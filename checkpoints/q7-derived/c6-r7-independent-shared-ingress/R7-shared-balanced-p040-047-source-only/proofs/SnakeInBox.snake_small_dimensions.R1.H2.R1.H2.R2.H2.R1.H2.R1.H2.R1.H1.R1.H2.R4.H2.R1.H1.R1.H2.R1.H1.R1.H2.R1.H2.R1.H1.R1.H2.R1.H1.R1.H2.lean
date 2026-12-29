import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4b292d1589ac61eb0f5c7e23dd47d23e15824252120e8c74aac017c8bec61e30347625752a68dcd5485b02e2226112258c44021f10f25652ae21d4a801580b411c08d045c22c115474239c2288e3089a388e203553719538b761610fe07e43ea04907b03c81e00ed else 0x771394d7087835b99df9e1a7865c12e01ba6dd23c12dc96e2dc853a370dca4e50d706b24b009392ca9604b0ce634b63550b969694b41711aa6d522e5259f5adac8289a330a4451428ca419baa55a47fa3f9a9c8fdd6a13649b6d506a5b529a93ac722e24888ea466) else (if page < 3 then 0x8f78fec7f840920241760b8432218c15e0ad17f8bf45f22f7afcd7aebb759715119ec236091aaa0c0860c4cf09b132898c4c108c12eeb0a03414609f84fa0b613d09e413826faf4d766b875afaca400a00d99a80c40321690b27be6339f01904c817313980f7ac66 else 0x9dfc7a65f71e19dec7a3613abdd55ea927286338aa1ca272e7338a79cbe2932f439945366cb2ead77cd9cb425d9852974a6c85d885242825ec56983195825e6568831417a53b29ad85ebfb5ddacd930c1d491c48f24f125897e4c2260c25e131b0ad7eebdb5b3acc)) else (if page < 6 then (if page < 5 then 0x64bc9a9943269651c9b194b27164b542994926f65049a296326ba6eec1d7551fc5ce2e923eaba78fcae6e9e4ba68fc2e8e3e94a85cd47da9b6aa1549aa4694ca92a586c77603acf422ce38f987c692bc9564b336b3e51f164bd2583c74bfcf2078c8f19e48f1b1ec else 0x78a3c72b16f199eebb5e78eee69e23b9e78b4dfac06cd3621b03d7cebc75a2eac9cece967433999cfce8e7353a29cf3a05cf4e7fa59b9eeafcdf96f7d625beb4ab6f9d5f363db17d87ec0b5f1af0d736b735a0d0f6833415a6928ba5fd3029db4bed842f91955274) else (if page < 7 then 0x3569ceb03b7fcc0f96b8bc1820b905c7f03971e2b96004ad96d0b67dffad9c40e0c701ce019001803c023671b36d99ec87625b05d7debcf5d3ad39f73d19e84f3f79f3d85eb6f5ea873d8a81550cd9becd7641b19d826beb5e5aded694f31dfaef977c3bd5e34f10 else (if page < 8 then 0x61a30a6fb98dfbef64271b98dbbd9ace96a6b3b5a62d1af7d7bd5daaecaf798c556dab6b210ad956c2b5f20b904bb127dd3f0a075002ab95538c4c60e36b17d8bd4bedccb1bd7314bddcc2e5f8d7b97234d1aa917b742456dcf6e648ce302dcb7583529b24d4c6b4 else 0xb7941aa0e36f0cdcbf3e02d98480ae617306f497a7bd3b0dcf69c97bdbb2eb930c36e4b9e04f05793bca5e49919c2ebcb1e4d91cc8de59722eeb5c22612b087847c20e12708584571f38f1d14e86c71ba272e38e06ca63372c394fca7358dac4d60ca8309984ec3e)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xc334f974033ebc344f9f0c9a049f4619746da00d1ae7ff405a349d4cd7268b34e9a34d2e6ff830ceb4df7065831970cb2e5ab2cd969cc3f027312986e0570219bdc0a66f3449a23915c8d24599d0bf3672e3831c6cdd5f1b36f9f18cb673a15f73cb9ddceb39f06b else 0xd106a0ea0b512a8ae4cf26ba14c9be85aa23514c99545f271a17c9a69d326da15d3fd3a69f5920a80648e9f791fa81649b411922d3664972494bac7fe3ef1fb4a3a3151968c9a199fccfde827877a0761d341da40d06505b0f3875a0961db483a0dd2768fe7a33e9) else (if page < 12 then 0xcce59eacef676b3ad9cf3459a0d2ee68f349631b16d8b2c5362ab1d665ec79642ccd6a17331999d4dd786bdb5ecaf857cb4a3992d40d756bb15d6aebd662b49978ad4e5ef2f3a45d236912b0b58dcb3d64b2d5a38cb4e8ef2d1a3ac9e557eaa955baacd55eae9a1f else (if page < 13 then 0xace561eacba86a836a0a9d74bdd30d1fa7fda549eae91e6c32e7d1168273f59ecced671210d9b0822e699fad99d7a96651e10eb6cb865718a59135afe40d5778eb50de3552998bc36ce064b637fa2a26d07687685cd3e98b359a63d32ea3335ba64d336a374cfa8e else 0x4d4a68933c9954c6a2c915e8ad893a2a91528a8453a2889f743927bccee58a4f589013c5f624f027793b89d5651b068f128703c199d4b0c77f11f1ddbeb87723b81dba84c7677a493ac65175abac5b1aa8d4387363861c20dfa6efd4fda2353d67cd4e58cf535a98))) else (if page < 16 then (if page < 15 then 0x85d40de069032816be89f42f957c53e25f0af807beb891c46e1b70d385dc2ae147093841c16e0a6c13605af0d776bab5c9ae2d6f6b6b5adaccc066012fd57e0bed5f0af5d786bbd5902c79630b115852c09600af9574ab853b49d84e8a7253869c14e026f53729ab else 0x20b83641ae0d41de0ed06d235c06507304501fe0f2078423a0f307783601aa0d3064831c4e814b12c88543d21cfdb9ed8f6bb5f4a8fd47a84f423a0fcc9e64d31b95ccae25692af90c485a429210905c81e35b1ac8d3c69234319f8cdc39e1cb0e386b432e1930c2) else (if page < 17 then 0x944450e3c11df89bc94249f13e8edc0b2056ac95643b85aaad2552829396d8a25630a8dd14285e3709de0eec7b93dc12acb867b79e4bba4f9a7943e49e44ee84ed948b4fd0d6d3143121506ae438216906c9904bb256105499c4b925512a03d01e50f110f0850419 else (if page < 18 then 0xbe4df0ef77767bf45f86fb3768bdadf82fab71ab8c5c5af856c3b60dafef537a7bd1de8ad65705b9a5c96e47719b8bdc56dd76d5b69db0ad816beb8ddc32d7569d6aeb572afed5b5672b4e3274de568a5e6152977a57a42d2234a5ac152b231d18d9df46325413bc else 0xc67e3473858d0d34ea034eda6ed35e9a3455a4bd0d67fb3fba0bd0567ef21b957c8564332ad90bcaae62b27d8f1c8b63b3255929c77645307d83dc1b60eb049806bdb5e1b31d7a8bf961e30e37a6bf7e19f0c37a5bf76166fe77f1bf65faee8793fc456216edf76d))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x506de4080aca8ba042e479cf2e0b594290888811e6b39490a80e61b2324a0a3f950540293b8e267bf1b04b2143b1e46400d5f2d777f555aab012199c3bae6a43ea1c3bab8d5623498d4cf4da66d436647119f8cf23f32cf153fa92c8867e31cb8e8c73e39b3afa72 else 0xaa3de299f747b9ec0bf85f8edca98ad08a2207567fb40cb68b14a721a0c00e3831bfd53aa7d5337473d0e8d6a9c2c28c46f34a9a557cf6970c3f02328a185a7328606548643542e9a3a7aca8162eacccaea360d83afa863eea246fa3514687b7604591136110b78f) else (if page < 22 then 0xdb7edb76d9b6bdb56d9f6cdb65db16d876bdb5bdad6d636a834e6438a30516b7e5c3d54cf626c23f758690f375b461a30193cc2b3ef3a314c50463fb28380015385758e64a3089159ed8d8a2f1d568829bdfd979158bddfd016b39aa424d55db539aa049273d47e3 else (if page < 23 then 0x1c50e247100196a1aac127c8d113d911c88828914a06ac34a1a10d0068c35a1a4045821810808104682165011787a8b46129684f280566c73a4e5014011c2b557ba4ed27dc927a344da268f6677276ebb6db573b99ddc2ee3af12f89744c68f947db196dcb6e3b70 else 0x917c30de6687ba2a301064f322474ba72f6101ba3c2909be32b56f936dcd0073952fcaba58eb90776517c47c3971dd064a5c459244e506cd2a7a0362122588075ba251ffd6617985c68c86bef6434bd176a9ad11da81a22d110887442220d1048800a80e4071838b))) else (if page < 26 then (if page < 25 then 0xac43baa46430a6e60d44ecd0cf5efc74e890fa867ec87c6a1458ab1c3398370e23c088dde76f32014a88b2048c2a1bd16edc42296393378d3974f63a31cd792b8f9f7ad346516a0022bbb91791fa6deb1c28f578da062f758eac6c1fba8d19f44905bac749b70b9f else 0x618219a43a1e6349d886e040230b9dbed65934a62744b6d9b03b2d7d48d2577722319fecdbf45ca348a705474321d3de214c8690280affa26b1bda92d89ca392d283434d9a6a12c85616283381bc02e0caacdc1997e26521e7096f64c21a473ece25269e96e834a2) else (if page < 27 then 0x5bcb6c85c4810a3ba002f2880aa260e096a837518394806103a424a8abaaa23ef603cf846f3085be70c8e5b8c5e2bbd15d646b2124fa5aa2f43a251e20c4a74027aa354eda56d2abaa898648f752a1550ad608e724384ce5870b316a0599167c0e3bbdb0a1b5cd20 else (if page < 28 then 0x180af06182c80811ddc2d72795b522ea1740c7f4d6472e478a103edb0cc924d1225739af27424aa259b54dad3ca1e3059a8858ea78e8fe0eb274ddb06a3f53b75735e06145fe1235aaedd46856e0967056cb2ef781b0342c06b459141323eab8c1c9684e4d9c23f6 else 0xb09c77acde2b372f82b502868ea8e9a78d3406b3cc1f3c5df52f28acb62589736b7eb74420a13315262ca44322099f5548e91764508e2c64b78afc56c7763d689581540a204f77d8bb45de52b294c575a4210908082241056ff6a870788e25801874920a9e6563f2)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0xb6e53dcfb2cf4be805dec8d528617db7d3c123f342cb20d0c17d0c61ab052f606514c6ee3746a8c558626db41b30cb13f66780aa3ae350415389435b97b8162279afb57fb150c931f2dcac0e23dcb03be7c6315fd30de242433519b000aa8666a39b00d84119ebdc else 0x4ab27309177501af88c025a148463b0c44c447c3b69a2c4af6666e6c689278d0d059483dcca92f32bd11c6cb1a312e373ec8a655aa1897ecab4446f183101b544969202540bb1410360cae2887ddb7611e8ea8f66017a24d31d55e595aca93c6942294597ad776bc) else (if page < 32 then 0x53e890e6f50be7e6af815acbdeaa6b741cb669449439719840c31f984a1bf8dfb460e2aa654df84f3b168a1949ba4cb7d822448045a40e42368b72a4ada96ec6743d1407e680e570b027a19d8c5b0935dea4e02d2b059474212d2109784b92b80de05e8280210107 else (if page < 33 then 0x63f49592a8a4c52535099a0cc4057b21582abc45e53065cd8cf510b38f5cd04563f5115125337b5c605e288742c9e1b2e82d27f5636be1ea88e6f18b37383dc0431931ab85ace997acad22a5952e3afd98d19a9df112bd20ec23952c15269bc82735935dd86136ca else 0x5b4d981eb0d1a63c5cb57e54a0be5dbe2e2486014c2d44640c5460730b99226b23f4b1bc820aa64d2368b144d27499cc852649262c60c69888b5860a2f19790e5aad0ae6178f71c4294a29cb27da27f586ea1e516635d3dac0572930484e6d26a2316a01781507ed))) else (if page < 36 then (if page < 35 then 0x648142d96ecd562b35ec0c02e008f921d63954b5f58334d2236d96d63b6f5b5fb7801fc5b7261a755a401970db658731a914cd868d7302ac978392c6882172c77d677b3b99da17e0c4463c0794c14ff362c750bcb1080701ce024c0e0a141898e690c68ded8dc927 else 0xb6b8779980ae62c1b6c596cf6d67228a14bccf833eaccc4274241231fe46e25782001495bb48c665cac3c4656a7118b10ccfcdf701d1ff412e0bc67508f02f4b1566c8ea688b4292fb90b19d0ce3119d820550e5d931987cfcabb8095ad404eecc66639669a98c59) else (if page < 37 then 0xe2cf08b88bc12e956e8b8bbc78dd87373813d2bddceed777fc7ce4df2eba6fc83de8eeab79bbbce10ee77a1bcdee5e6f2b9c5c77e1ef11b943cf1e5b749b905c34ddd702b90bcea7263abd35444e26492c43a0b3f2382e226324ca572ba2ea40cbe0ef9499717656 else (if page < 38 then 0xf1df803c39dd9f16f83fc4be13ee6780bae9e06eddf85fb91dfdec8796bce1de6ec0f5e3bffe22f3af9efbf1d8df10f6d37d3ceee58f1a7a85c73dc16df3a2db8bdfa6e479f5b80e5bee2b8d7bf1e05ee4b9ebc03e7bf3a395fb95e47f533749bc0ddb70479abbdc else 0xf44f6e3b75e61ec2f6d7b0ddf5ec4f947c0bdedef5f97fb11e50ee9f7abb97df6f347913cdde72ef7776bcc1e63edbfa23b8fdd2ee879cfc83e55f2e7977cd7e62f2cf97bc2de1b))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x12001f04a0660550c910801507b07a07109c08100d41a0870040a50580510de0b304f02911107d09601e04d0450d50210940840630060e808900b0dc0af0380fc02207e09b0dd0160920ef4da0f753b2bf07014004017a0770a70eb101018024 else 0x1108f4ac02e03110509719b1869984a96635c306c02754303c0cb5dc1c702b1330320f104417904b0860da03e05b0a309e0490fb0d908514301703511409a0a00c811206905c0ff0280140410430fa0730b10620b011507c0d6419088093037) else (if page < 3 then 0xe929f0680ec0df03b11301b12d0a80190c30e70e20540c227202c09805901c03001d1730cc03f10c05d0570100230b902a2011490c50db1042030ce5926060b700e09104704e6a30a605a05f11d0b60f80f60d10480b80ae0a910a076025102 else (if page < 4 then 0x7f0ba15d00100810b3500bf0122ea99e0e00b40720be03910e0e11066d50e61090a106e0c41031450000070e434d13e00a04c0c78c605e2341ba42211608c7d60530050f012e7d70a40d400300906b14100200f0131420420e300c4d702f0fd else 0x10f0cd0f40e508b01a0f51e90991de0600c10560aa0336172061000200b21ee11a0345c404613a03a03d0360610d80260b509d06d0d7)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x5318a106f5d425e0162041cb10d8a9a4f6aa609f248ae35a7c504f38c1102005085041111f09152ab5c4796a012c840704e63bdcfea26425064c30cb7d98fb71871a62f66b25f8e4 else 0x7f84c4c451b8da492402a0a4924253c86a09923a2027265c90a4bd920f249240e9220d1946b6d485130a39582d51c5c76b16a490592414a4446de328f4bc874942c4467263149a07) else (if page < 3 then 0x7c3c64924923f940864aa2e06f31544092470ba1649249245908b60223c5ccf30491d2559217e04340915a36ad3c896481f2083d27243f49248d68fc90344218190b61e924906724 else 0x2849180152e92e488a062263b2192490d0d20749248bc01c917e1b59bae40e2622c9dcf45d8ac22184d98cb9058011042ce9249111249226244a73749074546ec9138e75a2c23124)) else (if page < 6 then (if page < 5 then 0x9238249249242a4924924924924354924924923456f2492492492492492492492492483f9249119249243a49249235c8c575c94c4f2491bbe48a57d20dd439923b4f49a732000512 else 0x92492492492018cd2492492492454492492492492492492492492492492492492492492492491fb24924924924924924924924924924924924924924913b2492491cb242d3199408) else (if page < 7 then 0x9249249249236649249249249249249249249249249249249249249249249249249249249249249243c4924924924924924924924924924924924924924924921de4924924924924 else (if page < 8 then 0x9249249249249249249249249249249249249243e49249249239249249249249249249249246a4924924924924924924924924924924924924924924924924364924924924924924 else 0x9249249249249249249249248da9249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249244e49244cc913d24)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x924924924924924924924924924922be4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x549249249249249249249249249249249249249249249249249249249249249249249245f4924924924924924924924924924924924924924924924924924924924924924924924) else (if page < 12 then 0x924924924924924924924924924924924924924924924923da4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else (if page < 13 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x9249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249248f992491c324924924924924924924924924924))) else (if page < 16 then (if page < 15 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924) else (if page < 17 then 0x924924924924924924924924924924924924924924924924924924924924924923624924924924924920c48724924924924924924924924924924924924924924924924924924924 else (if page < 18 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x92492492492492492492492492492492492492492487d92490eb24924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924920364924614924924924924924924924924924924924924924924924924924 else 0x92492492405c924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924) else (if page < 22 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924384924924 else (if page < 23 then 0x9249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249225e4924924924924924924924924924924924924924 else 0x92492492492492492492492492492492492492492492492492492492492492492492492492492486d92492492492492492492492492492492492492492492492492490c39c924924))) else (if page < 26 then (if page < 25 then 0x9249249249249249249249249249249249249249249249249249249249249249249249249249249249249249248a49249249249249249249249249249249249225a4924924924924 else 0x9249249249249249249249249249249249249249249249249249249249249243a4924924924924924924924924924924924924924924924924924924924924924924924924924924) else (if page < 27 then 0x924924924924924924924924924924924924924924924924924924924924924484924924924924924924924924924924924924924924924924924924924924924924924924924924 else (if page < 28 then 0x92492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491d924924924924924924924924924924924924924924924924 else 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924) else (if page < 32 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924683564924924924924924924924924924924924924924924924924 else (if page < 33 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924))) else (if page < 36 then (if page < 35 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924923724924924924924) else (if page < 37 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else (if page < 38 then 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924 else 0x924924924924924924924924924923d64924924924876924924924924924924924924924924924924924924924924924924))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6f01f80bc04fbc05e02b007ef01f80bc0572d094cb00d803c01800b40540240064b015803c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240065681b405a025ad01e80b404b5a06d01680aeb405a02b006ed01680ac01b2a05501a807402c01580880152a05501a807402e01580880155606b01680ae500a801c00c00520260120022500a803400e00520260120022500a803400e00600290130022500a803400e00600290120022a40d2029012d481a4052027d2031014809f480a404e02593845e4c0a603300b8050027011001a4c0a603300d805c027011001a9c06e027003e701b809c00f9c06e02f013ee02f013801e9c052027003e7014809c00f4e037014809f380dc052027dc052027003ee02f014809e480a403200b00500250110012480a403200d005802501100129406a025002e501a809400ba80b404a005a5014809400b94052025002d280d4052025ca03501480975014809400b9405a029012da0290128017501680a404be40b203900ccc81640320099902c80840333205900c8056640b201900bc5812c05600f006002e0120034b80dc02e007ae03700b801f700f805c00f1404a015003801800a80480092a05500a80165406a015002d501a805400ba807402a005,0xebb0e8d0e5f0e310e1b0db70d530cef0c8b0c5c0c2d0bfe0bcf0ba10b3d0ad90aaa0a4609e2097e091a08eb08bc088e0860084a07e607820753072506f706ca069b066d063e061005e305b6055204ee04bf049104640435040703d803aa037d034f032202f502c702980269023a020b01a70178014a011d00b9008a005b002d0000) else (0x7f02080fc0770407e03b01bde81f407a02dfa03d01a8077e80f406a02df406a02d00ede81f408203dfa04101e8076f408203d016fd02080f405b7a04101e80d7e810407a0358203d01a8076080f406a02df4076035016c101e80ec06be4082039014f902080e406b7207901c80dfc81040720379b84be6e1299b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016b703b80fc06fdc07e037013db81dc06e033ee037019805edc06e033013f701b80cc04fb80cc04e017b701f80dc067dc07e037019fe037019805ff01b80cc04f35096cd42533405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a80900296a07501a8096d40ea03d01af501a80cc02b6a0350198097a80d4066025ea03d01a80cfd01a80cc04b33095cc816407201d00d00660220094c816407201d00d80660220095981cc06a033b301b80d4067cc06e035019f603701a80ce5e1299702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e,0xe570e290dfb0dcc0d9e0d700d430d140ce60cb70c890c5a0c2c0bfe0bd00ba30b750b470b190aea0abc0aa60a900a2c09c809640900089c086d083f081007e207b307850758072906fb06ce06a1068b0675061105ad054904e504810452042303f503c60398036a033d032702c3025f0230020101d301a60190012c00c800640000)) else (if page < 3 then (0xfa06d02e8136980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340da04d022ed02e813408bb409a04b006dd026812c01bb409a04b022dd026812c08b9605b026812f5816c09a04bd604f026812ed813c09a04ba4850692137a484d692129f206902c8126900c803401400920460220022c8144092047b204902381168e117a303180cc056024011c084006a303180cc056027011c084006c7027811c00f8e057027811eb813c08e007c7024811c00f9c092047003e3813c0920479e049023801e8a127a203100c8054026012008a042c502a811400b8a04d02280172813408a005c502a813408b5409a045002e2812408a005c5026812408b34092045002d0426f4109ad0425f41096d0425340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01c00c004140060020008203c01c00c00410204101e8086080fc07a021fe03f01b807ff80fc06e02ffe04101f807efc08203f017ff02080fc05f7e04101f80dff810407e0378203f01b807e080fc06e02f,0xd440d160cb20c4e0bea0b860b570b290afb0acd0a9f0a710a420a1409e609b809a2098c09760960093208ce08a00872085c07f8079407650736070806d906ab067c064e063805d405a505760548051904eb04bc048d045f04490433041d040703f1038d032902c5026101fd01ce01a001720144011600e700b9008a005c002e0000) else (0x1ba07d02e816fe81740b604dfa05d02d8156e816c0aa04dfa06102e816f081740b604dac851eb2125ac845eb21158103c81840b35806c01800b205602a0120031b207902c8127c8164092019d903c81840b3e40c205900cf90308164093e40b205500cf902c8154093e40c205902af902c815c033e40b2057024f903081640afe40b205702ad5c26be40ee05902bd581ac07602f015c0a404600b6b81640ae017d702c815c08f640ae04700beb817c0b2057be05902b805ef81640ae047b2057029811fc81d40b2055d502c815402baa05902a8116c815408a015d502e81640ab740b205500add02c815408b640aa053022e9816c0ae053e605b02a814e9e149a785069e135a784a7f81bc0be04fa703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ebe04f023803f7813c09600fbe04f025803f7813c096047de051027811e9a149a685069a137a684b69a129,0xbb50b860b580b2a0afc0ace0aa00a8a0a740a5e0a480a1909b509860958092908fb08cd089f08710843081507e707b9078b0775074706e306b406850657062805fa05cc059e05700541051204e404b504870459042b03fc03ce03b803a2038c0376034802e40280021c01b80154012600f800ca009c006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x7f037813c05fde06f033813ff81bc0ce02ffe06f033813ff81bc0d602ffe06f035813fbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027f1037819c05fc40de067027ff03881bc0cfc40de06b027ff03881bc0d76d0a2f681f40da02ded03e81b409bf40da04d016fd036819405bf40da065026f681c40da02ded03881b409bc40da04d016f681f40e206dfa07103680b7e81c40da04de206d03280b7881b40ca04dfa0710368197681ac09a02dfa06d0358137e81c40da06be903c81a4053e40e2069014f90348194053e40e2069032f9034819c053e40e2069033d8429f610a0d842536007002000c205e02e0140041840be05d02cef81fc0be01ffe05f027807f7c0be057027ff02f815c09ffc0be05b027ff02f816c0affc0c205f00fe102f813c03ffc0c205f027e102f816c09ff40ba04d00eee81f40ba055fa05d02a8076e815409a01dfa05d02a8137e81840ba01dc205d0268077e81840ba04d,0xb630b350b060ad80aaa0a7c0a4e0a1f09f009c2099309650937090908db08ad087f0851083b080c07dd07af07810753072406f506c70698066a063c060e05e005b205840556052804f904cb049d046f0441041303fd03e703d1036d033f031002e202b302850257022901fb01cd019f01710143011400e600b8008a005c002e0000) else (0x7d03a81b407bfa07d03d80f7f40fa07b03afd03d81d407bf40f607502ede81f407c03d81c80d405a01d7d81fc0f605bfe07b03980eff81ec0e605bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85c6f2149bc8506f2137bc84d6f2129bc03e010007903b01d00d0038f903c81a40b3f208103c8167e40f207502cf903a81a40b30207903a8167e40f207702cf903b81a40b30207903b8167c81dc0ea059f703c81dc06fe40ee06701bff03c81dc06ffc0f2077033f903b81cc06ffc0f2077039fa81e40ea035f207503280d7d40fa07903afd03c81d406bf40f2075032f903a81cc06bf40f2075039dc429f710a6dc4293710a0dc426f7109adc425f71096dc42537007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103480c7c40e2069028f881c40da069f103881bc0d3e207103781b7881bc0da069b78516dc0ee03f01bc0d406602700bbbc0fe06f017f781fc0de04f,0xb570b290afa0acb0a9d0a6f0a0b09dc09ae09800952092408f608c808b2089c08860870085a084407e007b107820753072506f606c70699066a063c060d05df05b105830555052704f804ca049b046d043f041103e303cd03b703a1038b0375035f03490333031d02b9025501f101c2019301640135010600d800c2005e002f0000)) else (if page < 7 then (0x1b00b8050026412808800c5c826412a019b9050826412f7209904b8256e416e09904beb02d813c097049021802dae09904b805f5c16e09904beb826412e087b704c825c10fae09f04c825e7c132097043ea826412a015d505a826412b32095042805754132095042da826412a085d504e826412b3a09904a82173015809c046822810800cc6053025811c088043801b10148094046022010a0048082040f20418103c81c40830207d03c8106040fe079020dfc2f37f0b8dfc2c37f0a7dfc2937f0a0dfc26f7f09adfc25f7f094df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f81fc0de03ffe07702f80fff81dc0de03fff03f81ec0dffc0f607701fff03d81dc0bffc0f6077037df42f37d0b8df429f7d0a6df42837d09bdf426b7d096df42537c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079fa07d03a80f7e81d40ba03d,0xcb50c5f0c300c010bd20ba30b4d0b1e0aef0ac00a910a620a330a0409d509a609770948091908ea0894083e07e807b80789075a072b071506ff06e906d306bd06a70691067b0665064f05eb0587052304bf045b042c03fe03d003a1037303450317030102eb02d502bf02a90293027d0267025101ed0189012500c1005d002e0000) else (if page < 8 then (0xee05f02c015e0a604700bbb817c0af055029811c02eef057829c11fde0bf057829fbc15e0ab047f782fc15e0abef05782ac14f7e0af055829fb01780b005682a814808cbc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b415a0a5046de82b414a08dbd05682ac05b5a0ab05280b6b41560a5046de82b41560a5eb05782ac057760af05580afac1760af055f582b415602bbb05682ac0575e0ad05580afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014dc82a414a029e905c82a414b720b10548297a41720a9053f482a414e0a5b9054829c14b6e0a7043809f9c15e0a7043f382dc15e0a7b7057829c10f520a7043809f9c1520a7043db82a414e087e705782a414f5e0a9053821ed01580a80528288108024e405a02a014a0a20420092d414a085012da82b414a085a9052821404bca0a90528216d41520a5042d682a414a025e505682a414b5a0a90528217601700a004c8258128088d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018,0xecc0e760e200df10dc20d930d640d350d060cb00c5a0c040bae0b580b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870081a07c4076e071806c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d2037c032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (0x72835418a085cd062821408baa0cd06281175419a0c5042f2835419a0c580030417c0bc05802800810106082e40830106082f4173820bf05c8106020c105f82e70417e0bd05ce002fc1740b6057027807dfc0c005f82e816c0ae01f7f030017e0ba05b027807dfe0bf057827efc16e0af01fff82fc1760afbf05d82dc07ffe0bf05d82dffc1820bf057e082fc15e09fc105f82ec15f800bd05d02d015809c01e7e030017a0ba05a0270079fa0bd05680f7f417a0b501ede82d415a03dfd05e82d415b7a0b50568277f41820bd01ee082f415a03dfd06082f415bfa0bd05d82b7f417a0bb05ade82ec16a0adf806002e416c0b405400e3e41720a904cfc8304172099c105c82a4133f20b905a8266e416a0a904cfc82e416e099b905b82a4133720b705a8267d817c0b805b829812c036f605f02dc1640a604b00dbdc1720b701bdc82dc14e037f705c82dc14f7e0b905b80dfdc17e0b905bdc82dc1660a7f405e02d41640a404a00d3d41720b5052fa82f41720b5f505c82d41677a0b905a82cfcc16e0b3019dd82dc166033bb05a82cc067e60bb05a82cef81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02e,0xdbf0d900d610d320d030cd40c7d0c4d0c1d0bee0bbe0b8f0b390ae30a8d0a5e0a2f0a0009d109a209730944091508bf0869083a080b07dc07ad077e074f072006f106c206930664060e05df05b005810552052304f404c50496044003ea03bb038c035d032e02ff02d0027a024b021c01ed01be018f01600131010200ac00560000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1fa0dd06a8277741aa0cd02efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0dd06d8357741b60d5066f083741b60cde106e836c1abc20d904c8167d81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b825c0afee0d7063825fdc1be0d7063eb834c12e057f706b834c12fbe0d7069825fd01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054f506a82540abea0d50628257741aa0c502aea834c12a055f506a834c12baa0d30628257d41aa0d3062ee83541a6095dd06a834c18be60d706a834f6c1ae0d5069f7034019e0ca063023809ddc0de068033c18c08e02777037819e0ca063023809dde0df067831fbc19e0cb047ef833c1960c7ec06803341940c40460133b01b80d0066831011804ced06e833418bba0cd06582377419a0cb062f5836c19e0cbdb066832c097be0d7067831f5c18e087023f3835c18e087e7067831c10fae0cf063821f9c1ae0cf063ea831410a045,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0a940a3e09e80992093c090d08de08af08800851082207cc0776072006ca06740645061605e705b80589055a052b04fc04cd049e046f041903c3036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041e20ef068c041e20ef076ff03bc1d40e606702b80ddfe0ef05781bffc1de0cf037ff83bc19e0afff077839c15ffe0ef073833ffc1de0eb057ff83bc1d60cff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075fe03c01da0ea07203300d9da0cd05681b7f41da0cd056fe83b41ca06dfd076839415be20ed05681b7c41da0cd056fe83c41da06dfd07883b415bfa0f10768337c41da0e5056fe83c41da0e5fd07683ac15be20ed07582b7e01d20e60720320150068f907883a4153e20e907282a7c41d20e7054fa03b01d00e506202900c9c20de06e03601a00a00304001c20de06c03401400608003841b80d806802800c101070837c1a3fc0e006f836819c09e02f7f037c1b40d606702780bdfe0df06b817ffc1be0d704fef835c19e05fdf06b833c13ffe0df06b833ffc1be0db06bef836c1ae0cfff070837c0bffe0e106f827f841be0cf04ff0837c1ae05fe106f835c13ffe0e106f835f841be0d7067ff83841be0dbe106f836c1aff80dd06d035019809c02e7e83741aa05d,0xd4b0d1b0ceb0c950c660c370c080bd90baa0b7b0b4c0b1d0aee0abf0a900a610a320a0309d409a50976094708f108c2089308640835080607d707a80779074a071b06ec06bd068e0638060905da05ab055504ff04a80451042103cb03750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b40085002f0000)) else (if page < 12 then (0x4001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1ee0ef05fff83ec1be0bfff07d83bc1bffe0fb07b82fe020ff07b82fe000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07682f40fbfa0f507682f6020fd05e81f6020fd07a81f6020fd07a82f6020fd07a83b7f41f60ed05efe83ec1ea0bd8083fc1fa0fbfe07d83c81d40da05d01ebfc1f60bb03dfe83ec17607bfd07d83ac0f7fa0fb07981eff41f60f306dff83f41f60bbff07e83ec1d7f20e905c81e6020f905c81e7e41ea0b903cfc83dc172079fe07c03dc1e40e605b01dbdc1ae0b703bfb839c1ae0b7ff07b835c0effe0f706b82dfdc1e60d705bff83dc1e60d7ff07c83dc1aff20f7079835ff01f00f50790390168074f506a82d40ebea0e506a82d7f41ea0d503afe83d41aa0b5fd07a83941abf20f506a82d7f41f20f506afa83cc1aa0b5fd07a83cc1ab0007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083c41620718083c41da0d1,0xee30e8c0e350dde0d870d300cda0cab0c7c0c4d0c1e0bee0b970b400ae90a930a3c0a0d09de09ae097e094e091e08ef08c00890083a080b07dc07ad077e074f072006f106c206920663063405de05af05800551052204f304c404950466041003e103b203830354032502f602c702980269021201bb0165010e00b7006000300000) else (if page < 13 then (0x1f703b7d40e9f10387bc1ddef0377b41d9ed0367a40d1e10707840c1df02f7741b9dd02e7641b1d702b7540a9d306973c19dcd06672c195c906471c18dc7023714189c5022704181c10206fc17dbf01f6f4179bd01e6e4071b705b6d4169af0176b4159ad0166ac155ab0156a4151a901469c14da70136941499900c65c12d9700b6541299500a4001fe0fe07e83f01f60fa07c03dc1ec0f407803b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4041fc0fc07c03c01800808083c41c20c18083e41e20e18083f41e20c18083f41e20e18083f41f20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20e18083fc1f20f18083fc1fa0e18083fc1fa0f1,0xabd0aa70a910a7b0a650a4f0a390a230a0d09f709e109cb09b5099f09890973095d09470931091b090508ef08d908c308ad08970881086b0855083f0829081307fd07e707d107bb07a5078f07790763074d07370721070b06f506df06c906b3069d0687048f02970240021001e001b001800150012000f000c00090006000300000) else (0x3001500400145b02a006c028b405400d00515c0a801700a2b015002c0147e01f0047c0060011ea0150047900a302464012004780040011db00d804768034011d400a0047f807c009f0024c0c1c0060009eb024c0ada809302a6a015002790093024640120027800930206001000276c036009da00d002750028009ff022c0fdf808b03e7e01f0017c008b030700180017ac08b02b6a022c0a9a8054005e4022c09190048005e0022c08180040005db00d801768034005d4022c05150028005c9822fec1e20cf03d81c409ff60f106581ec0e204bfd07c82b40fa079016fe83c415a07d03880b72c15e0ad02580bc05bf20f105481e40e2029c505582a408a02b014fc837413207902e80677c16e09902f80dc0338e0b704c811c06e019b705a826406e03500cdb82a4132037014806601080402080ff83fbfe07efe83f3fa07cfd83ebf20f8,0xa2a09fb09cc099d096e093f091d08fb08d908b7089508730851082f080d07eb07c907a7078507630741071f06fd06db06b90697067506530631060f05ed05cb05a9058705650543052104ff04dd04bb0499047704550433041e03d5038c034302fa02b10268021f01d6018d014400fb00b2009b0084006e00580042002c00160000)))) else (if page < 16 then (if page < 15 then (0x1980c80260123f00f8043e0030010f500a8043c8024010ff818007e0207e03000f8040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c00240103f816c07e01b7e02d80f8036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b5b010c06d800b602000dbf816807e01a7e02d00f8034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d2d0086034c005a01000696c0b401b00d3f015c07c0177802b80e002ee0057018005dac0ae02b00bb5015c0540176402b809002ec0057010005d6c0ae01b00bad015c0340177f02b00fc02cfc05601f0059e00ac03800b3801580600166a02b00a802ccc0560130059900ac02400b3001580400165b02b006c02cb405600d0059fc0a803f00a3f015007c0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051900a802400a2a0086028,0xb650b360b140af20ad00aae0a7f0a500a2109f209c3099409650936090708d808a9087a084b081c07ed07be078f076d073e070f06e006b106820653062405f505c605a405750546051704e804b9048a045b042c03fd03ce039f03700341031202e302b402850256022701f801c9019a016b013c010d00de00af0080005100220000) else (0x5a01d006cd0068016d0068017a00d002cb005d600b89004c90148026900480164802400f1c04e0078e017003ce00f003dc01e0078a025002c500a8016500a80162803400b2803400b5006801650048016a009002c3801e1400b0c00f1801e6007b003f02377dfa2f3d7c2b4ff03f00fc07cfe07801f80e1f80f003e01c3f81c007e0307e03800f8060f007001c00c1fc0d603f015bf01ac07c02b7003580c0056fe06a01f80a9f80d403e0153c01a807002a7003500c0054fe06701f809df80ce03e013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267e03300f804cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247803200e0048e00640180091ac0c802b01235019005402467032009c048,0x96b094b092a090a08eb08d708c408af088e086e084d082c080b07eb07cc07ab078a076a07490729070a06ea06cb06b606a1068d067a06680657063f0627060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 17 then (0xe2061028f102881278814409b840a204da204d024f1028813f0814409f4409e049a204f026c7021c5021fb01d80aff01d80afd80f4077e80ec067c4082031e2031014c101880a6080c405b880b40530406202fc405e0299c047840820218202100ce101080760808403b8404201f8202100fdf00f803ef807c02ff808403fb605bbb01dcf807e7403b6c03f6c03bf00ee6013d1028d880c6840434406344043880861004d1006e200d8401b4401f8803e1007f80363c01f3c05e00f9e01f007de01f007cf007801ef007801fe00f003c68036680b401b3403a00d,0x6d406b3069206710650062f060e05ed05cc05ab05970583056205420521050104e004bf049e047d045d043c041c040903e803c703a60385036403430322030102e102cc02b702a2028d0279026502530240022b0216020101ed01d901c601b3019f018c017901650152013f012e011900f800d700b7009600760057004200210000) else (if page < 18 then (0x688236c411b4208d8d044e8823ec411f4208f8f044c782373c15e08faf04f823f3c11e087af047821e7c11e087cd05682373411a085ad04682167411a085cb045d5822e3c1171a08b99044821664112087c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c505282171412a085a504a82171411a085a504682165411a08593043c5821e2c10b0e085f6073019f703980cfd81dc0e7d40e6033d604b015fb03580afd81ac097ec0de06bda06b015f7033809f7819c08fa40ce027de069033e502280974819404bb40d2065f3039f28197d816c0977c0b604bf605d02ddd02d812ee816c0a77c0ba05b,0x773075e07490734071f070a06f506e006cb06b6069406720650062e060c05ea05c805a60584056f055a05450530050e04ec04ca04a8048604640442042003fe03dc03ba039803760354033f032a0315030002df02be029d027c025b023a021901f801d701b60195017401530132011100f000db00c600a500840063004200210000) else (0xe50628297b41ca0a5ed0728317a41ca0a5ed0748397cc1d7e60e7f3072f583979c1cbbe0db069ef83741b7e20e1068f8834419bc20d1066f8834419fc20d1067e8833c19bf60bb055fd82ec167760b3055df82ec1577e0bb059de82ec1577a0bb059df82f4177e20c1058f882c4153e20b1056d882b4153e20b1057e082c415f620af054d882bc15bc20a104ce082841334209d04cd0827c133be09f04bde827412b3a095046ed02e813c09c049022b6c1777608bbb049ed827eec13f3e08b9f049ed8276ec13b3a08b9d049cf82774c1276609397049ca824f401600a00470230111a20b1d1050d882874411362089,0x77c075a0738071606f406d206bd06a80693067e066906470625060305e105bf059d057b05590537051504f304d104af048d046b04490427040503e303c1039f037d035b0339031702f502d302b1028f026d024b020201ed01d801c301ae01990184016f015a01450130011b010600f100dc00c700b200690054003f002a00150000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0xe805c02d415a0a904400a3ec1be0bf04e02481157106601b00b80500268110019fa0f107703a01a00b003f81bc05fa00b0050022c111d80dc068032018808c02601228209c02e00f004001d00a0032fc0fe07703841a00cf063023810007f03d01d809c03ea603901a80cc06402100b8050027011001a680b402080e006a03201200740294f07002000c205e02e01400411703901a80cc064021008a6a09c02e00f004001d00a0033f81e008003f81d80e206e03401780a003e0187f033810007f03b01b80bc050027811807c00eb8830010004101f00e0060020ff07703041600af053023805dda0b4052828810802d0125c02d014009c04c825811008400c0052980cc06401b00b80500240110019f20f105c02a414c088014780380102079020d40218108028b6043021006dd80dc068031018008c0260103601aa0c105a828013208800c7f02d810007f03b017809e03801b80bc0520168003841b00d0050027c12e060a603841bc0d806a83401980a0030017c0a004f026811001e00cfa05f02f01760b20556c035c16e0b504c8250110018fd07a036c1b00d706a82500a97c07e03841ba0d504001f40e806c01e7f83c41d80e806802c00e1fa0f107703a01a00b00384a015006801c00d4060029002ff83d81b00d706a82e813c09c04b0248114056be03f010007d03a01b00c204d01e7f83d81b60d806b835412c0569602b00d803c01a80c005a02900645c0b403a00f007002400abc03e01ee0d705b82000f207403400e36016e0a004c82501100189402a00d003801800bc052007f607083781b00d706a834014009604a81800adec0de06e83601ae0d504b02540adb00d705b82a414009900c6c035c1aa0b705a8280132018d806a82dc16a0a004c8258031fa0ec06a834019a0c40460132e00f004001fc0e206802780c2e00f004001f40e206802680c3c018007f03881b00a004101c00c005e020fd05802b41540a404600b2000f1076034016007903480a7ec1ea0f3ef07582afbc1d60cbe7063829fdc1ce0a7ef073829fa41ce0a7e9073831fdc1d20e7,0x17c4176e172516c11651161515b2154e149c141213a1133d12e6128211eb115410f0108d10370fba0f490ef30eb70e880e590df60d930cfc0c980bcc0b830b200abd0a3f09e90993092f0898082707c4075306fc067e062805c4052d04bd0467040403a1033e02da027601ec01960132011000ee00cc00aa00880066004400220000) else (0x10007883b019e0b005781c3681820bf057827012408aa083c010007f03881a009e0308003841bc0dc06c0183741aa06102ee002a010004101e00e006e03001780a40480089a83001580a8040010407803801780b405202400464a31082e8075f20f107603841a00b005481c3b01760b0056829011802c9a02d00fa07901e00d405202400a66831014809404402140097007802000e206b03401400617007801fc0e206c0340140061f20d705c028013208800c005ff01e00e406602f01600ad05202300d802cfc07803b41c80cc05581b3601aa0b8050026411008500c5a02100e804401e00e00480140060027f03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400af107703a01c20c105801c3fc1fa0f107703401600ad0387f83e41e20ee06802c0152070a0030010004101f00f00717e07883bc1be0af04001fc0ec05e01f7f83c41c20d806b82800c1fe0f107603a01a00b003c81a40532f05b01d807c03801b809802d7105401a00700300148098011fa0da06082f413c0920454001fa0f106802b40f2069014cb015806c02680f006002d0157e83740c205dbe03f010007d03a017009a041016cb015806c01a80c005a02a0064a415c06e01f00c005e0260074a40a00300100038018008b405401d00d003c01c00d40600290120050011ac086042015ab810c084017780218108070ce043021009dc00860420183fc1b00d7069031812c056e805802bc1520a4044021c051a80b404e02541080148003f41f40f4078835419a07cfe07d83e01ee0e605b01db5010c08402a66021810804cb40430210069fa0f807a03c01d80e006e030017808003e6b833c14c096047022010e006d006682b41520a004702225c0c805701fc0e204801f00c004c00efd07883841b00d50500182820b403a00f00700350120052d812c07602b00f8070032013007803001680900190007e83d01d80bc055827813809204501f2b010c0840165901c80d4066032010807403401980880253303901a80cc064021008bfc1b40c105f827012408a,0x17b91762170c16a8165e162f159814f314c1145e14081397134112dd12791216118c113610d310570fce0f380ee20e7f0e1c0dc50d470cf10c810c1d0bb90b630aff0a9b0a6c09fb0997093308dc0845081607e707b80789075a070406a1065805f4059e056f054005110487042403ce035002fa029601f10166013700ad00560000)) else (if page < 22 then (0x3621a774f19df4e19d726189725188f1117ef1017e70f17defc1746fb173ed215f661126e4d117e2f10dfb81c8da40880045c01e007f03881a00a0041017d240a00300100038018008a0814006002000700300117c07e02000fa074030813407802dbe03f010007d03a018409a041016c001fe0f1076033c160070e106b82f816e0a004f823803db00d706a82dc16a0990440062800c004001fc0820380178083fc1fa0f407882ec15a07cf603f01dc0e406a03301900ac04201b008b601ae0b805b82801320940444b015807d02680f006002d0124b015806c026810406a0300168092fc0fe04001fc0f407602f00bef81760b005782b414c08e01750018008002080e006a02d0104a418008002080f8078038e405a02a014a0a204200d40534e06701b80da05e028013c09a046022fe030010007d03c81b00b804101a80c0041d00b805b82bc1520880144a015006801c00d405a0290047f83f41e20e805802bc15a070fc07603001680b0056829013808c01e00b3f81f40f6066032018408402201080480152d05a01d007803801a80900297b03901a80cc064021008af01760b005782b414808c0167ec0fe07dfc05a02000fa074036017007803801a8090029d80dc066832818804cb803fc1e00ef05782000e206c02800c39816c0a8053828810c037014dc01e008003881b00d0050020ff83f41f60e106f827012408a8003c41d80e805e02c015a0a403800b36815e0ad055827813809204550018007d02080f80700300105d82d41600ad055029011802cff07883a01c20b005781c25c0ae038813c07c02f0135802b41540a404601f408203d0167883b81d00cd05802b40e1fe0fd07883b81d00b005681c3b81bc0cf065031809dfe0fd06d835c1aa0caa0030010007d02080e005a020,0x1472145a1442142a141213fa13e213ca13b2139a1382136a1352133a1322130b12e71283122c11d5116410f3109c10390fd60f720f1c0e920e2f0dcb0d5a0cf60c930c2f0bd80b750af70a6d0a1709b3095008c6083d07d90782071f06fc0665061c059e053b04d7047403f60393032f02cc0276021f01af015900f600ad00640000) else (if page < 23 then (0x25605a01d007803801200549c0b403a00f007002400a92816807401e00e004801533021008802400a0030013c81b407a03b01d00e605e02e016c0a404a0194a41d407a03701b00d604a0155041cc07603701a00ce0460135041c807403601a00ca0440124f01780a003e018008003e01600700300117904f017807c02000f805801d4104f017807c02000f805801d3502800c004000e0060022fe050018008001c00c0045c410c046013005801c008003d2410c046013005801c008003cb410c046013005801c008003ca410c046013005801c008003cdc10c046013005801c008003df410c046013005801c008003d0410c046013005801c008003dc41080440120050018008002d241080440120050018008002cd41080440120050018008002ca41080440120050018008002dfc1080440120050018008002d041080440120050018008002c3620683400a10307c60ca0257c43b905f00fb901b382c0061b30cf414c026cf06260a00106242d304b025002c0149860f603b57c049022802400ab24569049004ac9022810c08400500180095a01140840050012b4022810c00a00374307901cb8183a81cc0e403501980c9d08e060ea07201a80c9930c460b601b5d02d2828813c02200f5e62de8288045740b4e0a20115bc2d3827803d698afa09c00e64c31182e8075920c3e0ba01d6242fd82d0069bb8d8a0da02d6c706d016b4f19cc1980c802601233b8330099a78cea0c802469c33983200919dc190048e046ed07001837783800c1dac1f807cddc6c7dd86c5d8c69f,0x11ce1177112010c910720fdb0f770f130eaf0e250dc10d5d0d060caf0c4b0be70b830b1f0abb0a5709f3098f092b08c7086307ff079b07690737070606d506a406730628060305c40592053904fa04bb0496043d03f103bf03730341030f02dd02ab02790247021501e301be0172014d011b00e900c40092006d0048003000180000) else (0xee070835c1a00cf063023809dc20d106401380917e07f03841b80d8068028010007f03b01b80c005701f7d01f00f607203501980c805a02100e8045c20de06c03541a00cd0500183f81e00e606702f81600af05302380fe0710174a01500a703400e006e0300148023f81f00e606f03601ae0c605b02580ec056b605a829406c029012de01f008003c81d00d005701c7083541780b505002741194406a82140c805402401140850007e83841bc0d806a8182580c805601b009a04801e00d4060029bc03e017207f03e81e40ec06801afe03e01c80dc06c03541880b404a01d00a97807c02e410007d03c81d80d0035bc03e010007f03c81d00d003701aec03541820a9050026411008500c5e01f008003c81d80e806800cde01f008003e81e40ec06801a80a7d01c20dc06c035c1aa0d0050025c12806002a7a037c1b80d806b835412e09402a5301ba0cc03e81b00a004d02200b6f80fc06e82000fa0740388134079c20db06c035c1aa0d00500182500a803400e006e030014801fe81c80d4066032016808403d01a808803c01200553819c06e0280118017ae0c6053027c1100870037e83d01b60d806b83541880549b02d80fe07601c00dc05e02900b6222de8288045c008d04281c40da060d805c02dc140099044021c031930b4e0af05682ac14409e01d008803db00d706082dc13208800c53819c07f03b81b80a004f02300fc01ddc0c105d82c015e0ad04700baf00f807203501980c804201e80e806802c0110072000ff07083701ae09903050018008002080f006e0300106d02f01600af056829013c09c049023011402cfd070837417409e049022a980cc03601700a004d02200b6500a8034010406e02f0148023f010c08403e7f021810807ea9053821004f32097042005fc41d2069990448123f41da06dac81c80d406603201080454703901a80cc064021008a8a07203501980c80420114ac0e406a03301900840229381c80d406603201080452503901a80cc064021008a2a07203501980c804201147016809c03a0170078038012007802800d5902d00e803c01c009002a8a05a01d00780380120054cc0b403a00f007002400a,0x18b0184d1811175f16d5167215db156a14e01497143313dd1379132212a4123311a9113810c710570ff30f820eeb0e7b0e0a0d990d360cd20c2f0be50b8f0b2c0abb0a890a4009dd095d0907088908260782072b06c7063005da0576051204e304b4048504560434041203f00399034202eb0294023d01e6018f010500ae00570000)))) else (if page < 26 then (if page < 25 then (0xd405a01f40f2075bf05f01fc0fc04001fc0fa07303701b007c03cee06d834019e0c6047013a500a803400d40600290130022f80fc04001fc0fa07303600f006b5a0114049005002777032017404801d00737c19006102f8123b81900be05802a811c0480177e838419a0c40568132000f907083701a00990304001b40c105e02bc14009c04902280817007802000fe071036013c061dc0de06b834019e08702756804500a40140098003841b00d506682800c10007883b81d80e803867506d03200b4048ff077034416e0af04380bba41900a903481228008002080f807003501800765c0ae03700f806002f014801efc0fe03f81f40ec06e02f00fafc0fe04001fc0e206702f015c07d5a011400a0030012f01680b005682a81500a204a823006a02c014fd03b81d80eb06502aa580ac03881340780300168092000e106c035c1a00bd05d028012408a0304001c20d806b833c140060fd06e02d414009d042d3819c06e02f014009e027003df81fc08003f81c40bc05701b80bfe01e008003c81d00e206c034015c0a00380186c02dc1520a004c821c031c20d005802b413a08e0445f81fc08003f81e40e205e01b80befc0fe04001fc0ec07102f00dc05ffc0ee06002d81600af053027811c07f01b80ba980cc03881700a004d02200b6fc0fe05f82dc15e08003f81d80dc05eec05e02ec1600af056823005928056829410a06801c00c0052008c405682a412808c0440216c9024811408400900280097c07e02000fe07d03a016c0aa03c9a035416809904a81f40f203c01a80a4049780b0056829011807d03681376603701adf81fc0df04001fc0ec04f01b80be000fd070836c1b00d703070837c19e0ba04e0248115c20df03f817f2011e04e02400bafc0fe07782000fe07602f00dc05f7e07f02000fe07602f013c06e02fa603300fa075036014009a04401e8033901580a8052821c05a029b803c00fe07903881a009e030a703380fe050027812808c00ebe03f010007d03c81b00b8035016f603701a00cd06202b40997807c02000fe07d03c81a006e035b803c010007d03881a00a002d,0x181817dc174416ee168a161915da158e155214ef14a6144f13d1136d131712d81281123711f811a211661102109e103a0fc90f8a0ef30eaa0e460dbb0d640d1b0cb70c460baf0b590b030a920a21098a092608a8084507d4077e072506b4062905c605a3053204db04850456041a03a9033802ba02640200019c012b00d500640000) else (0x3fc1e20b705802bc14c08e0175bc2be8278138061010ed835c19e0cd047021c09d3605b01d807c03801b803c00fc20d704c825011008700c4001fa0f4076037017607cd706782dc152088043e4012002400a00300124c0a603300d805c0270036b833c16e0a6047022010fd80bc05a82c015a0850167b03781ae0d506302580ade20cf05f02bc14c02eb260c8024688310148094042d2419c0cc03e81780b6050027813408c044d605b025c12408f00b780264112070ce05701b80bc050027811807c030017809b3017a0a5046822a5c0ae03580f806002f013003a800c003f81c408203801b80c00414006001f408203701800bc040019ff07883841b00cf0500183fc1fa0e106b8354140060a0813c0920300178080018008a081c409e03001780800180088003fc1c20d806802e813c09204682280c15a02500a805282280d003801b80c005200aff07e83ec13c09c049022b141680a8052828806a029d706a8280132094044021c0313405a01d007003701a809c04801700a7883b81d00c105c82c015e0ad04681c005d980b804401e40b204c024e6026411204c8003c41d80b005782ac11e0708003f41f40ec06a82f00f93405a01f40f204101c00d4048014f306e03601aa0c404a01535415a0a904c822010a045f105c02a414c08803480c7c41700a905202200d20319a02d00e804501e00e006a005d705b82bc14c088043811e6c0b603f81e408203801b809802d900860340140092046022009802c00e004001ee2086027812406e02900b002000f8807203501980c805402601140840220024a016e0af05381a00700300148022000ff07c83b81c20d705f01fad810c07602300f8070037013005801c008003c001fe0c105e02bc140040fa07b03d01e60d20595f81fc08003f81d80dc05b01f53821006e0278003fc1e20e806802c00de04f017dc01e007d03881b80d0021ad012805402280d003801780b40520210057f03c00fe07d03b01c40d005e02780f80617007801fc0f207102780c0053928b4e0a204f008803dc20cf058026411c08c0447e83d01d00e506202b4148064,0x180a17a7175b170516a1164b15f415ab1562150b14b5145f140913c0139b135f12d4128b125c11d21196113210c110500ffa0fa40f400edc0e510dc40d6e0d180cb50c370bad0b570b280ac40a6d09fc09a6095008fa08a4084007ea077906e2067105e705760512047b042403db0377034802d7028001f30169010500b900630000)) else (if page < 27 then (0x50018008003e810407c038016d0018008003e810407c03701adb02a00fe07903400e006e02f01480580114008082f410007d02080e0060020fd07c83841bc0d806a8183f810007f03b01b80bc04101f00f00700300107e836817a0ad04f0248115fc0c004001fc0ec06e02f010407c0380180083f41e20e106c02740c17c07e02000fe07d03a01b00cc06402100f004401e00e0048015d80bc05682a814802cd4066032016808403a01b80d406602200f007002400a9401a007003501680a404c0089a02d00fa07401c00d405a02900a4a015003801a80b40520260045501c80d4066032010807402e01580880153506701b80bc050027811801d5005002680e006a03001680a404c0200070022000fd07883a019a0b00384b015807d03600d405a0290065802bc1540a6047021810807e0177083740fa05de406a033019009e04d025810807402200f007002400a8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c00df06f03701b60da06c835c1ac0d506a034c1a40cc0658328046de06b82f814009f04c823a500a803c81a006e02f0148023d01b00d506202f413a054b803c00fe07103601840a0030017d0413c05e02780f804001f00b7f83e41c20d806a8334140060b1057821810802cfd05802a814808c04302100594e067021810806e02f014009400ebc03e017208003e81e40d003f01b80d404ffa0ec06d834019a08c026012ea80e406a033019008403a01600ac04400ab803c010007f03c81c40a002f014d801c008003f81840b804f0106e82d012a08402a8053901a80cc06402100cc0140060024001e20e806782c015e070ff07e83c419e0b005681c2980f107682b40b804d02200c7c0180041018f083341600ad0500238111fe0f007082bc0e0049023801ffc1c20cf06302bc09dc20cd05682a414008e0447e03e01e00e106e03601ae0d00600280100060fc07c03c01c20dc06c03401800a00400183f01e00e406602f01600ad05202300fa04d0167f030017e0ba05b0278082037e803901c00d40690330190090042014008bd81bc0d806b835418c0ba04e026412408a02b75832c1600af053023805dfa0da05802bc15a0a404f027012408c04500b3d81e40be05d02dc1680a605102581240360194001fe0fa07b037815e07efd05d82c015e0ad052023005990084034012408c0440188090028005da05d02841320920457f82c015e0aa053023805d40060020008203b01c00dc06b800b7053821c080031,0x1ca31c3f1bdb1b511ae01a8a19f3199d190618bd17f117a816f81694162315bf153514d1143a13e3137f130f12e0123010380fe20f7e0f280eb70e530df00db40d510ce00c550bf20b680af70a930a4a09db0984092e08ca089b084507e20799074306ac0622058b0528049e040703b1031a0283022c01c9014c010300ad00490000) else (if page < 28 then (0x9402bc14e08701c00dc0600290120022a414e08701b00bbc41bc0c8057821c0ac04e0245f81fc08003f81f40d605e01f00bf11836817407f03e81ec085a00c105802881320920470230115aa0cd05a82a414408a042da705402880b403a014008803daa0cd0520250110085f107703a01a00b003e81b405b7c07e02000fa07a03a017005b7e07f01fc0fa079033817807c02fb5054029011808804281340920450147603541a00cd0650230099dc0d7068033c19408e0274c822405140060010407c03801a80b4041fe0f105d82c015e0a604700ba9c0ce030816c0a004f026811801d7007802000e206c03401840612c05601b0078030016809001f7e07f02000fe06e02f015c0820378003fc1e20ec074033c1612805401a0082037014801ffc1e20e106b82640c1c20d505a82a4132018e106b82dc15209900c7f03f010007f03e81e80ec07403701b00bc05c86042002e2c0b704c80d803c01800b801a000e106a8334132060f807803a41900a8c105e81f407b4c066017c0b8050027813408e0440065bc2be836c03c01cc9457d05d028807402200f0072e71697d20f1f683f7c41a00cd056828011c088b2457d070835417009904b0220031ae0a604c8238110087023801a500a802080dc05e0290120022500a803c81a006a0300148017c41d60bc05802bc15a0a401676a381d201ae0c704381a00a00490220023f41aa0ad050027410bfa0d806a834818809402a56806302dc15e09904502200140069b02d80fe07601d80e006e03500b62830010a049022810300092040004dc01fa0ed06682000e206802800c3000800060027c83c41c20d506682800c19c06e02f014009e046018008001c00c00453819c07f030814009e046017fe83c41d80e807082c00e1b40be05802bc15a0a604f027012408e04500bbd01b80d706a8310128054a30300167f01e008003e81e80e206c03401700a003c0187e033010007d03d01b00b8050026811007800c,0x166415e615aa154714d6147d140d13b71351130812a5124111d0115310fd10a7108510210fbe0f4d0ee90e850e140dbd0d660d1d0cd40c8b0bf40bd20b6e0b240ae80ab90a3b09fc0996097e0968095208fc0889082607c2075e06fb06e30672062905d3056004ef04a60477040603d7038102f70293023d01a60150012e00970000) else (0x2000ff07e83e81e20ef076036c1aa0a203e7503381980cb045013c09b0007f83e81dc0d705f01fb00100050026810407003501800b404000e0044001fe0f607703780fc04101f80def20a804201e40d004401a80a4028008002fe83c41da0c0043820009804101c00d4041aa0d005c02c0140099046022010e018ff07e83e81e20e406a83341600a203e01c35c1aa0b8050026410e018ff07e835c1aa0ca05d028013c09904380633010e04c0026ee2be82880b404202080f4074035011007b00100079024810407003701780a4048020c005402000d004101c00d405a0290100023fc1fa0f207883a01a00b005101c2680b402080ec07003701a8090029fa0f306e03601ae0d504a0152b48350124054ff07703a01ce0d706302a410f8c0af05482581100878003f41e80ec06e01f008203d01ae002b01000710268104070035016808000bc80b4056029414408401a80170010004f02481040700370178080018008fd07903c41da0e60517f83c41ae0d0067821c09dfe0ee06b834019e0870277f83cc1ae0d5063026412c056ff07e83c41d00cf05801c37715f414405a02100e804401e00e51026412408a044f402e01600af05682a414409204500a3fc1e40f10778390145d40da067032c11405b027ff83f41f60e6072028bfc1f60e6072036c145b40ce066032c11404f026f503681980cb045016c09bbb8b260a2021008b3b19340859d0c96042ce46490217e83ec1cc0e4065828813c09c049022ba81b40cc0658228095d40da067032c11404af206d03581a60920297903681a80d3049014bc81d40e6072028a8812408a0430213981ac0ce064031c08dcc0ce064031c10c046e406a03301900c50227203301900c50420112f80fc04001fc0fa07403580f005bae0d505c028013209604402175c1900a9044021c09c04801b4a015006801c00bc052007f406e035c1aa0cd05a82140a99809204502180980069702b80fe06b01f00bc05a026ac05401b00d003c01c00b40520240060023d81bc0d706a831814e096043815a980fe06601f80fa05c028011005a00c,0x17ce174316ed169615ff158e1503147913fc1372131c1292126311d6114c10c210520fe10f7e0f4c0ee90ea00e2f0da50d420cb80c6f0c190bc30b600b0a0a970a5b09de0995093f08f608ad0857080107c2079d0778075306d6068d064405fb05b20576053a04f104a8045f041603a5034202df0288022501dc017800ee007e0000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0x7f83f41f60ed06a828013c099042c001fa0fa07a03700f806da0020008203801b80d406002f0168082e00ff07803bc100071034014009c030ff06b830413e0990475402140500068003fc1fa0ee07503901ae0af04f027010a07eff07e83c81e20ef06802c01520a20387702f815e0ad053023805dfe0da05f82dc138085b805682a414c08804280a3b81ce0de06b834019e08e0276b835414009904b0214031fa0f306b835418809904a01535c1aa0a004f826410a018ba05b027813808501b001bc010a0700036b82e014009904a02200312902800c005e02000f80300110007f83f41d80d505e027813809204501f2580ac036013407803501680a7f41e20d5068033410a04cfd07603541a00cd04281335c1aa0a004f826412808800c7f83f41ee0f1076835c145a808502a001bf41aa0bc0500274132085b604301e40ae04601f00e006e026007002000f4102800c005e020006002000f0c084009fb03781b00d7049815ae2084026812404801400400177715f414405a021010407e03a01b80880393605b02a414e08403b00f807003701950410804d0248090028008002f903981c80cb055828b601aa0b5054826412c08800c74035416e0a904c821c050018a082100880350168050010005a081400600200058023fc1fa0f807a03c01d80dc06002f010007cff07e83b01aa0c1056827813208703e7e83d41d40e606a828ae00f004001c40d005002780bfc015808003881b00d005001e00b404800cff06b82f814009f043ff021c10807e0024b015806b01e00c005a0240064001fe0fd07a037017809e04e024811407cff07e83b01aa0c105802b413208703e0103c015008003881a00a004d01c00d405a0290044001fe0fd07603541780ad050027813208703e7c03601800b4054028013209404400e0031fe0fd07d83c41d20a905177035c1a00ca047021810804e8003fc1fa0f1076035419a0b0050027013208e04381f00e10007f83f41e20ec06a83401780b0054828013208703e5602a00d806802080e006a02d0148030011a80ac05401b00d005402681040700350044b815c071027810406e02f014c001fe0fd07883bc1d80d505e028013208703e4001fa0fa07a03b01aa0d304a81f2680b403c81cc07803801b80d4049ac0ce057012408e02e,0x1a1f19af195818da185c181317e4174c16cf1679163015da1577152114be1468141213e3138d1329129e123a11e4118e112b10d510a610500fb90f550f330eea0e860df90d7b0d170cce0c6b0c080ba40b5a0ad00a530a0a09a6091c08d30897083307a8071e068705ef0565050f04ac03ed033b02b1022701c3012b00ba00490000) else (0xff078832018208402400dc052027f105b82a413208804381a40514e06701b80a004300767833415a0a9050023811140060020008203c01c0027a01cc0b005702a414808804280a000f2807002a00d006002080e006a005a603300d805c02801340920059602b00fa04d02080d405a024ee05d82c015e0a604700bbf81c20df03f012408e007ff07803bc19c08003881a00bc050027811806000efd07082f013a0990428073841aa0b804c8214031000708300132060024811c080007ff07e83b81ae0cf05f02dc0fdd80e005482140c004101e80d7f41d80e006a833c10a0600264b81c00ae038818009e03e0135c01fe0f007782000e206802800c29208402200d405a0140040017fc1dc0e006b834010e06002778038018c0a904b023811008404001a00c0050027810406fe00ae04001c40d0050027810406e02f01370826412608802a0062000ff070835c1a0099030540210092009fd07603801aa0d00428180099fe0ee070034011c060027012408e007e0056018008203d01aff83f41e20ee076835c1aa0cf051028013c09904281fbf41be0d706a83101400990428150031fe0fd07883b81a00ad0387f83b81c00d006782380c0049023801ffc1fa0f107703b41d20d706782a414407e8003f41c20d506802640c1800bd05d02d015809c02080d7f41e20ed07002a00d006002080e006a0290040017fc1fa0f1070035416007c038018001a005fd07883841aa0990307002b00c0041018fe83c41da0e0042018008804101a80c002800c0040016a01080280027f83f41e20e005801800a2049d404201500092805b02b81580a803400e006a0290046703300a2049f006002000e2068028013408203801a80b4041fa0ec07403941aa0a9042e702000e206b034014009e04d02300c001d4408a04302100b403a00f0073fc1ae0a004f821c07f9c05a027010807401e00e001800964c1b40ba05102781380420117882e01680b005602a414c0a2044021006a02d0147e83c41dc0ec07082c00e1fa0f105e02b41520850167602f015a0a904280b3a016a0b0054826410a028ef05b02ac14e0850134d01680a905282140e803c01c00d4029fe0fd07d03c41dc0ed06b833c14407eda06802e8160099047023010baa0c40520264118085,0x19d41964190118b71861180a178d171c16b8165415fe15a8150414ae146513f41391132e12cb126711f61192112f10710fe70f9e0f470f180eb50e380def0d3e0cc10c6b0bee0b640b0d0aaa0a06097c093308f70846081707b40785070706d8064105eb056104fe04b5044503df033b02e5028f024601f001a7012900ac00490000)) else (if page < 32 then (0x2500d405b02a010a06802a01040532805b02b815006801c00c0052007d605b027812e08502bf503381980cb064022809a048ff07e83041760b00500103201620a902400bb6815e0ab04f027012408a015ff83201760b005682a411c08702400bbfc1e20e807082bc0e10007e83e81e20e006a818008203d01aff83c41c00a9043818008203f01bf483601520a7050026411008700c7802b8100071036014009e04101b80c005e026e005802a814c08e030010407e037e006002a414e08404001c40c004f02080f00700370184a410805502680d4048008002f80330100071035814009e04d02200c00193405a01e40aa04101c00d405a005fd070837416809504200d75016809c04a821006b2c05601f409a03501800b4049fe0f707503901ae0a2f607503901bc0d806b8354132096043815a000fd07d03b01b807903a80d7a01600a904c825c12a08804380a3c019c08003881b80d805e028013c08c030017e002d010007402080e006a02d0148080029c0c0e406a03301938183900e406a0330192000fd07d037017807903a80d7a01600a9053022006a0280128016e014e078033810007103581780a004f018003a1810802386042010ee01600a9053022006a025002cb82580ae056010407803b01800bc05a0260126c035417009904b0220030015b803c0100071035814009e030016f202c01580a9053022010807903881a406a02dd8051026411e0880430210031bb8b4a0da064028813c05a024010804401ed385f90640120085ec0f306f035c1aa09904b015b5015c05402080fc06f16042015803c01800b804800dd00b705802a413208804380a2e00f004001c40d605002781340617007802000e206b028013406002fec03e01c80da066032013009602c002fe83741aa0ba050826412408abe05802bc14c08e03881bc09f680a803a00f007003501680a404c02400a0023fc1fa0f407603541820bd04f024811407c9a03f41820bd03a00e006a02400a7e83c41da0c8060020009004101c00d40400058003fc1e20ec068032016004802080c6500d405401e40d005402080d400b2806402a00f2068024010406a005d605b02b80ac029013e602b001a005c0040014009e04101c00d406002f0168080010005c0040014008203801a80c005a020007002000b900c005602000d804802080e006a020002e40300158080038813409004101c00d4040005,0x1b4e1add1a6c1a2319c0196a192e18cb184e18051787171716a7161015a014ef148b14011390133a12f1128d124411ba115610e6104f0fc50f860f3a0ed60e660dce0dac0d8a0d270c8f0c2c0bbb0b240ac10a3409f50992094908e50882081107a0072306c0065d05c6053c04cb043403b6034502d4028b025c01b8012100970000) else (if page < 33 then (0x5f81fc08003f81e80bc04f01f00be000e106c034014005f02b813e9c10e036014809e520f003f81e40e204f01800a6e00f006702b80fe0790388140082030014cd813209704381d807c03801b80cbf819c0c004001fc0ec07102f014009e04602080f8070030fe06703000fe07903b01c40bc050027811808203801b80c300108080022010407c03801a80b4028008002ff033810007f03b01780a004f023010405fdc0be05782a414c0870177f03841be0cf06002d815e0a905302380de04101b80bbf81dc0df06002d815e0a905302380fe0370177702f815e0a904380bafc0fe06702b810007f03b01c40bc05702080dee00ff078038016e0a904382000d0060028013c0612e05700f806002f015009800ffe0d705f02e016e0a604b00dafc0fe07782000fe057027810406f4107f03c41c00d7057021c10007f03b01b80c003e018007803800ef006002000fe071034014008203801780837715f42fe0ce060028810007f03701780a004f026810808203801a80c004401e00e003b0015c079037018409e04101f00e006002f0136b02fc16c097042815fc019808003881a00b8050026811005bb40bb0560278138085016001bfc1fa0e106a8340132060fd07c03841bc0d806803001400800307503801b40ce06582280c005ba0030010007f02080ec07003501856021407402c00f007000d4007e83c41c00c0054821410006001c00d4060020bf03f81de08003f81d80c204f01b80bff41e20c004c81800a8040fd07883a01c20ad0385f81fc08003f81e40dc05e02080dea010007103701a00a004d01c00d406002d0148023f41e20e005482140c004101e80d66c0b805b02c01520a404401d807c03801b805800f4e06701c80dc06603201780a004f026811808402200900280097105402940d003801a80c0052008d806b82dc15209904a0220031680a803a01a008203801a80c005a02900a0022800ff06002fc1000710308104071fe0bf02080fff41e20bc056829011802cff07e83dc1e20e406b83401600a20384001fe0f207883b01c80d005802880e15f41c00a203901a80cc064030010807402200e7f83f41ec0eb06f02f815e07ec005a02000e804101d80e006e0350127403601ae0b705802a41400990440214051700b00548290110037013801f0017e0b605702ac13c03edd857d051010807402200e7203501980c806102f816809e04201d00880380120056002d810004101d80e006e035013005b7781c80d40660326f4082035d605b027812e085003fe83b01b40ad054827810a02cda05982ac142099049022a500b505400f407003501800a404c008ce057027811e085,0x1e1b1daa1d461d0a1ca61c1b1baa1aec1a2e1997190d18b71806176f1726168e15e91585152214b113d8134e1232119b115210d51072101c0f9f0f3c0ecb0e750dd00d520cfc0cb30c420b9e0b2e0a8909bd094c08e9085207e107b2075c06df066105c7056404e7045d03fa03a4034b029b021e01df01bc0173011000ba003c0000) else (0x3c019808003881b80b8050026811006002d8003fc1f40f607903c41c80de05101fbf817e04101fe302a0132088043810406c031ce06002000fe0610278118082038017f883a01700a9053029010ffe0f107002dc14c08e03000ba000ff07a03c81e20ec07403101480a20380193fc1bc0b7050027c12c08ef106802bc14008c044021f3015809c046821f6016a09904b0220082021a8034014009e03801b80c005e0290100030011d80bc056829014202cf005402000e2068027810406e02f0148023c018007903881a00c204f02080dc06002fff07083681a00af056829813c08e044021c05dfe0bb05782b414c08e017780338100071034017809e046017ec02d414009904b0220031fc0c004001fc0ec05e027810407002f0105041fc0df04001fc0ec04f01b80bf741980ac046821c019e20ef06782d815c0a80538288108029c6054026411008703f810407e028f405e02d41640a404c80d3f41f60e607202ec145580a802080c66e0c005702000fe06e02080e005e026fe07c03781b00d706302d81520a704b021c0ec056bf830015c080037010407c038017809bf815c08003f81d80bc04f01f00dc06002f0135fc16c07f03c8104070037013005b00150079034018408203701800bc052008ee05f02ec15e0ad04700bbb019a0bb05802b414802cff07702ec15e0a9053021c05dfc0c005b02bc15a0a604f02380fe07103780dc05dfc0ee06002d815e0ad053027811c07f01b80bbb81c00a9043818008203f01bff035816c07903bdc01e008003881a009a02dfe077037c1800b605782a411c08703f80dc05dfa0cf066832c18a0ba05a828013c094043eee2be82880b404202080e8044021ce06601840a3fe0e006782a410e06002080fc06f4004001fc08203801b80d405a020ddc013fd07d03c41aa0c105681f3c41de07f037df82680fe05a02000fe07602f00ec07003701a8090029fc0ce04001fc0ec05e028013c08c037017fe83e81e80dc05e01f00dbfa0f307603701aa0bc04f027010e07cfd07d83cc13c09c043e802e01680b00538280132088043821006a018e00660180092045002d69051024810c084ec06282c015a0aa054028811803501600a6000fd07d03c41d80e006a83341680a803c81a00c004101a80a40480140046d02ec15809e04e021c05800494821009a049012005001000594830010007f02080e005e020,0x1b1e1a941a1619e71984190718b1184e17b61760170a16ce167815e11598150e148413ed1397132712d1124711d6118d111010a0104a10010fd20f540eb00e320d9b0d2a0ca00c4a0bf40b910aed0a5609f309b7096008c9083f07cc079d072d06bc06a4064e061f056d04e3048d041003c7033002e702a8021e012b00c800640000)))) else (if page < 36 then (if page < 35 then (0xf006f8338100071034015c09e046017d0416807402080e006a02400e8053c018008003e81c40dc050026810407c03701a80c3f81e00e6067030016c0a9053023810007f03c81d80e205e028013c08c04101c00c3f818008003f81d80e205e028810407c03801800bf3816807f03881bc0696c0a204f027012408a04200d80096c0a803b01a008203801b80bc0520160047802a0100071034013407003001680a400bfc0ce04001fc0ec06e030814009e04601f003bf41d80e607203541780b005782b414409e04e024811808a04381f0059fe0fd07883b01a00af0387e83b81cc0e406c03541600af056829814409e04e025012408e045015005de00ce06002d00f207403881980c8061027813408c04202080e006e03501800bc048022009002800bb00b705482641280880438063c019c0c005a01e40e807103301900c204f026811808404101c00dc06a0300178090044014009002bf41e60db06c0354128054fd07403941aa0c405682a7f41aa0ad050027413208cfd07603981c80d505e02bc15a0ab0510278138092045021c0f9fa0fa07a03b01b80c005d02d015809c03e00f3c018008003e81c40d005002681040700350180082f010007e83e81f00f307603541780b9059025410007903400dc06bd20d806002d81500a004c825811007901c0062e20f804001e40ec07403400e2f00f803f81e40d004101e80dc06a0259402a012408604201e40d004101b80d40617807c01fc0f2074034010406e035fd07002c01540a404601800594006001e40c204101b80be500a803400e0060023f405e02d415209904280d3b01b80d0045821810804cff05f02d81600af05502a014408e043021005dfe0fd07b03841ae0af04e026412408a03f7f835c15e0a004f82666c10007f83f41dc0e006f035c1800b6057027810a07e030010407002600b6c035814009e04c825c128088042806000f4c06601ac0b804f02680b6800c0040010406e0300168076e00fd078038016a0af04282000d006002801340617007e83c01c00b50548214100068030014009a030b803f41e00e006d02a413c08504001a00c005002680c3681760b604f027010a0360036d033817609e04e021409c006bf03f810007f03b01ac0bc04ba704a01ec0ce05f02dc15e09904b01b80d006602f014009e04201c00d806002e014808802400a0040013f41e20d005801fc0de069b805b82bc1520a404400a2c983681680a204f027012408a01a5680a704a019c0a804502180dc06802f014009e03801800a4015fc0ee067830016c0b0057829813c07f01b80ba6c0b603b00f8070037014806400f5f41b40ce06602d81500a204f02700d005e02e011008203801b0084010007bf03f81c20df04001fc0f206e02080de6c0b604b81fc0f204101b80a400f6c08603c815c09e03e01c00dc04c008003eee2be83f81800b6057028810007f03b01b808404101c00dc05e0260110087b817c0af055029805d7e07f01fc0f2071030813c082037fe051022810c07e0037b03901980c805a025810807402200f007002400abf03f810007f03b018409e037017ff02b810007f03b018409e03e01b80c005e026,0x23d8235b22ea2246213a2096204d1fdd1f531ec91e321d4d1cf71c051ac51a62192218cc18761820175516be161a154114aa144613c8133d12cc1269121211c81172111c10850ffb0fb20ebf0e350dde0d7a0cd50c300b7e0b1b0ab80a54090608b0085a07e7071906820611051c049e042d03a302ae026501f401ab010800970000) else (0x1fe0da06b82bc15a0ab0500270132085b883e018008604001f40f2074034011808203701a803800f7007e03c01ba0c005a02c015a0a404602000fa07103401400820350187e03b01ba0c005a02c015a0a4046010406a02cc005b02000fe07d03c810407003701a809802d3706002000fa04101f00dc06be00c004001fc0fa071028013c09a04101f00dc06a030fe06082fc16c03ffe04001fc0ec07103701b00d005e02800f80614e096033815806e02f013c09a04602280f006a02d014de01f007d03c81d80e206801a80a6e00fe07803800f2071034018009e030d806b834019c0b00570280132094046022010a018fd07603681760b005782b413c0920460228059800a803f81e40d004101c00dc052020003fe83c41d00e4070035c1a00b0057827813808503f0183e015007f03c81d00d004101b80d4052007f006001fc0f2071034013c08203801b80c00413606002d810007603501980c805a021010407003701a809804401c00b0048015800b603f81e408203801b80c004c02000b53019806c02e816c0a004d0220032e20f806002d010007903a01a008203c01c00dc06a014f007002a414a08504001a00c0050026810406be00ac04001c40d0050026810406a02d0127c03c010007f03c81d00e206802780dc06a030fd07002ec1600af05202300c002cf005402000e2068028013c07003001780a400fae0d505b82d414009904b022010b5c0a803f81c40d003e01c00c005e029003f702ec16e0af056823805db00d005b82c0140099047022010a0188003f41f40f007503901b80cc03c81d406b4409e04e021810800600250018007f03c8104070037018008380150084034018008804101c00d402800c0040017c015008003881a009e03801800bc0520200040017f81e00ce05b028810c08403f81e40d005e02080c2d815009703f81e40d004101c00dc060029003ed02b813c09c049021405c006fd05a82bc15a08503680b3f81e00da06702ec16c0a8051027812e09204281fc0f206802f0104070030ad017106702a011408603f81c40d005e028013c070030014802bf41c20de06c035c1a00990307f03f41c20d806b834019e0c005002000c15a02fc14e09403f81fa0e106c035c1aa0d006702a0132088043021010007903701a00c005002080e0060018a0030010007f02080e005e00dfe07803841be0ce05b02b810007f03b01c40d005e0280104061fc0f004001fc0ec071034017809e03e0187802a010007f03881a00a003801800bc0520078003fc1fa0fa07883b01d00d506802f41600ad051027812408a03e5602a00fa06c034010407002d0148090018008ff078838014c08e030010407e037dda0e003f81c80de06a032018009fb00a004c822010e07902a0104072018f006002000e2068027810407003701800bc041fe0f006002a41440a104c821c100068030014008203f01c00dc06a03001756807e83c018c0c0054028413208804382000fe06803001400820380180017f41d80b5056829014202cad00ff07e83c01b00d506002d816a0af05402981440a104c824811408003881a00a805002080fc07003701a00c005c0290050023f81e008003f81d80e206802b814009e04101b80c3f81e008003f81d80e206802f014009e04101b80c2e20c005b02000ec07502080f807003701a805af00f804001e40ec06801e80e006a033fe07803841be08003f81d80e2068028010406002f,0x26d52658259924b3241c2385232122702234219d20eb207a1ffc1f581ec11e371d861cfc1c651b651adb1a6a19b8192118971800179016f9168915ff15a9152c14a1144b13da1336129211ee115710f4109e0fac0ede0e7b0df10c940c300b650adb0a44096b08d4086407f1077406dd05eb04f604a00302025e01ba012200a40000)) else (if page < 37 then (0x1500a504280d404bae0c405a82a41320880428063f01e20ed06002b410007d03c81d00b804d022010406a020fc06702d815008503e01a008c04100b7083701b00d706a83401880a004b82500c0054f0066021410006802e014008802d00378033015008003401700a004401680a3c01b40cc05b02b015009e04e021410007d034010406002ca804301a008c03801b80c0052016007001ef00f805c82000fe07d03d81e40d003f01ae002d00fa07902080e006a0300120080029c20dc06c035c1aa0d006383101400940300153c419e0be05b00d8052027003e002a010c080034011808203c01c00dc06002900b001ff81ac0b6054025c0f206802b0104070030014801ff81b40b605602a013809704281e40d004101c00b3f01e00c003e81e40e206802e010406a030016fe030010007d03c81b00b805102080d4061b00d5069031012807d03c81d40b3f80f006e83301680ac03e81e40d00410166002a014a07d03c812408203501480800114104301dc08c0370198038010007c005402000fa06802080e006002d0148090040008ae05401b80d003e01c00c005e029003ec02d41520a004c822010a018fc04281f00440120037f03c016c0a804b82140f20700340107f01e00dd04001f40e80710340134082035fc07802000fa07403881a00aa04d01e00c2d015007d03a01a007003501680a4028008fc06e83501980c005e82d00fa05c01afe03c01ba0c005a02c015a0a404602000fa07403881a00b805002080d406002cfc07803841b00d7068030014007d03c81c40c0059028013408203c01c00c0041e20e6070030016c0a804702141000790340180082020fc066030010007d03a017009a04402080e005bfc0cc05b02a012e08503c81a009804101c7e030010007d03a01b00b804101e00e006e02ffc07803300f8051fc07803901980b0056829011808003e81d00e206802e014009a0410167e030010007d03c81d00b804d02080e005a020fc07c033818007f03e81e40e806c034017009e04101e00e0060027003e002d015008003a01a008203801a80b4052014fc07603001680b0056829013808c03e81040592907e03e018007f03e81e40e806802e0104078038f806002000fe07903a01a008203c01c00dfe01880c005c82d815a0a804c825c11008501c7f03e01d80c005b02c015008503e81e40e806802080a38016c0a804281a00c0046020805801da80ce042815001f9c0a804280a001f500860340118070030014809802c00e003f602ec15e0ad0520230059fc0f006702a00f2071034017808c030014003bf01e008003e81d00e206802e014008202dfc07c03c01c20dd06d83601ae0d006002dc132080030015b8019c085030003ff01d80c005a02c015a0a404e02300820350167e030010007d03a01b00b804101f00f0071f80f807883b01d00e006803001600800387e033018007d03c81d00e205c028013408804101a80c26a0f8060021810007903a01a008c04101e00dc01c007be83e01800b404001e40e806802080f006e03500a5f01f808003e81d00e205c02080b7fc1dc0e607203781ae0bb05782ac14407e,0x237d234122de222021a3210c208f20121f541eca1e3f1db51d1e1cbb1c0a1b661ac21a2b19a1193118a7181d17ac1708168b162815df156214d8144e13c4134712481149109810010f770ee00ea40dbf0d280c430bac0b150a7009e6094f089e082107e507a9071f06c9063205a804ea04ae0417038d0303025201a000fb008a0000) else (if page < 38 then (0xfc07803841ba0d505a021810807d03c81a0083fe0e106d034015e0ad053028012c08e044021c05d4006002000fa04101d80e006fd00b005682a414c0880348097f816c0ae02080fff819c0b605a02b810007602f014008c034fe07c03801800b605a02000fa0790340180082038f806002000fe07d03c81a008203801b80d7e018008003e81e40ec06802080e006a0300107e03c01b00d5068030014008604201e40d006002c810406a030017d602a00fa071034010407002d014802000bfc0f0077830010007f03b01c40d005e02080f8070030e006c03541500a2050026412c08804201f40f2068030010407002900c7e03c01c20dd06a821810808003e81d00d004101aeb03001680a804e021c10807d03c81a00ac0410148083fc1e20e106c034015e0ad053027812408e04682280c002eddc57d094833814405e027813408c04202080e80600220070030011e20e106c03581aa0d0067028013a06002b7f03841be0da06b033813c07f9603581980ac03e815807803501800a74a029002da02100fa079022010406a02900a003000be20ee07403401600af056829811c08d03800bbc41de0df06002bc10007f03b017808203e01e00e36016e0b50500264128088043ec02dc16a0a004c8258128088fe077030016c0b0057829813c08e02080dc05d4d07f030015008003f81f40ec068032017808404101f00e00520220090028011fc0c004001fc0f407602f010407c03c01c60027810005e02080f8070030017807c02d7906603000fa06c02e013408804101f00e006000cfe07c030010007f03e81e40ec06d03401780ae04101f00e3fc1e20ee05d82bc14c08e0177f03e01c20dd06b03541800b505802a014c09e04e026411c08d04382000fa07903b01b80d0056028011008203801b80d005c029fe07083601aa0d0067028013a09904b821c0fe060ff07883bc1ac0ce05b01780ac05002301040530007f83c41dc0d606803301760b6054029811c07d03c81a00b8056028013408804101c00c005200c0040016d80b403a01b008803c01c0090018009ac0d403c8164093fc0f1066030015e0a804001fc0fa07603a81c80d006402f013408404101f00e005c029011003000b7f06601b00b80500268110019680a803a01a007803801a80c0052014002df01f808003f81f40e805b02680f35813808704201580097e07f02000fe07602b813c06e02fc005a01f40f204101c00d40120059403f81680a804201f80f206801800a6980cc03e816c0a004d02501100194007f03841ae0c005b82d015c0a8050027010e08404001f40f206802080e006a02900a5a02a00fa079034010407003501800a40280059403801680a805102100d006002080e3f818008003f81d809e04b02080f8070030010003fc41a00c00540288140092044021810808003f81f40d0038f106002a014e0a2050826410807d03c81a00c0037ee05f02bc15a0a104c824811c08a02d80bb0015008003e81e40d004101c00d4052020002ff83c41cc0e406c035c1aa0c605a82bc15a0a2050826412c0920450158059fc0f706b81e40efac0b604b82140ac006f006602b8150080034014009e04c01c00a400f50086034013c08c03801b80c0052016003e70330150085034013008c03801b80a402df80f006e833016c08003e81d00d004101b00d6500b4054029410a06801c00d0060008,0x262c259524f1248d242a23ee236422c02236219f20c7203d1f8c1ea71e031d521c941bb91b2f1acc1a4e1a2b19a1190a1866180317a017091609157f14f514501392132f119410f010590efe0e810e450d050ca10c170ba60b5d0aec0a7c09fe098d087307dc075e06ba05fc055804ce04370345030902c00229019f0115007e0000) else (0x1fa0f107603a01b00d706883201800b6054827812808804282000f207603481840a804801a805800f3608003e81dc0d706402d80fc0760240104070037013005bf01f00d806883201800b605a02a413208604001e40ec07403481840a804800b68030013208603c81840b3e40d5066032018a0c005b02a414e08504001d80e206603201840a804d02400e006a02d00b001e6c0fd07703b41d40e406c035c1900c005b02a414e09e04e02500f207602a0120060026010005bc81c80cc064030016c0a9053821410007603881980c806102a013409003801a80b402c0079602a414a0850388134078030016e002000a004d02080e006a02d010005c00ff80f806e03601aa0c405a02a414a09404281d00a9f80cc06403000fa07903a01c40c205002401100820350187e03b01900c005a02a413808c0428120059f80ec06002d015a0a904e023010a07d01a80b30013208603c81a00c2059fd07883b41b00d706883301900c005b02a413c09904282000f206102a012006a016003ff83f41e20ec06b83541720b0054829414409904281c00a9f80cc064030010007903601700a004802200d4041fe0f907883b81a00b005481e4053fa0f006a83201800a904c8214100068028013409003801800b40414c07e83cc1b00d706a833013208503601840a804d016ff83f41e40f107683401600a905101c3f41f20ec06803201600a90380123fc1fa0fa078835c17c0af03f6a833415a0a904a022010bfa0ec06d032015209e0428120059fe0f10778320180079038818409003701354026410c0790308166520fc04001f40f40740360173f016c08003e81d80e806c02e010407003701a80bc04c0168003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280cafd07883b41900c004001200700350148083e01c008003f81f40f2068030813c09a03701a8082e014007803541900c004a022010a08003e81a009004101c00c0041aa0cd05a82b4128088042ff83f41dc0d706402f816e07e0270122020fd06c03541a40bd04a0153fc1fa0f106c035c1aa0b7056827813809604902280f8056ff07e83d81e20ec06c035c1aa0ad04f027012c09204501f00adfe0fd07883b01b40d5056827813809204501f32413207902cf083781b00d706a834018c0a004b02540c0056de06e83601ae0d5063025812a056fc07c02e410007d03c81d80d806802e010406bc00a9053821c0c0036,0x1ca11b611aa219a3194d181a16e615c0154f14c51421136312d9124211ec10d310150f710f010e290d770cfa0c8a0c270bd10b610ad70a8e0a2a096c077406ea0646056d0517049a0436037802ad021601e7015000e000490000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2476 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7818+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7818 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7818 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7818 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7818 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7818 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7818 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7818 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7818 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7818 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7818 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7818 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7818 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7818 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7818 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7818 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7818 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7818 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7818 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7818 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7818 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7818 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7818 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7818 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7818 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7818 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7818 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7818 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7818 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7818 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7818 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7818 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7818 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7818 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7818 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7818 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7818 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7818 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7818 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 44, refAt (2432+i.val) < 7818 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2476) : refAt (i) < 7818 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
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
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
          · by_cases hp27_28 : i < 1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7818, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2476) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7818, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2476
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b703e9833c40fde0851036b81ae40f0608fb0482803bc0f12087f054d80a940536011707c6801640e82001f001580d940b36044d038d82654138210050866403be172e076703818037c10ba06d5035b81f4c19e207ef042882e640dae06b903c1815140a7e0543098d81c6c181a0f8903a08007c1c0a036504e18166c00b200ef03aa82704219a0121085e846f41a0e095304ac81cbc2656078c8085c13940ece0703006f821740daa06b703e9833c40fde085103c280dbc1732078302bf81e2410fe0ad70736843640e8209b90731804840536071b008b80464052e044f09298042c0e5e093d099d4042e0f120703042e80a5c0fde0adf08dc8042c04e6131303c644cee11ce03a90230833b41f360780856bc1e240ece0703006f821740daa06b703e9833c40fde036f05cc81e0c12760ad70731845bc003e074103bf8016406ca059b027d80484070601170218803bc142d0ad784838241411f6076703818037c10ba06d5035b81f4c19e208b1036b81ae40f06071b056b804840536011702278439407ce133b039780f241a0e0abb01b284cf60b3609c0855dc1c0c0dde078303a082aec1986059905e144cee0f120703042e80a5c0daa06b703e9833c40fde0adf08dc809cc2647078d08c6c39240f01057f827281d9c0e0600df042e81b540d6e07d3067881fbc10a2078501b7822c40dae06b9059d8339416720b9903bb81bb40dde078308c6833041cda10d901ae80d9c0e8209b900118398c02420229038d8045c0232094702278038401ce1253094781e3421f6010d056781cbc11ce03a906ce8329c080a0ce7077781224079603c903c0815ac1d560db90109838b416220b010991815fc12ce05e10998c28f41a69132383c08239c034206d5035b81f4c19e208b103c1843b41b6210a5040281dfc16a2019d009b8058c17860b168947c3c64261d125383b381c0c01be085d03aa810e4237a010702dd81e341d4a0e9888c6c1d9c0e0600df042e81fbc10a20b99036b81ae40f06118d07318007c0e82005901b28270c0b36012103aa82704023210bd08de8041c1a0e072f03c6817042655118d849b824d4120a08fb03b381c0c01be085d05cc81b5c0d720783038d82b5c02420117008c8113c204a03e7078f8166c1412060103c680d9413860faf808281d521e3f0767038182174022e044f049b824d40dae06b9037781e0c0e820abb06618166417860a0906838180407920cc783c682e1e159e072e856bc1c6c0e0600df042e81fbc1f1a005903a0800ac2319018f80ef84c240e06076704288174403a6078500ec81e0c03d601e300f081e2c17b60905049d8139405ae02d1011c808dc0f12018f04838482a031f078b03b381c0c01be085d042881b540d6e07d306788063c0ff6001f012d803b415020123018b801c415ae084582a481dfa031f078503b3821440e06078b05ed824ec120a08f3006f8217406de07d305cc81b5c0d7206ef038d815240a82054b03bf80804156e074101b28270c0eaa018f08a280464237a0faf03974063e0f16077f010081b540d6e0cf103fe821e40e06085d03f78214402420187011580c5c15b6017904ec8089c061a0305044481f8c031e08450432803c41b560b868272c1e0c0f0a0767042881c0c17b60937049a8241411f600df042e81b540d6e07d3067881fbc0eee0b0d071781b5c0d720b3b067282ce4173206ed037784a4414ee04e503a081c6c06ca09c303aa842f40e5e0f1f03c4821fc04960a9b015280a6c022e0119097d8331c01e200f3008180fb417730bb9059043c7e0daa06b703e9833c40e0607ef03b382174217a072f04288037c14ee071b094881d04120a08f303c280dbc0dae06b90377815240a82054b03bf821e404020f1f008c846f41f5f010703c68158c07fe08cf01d684a3a1e3f077f03fe81c0c0fde012100c380164185b07e304ec42f6e0ece00df042e81b540d6e07d3067880dbc17320cc1086c80d9c0e820023093542e26120a093b0905413960ece0703006f821740daa06b703e9833c40fde085103c280dbc173206d7035c81e0c25220741086c80d94138608fb048280e0c0eaa0431085e81cbc14ee071b027280b140582078d04d98341c08760c2c853bc21740fde001f0929413960daa06b703e9833c40e0607ef03b382174217a072f049b824d4120a08fb03c18214401be129103a080d940eee0b0d071781b5c0d720b3b037681bbc0e3604e5008b8046425f600f100798040c16420bb901f3413960e36093b0482823ec11e606d5035b81f4c19e2070303f780dbc116206d7067282ce4173206b903c180484030e022b01708331c00b60059016c829b4192207e303ed80ad41a0e035702548121409860781053b8139410e6022703bf820d615b6083380c7805f20ba301df05cc84c240dae06b90377807640f0601e300f083874264605d1049c82f6a0ba3130900ef82e6403c601d903c181ae40dde06d7070e80d8403c201d303c284c8c205a0755035b81b5419ca0b390599807ac0ece0851006c84cf405ae02cb01688316426a20907047f824241dce0ee3092780dcc0e82135302e882e5c106a07890694808dc0466022f05c482afc01ca012300938061c054a083306f78338c0786077f099884d3a1713075503b38036410a2078301b082e640e36038b029e815341b42099501e18012423b20f0903c684d341dfe012908a2840a40e5e0e7b08ff817560baa09c0841ac2594267505d185cc8241c249e074103c183b9c06e60ee30484823fc18b20361081681d540ece00d9042883c7c26ae07890694808dc0466022f02e882afc01ca012300938061c054a083306f780f0c0efe134b012684cc21067078903a0820bc0fa206d7036a81ae40d6e0b3b057581ddc0dda06ef03c18230c072a134906cf83a0c014e077f0254825740f020fb507e482e240f8e0009041a820cc1f5d0fad87d682bba0ba3075503b3803640f06071b099380e2c1e1a03e90254827040786044f09888174400920f09008b847640252135489abc316426ad) (ReplayFast.packedGroup 2 0x8730109834d400960d7100ce80cdc110a010d007f8449416fa0b8d02bfc0004115e09ec8085c0d040242078d036a81adc0fa60cf1038181fbc1b5610390397831c404260dfa8077c1d9c0e0600df042e821440daa06b703e9833c40f0a036f05cc8042c172e00ef086c81d041372131b014d813961bb207888077c2e5c0ece0703006f821740daa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3e684a9c1c0c0daa06b703e9833c40e82002303c681d9c01be085d03f7821440f0a0b9903bb81bb40242012700d2808ac0682005f008581d5420f60ced06d681e0421ee) (ReplayFast.packedGroup 0 0x2566022e00e90075843941e3e))))
def a0 : List (Nat × Nat) := [(119,0x3f41b00c806002a013208704001e40d006102b0150090018), (133,0x5041fc0f106402a010e08003c81b80c2056024010406e024), (199,0x3f01800a804c81e40c2059), (626,0x170078032010006c0340184090030), (703,0x2680b403d81cc08203801a809003a005), (744,0x9904301e40c2059), (746,0x10107e83b41b60d806b8354128054), (1049,0x2980cc02f81700a004f026811001e00c), (1050,0x14c0a083300be05c028013c09a0440180080018008), (1058,0x1e20ed06402b4098048), (1193,0xa083f81e20e006403001680a804c823810e08003c81d80dc06603201840ac048), (1196,0x14007e83c41d80d806b83201800b405802b41500a104c823010808002a012008203801a80c0058020), (1339,0x30015008003e81a008203801680a4040005), (1373,0x3f41b60d806b83201680a805282100a8048), (1475,0x2800c806002b810007f0240104070020), (1476,0x3f01f00f107603a01a00c00508264100070), (1500,0x32615f415e0ad055828813c09c01d008803c01c), (1517,0x1b00d706a83201800a004c821c0fa07902400a4040018), (1558,0x2980cc06401b00b80500240094018005), (1635,0x2800fe064030015c0800240104070020), (2006,0x69c2e88320090042), (2007,0x1900b603f812008203f), (2246,0x7f83b81ae0d0064021c09c048), (2375,0xff07e83c41b00d706a82dc15a0a004e025812408a04381f00ac03f), (2449,0x77035c1a00c804381f809c048), (2456,0x16007e83801ba08003f818409e020), (2462,0x7e836c1b00d706a82d4128054)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7890694821fc05220117093582514054a07e303ed800c4005a0adb04098038411c60f79091581e0404960ccb054d81cbc18b2095981cf84be201c3087f03c580acc268607668008c077c0eaa078b03b381d0401d202b3006e81b540d6e07d30678807ac11460127018b8029c005a071b04ac8077c0e8206d5035b81f4c19e2078b015981d9c01ba00e900f581d54114601270053800b40e36094909528074c0f0a01e1007080b2c002108a383b38293c114609af808281e3200230c5903aa81e2c0ece07410074821440daa06b703e9833c41162012700948061c062e00ab00538022c0fc607db001884be42456039f05cf8238c0e5e077f042b8040410f20201056d8032c061209f300be820340022088b04d7403861292078b03b381d0401d202b3006e81b540d6e07d306788489c0f1a08a300938029c005a00e1038d4228e0ece0a4f08a280676080e072e8070c1e2c0ece07410074803740566122703c68481410a206d5035b81f4c19e2077703768049c030e02e100558029c05b2008b004681f8c0fb60031001780b0c017200c30915823fc11c6018f03bf821cc0402030904f9805f411460163052b820ec042a0d46803bc4c2403be078b03b38078403c601d903c182e6403a6078502e880dbc01820eb703a0803a401ba0851036a81adc0fa60cf100f5823cc11f609050483824d4126e00e1062c806740f120d29011b821fc022e0eb5015281d54052201f7003b80f0c0496039f014c81cbc1a920273013784c8a05230767038d809241f050077875a81d540ece078b05cc80dbc1d6e074100748214401ba0d29008b80a9402460789043f81b540d6e07d3067884a9403ee122b01e181fec005a024907c280e7c053200770112c01f40e5d01f783b382e6406de0eb703a0803a410a200dd008b80d04024e087f036a81adc0fa60cf1095280acc0eee0b0d071781b5c0d720b3b037681bbc071e00a7080d80d9c0fb2000101c182b6c164203b101ab812140f020ccb040782c8c164e07c5057a82c7c1fe2110903c640676261201df03c581d9c03c201e300ec81e0c173201d303c28174406de00c1075b81d0401d202b3006e821440daa06b703e9833c403d60b2500ef84c24018201e100e98078c03d601d903c18174401c20c59016b824dc120e0905047d823cc0ece078b05cc81e1406de0eb7036a81adc0fa60cf103a080374254a00e90159821440eee06ed05c480a34051e02370148808cc045e029307c182adc1efa011701128081403ee075500918049c062e030b00ce848ac078607fb0016801dc1f0a039f080d83a0c114a072f0120c203414ad019d83b382e6406de0eb703a0803a401ba011700d28049c0daa06b703e9833c4254a02b303bb81bb4071e00a7080d83a0c06ce07d901c182b6c0762035706d6812140f02019d04078441201c309370482823ec11e6078b03b382e640f0a036f075b81d0401d202b3006e821440daa06b703e9833c401c207890694821fc022e0127015280b84052a0c0105338092c0482071b091580e3c014e0367000080e0c205a043705ef80ec40eaa02c3015e80d5c244e101b07e4812140f1a07c703c0831cc1d520ff08070c1e2c0ece0b9903c280dbc1d6e0741007480acc01ba0851036a81adc0fa60cf1007082c96164a054902a5825640efe0313043c80804195213368592c1d9c136b071b012d83e0a12b3078b02a48152c136a077e8070c24dc120a08fb03c581d9c10a2078501b782e640dde0741006e803a401c2011705408293c10ae071b091581cbc071a039f072b81224080e078d087d8041420d6075502ad810ac1c3e053f82d58109a080f039f08138158c20d500e183b381e2c0daa06b703e9833c40e8200dd0952803a405660907042881e1406de0b99036b81ae405c200e1042d800b424d6036701c1840b4086e0bdf03aa80b14244e078d04d98341c031e00ef039780e7c0ac610b680c7c392c0f0100ef842d8214410e60f868070c0b84024e076703c581b540d6e07d3067881d0401ba12a5007480acc1276093704838241411f608f3042881e1406de0b99036b81ae40e36122b01c78029c06ce07d901c1840b4086e0bdf01dc80ec40eaa120b016280d5c244e087f0430812140f1a0adb03c0826cc10220ff1068340306261201df03b38214403a6078502e880dbc0fa60b99036b81ae40dde01d903c1807ac03c601e103818037c031e00ef016b80b2c05a20239011b81e2401820545029f84c6c0e360c0d03a08436406ca059b047982414120e09c104dd8341c087a04170203839340912098701ab403060e0600ef011b81e2404620235011c81d9c01be085d042881e1406de07770586838bc0dae06d5035c81adc16760b99037681bbc0f0609590660839b421b20bdb01ae80d9c0872074107e581c6c128e103b00608045c023200e1007384a3c1642078d056b843ec164a0acf008682bbc0e5e0af301d48329c1dde0ced02028426c0ab6078101e482c7c14e20af5071681f1416220b270580836ec162e0e3b04a981dfc12ca0dab84718379212a702130439807d402c60d350116c08b4033900c183c481d9c0e0600df042881d041f96071b081d81b540d6e07d306788008c10ba07ef03c282e640eee06ed00908049c0682005f00548029c075e00c10075827b40f1a0ad70676836b412a60781087b809d40502021303978012c171a0eef04578118406650ad783c681d9c10a208e9047381e040e5e0a8781098435a13db0947030083a1c150d09598381803bc046e07890118808d404720767006f8217410a206d5035b81f4c19e2078505cc81e0c11e609050483824ec1492078d089082564003e09ed01b28270c0eaa010b08de427b60ece0703006f821440e820953055f4256601de09070381808dc0f120905011c829240f1a11210118808d40ece00df042e821440daa06b703e9833c40f0a0b9903c181c6c12b2036504e1811240eaa10e508de800ac02150959838d824ec120a08fb047981d9c0e0600df042e821441162078503a08254c12b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9903c280dbc1d6e074103b3803a405660937049a8241c11f608f304a4803740dae06b9021b82f7c244e02c503c6826cc0c020d0707c8829b403ee03b904de40046261201df03b38078403c601d903c182e6403a6078502e880dbc01820eb703a08037410a206d5035b81f4c19e201eb03c5803a4254a007706608268c1cda035d01b3810dc0022) (ReplayFast.packedGroup 1 0x3bc1ae400ee038301b38029c0062002301e284394077e08cf06b9814dc095202d901628135a00ef))))
def a1 : List (Nat × Nat) := [(8,0x1f80c004c81e40c2059), (59,0xbc04d01fa0f107603601ae0d506403001680b005682a414209e04c825812408804382000fa07903a01a00c205602400f007003701a80b0030005), (96,0x1800a804c81e40c2059), (119,0x300100061027810407003501780b4010005), (199,0x7f83c41ae0d0064021c09c048), (206,0xff0788320152087024010407e02e), (251,0x3601ae0d506403001600ad054829413c09c04c823810e08003e81e40e206102400dc060018), (274,0x1900ae037812005600f), (278,0xb083380dc05e028013c094046), (288,0x7203501980c805a02100e805e02200e004801e00a), (328,0x3201800ac04001f40e204801c00d4040005), (515,0x7f83c415e0a9043810407e02e), (671,0x79835c17c0b805b829812c036), (1105,0x14007883201800a904382000f206102400f0070037), (1193,0x38019c08003f81b80c205b027813408c020), (1196,0xe805802bc15a0a9044021c0d2025), (1239,0x1fc0c8024010407e037), (1242,0x7683201800ac04001f409004101c00d4040005), (1270,0xff07e83c41d80e806a82f015a0a004c821c0f8070), (1347,0x3f818008003f81d80c204f02080e005e020), (1387,0x1fc0c8060023c10e08003b0184090038), (1749,0x3b01aa0d0066832815a04c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d00b981a6c13e9028383b382e640f0a036f075b81d040e3600e5036a81adc0fa60cf100168216c0ff600dd042882afc02460ea101a080b8402520127009283e0c129208b103aa83a0c078e02c10230832a4073e0b9f039783ee405060ca48145c4c2403be01e100f1807640f060b9900e981e140ba2036f006083adc0e820767006e8214403d60abf009381b540d6e07d30678800b401ca02d3021b83edc014d028383c281d9c01ba094903aa80b041952039f039780e94119e0105045881f4c0eee06d7036a81bb40d7206ef016c81a8c17e202b70145809fc04f60283063882aa413d2078106f1826ec06660fa7029a820dc1c5202f48230c1d040ece00dd042881c6c157e02e10115803940dae06b9030083314031e0c2f069a8114c147a0fd1067a8165417b903c783a081b540d6e07d3067881c6c005a0767006e82144157e0127007283a0c10b607fb009183a84045601a505cc81ddc0dae06ed035c81bbc0f1a060106628063c185e0873022982534107a132b073d81cbc0aae056502ae81584020200ef040883aac20a607d50510817a4074e0045005381dfc147a0dad015b8376c13e61011011340e3e0e820767006e81c6c157e02e10091800b410b6094905cc81bbc0f0602b3014883dbc24d6132d03bf80d9c09f6102d072e812640eaa047705ee81e340c021020803bc24dc126a09070479803041292001109848077c0ece01e100f1807640f060b9900e981e140ba2036f075b81d0401ba0851036a81adc0fa60cf1036b81ae40dde01eb003b80b5c059602d1062c80e3c081a078d089080f1c157e00e500168049c068200a7035180d9c205903c78483825240dde06b9036b824d4126e0c5901c7810340f1a1121047d823cc0ece0b9903c280dbc1d6e0741006e821440fa60461021580e8c19e60cad01ab836b4078e07810244843dc0426072f06b880f6421f604048230c24dc126a08fb0479825240ece0b9903c280dbc1d6e0741006e81b5c0d7206ef03aa81a8c0682046108a2803ac0e5e10e501f3829261cae048901ec41a8e0eaa078d04a481d9c0f0a10390654831c40d4308cf0862410360c020cc508ce830ba071f0c590483825241732078501b783adc0e820767007481034024e038f01d1840b41efa12f9061140e3e0f0a0907020680d04126a08f304a481d9c1732036f075b81d0401ba075501c781e3419521121046780e9407bf103901e2c31c417e1038f862c824dc126a09070479825240ece0b99052481804137a058f07c8807dc264a03a701e1401de126e09350483823cc01820949000884c2403be076700f08078c03b2078305cc8074c0f0a05d101b783adc0e8200dd042881b540d6e07d3067881b5c0d7206ef00f5801dc157e00e500168049c034a0341035080e3c085603a30816833cc261e035706d680d9c0f02078d02448029c10e60d8d010980b1c0e5e040301ee80f7c078e053508ac40e3e261201e100f18077c03d601d903c18074c0f0a05d1006080044120e0077035082e6406de0eb703a081d9c01ba0851055f80d0405c201290093804940daa06b703e9833c4005a00e5042d824dc126a08f304a4822c40eee06d7037681ae40dde075501c783a0c05a602c7015b80f141952078d046780e7c173e03a508ec8041417e2072f0068831c4183a0e070045830d418260ac306b881e041bc609bb013d814d4155209e9071480bd4106e0fa68350c2e6406de0eb703a081b540d6e07d30678800b40ece085b006e82144254a06a1035184bbc24d60367081681d540582078d00c7845a401de072e803bc24dc126a0907047d803041292001109848077c0ece01e100f1807640f060b9900e981e140ba2036f075b81d0401ba0851036b81ae40dde01eb003b8103408c200eb0872830bc071a078d056781cbc1cae0a098244845aa08c30937049a823ec11e6094903b382144173206d7035c81bbc022e0a4f04518217410ae0755075a81cbc1bfa042b029981184223e03d90202410361292076705cc80dbc1d6e0741006e821440daa06b703e9833c4056600e9008b8293c1146081904148215c10c20e0f03aa81cbc1bfa042b0816833cc22d20ca7023083eec06ce078d08358029c0426056b06af401de126e0935047d823cc01820949000884c2403be01e100f1807640f060b9900e981e140ba2036f075b81d040ece07d3036b81ae40dde01eb00948069405c20341003b8103401d610e501f3830bc0f1a0a09063d80e8c19e6035706d681e040912087306c680f640e5d0c7b83c6825240ece00dd045881d54020a02c105ee832a401360ebc8504c16540c1a0a088617c18041db1040d89848078403a601e300ef807ac03b2078302e8803040022007701a080694024e0937049a823ec11e6094903b382e640f0a036f075b81d0401ba06d5035b81f4c19e206d7035c81bbc18f6042b01d1840b419e6130f01ab836b406ce078103c68122410e6021306c681cbc1f7600a7005780b1c0b3a0d4702548100c079603d901e3814d41c3e109102d581034192903d981c680f6422d504038201810140ad60c2e86a3c24d411f611e50683431ee261201e100e98078c03be01eb00ec81e0c0ba200c10008801dc068202e10093824d4120e08f304a481d9c1732078501b783adc0e8200dd042881b5c0d72075501c780b4c058e03c503c6832a4119e039f01d282fc40e5e0c71086b830d41826078102c5831ec07660d730872432a60eaa076703c68041410a207d301ab812140f020213086b80cbc181b072f0592c15ac186503c582ce824dc126a0601066282b341f3a0fd081c7c24dc126a090704a481d9c17320eb703a080374078a0437029b84cb40706069d01b380efc071e00a681e2c1d9c0f0a06d7035c80b64244e02c5098681e3200ef012704a481d9c1732078501b783adc0e8200dd036a81adc0fa60cf10159803a400ee0755021580e8c205a03670070c3eec014d007785cc81e1406de0eb703a081d9c01d202b301708049c126a0949006e81b540d6e07d3067881b5c00ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf101c780a0a05eb130900ef8078403c601d903c182e6403a6078502e880dbc01820eb703a081d9c01ba085100f5801dc0e360abf0091803940daa06b703e9833c40ff6085b0016801d40682022b07c1824ec120e08fb047982524002208b10377810ac0746102d067983c4c06ce078103f783f2c01de0eb3016381cbc19fe078d0109834d40806) (ReplayFast.packedGroup 1 0x283814180b2c18b2028f04de81e34224206a28141c1e0c1732078501b783adc0ece0851036a81adc0fa6))))
def a2 : List (Nat × Nat) := [(59,0xf1076030015a0a104c81e40c2059), (112,0x13405c02d01600a905302200e803c01c00d4028005), (321,0xbf03f41f00f107603801b00d0064030016c0b005602a413c09c04c825811c08c044021c10007903681840b205602a0120070018), (325,0x3e418009903c81840b202d), (378,0xf1076030016e0a104c81e40c2059), (482,0x1fc0f807303601ae0c806302d812c076030817c0ac048), (492,0x3f41d80e606a82c015e0ad05582a414a0a204f027012408c045021c0f802c), (495,0xbf03f81f00e606c035c1900c605b025810007f03c81d80dc06102b0120082037), (513,0x2fc0fe07882dc1600af055029811c08003f81d80bc02e), (518,0x3fc1fa0f107603a01aa0d005802b414409e04e024811407c), (848,0x7f03e01bc0d806b82d81520a704b021c0ec056), (849,0x2fc0fe07c03c41b00c806002d815209e04b023811008704001e40ec06e0308158090038), (1284,0x3f41d80e406b835418e0bc05802bc15a0a204f027012408c045021c0f802c), (1316,0xfd076035c1aa0b005782b41560a9052828813c09c04b024811808a044021c0f802c), (1426,0xfe078830016c0b0057829813c08e03f81bc06e02e), (1542,0x1fc0f1064030016c0b0053027811c07f037812006e02e), (1559,0x3fc1fa0f1076035417809e04e024811407c), (1620,0x5f81fc0f106b83201800b6058029813c096047022010e08003b0184090038), (1699,0x3f41d80da05802bc15a0a104c824811402c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0507cd8341c091203cb0273826cc1d5605af02d3817ac25de05e88022c0044261201df03b38078403c601d903c182e6403a6078502e880dbc01820eb703a08037410a206d5035b81f4c19e201eb07c9803041292001109848077c0ece01e100f1807640f060b9900e981e140ba2036f075b81d0401ba0851036a81adc0fa60cf1036b81ae416760aeb06db82bb415e2077700f5801dc198209a3073680d7406ce0755021b8023c0e36085b03fd82afc01ca002d00918049c0456034100538397c1d060ea1016880b1c056e004503c682b5c0d46046700828248c124a072f058e8395c1c560485058781e0415fe11090109835d40666056b013c83c441f920d3503e38221c1631004583a081d9c0e3600e5006e82144157e0127036a81adc0fa60cf100168029c0b3a085b093581e140c020045049183a940a42045302f3817840bda09a48022c18040e820767038d8039401ba0851055f8049c0daa06b703e9833c4005a00a7015b8167410b607fb009183a841d060e5f003a808ac24d6078503bb81b5c0dda06b90662830bc1fa20a21022982534147a04eb025781dfc12a209f30513821e40916048502448089c0f02021501088084c14ae0b7f073d809f400c6004505b94023e018201df0984807640f0605d100e981e1403c200770736810dc03c609a303aa82e641982036704a4800440ece036f075b81d0401ba085103e981b5c0daa06b9035b82cec0eee06ed0377807ac011e02cb01688316407c2078d041b82b5c020a09230492820ec08c208a3068184514237a00e70397820641052029306dc80e7c1cae0d8b0716836b4090a0b1103c082c0404260b1704f1807d42242046984b281dfa08c3083b04928248c0eaa076703c6804140e8200dd056b831641292085103c280dbc0dae06d5035c81adc16760b9903bb81bb40dde0127011580d0408ce072f01cf8395c25f2048500538406c0f0200e704398442404260db906c580ccc044e0e2d04438317207c3008f062c81e141346075505cc8330406ce094901b783adc0e820767042881b540d6e07d30678818041ba607810439811a412460925041d8239422720f190752814840e5e1145042b8204405ea03e100728118208d3060104a4831641ba60781043981d5406ce035d03b381d0401ba0851036a81adc0fa60cf103c280dbc11620b99036b81ae40dde0cc502ab8228c024a012702348029c020a0031001784be4119e039f05cf8391c144e072f0259812d4151a10f082abc03a40aad046983008252418b20dd303c081d9c0e8200dd05cc8049c08d2039f055884be40526126b00538155e01d60e988234c18040eaa074103b381b540d6e07d3067881b5c0d7206ef03978215c02020811017a83a641ae6043f028c839fc08d205f8817ac0374254a126b0101c1f6c15b5008f83c2839b4086e09a303aa82e641982035d03b380dbc1d6e0741006e82144011e0203017a8155c12460925041d8239422720f19055f8039407c10203821b81e141346075504a481d9c01ba085101b781f4c0dae06d5035c81adc16760b9903bb81bb40dde078d01608041415ae08370491824941076020304518340c228a11bd007381cbc103208290430836e4073e0e570716836b4090a0b1103c082c0404260b1704f1815ac1e2201f503bf80ef612ca0a1280fac07d413d60dda8101c20ec12460767006e81d540f1a02c1056b810dc1292085103c280dbc116207d3036b81b540d7206b7059d82bac1b6e0aed057882e640eee06ed0094808ac05c2034105ee80abc056e0467039780e7c1cae048503c0844240426103902b5809d404f20f1105c6827a41f920d3507d381f1c194a0d9b0582831cc009a0b1d05808080c077a0e2b054482c5208cf092303aa81d9c0f1a010503c2827d41a9e04670881837ea13eb078d060e814740f01083783c28268c0eaa078d016082b5c0ece0105042881f4c173206a301a084514237a072f040c820a4073e10b302b58159c1b5a116d03c041a8e0f0a09a303aa81e3405820ad704a480dbc17320ca9035180e7c1fd2109b0397809ac04fe09bb034dc25840f010557804781e141cda043704d181d5417320cc101ae8252406de0eb703a081d9c0c0202f5049182494107608e5089c83c641d4a052103978451407c20461807583a3c196a08ff02df817b407ca044f81c683f4a07c30127009281cbc10ae060103c28268c0eaa0b99066080d9c06ba0e6d01b783adc0e8200dd042881b540d6e07d30678822c40dde03e104178258412ca078103bf820440ffa0adb03f781f5c014e0e5f02ce80adc089e08cf05cf83fa407620e47051382a34096610f08227c1b540d6e07d3067881ff40f0201a5030080dbc0dae06b9059d82e640eee06ed037780d5c1b5a044f02448376c071a0b17071c82c041fa20b11051e838b413e60db881f0c049c024a072f042b818041346075505cc8330406ce035d04a480dbc1d6e0741006e821440daa06b703e9833c41162090b06d88063c1d1e080501f081dfc10e60811056d81fbc0fae00a7072f8113c173e0fe9054681612089f087300d2818041292036f03e981b5c0daa06b9035b82cec17320777037681bbc06ae0dad01e1812141d2a0ddb07e882c5c147a0b0104f980f1e1622038f8716836e205eb060103b3803740f0a036f036b81ae4198a0e990227835cc114604e704d980b841fa2028382d780b62011f07850736810dc1346075505cc8330406ce035d04a481d9c06de0eb703a08037410a206d5035b81f4c19e206d7035c81bbc056600e905ed8489c1146078d009380b840c0200a7005582f7c0062002d004780b14017e09b301418248c0a420d1507d58233c07860535074a843f20507078d0300825240dae06b90377833141ae6092d01f2835ac22a60955047f839ec264a0ef0803bc03041292001109848077c0ece01e100f1807640f060b9900e981e140ba2036f075b81d0401ba0851036a81adc0fa60cf100f5823cc11f60907049a824dc12760077038d83e0c157e0341014580bd40505) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19908b281dfc1a760d0706b980856079e03e68108c24dc126a08fb04a281d9c01ba085101b782e640dae06b9037782afc022e10290074803ac21ca03e70047845141492072e8047c0dbc0eaa042b01d18417200ef06b9036b824d4126e0cc50483823cc128a0767069481e2401ba078501b782e640dde029707ac846341d52072f07f880e7c1cae) (ReplayFast.packedGroup 0 0x115c09bc151a0299004180e9c00d612f901ab836b4090a))))
def a3 : List (Nat × Nat) := [(34,0x1e20c004c81e40c2059), (59,0x2e00ff07e83c01d80d806a83201800ad054828413208704001e40d0056028012006a020), (71,0xff06b832017c0a904c821c090036), (250,0x70033810006102f016c0a004f026811804000e), (257,0xa081400600250100038010005), (264,0xa003fc1fa0ec06b83541900c005682a414209904382000f2071030812006a030), (266,0x7602f01760b0056823005802b), (277,0x5c029c12e07e83c01d80e806b83401900c005a02c015c0ad054828413c09904b024811c08c045022010e08003c81d00e206903301900c2050027812008404101f00e006e03501800bc044012007002800c005), (321,0x2f00ff07c03dc1ae08003c81d00d0038), (378,0x14106002d00fa079028010406a030010005001c005), (455,0x6742be82e814404201d008803c01c), (478,0x3c419a0ad054828011c088), (483,0x1a78afa0c805d028809004201d008803c01c), (551,0xf607503781b00d706a82b41520a504c825810e056), (564,0xf10688320098048), (683,0x10007f83f41d80d5056828013c099043810407a035), (845,0xf1068832009c048), (1274,0x5f81fc0df06b832013e08003b012006e02f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95101e480f54192e071b0864803940ff60d63003c801d2008b08b1021981c0c1efe094b03c2803040e8206d5035b81f4c19e2002303f78036c1272036f036b81ae40dde0855002f8048400f200b10022808440e3607fb0047808ac0f160ecf07fb826da0457025b06ac408460c16094b03a081e140dae06b90377815140a76054103c5829ac01d20dbf023a828041faa09b28022c036c0e8206d5035b81f4c19e2043303818008c11620f7f03f78215400be00b1009081e1401820435049c80dbc0dae06b9002281c6c011e006b03c5830bc1f2e01f782ce83e52018308e5077b4023e10a20efa8022c036c0e8206d5035b81f4c19e2043303818008c11620f7f03f78215400be012103058252c086a093903c280dbc0dae06b90022801ac1d3a078a8035c02c405b6060b04a580acc14d60dbf023a82804136605af02f980b6404720237062f4011608660703042a824e410a2046f008083a94023e00e902ab81e2a0023130900ef81b540d6e05d103e9833c403a6078501b782e6403b2078300f58078c03c207670428803041d6e0741006e80044008a07890694821fc00d60b9707c1825140a7a054d02a88023c0f1a099703978239c073e0e570042836b4090a0489016583164046e0781075a8084c22f1008f83c182e640f0a036f075b81d040daa06b703e9833c40ece0851006e83e0c0f12087f069481bbc03ee022b01088023c18b202a5014c809cc04de078102428391c1cb20e1e80fbc1dfc128a036f05cc81b5c0d7208f30483807dc0e5e0ff1072b8341c090a0ff90541407de0f12087f03b3834a4011e02a5014c809cc04de118c8047c1d9c205211450047401ae03be1309002281e2410fe001103b38078403c601d903c182e6403a6078502e880dbc01820eb703a08037410a206d5035b81f4c19e201eb003581c6c05220e53055f80394005a028b03bf8049c054a04fb00fb8330406ba0367005380b44058e059d01e281e3415ae105707fa80212078b076703a081c6c01ca0d2903c483d641d5e045304a6801dc052710650397401de0f1200770754809f612ba078080fbc004403be130900ec81e0c0ece01e100f182e6403a6078502e880dbc01820eb703a08037410a2006b038d81b540d6e07d30678801140f1201eb072981dfc09f60abf01a080a2c1f06087f0458823cc11f6090504838126408ee01f703c68021405960c59011b80a241f660eb5046780e9407be075480fbc077c261201d903c181d9c03c201e305cc8074c0f0a05d101b7803041d6e0741006e8214400d6071b036a81adc0fa60cf1002281e2403d60e5303bf8004409f60907047d8126408ee0de5049b824d4120a08f3055f8048c01ca07fb0694800b400ea0291036b81ae40dde0cc500fb81cbc073e0e5706828344c091203d507558455a03ef130900ef8078403c601d903c182e6403a6078502e880dbc01820eb703a081d9c01ba085100f581c6c157e02a5009381b540d6e07d30678800b401ca004503c4821fc1a5208b10377801dc05a20fb300538233c074a07d50723803bc1c3e078102b68463200ef078907ac83aa42319006b89848077c0ece0045069481e2403c201e300ec81e0c173201d303c28174406de00c1075b81d0401ba085103e9807ac00ee09a3073681d54086e006b03c68335405820341056b807da00d700c100ef84c2403b2078302e88074c0f0a01e1003b839b4086e01e304d181d5417320cc101b382514008a0789043f81d9c1a52001101b783adc0e8200dd042881b540d6e07d3067881ddc0dda01eb01158451404220125009380694054a02cb016883164046e02330117801ac0f02081101378019405ea0299047380e7c25f20dad0053802a422c201990072802341f3d006b83b381d54228a02a500c3804a402020789043f834a40e8200dd036a81adc0fa60cf1045881e140eee06d7037681ae411d2048507bc80d5c144e077f05cf812a4096a04af07d08032c01a2008d04f4801ac1f4e0eaf041d835ca00d7077f03fe821fc0ece0741006e8214424d602470100830b200cb0c5903b380404128a0d2903c481d040d6e0777037682a341022026f01d38020c053212f901e1801ac113e101b0053802a4071a00e7004683f1c171e07c7003280f3c18e5022b83c182e640f0a0cc101ae8251406de06d7035c81bbc0e5e08e701cf8395c22720ff106828121409120e6b049680f2c0f0204e70254826cc1d5604c702d48387c08ee0e7d03bf408460f0a09a303aa839b417320cc104a281e2410fe0767069480dbc1d6e0741006e821440fa606ef08a284384054a0781077c82a6c11d2048507bc8146c231a04a301ab8391c144e077f047f80e941fd203b1025a812cc1e42024304ca832041d71007780608251403be1309002281e2410fe076706948078403c601d903c182e6403a6078502e880dbc1d6e0741006e821440fa601eb0479801dc0f1a0085016b80b2c18b20237075a81d5419aa034100fbc44240f020485072b80d5c0e5e03a501e2830d2010b078d03b3834a40f121057039780e7c1cae0485024481e0417ea0c0b087d8278200ef0937049a823ec11e600c104a28077c2612004503c4821fc0ece0d2900088078403c601d903c182e6403a6078502e880dbc1d6e0741042881b540d6e07d3067881b5c0d7206ef00f580844034a02a5003b80b4418b202370119808bc1d6a0755004280e7c1cae12f906d680f0c090a048900fb808ac1a0a03dd01ec408ae0f020907047d81e2410fe0767069481d0401ba06b703bb81b5c0daa06ed035c845941022026f03bf806641bca048f034f8351a010b0767042881d040f12087f03c2834a4042202a5003b80694024a09350483823cc06de08b103e982e640dae06b9037781cbc0202022b03c084634090a057102bb815b406ae0e47051380a64173e0e1f025480214071a0d73003584392045707670397804040f12022f011983164126a0907047d823cc128a087f069481d0401ba06d5035b81f4c19e2036f05cc81ddc0dae06ed035c820440455) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9df02008233c075a0e470513812a4096a04b3049680f2407a6071b01ce8387c04a202450298408460e060789042f81b540d6e07d30678845bc049e0247038d83ab40f15004583c2803040e8206d5035b81f4c19e2043303818008c0fde00db049c80dbc116206d7035c8252c0c160f7f002281cbc11ce045902b18100407fe08cf0513812a4125a) (ReplayFast.packedGroup 0 0x1de10be023706d480a6c1eb20295010881dfc00ee072f04738250408b2))))
def a4 : List (Nat × Nat) := [(8,0xc004c81e40c2059), (34,0x1fe0f106c03541900c105c82d013809904382000f206102b012006e014), (50,0x17009a04b81e00c806002d015c0ad054822010e08003a01a40cc064028013c09003801b80bc050014), (53,0x12907f83e01e20ec06c035c1aa0c105a0280138096049022810007d03c815808003801a80a4048014), (59,0x3fc1e00e806c035c1aa0c806082d01500a204f027013209604a824811408704202000f207102b014009003801a80a4048005), (66,0x1fc0f006b83201800b0054825811c08804382000f20680280120070020), (71,0x280080030810407003701a80c005e02d), (96,0x1fe0d7060827c132087), (251,0x2680fd07a83541820bd01c00d4048014), (277,0x9603b415807d01a80b405200c), (318,0xd1066832009c048), (329,0x3b81900be054821c09002e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dd03c08084c044e061306ad816340efe028102af8156c1d560229008580974088a0f9500d1802c401660b5306ff836b423d9025d86348139c0bc1010b83c681b540d6e07d3067881c0c004608510085842820453085906b2802cc1fad022783c68084c0ff60741001181fbc0eee06ed03c181e2c01ee0d65018980cf416a60ad9070981dfc12ca047b02c5804ec05020b9100bac0b9c066d0173838181c6c10b2072f04a08239c0f1a0741036a81adc0fa60cf1001181fbc0f06035d03aa81e140dae06b9037780164042202db03c582f740c26059d00b981e041bf6096102b3814740a2e0df506f18290c21d6049502f0405ce0e82078d03aa81c0c0e360859036a81adc0fa60cf1001181fbc00b202db05ee80adc0422078b03c1816740c26036703fd822c416a200b1003c808a403420339016081e140d72087301098426402e60269081b80cdc0efe047b0510813ec15420bc303538171c0d4a0e2480b9c1e340426087303c58184c0e06071b042c81b540d6e07d3067881fec0e5e0941047381d540582078301ae824e40f0a036f045881b5c0d7206ef053f8089c050210390197847c408ea044500388097402ea017300b680d64032e0df5040b8259c1a69025d838d81ddc0f06077f0505811ec04ba013a8113c1cbc1282078b0309829fc0f1a0213038181c6c10b206d5035b81f4c19e207fb047381b5c0d720b3b03c281ddc0dda06ef03c18317c1e22058904b281dfc026e0bc3053e80ffc119e03ad05f8814e40a4e097104b78248c107605b5026b812bc0bc205e902228173400e202f300b982c5c1a6a0b01042680f1a00a7001100ef84c2403a601e300f5807640f0605d105cc80784127209cd03c282edc19820e6d003b81cbc128208e703aa801140f1a02c1021981c0c086a00db01b380d740c7e0741036a81adc0fa60cf101b7822c40eee06ed035c81bbc0cc2066503318189c0cae03d303bf8089c104a0819042e8217c10b2039d01a3808e400a603dd031581e04078a061304c98163411fe03de81e2c084c0cd60941011c80f740cba0231011a808040cce02b3033e82a940c6e067b0325824e411ce03d3032d819d41b6a063b0160819fc0d160023096b81fbc086a0681006d8190408660631030f8307c0c7a036f0312822c40fa6068d034380f140502055b033b839f40cb2020506d68122c07e603f9032a818d40c9203d904c9811d411fe09670221842240cde064303288186a07b30635031b819d41b6a0631031e8185c08e2066f0322835ac0c360cc303284081604260201043c8081407b209e3007c80442078b094101ee819740c6e067b032d819d41b6a08e7031d818c40c7a0679065e8317c14aa03c50238811b40cde08cf03228313407ca0649032a80f2c079a0cc3073e818cc0ca2131c81cec25040f0a06d7035c81e0c0f16109d03098110408ea0c6904fe812a4157605c3026c82a5c130205b481a3c250411ce078d016081d040daa06b703e9833c40e06002303f7822c405660c0301a580b6c05ba005d005483244016a0357024281e040426131906298259c0c2e027582b581622044f01df098482e640022093902e88074c03c601eb00ec81e0c03c209cd03c282edc19820e6d003b81cbc11ce03d303bf825040eaa004503c680b0408660703021a8036c06ce035d03a0822c40dde02270168808e4046e0235011880f740f020213013a8184c08820d8b04c98163411fe028102af8156c1d5603df042880e74207205e101a384cc207bf044104a081b5c0d720475063480fd4157603ee81eec25840ace058a813ac1e2c1732093903978239c07a6077f03aa81e3405820741036a81adc0fa60cf1021981c0c004607ef021a8036c0f0a036f03bb81bb4042603dd0467837fc075a0339005882fc421320a6b00548359401f20dbf0046809d405020a4d019b8044602220a58813ac08a40402072f04a081c0c0e8206b703bb81b540dda06ef05d9832f414aa0c730626834d40f8e03cb01e6821241f920a5900b2808f404ea0b7481eec084c040207fd043c8239c06de08b103e980d5c1b5a03c5024280a0407b202e7017480bac155a021301028363c101e0bc881ecc1ff4066e0dc901a282ae4169d0227836a81adc0fa60cf103fe821e40e06002303f7822c40f0a06d7035c81e0c00b20211016d808a416a2078b05ee804dc0c26044102ce8178417860a3d0275831a410a20227069a831c41bf503d384b2836c2040b021304398029c067a01a300ca80cdc102a080f052c8081413cd03c58777811b418bd039d81098214408e6010500748163405020d748108c016405b60c02803bc1d54008a078d03a081b540d6e07d30678810cc0e06002303f78036c10aa0037002f80a6c00ee0789043f834da00ef0755002281e34058200db03a081b540d6e07d30678810cc0e060023042a81fbc006e005f019c8440c0f0208e9003c810d406ce035d049c822c4173206d7035c81bbc1296096106fa8201416a20077010881c6c21d6022b0145c150c0f150211805880b6c061e085503a08008c0fde06b703bb81b540dda0db102a5815140efe078b043c804d405660a6b05f18080401f20231018682964021f0849076d401de0d72094b03aa81e34058200db036a81adc0fa60cf1021981c0c0046085503f7800dc00be0339088181e0411d206d70377825841bea078502428043c01aa00d1016d80484086a035d049c80dbc17320211060182f740f16059d0309801dc21d604fb067d817841486046b04fa8353a00ef078b03098252c0f0a06d7035c801dc0882109d02f0811d413fa13048108c25840eaa078d016081c0c0472023702c58159c0eaa0703001b821540f1a08b103e981bbc023e0781047482584090a058b086880d5a023f010f0880401de1296078d008782154058200db0428811cc023e00e9004d81e2c17ba0a41011c808dc12c2058d081f81e02008b0741036a81adc0fa60cf1021981c0c00460435006d80d9c06ba078501b7822c40dae06b9037780304008a078906e0821fc00ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x135017380ba405d6003b005a802f41792083b010b82db200a7001100ef84c2403a601e300f5807640f0605d105cc80784127209cd03c282edc19820e6d003b81cbc128208e703aa801140f1a02c103a081b540d6e07d30678810cc0e06002303f7810d401b6036701ae822c40dae06b903778014c0e3607fb042c805cc05a20239011b808d40462) (ReplayFast.packedGroup 1 0x85c191c0c5a0dad032f83542017b0023015980804154607ef01088300c104a0819018f80b6c05ba0e750186801740152))))
def a5 : List (Nat × Nat) := [(34,0x7f83601aa0c806082e416809904a821c1000790308158090037), (41,0x1e20ec04c81e40c2059), (59,0x6c03541900c105c82d816809904a821c100079030815809002f), (94,0x3f01f00b4054021010007f03e81e40d8068030813408403801b80d405202200a0048014005), (133,0x10007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407003781b80db06d03641ae0d606a83501a40cc06583280d7069029813208e044021c07c006), (135,0x9481840a0030017807c018008), (136,0x3f81f40f6066032010807e037011007002400a), (143,0x3f815c08003f81d80c204f01b80c005e026), (186,0x17e07f02000fe07d03b01cc0dc05e), (258,0x3f81f80ce05a027010808003f81f40ec07403701980c8061027813408c04201c00dc06a02401100800280120070028010005), (264,0x1f00a804001fc0fa07903400e006e03501800a4048008), (276,0x2d015807d03a013407003501680a4048014), (302,0x2000fd07a03b01aa0c105e02bc14009c04902280f8040), (314,0x8003c41d80d005802bc0e006f), (325,0x1e20ed06683200f8048), (489,0x1e20cd056828011c088), (494,0x3c41d80e806782c015e070)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6110812810fc188d01bf838d8251c0eaa042d03a081e3406e2076703818217401be06b9035b81b540dae0ce5059c8318c0eee06ed03c58483c01d2054b02a481dfc040e1229018284c0c156e120d002d83834063605b3044e8209c21f6032b019481cbc182a08ed0891405c626120741000881e1c0d720d85036b8387400660755002281e141b9e078d03b381c0c10ba00df04b381f440d6e06d5067282ce4166604df049d82e640eee06ed04d580054109e001300ee81e0c1e62078b0159803a424d60fcb008b849fc004a071b018b837bc11be094703bf80d54121604810409805c4047202370118806fc0a96127b0185813bc041e0a590297820ec021a022305b5406fe128e08df04b38162c241e03e908fc8245407ee052f02848400202e3081303bf81d9c0e06085d006f81e2c01d2011700d2804840d7206b7036a81b5c19ca0b3906318016c1c1a07eb03978305411da086f056d8302402de0171099b401162612001103c38137c12760b9900eb807441356036103c1400ce2612076703818217401be06b9035b81b540dae0ce5059c8318c1666001106c2838740f0e04df049d82e640eee06ed001c8011406be005303c680b04020a003303c28075c03a2000d086c826ac0f0611d90652846d41e62081704238212c067e0235011881e2c19320a5900df80cca0067130903b38011400a6078d008281ae400220d85036b8387406be0703035b81b5419ca0b390599800e410ba00df063181e1c09be093b05cc8036c21b209c3001980dcc038e11d9040b83b2201b7130903b38217401be001103c3824ec1732084f00098077423b2078301b88472200671309038181adc0daa06d7067282ce40d720b330022800441b0a0e1d01af8014c0f1a00770118808d4046e0239016882e640ece0787049d8137c18c600db008280b040072085d006f8259c21b209c301b98444423b20129018a80cfc01aa084704258293c00be0033038d803b40f1611a908d581e04182e09cb081c8062e0e5e006d84a1844820067039903b380414149e07d103c381adc0eee06d503768237c128e103b0225801b407ca078b00198152c25f60a5900f882dec061a01fb00f44036e020a02c1001c8037c01b6018b088b8444421b1018b842e804a401aa100305274036e0d2609aa803bc4c240e06003903b38217401be06b9035b81b540dae0ce5059c8318c00220787026f82e6423c6005b000b843a401aa09c308884014e261206b90008836140dae0e1d01af81e1c12ce06b7036a8339416720b33026f824ec17320a4b030481e140a5a01d70289844d421b10045898481c0c0d6e06d5036b83394167206b90599800e40ece00df0631800441b0a0e1d03c38137c12760b9903a0801140f1a0105002981e0c03ba01d100dd81e1400ee02d7011c808dc1d2e08bf01b1822e406b600db007bc1c6c01eb00e50071c00741f3100db83a081ae40d6e06d5036b8339416720703063181d9c128e103b03c5835f401d2012106b18483c0a96054909068081c0efd007783b381e34020a0703001c8217401be06b9035b81b540dae0ce5059c8318c0f0e0967063c8477c02420339030a8293c1afa052d0622803940f160c1703c081c6c2072094702a280a0404d20f108029c4c240ece004503c68041405820741038181adc0daa06d7067282ce40d720b33001c82e6418c60ae1042e8037c0022078704b3836141c3a04df049d80d841e62078b06be8048402520dd1002f8358c05ae127f038d83a5c1bde08df04a380054109e001300eb8445c0efe090b03c280dc410260bcd070882cfc16b2042302108107416820695059e833a416860ae9034b81424168a0ae706b881e041c6a0ae305728063403160b4705a582d22008b130903b381c0c10ba00df035b81b540dae0ce5059c81ae41666001106c2838740f0e04df049d82e6414960cd103c281e0403ae01d100a3800340f06128701b080b5c1d2d001189848078403a601e300ec8077c03d60783035c81b540dae06b705cc81e140ba207d301b7833c40022093904e682edc19820e6d03a081d5406ba0433006d810d40e0607ef0011801140f1a02c1003b81cbc11ce0941002981e2410fe085f011b8084400b2078b016d80a6c17ba0c87053280a5c0b3a078105cb809b4090a035701d682fc40a3a0517053e8290c125a0c6f085d8256c0e3605e3074d802f609f6077e8029c004403be130900e98078c03d601d903c181744173201e1049c827340f0a0bb70660839b400ee072f04a081d54008a078d03a081b540d6e07d30678810cc0e06002303f7810d401b6036701ae822c40eee0b0d071781b5c0d720b3b037681bbc0cc2066503318189c00a600bd038d81fec10b200f70168808e4046e00f903c58184c172e0543069781dfc0f0210a501098042c026a00f500718111410b20941023a831a408ae11f1022a82c7c15ea07c50593833f41b76080f05b483574197e0b6e809ac029c01660ed68085c039415560ac4807cc08ac01660d64807bc1c0c0e36085903fd8008c0fde06d7035c81e0c15660211016d801e416a2078b05ee8184c172e054302ce826c41d1a077f0222804dc17860c68805ec1cbc128208e703aa81e340582067f03a081b540d6e07d30678810cc0e060023096b81fbc01b60641030f8307c086a063d049c822c40d1a0b9903bb81b5c0dda06b903778195c0a96054902a2815040efe078b01cd81ff405660aa50100819f40cce0aa30074803e41b7e00f7005e808e4046e02350118805cc0f020213009a819ac104a08190085815f405020475010280fe41b59017384a0825840ace0cbd06fa404d604020667033e82a9410f2054502a5825040cfe093903468084c0cd6010b02be80a0408ea0dc908f882964065e0849040782d9a0217067b031b819140c9605450343815240cb6054b0339814ec1b6a09410473818ec0d1604350340810cc0c62063f049c80dbc0c4a07d3033c832f414aa0df501f6819bc12c2058101e6819741cfa04750634818cc0cb211f101f8812a40215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x755036b81b540d7206b7059d81ddc0dda054b029d815040a92077f010380c14156e120d018980c64103a082704208212c21f600ff0084802ac02f2072f060a8058c02ca10a7052b81f1c01220b2f02d88074e0756042480dfc1d040f0e0dcf03b381c0c10ba00df035c81adc0daa06d7067282ce418c60967049d82e642056071b04a38242c037e) (ReplayFast.packedGroup 0 0x1ff0c170297402460e82076703c5803a40f1a))))
def a6 : List (Nat × Nat) := [(8,0x4c81e40c2059), (25,0x1e20c0054026410c08003c8164090037), (34,0x2dc13208503c81640ae048), (41,0x7f83c416a09904301e40b2048), (54,0x3f41e20d005781fc0de069), (59,0xd706002d415009904a01fc0f206802c812006e007), (72,0x3f81f80f1076835c1900c005a02b414409604782000f207403301900aa04801c00d8060014), (94,0x1fa0dd06a8320098048), (109,0xd706002d413208503f81e40b204801b80a404c019), (113,0x2d015007401e00e006a02d0148098028008), (122,0x2d015007402080e006a02d0148098028008), (123,0xc805a02b015007402401040700350148098028008), (124,0x3b41680ac03e81d007003501680a402800c), (127,0x7083701b00d005001fc0c005f), (133,0x5a02b00e806c026810407003501800b4048014), (154,0x5a02b00e806c02680f007003501680a4048014), (184,0x3c41800b4054026412808604001e40b2048), (185,0x1e20e806783041720af056828813209204702280e002e), (197,0xfd078834019007f03781a409002e), (223,0x3c41b00d706403001720b4054029013809904602000f207403401800aa04801b005000e004), (233,0x7b039c17c0b705902bc12c036)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603089d846ac188a072f04178472c0f01021783c281d540f1a05ad03c38142c0d7206b7036a81b5c19ca0b3903818318c0ece0d2903c4808dc0e8200dd081581c6c0eee06ed03c5803a4248e0a3303bf8009412c6052f027a80264127a072f070680484061e02db014d8045c060a030905ef83234047608ab0105c099c1595009986948483c24820553092e4014e2612000d03aa81ae400220d85036b83874008a078501b88002c0f120703011b81adc0daa0ce5059c8318c0ece0741006e834a40fa20b3303c38137c12760b9904d580e24109e01dd02168398c0f06071b046f8014c0f1a01df02758397404020e0d002d801641856072f002080d54127a0d0b023f8265407960e1f02d880824133602a5008c8045c21f6009906874082617320781060a8320a04030767069481e2417320121014d82b3c190e072f03c083054127a0c8280efc1e340ece0d2903c481e1c0f160619007483114022e0a7b03c04014e0f0606b9035b81b540dae0ce5059c8318c0ece0d2903c481e1c12760b99000e8333c1856078b06f781dfc10f611548006c4c24001607890381808dc0d7206b7036a81b5c19ca0b39063181d9c0e8200dd069482ccc00220d85070e81e1c09be093b06e8804840536000d045f80d8c1172036101ad81e0c03a201bb03c2840ac00a6078d00828321c1afa01b983c081e2c01b7095f08d44014e0e360767069481e240f0e093b02858014c23560603060d820bc1212095f014b826540f02026f0037c47fc0e5d005383a081d9c1a52078903c381e2c133200e906be81dfc022e010104b18209c0e5e052f049e847ea001b1309035b81b540dae0ce5059c81ae41666000b03c481c0c046e076706e880a6c01aa003903a0803741a52001106c2838740f0e04df049d82e6400a6078500eb80034008a0387074b80dfc06ea0ca50828816ec0b6e093303c6817dc0a5a082f07ac4014e261206b7036a81b5c19ca0b39035c82ccc001607890381808dc0ece0dd1006a800e40e8200dd0008836141c3a0787026f824ec173201e300298478c194a001704d54014e17321309000881e1c127604df00f180a6c01aa07890381808dc0ece0741006e834a40f1a050b000e8077413560e9701668181c0196052d0083820bc1eb20c9a800ec0a6c02420767069481e240f0e04df049d82e640f060ccf03c582664262e077f000b811e412c604e9093b80e1a00171309035b81b540dae0ce5059c81ae41666001106c2838740f0e04df049d81d9c1732001d04a48002c06be042f01c88493c00a60389000d8213c002601d700ee81e340f0a078301b883cc40eaa078b080b80b04020a00db06528476423ee0205009480b7c10b60cab052781c6c17b2044b0019c0ad42281000b800e84c240d72001106c281b5c1c3a0787000581d54008a078500198372c06c2005780ee81e0a0017130903b381ae400220d85036b83874003a074100ec803740fa206b7036a8339416720b3303c38137c12760b99010082304117e0363045c80d8406b6078300ee807440376078506e78372c0f1a010505278049c025202e10053802ac0116000b08888015c03be03808005c1d9c0e8200dd03c38373c0f1a0105052780d0402520b9904b3824ec1292090b01028489c18b203c3002483294001601b9044981d9c0e8200dd03c680414149e0341018b81e1c12ce06b703bb81b540dda078b0612801bc0e36020b012d8095c0412077e8105c0c2c060a0d550105814bc14b20c17044b840e20413049b024c808342406058b084d8261c07f6098d024f815ea00df078b04b38082400de030506aa8081c0efe021382a4812620413078b03a081d9c0d6e06d503768483c006a054b02a482dec060a020903bf4081612920437029b80efa0403130903b381ae400220d85036b83874003a074100ec803741292078704b381adc0daa0ce5059c82ccc09be093b05cc800cc0f0a01d700e880034008a038703c18337c06ea0f310485824cc0f1608e1046f814b40a5e02b303bf81c6c0c1204ef012b81e3403f701050906400ce003a1309000881e1c09be093b05cc800cc0eaa01eb821582b2200670b990984800440f0e093b026f8078c1b9e078d03b381ae41b0a06d7070e800740e8201d9006e81adc0daa0ce5059c82ccc020a0a4f0094800cc00720ca503488372a00671309000881e1c1b9e078d03b3804140e8200dd035c836140dae0e1d000e80764149e0341009480b041732093b026f8078c12920967035b81b5419ca0b390599800cc05ae02d1062c84064194a00cf044c80124011a03c300d8806e6235611210889406c60716071b03a081d9c149e012701ca8029c18b20317009181ddc0dda078b0709806e40f0601b109068480c11220d1680dcc06e403c101e381b98004c070d01e183c581d041186039501c980e2c17c2071b027483dbc0efd00338984800440f0e0dcf03c681d9c020a0741006e80764149e02e1049d82e640066078300ee806ec1dba01df821b8452203b300e900dfc039401d6017183c5802461e1e071a8019c4c240ece010503a0803741292001103c38137c12760b99079881e2c05660d7d00748049c244e0437029b82974077e0015078340076261206b90008836140dae0e1d03c38137c12760b99001981d54008a078501b88007406be12cc800ec4c2400660755035c800441b0a06d7070e801140f0a037103c38373c0ece0703042e8037c0d6e06d5067282ce418c6096703e882ccc09be093b05cc81d0402e208c1045f80d8c1172036101ad81e0c03ba01bb01c0806fc05960239011b808d4046200910308840ec0a56071b027880394003a077f00538042c14e6054703978059612860d8a8048c1d040f1a0767006f81e1c12ce06b703bb81b540dda078b004881c6c1f96001d06b282074108e084b011480c4c0166022b052c81dfc093204f506f5402460f16074103c681d9c10ba00df03c38259c0d6e0777036a81bb4128e090b00488162c241e109b07e583594108e084b018980cf414b20deb019b8355401fd) (ReplayFast.packedGroup 2 0x99a8037c1c6c0f120703011b81d9c0e8200dd069481e1c1276050b01138180c23560c1b041782424233e006f04ca4089e0e3607890381808dc0ece0741006e834a40f0e078b00748491c0efe09630297813d4245200990111c3834127a072e810bc1d54085a078503c481c0c046e076703a0803741a520787049d81b5c0d72078d0285816b4042e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x93b08d5846a41216050d0282834442001022783c481c0c046e076703a0803741a5206b7036a81b5c19ca0b39035c82ccc0f0e061900ef8089c188a0827060b81e04235a) (ReplayFast.packedGroup 0 0x25b811081fac004a0c57078e8295a0477))))
def a7 : List (Nat × Nat) := [(5,0x78830013208604001e40b2048), (6,0x1800b4054026410c08003c8164090037), (14,0x9483fc1e00d7064030013209404282000d006002c8150090038), (25,0xbc05a82a413208503e81e40ea034), (41,0x1800b4054026412808604001e40b2048), (43,0x1a80c803c8164090019), (55,0x3fc1f00f006c035c1900c005a02a014809c04c823010a08003f81e40e806002a8120058007), (72,0x7e83c41900bc054821409002c), (76,0xfc078037419a0c005a02c015a0a404e023010007d03c81d00e206802e010406a02c), (109,0x1fc0fd07083601ae0cf0600280100060), (178,0x3f41e20ec074038415e070), (184,0x7883201780a904281f009002c), (216,0x3f01f00e106c03201800b4054829412808504001fc0e807203481980b204801f00f0070028), (220,0x7f03841b00d7064030014008003e018009c048), (223,0xf106402a410a07c024010407a035), (236,0x788320152085024010407a035), (239,0x7f03f01f00f006c035c1900c005002000d006002400e006a020), (240,0x9603f01f00e106c03541900b4054829412808503a0150090041), (241,0x6c035c14009904a02200b2017), (245,0x6c035c16e0a90500264128088), (253,0x7e030010007f03e81d00d805c02080f0070037), (256,0x4a41e00e1064030015a09904602000fe07902400e0052020), (258,0x3e41e20a90520264110028), (260,0x708320160099046013809002e), (261,0xf603f01dc0e407103781a80c805602100d805e022), (265,0x7883701a00cd06202b411804c), (267,0x1e00d806403001720b4054029013809904602000fc07903a01800ac05502400d8028007), (273,0x2500c805882b415006802400e0052007), (275,0x3f81f80f807803601ae0c806002d01500a4050027011808604001fc0f2074030015409002c), (285,0x7f03f41c20d806b83401800b00568290138099049023011408804282000c002c), (301,0xa0033810007f03901c40d006602f81680a004f026810808203e01d00e006a030014809c04a0220090038014007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38b038d80394149e01230093804a426920e83065281dfc036207eb04b1846ac23520c1703c08018610ea10708004c4c241732001103c3824ec09be000d00f581d5403c60217062c80b440ece0741006e8002c1a520789035b81b540dae0ce5059c81ae416660d85070e8142c0306000900da81e0c03ba006101c3846ac0c06036b04178242412c60ce305d78306c0786077f0099813e400920e170652825ec030a0c310993406d60ece0105069481e240f0e0ccf06f781e2c0efe00e90123835f410f6031708bd80c9c06150009898481ae400220d85036b838740016078903b3834a4001a021700c181e1c0a160c59035b81b5419ca0b3905998137c12760b99000480774070e036b00308333c2356060304178242412c60ce305d78306c0efe04f905d4804cc0b820e1704b6825ec1eea1327022f80934186205f9015482a7a00c30b990984800440f0e04df049d80774070e036b035c836140dae0e1d000581e240ece0d2900068085c0306050b00f581d5403c6022f01198316405a202cb016b81d0401ba06b7036a8339416720b3303bb81bb40f1600e900da80924050e1203055b8483406220315018e82074104e084b0083804040532072f02bc824fc078600490142823fc11de08dd04708237c1a3a0c6f03bf848ec1472006100db8476c0577083f028140a1e073607868142c1d540ece00dd080781e240f160249069481b5c0daa06b9035b82cec0eee06ed090182adc263e0315018e8209c108e084b0104803341f6a008d07e481f1c160a0c7305808246c16220b21071683212036b078b03a081d9c1a52078903c381c6c11be09450614806d40a5e082f04b181dfc040e01330904406d6041a11f9025c825ec0496049709218298200131309035c800441b0a06d7070e8002c0f120767069480034042e018303c38142c1732093b026f807ac0eaa01e30117808cc18b202d1016581d0401ba06b7036a8339416720b3303bb81bb40f060ccf06f781e2c0efe00e9043d8091c0012080300f680a141212095f067180f0c0f02048100248202c1fbe123b00fe8083c03690285898481dfc1006001103c3824ec0f060ccf03c581e24048e087b03b3803a4045e0233016880b5c01ba0d29026f81adc0eee06d5068e848fc09de0bcf04238212c2476120d018880c64063a0be9007e8040403e30a3900bc80a64050e0b8303978229c0af201630142407b60efe080303c581e24048e087b03b3803a40eaa0d29035b81b540dae0ce5059c81ae416660787049d82e640eee06ed04a2832bc0786123b0024813bc03fa020f02978257c0f02080b07ef806d623b6012900c280a8c1eee017b014c8063416b9000989848002c0f1206b90008836140dae0e1d03b3834a4001a021700c182e640f060def03bf821ec0e820787049d8333c0f1600e902858137c03d6075500f1808bc04660c59016880b2c05ae00dd035b81b5419ca0b39059981ddc0dda071b04a2832bc078612090024813bc03fa020f0807814bc12be078100048213c022e0129015283e8c23b500098984800440f0e093b03c18333c0f1606b906c281b5c1c3a0b9906f781dfc0e820767069481e2410f6071b065784824041e01fd02778137c03d60755035b81b5419ca0b3905998251407860049046f830a408fe0247028581f440dda03870004807a409a604cd02618168c12e6097504c883dd40aaa03e9078480fc40be90009806e807b403e20b850004800d4108e126a80c1c4c2400220787028580b4405ae076703a08037409be093b01ca80e2c0e3600e5015d80e742356060304178258c175e077f027c8093402160c490401806d4030609d881cec1c6c0ece078703c580924068e039b86aa8081c0a5e037584b181dfa068f00e5018282adc066f03110186c207400e102bb83a080e2c0e3600e501c98230c0f0e0783066781e2c03c20be1012480c44137d0217800684c240ece0741006e8002c1a520789035b81b540dae0ce5059c81ae41666001106c2838740f0e04df049d82e640576078500eb80744008a038701bf81e0c0eaa000f07fd8337c086e09230492824cc042e02f386f781dfc05ce078b0275829e42092060304af81e34050207808173c21ec05660247061e4085e117603b70781820bc12c6021703bf40aee001a130903b381d0401ba000b069481e240d6e06d5036b83394167206b90599800441b0a0e1d03c38137c12760b9900f1807ac0eaa005303c680a040f020c4504af814242352061902dd814bc0f16037f034c847dc24be0049077581c6a0503130903aa81d9c020a02c1006e834a40f12001103c38137c12760b9904cd8477405ca1185000b8452404cf043701bf4096e1a5209990113c0a941af90053898482e6400220787049d8137c03d60755002984c2400220787028581d040f1207d1026f824ec0ece0b9900ee806ec070e036b004c8333c0c0611ab05d78306c105e08ff04b1813e40efe021701aa804cc1c2e104f04bd84c9a042f078901ca80e2c23a2071a804cc1d040ece0d2903c481e1c0f1600e9092381dfc11c209630297813cc09ea125f038d80e2c128a00988029c4c240ece0741006e834a40f12001103c38137c12760b99035b81b540f060ccf03c580acc01d2005306f781dfc10f6124908aa82664048e0baf000b8211c109602a5018e80b94060a06070681807f417da006f85c2807a200a7074103c3824ec0f060ccf03c580acc0ece0d2903c48230c0726038b038d8497c09de0baf030382f82001b130903b381d0401ba000b069481e240d6e06d5036b83394167206b90599800441b0a0e1d03c38137c12760b9903818318c046e000d03aa801140f0a03710029822fc06c608b901b080d6c0f0601dd00dd80e042056042d038d8085c00de0227012d846a404760781049e821d4233e072e812dc1e240e060237035c81adc0daa06d7067282ce418c60767006e834a4166607770376820bc12c6095f03bf81e041016099b013480a9405ca02ab014d8411405b2111b002d80164057602bf01958086c04b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18306528476423ee0129006b80a8c102e084b03c58293c142200e50075824fc0e360f6707868237c172e023b00c2c319c17f9018380248010c1fea03c28099c4c241732001103c3824ec09be000d00f581d540ece000903c68041403c6000b03c48085c045e02d1016580b5c0e8200dd069481adc0daa06d7067282ce40d720b3306c283874072a) (ReplayFast.packedGroup 1 0x1306b90599800441b0a0e1d03c38137c12760b9900f1807ac0eaa000903c6804140266))))
def a8 : List (Nat × Nat) := [(4,0x15a01e00e806b83201800b4054826412809204302000f207102c812008203801a80c005000a), (6,0xc005a02a013208604001e40b2048), (41,0x1fe0f006b83001680a904c825010a08003c81a00b2048), (48,0x1fc0ce06001fc0f2076038817809e04602080e006e030), (55,0xd803001680b205602a012007401e00e006002400a), (76,0xfc07803781b00c806002d01520a004282000f207403401800aa048), (193,0x1d00c8054829011004801b80a004e007), (194,0x5c01e00e1068832010007f03881b0090030), (246,0x7e03c01d00de06c03541980c806002d815a0a9052026410c08504001d80e8066032018009003801a80b4050016), (248,0xb8053028a12c07f83c01980c805602000fc07103601980b8050026812007403501800b805a01e00e004801800a), (267,0x30016809904a02181000790340164090028), (275,0xb8830010007d02080f806e035), (301,0x3c018008003e81c40d004d02080f806e035), (307,0x7c83601520a004c8250110018), (320,0x3c01800b6054826412808003f81e40d0059027812006a016), (322,0x3f01e00e1064030016c0b0051027813208c04001e40ec07403301900b804801a80b404c016), (323,0xde06c032014007d03001740aa048), (349,0x3f01ba0d406602700b805b), (371,0x7c03c010007d03c81c40d005702680e006a030), (377,0x7c03c01c20de06c03541900c005b02a41480a004c825011008504001e40e206803001640ae04801c00d4060016), (390,0x9602b00d803c01800b4048021), (411,0xbe82b00d803c01800b4048021), (419,0x1f80c005602000fa07903a01b00b804101a80c005a024), (442,0xe10688320098048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b01a880d34069e078903c681e2c14960f3103c2807440f050009898481adc0daa06d7067282ce40d720b330008836141c3a0787026f824ec0ece0b99000581e241a52000901af80034085e039109278006c109e0013000c8075c03ba078503c1807ac1be6075503bf821ec001e0c59011b8060c1e1609ff08ec82424127e071b03c68412c0e5e080303c5801161d8e0cd28007c1e240efe087b03c180e4406be0767069481e1c12760b9900078333c0b3604eb099981e341b0e071b08ee8415c117a094501044003e0efe0767069481e240f16099901528045c150200f3009940036261206b90008836140dae0e1d000480d7c0ece000b069481e240d6e06d5067282ce416660787026f824ec1732070306318037c046e000d03c28075c039a01d100228436406fe078303aa8003c08620dd108b880b6c0536072f05f68168400ee0def03bf821ec133210ad014a81e2c2362071a803bc1e0c0f1208c301cb812fc0e3604e9000ec42b40efd000d89848002c0f120703011b81ae400220d85036b838740012035f035b81b5419ca0b39059981e1c09be093b05cc800d40eaa007703c684c240d6e06d5036b83394167206b905998002c0f120703011b81d9c1732001103c3824ec09be000906c28387406be003503aa8374405360089016d80c3c00ee00df028580034003a01dd00dd8436406fe036b021880b64058a01ad0301846ac188a0baf041781e0409ee113b0029406b60ece0d2903c481f440f0e06d7035c81e2c050e0999090181dfc0e3608e104b1829a41a3a04f302498138c092e092d090c829b40e5e0e89047a8040418aa0273004cc378c0f01003581b884b32001b1309000881e1c0a1607890381808dc0ece00df035c81adc0daa06d7067282ce418c6035f06948137c12760b9901cb80e640e360059018780a6c003a10ad00ee806ec0efe037f04b1810c423560d1d03c58083424050009898481d9c00160d2903c481adc0daa06d7067282ce40d720b330008836141c3a0787026f824ec17320741006e80034001208bf045c80d8406b6078300ee807440376078506e581d54013202d7016583164046e0183001a81e34020a01ad01428305c0a120781013480184065e07e9085f40a160f0a06b7036a81b5c19ca0b39035c82ccc0f0e0b9908d58242412be03c301df81e0406f2021705f88052e02960e1880d6c1d9c0f1a010503a0834a40f12078703c5818641afa0c45015281e0418ce0249012584d02006b130905cc81adc0daa06d7067282ce40d720b3300068002c0f12001103c38137c1b0a0e1d0004822fc06b6036103c180774037601d103c280264046e0dcb03aa831640306022f011980b2c1172036303b381d0401ba0d29049d8142c006a060308d583114175e0c1b04178242412c6078101e180efc0efe0379010b83dd422720ba900d68041403e200e501268293c054a0c6680f8c342c0e3501ad836b81ae40f0a093b089c82ea408be0cc5026f8142c042e077f027c81e040c06078303b3834a40f1206b7036a8339416720b3300f881fa41c32113b0513816a41c4201ad02fc815e41e1210ff00f64085e13160989026a407c60efe04f903018142c0eaa0767069481e24127606b703bb81b5c0daa06ed035c806d422720cc505d48117c0bf205790784807b4049a0803014c80a94055202a30898844cc02f2016308ed407b6132a071a80dac1d540e5e010100a3c291c151900b788fa8032a006b0787028581d540ece0741006e81e241276078b007480a1c016e071b09a0800d4128a024b091b80822016f074103b381e2c01d20755006e81e241276024906038483406260101005581cbc016e093f089c80a12006b0789043a81d040ece078b0074834a40fa20777037684d0404960305055180c4c063a0035005580a64011a026105c5402660f0e0dcb03aa81d9c0e8200dd069481e2412760b9900da81e3405820105004c806e41212095f00a381e020373078d03b3834a40f120787049d846ac23520c1708d081e020133078d03b3834a40f12078703c580264182e0509064481e02036b078706e581d540ece0741006e834a40f12093b05cc81b5c0d72050b004c846ac0c06082f04848257c175e07810029844e41752045f005980b04020a014788e78266c086e02a30531840ca0167093b089c833140c06050b089d817e40b5e05a708a783d6200a7078903978010c1ea10009800684c240ece0741006e8002c1a520789035b81b540dae0ce5059c81ae41666001106c2838740f0e04df049d82e6400120237002981e1403ae01d1002280e1c06fe078303aa8003c2012043701dd824cc05e5005389848002c0f120009011b800340ece0741006e81adc0daa06d7067282ce40d720b330008836141c3a0787026f824ec173201e300f58014c0eaa078d001c80a0423ee01b88004c00342612076703a08037400160d2903c481adc0daa06d7067282ce40d720b330008836141c3a0787026f824ec17320217016b80b2c05a20c590119808bc0012078500eb80744008a038701bf81d54001e0cdf08048248c122a0925041d824cc0166018300a381e34020a11d908fb8208c0f16110f05fe84122028f078303c38051c0363060305f34051e0f12078305cc837bc0efe087b035b81b540dae0ce5059c81ae41666075500c181d9c0e8200dd069481e1c12760777037681e2c01d204510099807b4100601b102978257c19c6078102408202c028e123b07ef807f4041e11db009483ddc16b901b183bf8200c0f12078b012381d540ece00dd08fb803a410f6100f03c1834a40d6e0777036a83554179e123b055b84c7c06220319018e82fa4109601f08099c1dfc0f12078b012381c6c1e1a08df04a2830a4016b03ed04bd8297a01670741035b81b540dae0ce5059c81ae41666076705cc822ec072a038b01db8320c1e06071b03c08258c01ca080b00a381dfc26920123005983ddc149e00ad005a82d820013130900068085c18b2076703a08037400160d2903c481adc0daa06d7067282ce40011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e1038d8239c21da0357002c8033c05b20db10402812140fc60029045481dfc2562078104378006e182e09c7056d4003e0ece0703042e8037c0daa06b703e9833c40f0e093b036b8339416720b99035c81d040046126b03c58333c1e62078d03c4808dc13720121014d83354159e099b03aa81cbc0f02000d82428367200171309000881e1c09be) (ReplayFast.packedGroup 1 0x77835b81f4c19e207ef01b7822c40f0e093b05cc81ddc0dda096706e783cc40f1a078b0160804141af611d908de829dc0e5e0c910090804a4030e))))
def a9 : List (Nat × Nat) := [(4,0x30013208604001e40b2048), (5,0x13208103c8164090041), (6,0x15a01ae0cf05b82bc13208a044021c014006), (7,0x1ae0d506403001680a804c821c1000790300120040014), (13,0x5302820e106c03541a00cc05001fc0c005f028013c09a0440180080018008), (14,0x170078033019008003881a009002d), (26,0x6c035c16e0b50500264128088), (34,0x6001f40a004101b80c005e02000c8030010007), (41,0x3c01900ae04001a00a004f024010406e007), (59,0x7c03c41b00d706a83201800b6054026410e08003c81a00c004802080e006e030014808002c012), (76,0x77035c1a00ca064023809c048), (89,0x7f83f41e00e106b82f815e09c04c824811408003f01e40e80710340140070030), (90,0x7e03c01da0cc06282f01600ad05202300d802c), (91,0x6002d810007d03b010407c03801b80d404c016), (163,0x2d815c076038813c07c03801b80bc04c016), (165,0x39819c0c8063821809e007), (216,0x3fc1fa0e106f03601aa060), (218,0x32016c0ae03b01c409e04802080e004c016), (220,0x3f81fa0f006c035c1a00c80600264100076034018009003e), (246,0x7e83201600aa052023009002c), (248,0xfd06402ec1600af052023009002c), (267,0x39c1bc0d806b829c12c056)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77f08f981e0202d70085016b84c240f06000f03b38002c00220787026f824ec02d6029184b1806be09d20d1c80b5c4c240e82076703c5803a401ba06d5035b8002c001207d3067884a940f06000f03c480214046e0007062c80b4405ae0d29000a800141162001103c38137c12760b9903bf821ec048e01af040b8005c108e084b01408355403fa0d1f04848257c0f02016b001880f0c073e0b9f07f381cba02d707fd080d8029c170a01a305a9807a402d601c700e18066a05030247043d803a401ba120903f182a8a035f130903c58003c0f12077f0123821ec0daa06b703b38002c001207d3067881ff40e8200e9006e84a941a5200150002800440f0e04df049d82eb424d6123f00c380a9415b607e304af80a6402f6019180c881e02010b130903b381e0c001e0d2903c481b540d6e000b000481f4c19e20741000a8001401ba000701b7800440f0e04df049d82e64035e0e0f03aa821d4085603a3061d8213c041a078b066781e3420ae072f0473824fc0109020d83b381d0401ba029109358077e128a0fba80d7c4c240ece07830007834a40f1206d5035b8002c001207d3067881d04002a0005006e8001c06de001103c38137c12760b9900d78333c0f1a02c10082806e4105e08f704848257c010a0781000b8211c1096099b013480a94069209e50649841140386006e80d7c1d9c1a52078903a0803740f0e093b03c5803a4035e078d00828293c04b602a503bf8266c009a01c9828481e02035f074103b381e2c01d202b3069481e2401ba0787049d8142c009a077f04cc84924027b11d5009dc181c175d004d84b182fda001f1309036a81adc0ece000b000481f4c19e20741000a8001401ba0007000881e1c09be093b05cc825241e62078b00268003c0eaa042b01d1830ec195a0fbb0427849aa001f13090003800440f0e04df03b38002c001206d5035b81f4c19e20741000a80014009a0c59016583cc40f1600e901598373c0f1a094904b38037406de093b05cc80834024e03410053800c400460f7d01e180efc119e039f000781cbc039213070284830740f01004d83a081d9c0f0e0f3103c5803a405660dcf03c68252401ba06d5035b81f4c19e2093b05cc801341c1e0755021580e8c18760cf307dd8213c24d600a7040c820a410ba0857009380b74034609d703978293c05b20ca70028c0ca41769004d83a081d9c0f0e0f3103c5803a405660dcf03c6803741732020d09138049c009700a700188008c04090015898481d9c0e8200dd00038002c0012036f036a81adc0fa60cf1000881e1c09be093b05cc81ddc0dda0cf700f180e2403d600150427800640eaa000f03c4834a4009602cb0117808cc00a2078b0667813ac0f1a11d908de80414074e0129015280d04019e008d009c820bc12c6095f03bf81e040ffa0fa3066582e3400aa004c809cc1e340ece07870297846a40a1e07810134840e200a30c5903aa81d9c0e8200dd036a81adc0fa60cf1045880a4424d60945097c80e7c173e072f0080802da00971309000881d9c00160009000382e640f0e093b026f8078c06de038900f5833dc002a000f03aa810dc03ae084f03a08012c199e078d014080b04020a078104af806e200970767069481e240e8200dd036a81adc0fa60cf103c381e2c03be02b3007480a4425de050b08ea80b14133204d503bf823241a41000f83aa810dc0ece0741006e81b540d6e07d3067881e1c17320dcf04a483cc4041a078d03c58049c05c202c108fb80acc01d20be301d38029c18b2005507e14001e2612076700058002406de001103c38137c12760b9900288001c06ca0057086c4001e2612001103c381c0c000e023703c48373c0f1a09670118808d405a2005103b38217401be06d5035b8002c001207d3067881fbc116204df049d81ddc0dda0741001180014001e0d330295818440f16126b007480a1c103a0847042580c4c16a60a5900d780c22001f1309036a81adc0ece000b000481f4c19e2005103a0800140e060023000881e1c000e023703c48373c0f1a0231011a80b4405ae085d006f81fbc06de08b1036b81ae416760b9903bb81bb419ca078307988003c0f16081d000b8211c109600e901438296425aa0daf009380c4c016203090185810e4041a0a4f002f805fc021203af03bf8012c08f6013d009d4001e00a2130903b381c0c10ba00df036a81adc0016000903e9833c40fde036f0458800440f0e04df049d82e641b0a02f303c18077403760007086c8288c0e82092f04988008c137212ad091680a6c1fc200e9038d81dfc0f160c6d04b1815441ade0cc3009c846ac07ca078905a88142c0a12093d0410841dc0f1902f383b381c0c10ba00df03c3824ec06ce036503a08008c137200b1014d80a1c0f160ccf03c683cc40f120c87006d81e02050f00e90535408360ece078706e783cc40f1a078b003bc04141af90051898481d9c0e06085d006f81b540d6e000b000481f4c19e207ef01b7822c400220787026f824ec17320cf700f180e24002a084f00ee81e0c001e12cf021881d5400ee02cb011c808dc046a023103c48259c1b9e0f3103c681e2c020a11d908de83244006e0051009181cbc11ce10ed01ab82014090a0b4d03c0808340e3600ed056381dfc09d2047b093440836100a078903978250c0682078d03c38259c0f0606b703bb81b540dda0c3906d884b4c0efe109b009b80cbc066a126901108296409de01ad8078827ca00ef075503b38213c0e06085d006f81b540d6e07d3067881fbc06de08b103c3824ec1732007703c4806b40f1a0d7b08ec8477419220781060a82852035b078903b38213c0e06085d006f81b540d6e07d3067881fbc11620787066781e2c14ee071b00d68353400b600590397832440fc607db047380d5c090a0781043a8083412c6077f04cc8091c054a02e50154805dc022e0119006380a16060202d88106c239c179a12fc80d6c1e240ece084f009080a6c19a60999039781dfc030708e70099c24f41a4d007783aa81d9c0e06085d006f81b5400ed) (ReplayFast.packedGroup 2 0x1e905ca80bc4170901ef8134804141a520cd506b8804a4054a01c3011083e8c03d201ef05ca83e9c05e7008d00674005e2612076703c1800440f0e093b066781e34020a000b000481f4c09be077708d5846a40272050f03c080d0400c2011900e38122c029e001700f9807a2058b076703c6804141a52078903c3835f40682013904178258c12be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3c080a7c34a401ba08b103e9807bc108e084b01788411400de006100e38122c03d201f300a7401be0386021b003740bc604d20105015280d041f461039064980cd40386) (ReplayFast.packedGroup 0 0xe1c4764074e))))
def a10 : List (Nat × Nat) := [(3,0x35c1800a804c81e40b2048), (7,0xf106b83541800b404c81e40b2048), (10,0xd706a830016809904a01e40b2048), (11,0x7e83701ae0d006002640f207603881980b205402400e006e030), (37,0x13407c83c41680a904c82200e803c01c00d4028005), (38,0x3841bc0d806a8334140060), (40,0x14e06701fc0ee050027811807e00e), (55,0x3601ae07f030017c0b2054027812007401e00e006002400a), (59,0xa0030010007f03e810406e035), (66,0xd706002d013207903401640a8048), (153,0x38419a0af056828011c088), (156,0xbf03f81fa0dc06c035c1a00c806002801000790388180090037), (157,0x3fc1f20e106e035c132060), (158,0x5c41fe0e106e035c1800b404c82000f2074034018008203c01c00dc06a014), (167,0x1fc0f006c035c19c0c005b021c10007f03c81d80e206603201800b2054028013c09a048021010406e035011006002400a), (181,0x1f80d706002d013207902c8150090037), (193,0x38419a0af0568280110087), (200,0x19c0c8037812c09000f), (214,0x14104e01f40b8041010007402800c), (215,0x7e03e01e00e106c03541a00cd0600280100060), (225,0xe806002e016c0b0054822010e07f03c810407003701800a0040016), (228,0x1c20df06b832009c048), (239,0x5c02b41520a604400d404a005), (262,0x6403001700b4054829811008003e81e40e20480180080028005), (320,0x7e03301800b404001f40f2074038817009a04101a80c0028005), (322,0x2f00f804001f40f2076034017407a038), (323,0x13405a01f40f204101a80a4048014), (328,0x3f01f00f007083601aa0cd0600280100060), (354,0x7f03f41e00dc06c035c1900c005002000fa079030012006e035), (377,0x13605b01d80e603e01c00dc06a016)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4eb03018412c14f2082f028980a54198a0efc802ac1c0c0ece0d2903c481e1c127606d7035c801540f1604eb06bb816540c1e0c6b06e1820bc11fe095f03bf80a540f02116f05cb8266c0e3605e903c68456c1531005583b3834a40f12078706be82664020a077f06a281e32009f130903a08000c0f0a01d103c182e6400220787026f81d9c00160009049d8075c232a01cd036a81adc0fa60cf106c28259c1e62078b0159803a4009e0c3b03aa80154000a035d0098804e400be028f0146801fc10c2060900a7401fe0ece078b0074801fc0f0d014f83a081e2c05660787049d81d9c1b86052b03bf813bc0501013984a4822c4086e0537034e83f3c13b5013189848000c0f0a01d103c1800441b0a0787026f81d9c0016000900eb807341732093b08ca8013c00aa035d036a81adc0fa60cf103a0800141876075504a483cc40f1600e90159822c40eee06ed00328017c18b2013103c6804141afa012701a08029c015600310011800bc011a03c301cf82e7c0e5e11f700e0837e41bd20d168098c1e1c1e62078b04b3824ec0ece060907f7826f41b86052b039781dfc09de01010042c09642419006584a48259c1162093b021b836440a6e0a6f07388423c21d603e3087a401560f0e093b061d81d540e820767079881e2c01d202b304b3822c41732038701bf82e74119608c501b4810dc00aa005f014780a3400ca007f83c6804141afa120d01a08355417f5006585cc81e1c12ce093b04a48242c100a0f3103c5822c40ece06d7035c8182419920dc302958246c06b204ef091b83fc200bf0767016c8489c05c2078d0527804040339005585cc81e1c12ce093b04a48242c086e075503a081d9c1e62078b007480acc0daa06b703e9833c41162005f03c680414244e11f706be8316400aa0899009480d04078600cf00188023400ca052f060b837542136058b04ee80f8c0e35006583c581d9c0eee06ed0277813a4241a077f0129808f41a2d005f85cc81e1c12ce093b04a48242c100a043703b383cc40f1600e90159822c40dae06b90304833241b86052b048d81dfc06b204ef07f880404241a0d7d012c80b84137a0b9b05ef4013e2612074103b3800440f0e000303c2807440f060f3103c5803a405660b99026f8002c0012093b00eb846540daa06b703e9833c4254a01cd045881b5c19ca0b3903bb81bb40d720703042e8008c00ca075504d5800141466126b0535808e4046e0235011882074102e082704238212c024e031300d1802c4039e0b5305278017c075e007f03c6843ec02120a59082281cbc19de030906ce8339c009e0b7d03c0837140432088300a48072a00ff0787079881e2c12ce0741049d833440c120fef03c08370c0a56072f083e81dfc09de007f00cb805b415450065898481d040daa06b703b38002c001207d3067881c0c0046085d000881e1c0006078500e881e0c1e62078b007480acc173204df049d8075c232a12a5053a81cbc128600650002828cc14d60239011b8049c151e09af0527401961732130903b38002c0012001103c3824ec12ce10ed04028250c0e06085d03a08000c0f0a01d103c183cc40f1600e901598137c03ae1195036a81adc0fa60cf1074b80dfc05ae0d91030a816f41372077f063580c3c09de10d30009c2f3c000f030502a5816120007130903b38002c0012001103c38137c12760b9901b78001c000610d90217807740712000f81b281e0a00070007098481d9c0016000901b781b540d6e07d30678822c40dae06b9059d82bac00220787026f824ec173207770376836140e8200dd0009807740376000301c3830ec07020d3303aa810dc001e07890694802141fb2091b041c82454123a014f0032820bc1212096304af81dfc0f02013103fe83f7c02d6078d016080414239e022f011b808cc036608230423841bc1652071b0577804e415e610450538831cc1c5a07c7058883f241602088f004682c5c03f2021b00b180bbc03520b7680d9c1e240f1a026903b3804140daa06b703e9833c40ffa0d2903a081ddc0dda0cd506b883e04024e021b0110804e40fae101b06b4802a202d7060305d7401960f0e093b02978142c00c9014f83b3834a40f120741000181e1c0f160d1d04b181dfc040e02808042c4c240ece000f069481e24000e0b99000881e1c127604df00058002406de001300ee80e04086e0c3b03aa80e1c116206d5035b81f4c19e207410001834cc037601d1006e806dc036604b7025e80054199e02c503c680b04020a006504178242412c6095f03bf81e040ffa11cf07ef808bc046e023300428208c20de071b009c8293c01d6014f05cb827ec18cd014f82f08178c0a5204db026c81224143d0139862c81b540d6e07d30678822c4024a0127015282d3412b200168042c31640f1a0789013481d540ece0105069481d040daa06b703e9833c40eee06ed066a835c41f020125009380a9406820c17010d8005c066a04db026c80e7c091205b5097c8223c0b8a101b05fc401960ece078d008280b041a520789036a81adc0fa60cf103a08000c01ba036f03c3824ec1732052f08d4804e40372050f03c080cec067a03490117808dc04660875003083f740916071b000cc395c002f00650397400560ece0d2903c481e1c0f160d1d04178258c2412077e8007c4c240ece000b00048001c00220787049d8137c002601dd061d81d541732036f01c3822c40daa06b703e9833c40e82000306998259c1b9e000f0297814ac0f1a0fd902848184405820105049781e040f1610ed06be843540e5d0013898481d9c0e8200dd000381b540d6e000b000481f4c19e2001103c38137c12760b9903c18003c0f120d29004283164046e0013070781d5410ea042b061d83e94156a084f000c825140e5e0f87038d4004e26120783000781e24010a0233011b808bc000e0c59016581d9c1a52001503a080374001600090458800440f0e04df049d82e640d6e0777036a81bb402d60ccf07ed81e34002e082f04848258c12be0fa503bf81e04029e084f000980df40385) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b869484114022e00af04138102c052e0a6700498098c14050055836a81adc0fa60cf103c481c0c046e074103b3834a41b52029b006a80b6c02420787049d82e640dae06b9002a83a5c05b211eb01ae80ae40f16007f03c68041418160cd5052781e04104e00e5004d823a412be0297056f81c6c20ea1049013681cbc07020c1908e2810e200ff) (ReplayFast.packedGroup 1 0x27300e5007581c6c02620113022e804240402072f047e80ea4158101318694804640666082702e4842540529))))
def a11 : List (Nat × Nat) := [(1,0x1ae0c004c81e40b2048), (3,0x2f810007e03c41d00d005802b410007d03a01c00b803c), (7,0x1900b504c82540a8048), (9,0x5f02000fc07883a01ba0d005802b410007d03a017009a03c), (10,0x7e03e01e00dc06c03201800a004001e40e806002e0120088035), (11,0xb804d025c0f006403001680ae05682a411008704001d00d2066032014009e04801c00dc050014), (12,0x17009a04b81e00c806303001680ad054825811008704001d00d2066032014009e04801c00dc050014), (39,0x3c41800b404c81e40b2048), (42,0xf006c03541900c005a02a013208704001e40ec06002400e006e018), (47,0x3e01e20c806002a410e08003c81d80e806802400f0070037), (50,0x1f20f107083541680a904e0264110087038018006a018), (63,0x2e00ff07e83d01e00e106c0354138099049022810007c03881a00c0030), (66,0x7e03b418008003e81d00b804d02080f8078038), (77,0xb805002680f006002ec16e0b404001fc0e4071034019008404101e00e006c0350120088028012), (152,0x17e0b805001fc0fd07a03c01b80c005e02ec10007f03e01d80e206802f010407c038), (156,0x5f82e014009483f81fa0f407803841b80c806002ec16e099047021c10007f03e01e40ec071034017809004101e80e006a029), (167,0x10007e03601aa0d0064030016809904001e40e206002400c0028005), (181,0x3fc1fa0e106e035c132060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10103978341407fe098f02f7847041f8a0fd104bb8153c01d60d7304be82f9407850019815281e0405a2075503b3834a40f1201cd08c28293c023201c50072803ac102e117f07b481c6c1f8a072f02f883bba002f078903c3824ec0dae06b9003f842b422b6071a800ac1d540ece0d2903c481e1c12761049082581e34020a0c17000b80054073e072f08bb84602002f078d060b81e2411d208e703c0821d42345001583c68305c0eaa07670082834a40f12001501a080d2419aa099b041381e04230201c704f2400560eaa076703c680414065e0c3f01368419c0e5d0001898481d9c00160009000181e1403ae001103c3824ec09be01cd05cc80744232a078300278015418760755069481e240e8206d5035b81f4c19e20d85009c80b5c18b202370119808bc002a014f0000820bc11ee08ff04848258c12be078100de8001406ba0fcf000b81e34020a021d013483754037201ab019d80cf406920018800bc1e040f0e04eb03aa81e240f0a08b1036b81ae41b0a0603053c814540a2605070662824b4002e039f05cf81cbc036a010101378071419b5001783c081e240e820785036a81adc0fa60cf1045881b5c0d7203c301ab805241c36096d0728835cc1fe20017065a406f60f02077f03c381e0c09d6093b026f830ec0eaa0767069481e240e820785036a81adc0fa60cf1045881b5c0d720b3b05cc81ddc0dda0d8501c38232c06d203c300dd81314196204bf02cc8394422b601bd03c680414043a026906ea835c4067e034501a48205c108e084b083a83f0420aa01cf804684032037b078103c3813ac0f120785036b81ae40c060cc5053c814540a0e092d06b98388c1fe20cb500de8005e04de0b9707e640006029e0b9903b381e1c1276119503c1800540f120785009c808bc04660237002a8316418760755069481d040daa06b703e9833c411621049082581e34020a0c1700dc825140002000501ae83f3c002e0a1304858073c073e0b9f0397809ac21860c3680e7c1e240efe087b04a281e34182e04eb03e981b5c0d7203c301c680d5c19b203db01f1806ac0a220c19025081274090e109308658072e18960e1e80d5c1e340ece0d2903c481e0402921072800bc1b540d6e07d3067881d040f120767069481e34020a01b904748239c0f021063043a80cec067a0349000b40006128a078d060b824ec1876075503b3804140f0604eb062c81d040f0a06d5035b81f4c19e208b1036b81ae416760b9903bb81bb4070e0b9d04658231406d20c39050984be4121603c303bf83364037603e308498131412d60e230292806ac162e0b010588838b415ee0af503e282c9c03960b2305908000422fa0c5680e5c1e34182e075503b380414108e12c506b88071e20d2072e80dcc1e340ece071b03fd800b401ca0a4f009180d0400e201a9814480cba029f078703c182e640ece093b08ca8005409d6078903c2804e4046e0055062c830ec0eaa0741036a81adc0fa60cf100a7820bc11ee090904b18257c0efe078100d4800141f9e01b880e1c05241c3501a983bf81e24046e0c59061d81d540e82078305cc81d9c232a06d5035b81f4c19e208b103bb81bb4070e0b9d046580f0c006201a9008380404020a072f01ff806ec0f1a056f02b9807061d5604be80ddc25fc026f0137070a406a61a52117b0130806a2029f075503c3824ec0ece1049082581e34020a0c1706be80d04065e0c3f0134809b40e5e0c150855400560f120785009c808dc00aa0c5903c3824ec1876075503b3834a40e8206d5035b81f4c19e20b9903c58053c1a3a082f047b8242412c6095f03bf81e04002a03870002806e6037201070080804140e5e039f01ff8395c0292078d02b98386a0373074103b3803a41a520789036a81adc0fa60cf106be845ec024e026f005381cbc00620a24800ac1e2c0f120787049d8347412c6077f01238257c0f020909047b820bc0e8207670074808dc18b20755069481b540d6e07d30678822c417320b9d046580f0c0062001500538049c05420d7d014c8041c020201b787cd81cba002b074103aa81d9c2036078b03c481e1c1a3a096303bf8091c0daa06b7067881ff412be07810484823dc105e00e90117808cc1a520777037681f840002001507ef807f40352010700808040c0e5e0a5707cd83a0c0542029880d4c03a4045e0233011b834a41afa00b708bd8049c04de0e8304f74053e0f16074103b3813bc09d2077f043d80a040fc21208809cc1e1c12760055061d81d540ece0d2903c481d040daa06b703e9833c40dae06b9059d82e6419ca014f009c806a4086e0d7702ca8183c06fe0daf079c8001406ba08cb01b4820bc1212095f07dd81e04043e01b708c381e32036f04eb003f83314054205e500758029a03530767069481e240f0e093b016c80b84069602e500d4820bc11ee096304af830f4052e077f03c082e5c04de10ad04cd809c40e5e071b03c680e7c1dde060302318409c0aae0a4e80d4c1d540ece0d2903c481e1c12761049082581e34020a11cf060b80cbc0f020c3f0136823a42156072e809cc053c0f0e093b061d81d540ece0d2903c481d040daa06b703e9833c40dae06b9059d82e6419ca00e900d4810dc0c1e037f06d78370c1e7200050465804e40efd01b381508029a035307670074834a40f120787091380b9c0f1a077f04b18412a029f0787049d830ec0eaa0767069481e240e8206d5035b81f4c19e206d7035c82cec17320ce503c58026c086e037f06d780014119608c501068053c104e060703c6804141afa025b015281dfc180201a384b18284c0e35014f83a081d9c0f1600e9069481e240f0e0b9906e181dfc029e013984cc82424054200e0804dc1e2c0ece0d2903c481e1c05ce029103bf401560ece0d2903c481d040daa06b703e9833c40f0e093b05cc81ddc0dae06ed035c81c0c0046023706d480484067202db005880a6c00aa075504d582eec000a035d021682f7c05b2078b015c80abc056e04eb003f81e341816078104748257c20920c17060c804e40135) (ReplayFast.packedGroup 2 0x19898481d9c001600090027800440f0e04df000181e1403ae01cd05cc807441276119503c18015418760755000080b4405a60741004d80054105e095f03c0801fc12c6077f0484823fc11ee04eb015980ae41a520603000b829e40a2a051302838006200ff0789045880e7c173e0f51039740066053a077f03aa81d9c1a5206d7035c80064020e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x78500e881e0c1732001103c38137c0ece000b0004824ec03ae119500e681d04009e078906948015418760755000080b4c05a2009b000a820bc12be0781000c846240f19) (ReplayFast.packedGroup 0 0x19882d800560ace07808000c4c240006))))
def a12 : List (Nat × Nat) := [(0,0x1800b404c81e40b2048), (10,0x1e20ef06402bc09c048), (11,0x17007f83f41e80f006c035419009904602000f80680300134090030), (12,0xbf03f81e20ef06402bc10007f02b8120082037), (155,0x3901980c8062821009a005), (209,0xe106683201520a0047022009002c), (212,0x2fc0fe04001fc0ec07103681a40bc03e), (217,0xb882d00e803c01c00d4048014), (219,0x1900be058029811c071037813c09002e), (221,0x3301900c5052821009a005), (224,0x1fa0ea07303701b00d50620288128054), (225,0x3981ac0ce064031c0ae04f), (229,0xfa07903b81d80e607203281540a2), (231,0x1bbc0d406603200dc06a033)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca280e6c1dc40d8606c1036f81b840de6077b0584838c416720c750599820ac11e6090700de80dcc0372073502b180dec0e960937049a825240f520a2901b0807340f720f29030084104198a016100ab812041b3e04a90265813241a0e045f02ff407360ee206c3036081b7c0dc206f303bd82c241c620b39063a82ccc105608f30483806f40372073502b181d2c11f6094905148390401d2011700918071c25de053703028275c040a0a51071f8163c00920395012581c841bae0b5880e3c05840246074b0159803a40f520a2901b081f440ef606f3015e80b0c038e0815040d8055c195e0481039080d54072a0ea107b7801c404aa0c9e80e3c049c16b21255080b80716072a00ac80dcc202410ae0101002182d640231000380088000403b607a9051480d840d8206df0370836140de6077b0584838c4167206c305998390403aa07b103b88056403ce01e5038682174000609c303af806e41dce0ee300f1846d40f7601c700e282584035501c783dd81dc40e1a085d036081b7c0dc206f303bd82c241c620b39036182ccc0ebe0bcb006a8048400720a29063a82cec0f6208f5040984884028a013f03d0815840a3608ed054281cd422e2010102d78046401a60a4f026e8211c1096086302548390c038e07b90300844da038f06c30076803cc0e420ceb02a4814ec1c66079480e2c1d7c0ee2070d042e828a4037a122109438205c2422123d02b08146c1dd101bd809f81e840ac20f3c80dcc1dc40e1a085d036081b7c0dc206f303bd82c241c620b39036182ccc0ebe0bcb0090828a41676082b047982414120e0935049b80464022e11e3091e8041c01fa0101008181eec12da055d039a84664130a11e103dc803c401da0e43094981c820007001103b881c3410ba000100ed81ea414520361036081b7c0dc20d85037981dec16120e31059c81b0c16660c750720807540f62015900f3807942612074b0001829741dce01e304d583a5c0b6e05bb03af846d4059a0bcb001c845c40f7600d5039a8032c0ac6010702fb8146c0357121103d0804fc24410003838681ea414520361036081b7c0dc206f303bd82c241c620b39036182ccc18ea0e4103d881dc4105608f3047d82414120e0935049b8398c0e42004f03dc81514000607bb08f181d7c06e2009b039a8351c095209c106cf8230c2112102501e58175c035605b10755406ae09ae04d900a2812341c32055f04c18163a0137108107064000e0f7206c3037081ec40006037109874013e11f6082b03b881c3410ba07d100748495c022e0def01aa8048402c2079500968016c10ee001783f58055a001306c3037081ec4261e07b88001c1dc40e1a085d03af848f4179611e304b68048402320bad00808466401d2073504c2847840f710001800884c240daa06b705cc81e1c0ece093b026f8002c001207d30458833c40006078500eb8073403a2119503c18000421b20dcd01b280db4173a08cb046280da40e06037f03aa81fbc10ba0431002781e24046e1171000b81e34020a009b047f8242404120131810e846820137036d03aa81d9c0f0608cb046280da40e0608b105ce81b540d6e07d3067881fbc0f12023708b88005c0f1a0105042e8233406ca078503c3824ec0136059b027584124097e04c3060b825ac0a4a01ab00dc84ba40ece0703042e81e240f1a07550082846840e5e06d5035b81f4c19e207ef08598129c0e36116f000f81dfc00b210a9009080ce40536043d0098406e605f603030963406ae06da075503b381e34020a0703011b821740daa06b703e9833c40fde0777037680b64244e02e101a580b6c05be044d066a8314406660dd507c68016420ea084b017e8228410ca001f0014822bc1761009b83aa81d9c0f1a0105039781e240e06085d03c3834740c3204e9029681dfc182e116f043d82794216a071a800bc1cbc0e060789011b81d9c10ba06d5035b81f4c19e20787049d81b5c0d720017016c816840136082f047f8242412c6020903bf845bc0e3610dd00d581e2c09d6060302248456c1d3d01ab83bf81ff40e060789011b81d9c10ba07ef015880ab413320247015280aa4053612fb002d80164007607e307ef805dc1f92020f00cbc1f1c18e5009b839781e240daa06b703e9833c40e0607ef03b381e1c1732104b004d81e2c029f12eb038d404e60492119a800bc1cbc0f1207670381821740daa06b703e9833c40fde078705cc80b6c05ca0059000f81c6c013608ff04b181dfc1332078b02cd8005a0137093b08258437c09c20d1c8027c00042612001103c3824ec0006078500eb82e6409be01d103c180d9406fe043103b3837340e06085d00058002421b2036d03aa80da4118a08cb0466822c4173a119500e681adc0eee06d503768361412ce0f3103c58013c05a20239011b808d40462009b03c6804140272019704a18159c2596003705e084764067e0847042584a9c029d019783aa81d9c0f1a010504b3821740d6e0777036a81bb40e5e003705e084764067e10c704238212c254e056900a7c296413e10149860b80cca0273036d03aa81d9c0f1a010503c383cc40f160967042e80da4118a08cb045882e74127607770586838bc0dae06d5035c81adc16760b99037681e042576021d04e581cbc128612cb084d8416c1ae2034101a28205c104e0847042584bec149e01970590803b41646071b059380f4c0f8a077f057a8058c01af0af7058f838b412560c5c804dc1e1c1e62078b04b3821740eaa093b0668818241fde078106e1814ac0e5e077f027780404006e0811006580c5401ae0a3b004081c6c00ff094706474013e0f0e096703b381c0c10ba06d5035b81f4c19e207ef03aa81ddc0dae06ed035c845c40e5e0943087682014009e02d90158801540f1a12cb00828426c0ace0781010e8416c259212c106b880d040672082705278016401da030103f181c6c07a609d8802ac259c0c120563095f83322009f072f04a181e1c12ce07670381821740fde0755036b81ae4069602db002c8007c0e3612e103c6800642595) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12bf0683407460ee2082b00dc81cd40ac604370483823cc129206c3037081ec401d212ef008b816bc024609b306838117c1eda0401085d80124076a03d5039082d641bda0815051c407360d8206df037081bcc0ef60b09071882ce40d860b3304798241c037a09490514831d41c8207a903b880dec06e601cd040c820a410b6072101c5832bc202e) (ReplayFast.packedGroup 1 0xe8c06f411f6082b04a481ea41452036103e881b0c0dc207b103b8806e40e6a056300e881ee41e52104100b08055c0902035506cf80ec40952))))
def a13 : List (Nat × Nat) := [(0,0xc004c81e40b2048), (1,0x1e20e006002a013208604001e40b2038), (4,0xff07883801b00d505b82b413c09c04b01f00c0056), (11,0x14806401a00a0049022009c010007), (39,0x3801aa0c806002a0142094044021410007d03c81a00c004901c00d4010007), (42,0xff07883841b00af053027812408e04682280c002e), (63,0x10007f83c41d00d005681bc09e02f), (77,0x30015008003f81a008203801780a4040007), (107,0x1930c460c802d012008403a), (152,0x3f81e008003f81d80e206802b813c07c030), (156,0x5602a00fa071034010407002d0148090018008), (164,0x17e07f03841be08003f81e80ec03e), (167,0x6402b015007d03881a009004101c00a4010005), (203,0xe040c805d012007401c), (213,0x38019c0b605402140d0060024810402c007), (220,0x60021810004602080e006e02f0100058010007), (222,0xff07883801a008e030012408e007), (226,0x2680b4054829410a07401e00e006a032), (227,0x2820e006402e01680b0054826411808804301f40f207703401800a804902301040700370180058010007), (230,0x3fc1e20e006c035c1900c005a02a41440a104c825c10c08003c81a00c005402480e006e028), (232,0xff07883801b00d006403001720a9050826412c08e044021810007903401800ac05402480e006e0350180058010007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b08de804a419f2034100b0824d411e609490514831d416760e4108ec8366c03720049039a830cc2136056701978324c0f42022104388390c15b6015703ff8077200cf00110361836140dc20e4100008079c03aa07b100ed81ea41452036100f28000c205a075f036081b7c0de6077b0584838c416720b3303b880564261200c3052e83b8c03c6124f021b81d2c00ce081904148217410ae085b043081cd40e42056306578050c027e07a104b0823b41e790143851481ea40e4208df0614811fc0716073502b1825240d8206df037081bcc0ef60b09071882ce40d860b33063a81dc402ae0b63002480f0c0a66007103dc81804228e0da102a2832dc22cd007180b0807e41af90067800881b0c1b0a06e107208000403ce0a290001807940186124f03a58076c0f520a5d021b80d8403aa07b100f183b8c205a075f03e881b040dbe06f303bd82c241c620b390599831d41676077100ac84c2400ce082f047b823fc12c20965090881e840f2a013f003881ee402860d0308208429c107e0201039080394149e01070080804142332073501d080ec42656035500aac11fc1c7101438300825241452036103e88048c02c20b5900ab8010c195e0481039a81c8406aa0563007280e5407721349056282e5c0b19007184b081e84027e0a290908823fc11ee082f03a581f440ee200e901598481c00e20a4f08cc807e4076201d08038c0acc03dd0067800881b0c1b0a06e107208000403ce0a290001807940186124f03a58076c0f520a5d021b80d8403aa07b100f183b8c205a075f036081b7c0de6077b0584838c416720b33063a82cec0ee20159098480734102608ef00388051402aa013f03f58050c02a607a10807815840a3608ed054281cd4020200670300805a4214e083f00b7804a403fe0a4f010083d1202df075f03b883294226d0169830081d7c0ee2104108ec804a4226d006783af81dc40e6a010103a58403c129206e1036f81b0c0d820b3b03d481dec0de60b0903d881ee405660d7d005b80494030e05af015e8335c010e04dd02548019c103a084b08538404c16160fc90446801a41bde039501c580ee416e20ded0390401a60f2a016909504019e0e9607b9015981ea40ee20adb003481c841006006703ca82adc1bde0479027e84d1200d307b904a481b840dbe06c3036082cec0ef606f303b880e2c00d20def03ca8200420260b0b07e48094c156e016f0713814ec07a203e88038c23bc1026074b021b825240d8206df037081bcc0ef60b09071882ce40d860b330514831d416760e4103d481dc403d2060100eb8207400e20d030853820fc03fe0201039080394149e010700808041403e5020186d081514261501ff8300825240ee200e90159835f4244e01070080807ce0e6a0563099583a541dfe058e8038c180412920f29051480d840fa2012300b082d6402ae00430657812040e6a072101aa8158c01ca039501dc801c41376025102c74075e0c0209490794828a406c207d103b88410403720161056d81cd402ae05630657812040e420355040180ee403ad01e984778204c0e96043704a481ea41452036103e881b040dbe06e1037981dec16120e31059c81b0c16660c75059d839040ee207b9007480acc240e01e90413807cc1a060a4f0853804040e6a056300fc8055c195e0481039080d54072a039301dc82f841bda01ff01a3407e605c60d3d05b1407ce056608ef0409807be0fa2016101708055c17be0481092a8071406a901e983b881d2c01d2081301598481c11de0a2903e8806e4022e12ef039a8058424aa08ed005681e84072a087100e8c0d540902015680e6c1b0c0dc20e4105148493c0e9607a9052e810dc1dc60ee701b0840b40ebe0949036081b7c0de6077b0584838c416720b33063a81dc4037a090b04028237411c208bd046f81e540e4208770072807340c020cc507a08367c095204cb049680744102e01e905ac82d74149e0ca50083817ea03d300490021837740e6901d1830081d7c145207710820806e41cf20129039a81f9c194a0d0c80e6c1dc40e4200e5043b81d7c0d8206df037081bcc0ef60b09071882ce40d860b33063a82cec0f7202b300af8205c108e084b059082c8c164e07c5057a82bdc1c5a0afb057f82c0c161601cd06818293c214e119900fe8012416b60a3a80e6c095c056600e5043b8048c02c202e1018b82d641ede0a3900ab82f7c06160047044a82294038f02bd07e44057e05660e79091881f9c100e01fd01078403c1c8500c3800881b0c1b0a06e107208000403ce01d503d88076c0f520a2901b0807940006102d03af825240d8206df037981dec16120e31059c82ccc18ea077100ac84c24105608f30483806f401860391093e83adc1be6042f080b811fc09020373065d806e410ee073500ab8158c02c2015f05b183294103212110405804640a3604a50083813440906040102fa848041c6e0d068061c1b040dbe06e1037981dec16120e31059c81b0c166608f30483806f4126e08fb072081ec40f520a2901b0840b40ebe01d100e38030c070501c783d4828a411f60907049b81b040dbe06e1037981dec16120e31059c81b0c166608f300de807440e96082b04a4831d41c82077101bd80dcc039a01b9001c81cd40ac6133500e381ee41e5210410090805841ace015700eec32bc0e4101c783a581dc401d212ef00e38045a03a3074b04a480d840d8606c1036f81b840de6077b0584838c416720c75059d839040ee20829042b8216c10c2073503908158c07160caf079f837bc241e015703dc81e5402c2018906958340c1afa01fd010783afa0187043703a581b040dbe06e1037981dec16120e31059c81b0c166608f30483806f411f6082b04a481ea41452036103e8831d41c8207b103b880744018607b90794818042082016100ab832bc0902072101aa83b94268e039301dc838f403af079502a18163a018707e503a5828a40fa20771007480acc25de011709038030c02c200ad01ca837bc06aa07950240821dc02ad01d184798241c03a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a9051480d84205a075f03dd81dc4105611bd0170805840e960907036081b7c0de6077b0584838c416720b33063a8030c06e60383021b84bcc17ba07b9015c805a4039b0877076a81e5202d307a901b081dc402ae0caf024081c841b0e134700a1c13ec0f2900c383af81b040dbe06e1037981dec16120e31059c81b0c1666077103dd804140582) (ReplayFast.packedGroup 1 0x61c1eec0d8606e1072081ea414520361081681d7c0d8206df037981dec16120e31059c82ccc0ee200c303f481fac23b100c3836181b841c82))))
def a14 : List (Nat × Nat) := [(51,0x1fe0f1070030013208604001e40b2038), (52,0x2980e0066032c0fa06002d814008800c), (56,0x14907c030017208604001f40f2068023010406e03500b0038010007), (97,0x3f81e20e006c035c1900c005a02a41440a104c821810007903401800a804901c00c0040018), (161,0x1fa0e006e83540c004c), (170,0x7f83f41f60e606a8314144085), (175,0x1bb8afa0fc06002d814408003e81e40a004d021010407003701a80c005a0220100058010007), (183,0x26c10007f83f41dc0e006f035c1800b6057027810a07903000e004c016), (227,0x1c0c0f207703501980c8037), (230,0xfd07883801aa0d004281800a2049), (232,0x2900d5064029012808c04402140d00500248118010004), (252,0xa483e017208604001f40f206802300fc06e03500b0038010007), (256,0x7f83f41e20da06a82b414009e049022810a07c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48501ab82e7c076200d1005083acc228e072104a884092043f07bb03d880dbc0fa6087100ab8368c1b5a0e5701d281cd404330c1d05f84012e05c20127007480acc1806043701c180014009500bf80088000403b607a900f3807940d860d8503708390403aa07b1000180dbc01460eb703a5825240dbe06f303bd82c241c620b39036081f4c189e0c7503b8805642612021904d181d7c1fd600bf0527835f401ca00eb03dc81c840c020fed02a28155c0b7e0e8f07528148411fe05ed022784092017f00110000807540f62000301068028c0ee201e500f384c2402b201db03d481b0c1b0a06e1072081b040dbe06f303bd82c241c620b39063a81f4c189e036f075b808641346075f07f5839b4086e0cc101ae81d2c000a0949009380584017e07b90300808bc043e081d01188054c025607e303ca8150c09f6096500ff83a3c01d600a70229817041fa1023183dc8180402c207b10106821c4000a08b103e981b0c0dc20eb306d183cb40e420a270254812d4095e0acd02f4824b41d4a052105e2817b41c05022f8106825240d860857042d821840e6a072106968239c073e113902b183db407a60d05073581e5407960e7c810fc1ee40c0207b10106821c406ba074b04a480dbc0ee2021f03ee804ac1c9e0adb03ca839cc0e6a081304b280e7c0ac60f6d01e983cdc1d1d021f83dc8180402c207b10106821c4000a0949045881f4c0d8606e103b883acc1b460721072b8289c0a8a07350254812d4095e0cf5072781784125a0f33007583f8c178900bf817080584024e0125043881d2c0ef606c1037981b0c0dc207b1007480acc17be00ab0053816bc057a02c3005f8022c0fc6002d0017826cc1b460721072b833a40e6a0521042b82044010e092d066b80f3c1a71020d83d0825840419021983d880dbc0d8606e1010c81d7c085603a302d68109c1366045b068340866126e0935041581d2c0d8606e103b883fac04320ddf0527835f40e4200eb03dc81514185d021983b883fac0f6209070106821c411e6082b03a58252406de08b103e98049402c2021903dc8087402ae0da306d68395c173e0735072782a341e65021d8483823ec105607710095804bc0f2a0e7304ce4086605c207b104838083411e6082b03a58252406de06c3037081dc40566020f042b821840e6a039f02b183db414a20d07016c816bc1365020f80b0821c40e96077100f78368c1cae07350727820440fb202f48106c392c0f4101ef83f081f8c24d500a3800881b7c0dc20d85037981dec16120e31059c81b040d86000303e98313c000201d503d880dbc11620c7507208076c0f52077100ac8079c03ca13090386821740146036504e18436421d2075f0479807bc0f7611bd00908058400b60059064881f8c06ae0da302428081e10e207a080f7c24dc126a08f303b881c3410ba06df037081bcc0ef60b09071882ce40d8206c303e98313c11620c750720807bc252a0c9103dc8016c198a012108de80464020e0101099581cd203df077103868217406de07d306d680d5c23320485008c81e840242016104388016403af07e300ab4028e0022070d036f81b841b0a06f303bd82c241c620b39036081b0c000607d306278000403aa07b101b7822c418ea0e4100ed81ea40ee2015900f3807942612074b094d8008c0242015b005181d7c03ae07bb00f78330425ce000503dc8420c1e6a0795027d82594040e072101e9807fc11ce0153039a846942375020783ca81dc40e1a085d082281b7c0dc206f303bd82c241c620b39036081b0c0fa60c4f045882cec0ff600e50731846ec149e10a7023d80424107e0aa1024c81cd411fa08ef01d4833b41a26104680ffc1e5412ca03d30471823a4093207a10097807ce10e2015680f7c1dc40e1a085d082281b840dbe06c3036082cec0ef606f30584820ac120a1291008c8045c1cc60acf03dc8043401ce0721039a83cd41c8601e9841f8351a03af070d036f81b840de6077b0584838c4167206c1036181f4c189e074b0011822c40ee2129b03d880dbc18ea0e4100eb8330425ce000501ae81ee421060f35030081e54210e0cc500eec23940a4210ee80ebc1c340ee2082b049a824dc25220e63000481c82014700030458800440ee20d8500008056425360121038681b7c0dc206f303bd82c241c620b39036081b0c0fa60c4f03a58008c10ba0c7507208076c0f5201d503d880794014607bb0082846f4149e0d7d04158207401ca07b9066081c841e6a00050841846ec0f2a047b00e6c13ec12ca0c048051c000c1162001103b88361400020159094d802c40242070d036f81b840de6077b0584838c4167206c1036181f4c189e074b0011807540f62036f063a8390403b607a900f38079401460cc1073684b9c000a035d03dc8420c1e6a0795027d8030c0c021087021c83314083a0ea48061c16ec0b7202d3072a8029a0147070d001181dc410ba06c30370820ac126a09370948846f402320e6503dc8041c0e6a0067866284caa00070001000881b0c0d8206df0370836140de6077b0584838c416720c7507208076c0f5201d503d881dc402b201e700f284c2414520b3301b08000c205a075f003381eec020a00a3052e8078c249e043703a584bcc0f720169081a8293c02520161065281fac02ae00c3065783cba0187075f03b8804140582012300948058405c20cf906528366c019e02d9002380234013a02b9015b8030a02d3082f00e64030e0f520361036181b040dbe06e1037981dec16120e31059c831d416760e4103b88055c195e048103908361c09f60795073c82b141096023f080f4028e0d8606e1072081ea414520361081681d7c0ee207bb008280b04129206c1036f81bcc0ef60b09071882ce41666082b006180e441d6e042f01b98405c23b20ca5042e8216c025202df010281c84149e02d9022581684014611408061c24d411f607bb036181b841c8207a9051480d84205a075f03b881d2c0186085d042d81c8407160205097981ee4204a00eb06b98489c057209c08061c20ac0185) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x115d070f408de0a8a02c10483823ec12920517028f8341c186e0c130536808d6076609ba8119c241c11e6094903d880dbc116207d304388087c02ae0da3029b818341b5a0e5702c282e7c1eb500a181a080b8402c2012903dd80b0411f608f303d481ec406de0eb703a582524116207d3036181b840706102d021b82f74057209c106838087c0f42) (ReplayFast.packedGroup 1 0x46707d3036181b040dbe06e1037981dec16120e31059c831d41c82023303d0812141cae0357039a80e94046e0c6505f88380c09b60559029b816940966))))
def a15 : List (Nat × Nat) := [(1,0xf1070030013208604001e40b2038), (37,0x5041e20d805a02a413209604402000fe07d03c81a008203801b80d4030005), (51,0x3fc1fa0f106b82f815e09e04e024811407e), (80,0x5041fc0fd07883801b00c80548284132094044021c10007903401800ac054024811007c03801b8060010005), (81,0xf1070030015009904001e40b2038), (95,0xff078838018009904001e40b2038), (97,0x4d01fa0f907603701720b403e01e40b204101c00d4048014), (180,0x7e83c41c00d504281800a2049), (230,0x7e83c41d80d5066831015a04c), (235,0x14806401a00a00490230094010005), (238,0x3fc1ae0b7050027c12c087), (244,0x3f41d80b005782b414209904902280b602c), (247,0x30016807d03c811408203801a80c0040005), (249,0xa403200d004f0248118088008), (255,0x14807883b01c00dc06402b414008804381a00c004c0248118010005), (259,0xe006701800a2049), (262,0x3fc1e20e006b821c0c004e), (263,0x2820e006b83001680a904b022010e08003e81e40d006002781240700370180080010005), (268,0xbf03f81f00e606c035c18c0b604b02000fe07602b013c06e02f), (270,0x1fa0f107003541800a104382000c004902280e006a005), (271,0x5f82900fe07c03801b00c805b02a413208e044021c10007603401800ac04f024811006e008), (279,0x3fc1fa0f1070035c1aa0a905002641100870300104062018), (280,0xa083fc1e20e006c035414009c04b025411008703e01a00c005602481100820350180030010005), (281,0x5f829012e07f03f41e20ec07003601ae0d5068032016c0ad054828814209904b025411c08704001fc0f207603401800ac04902200f806e02c), (282,0xfd07883b81a00b0054829c14a070)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2903d48390400960c750415823cc0142074b01b28270c070604310051846f40232011703dd81dc4020207350081803f4020e07a903a580d9411e6070d069481edc0dbe06e1037981dec16120e31059c81b040d8600dd03dc8166c2316044d04e0832441a0e005b014d82a6c1eb20b97085d83abc0e4204fb08b781e5201bb07350479820ac0e1a0771069481edc0dc206df036181b041676077b037982c2414ee00f103908390c107e0d07085d843741eb20c9105224028e116207d300908058400b60059064881f8c1b5a01568050c24141056070d03db821f40ee20d29036181b040dbe06e1037981dec16120e31059c831d416760f73001184a441cc60121014d839940f720721068180464022e0a9b039a8040c01ce00a08027c00440e1a000100f28079c0ee201d503d88076c0f5206c306c281b841c82004b000181edc10fa0d29036081b7c0de6077b0584838c416720c75059d8056426120a29059980d8403e607bb08cf81cd401ba075f04e1826ac0e96082b047d82414009e0e6303dc81c8403a20119008b84114021a00e707218028c107e0295068380a6c18560d0a80e8c1f4402420161002d830ac0fd601d0806ec004403e607bb00008076c0f520a2901b081b040dbe06e106c281bcc0ef60b09071882ce40d860b3303868079403ce077100ea81ec41c82004b00018056426120dd1001c8037405820105006a8078c135600ca80f9c0044000201db03d4828a406c206c1036f81b841b0a06f303bd82c241c620b39036182ccc0e1a01e500f381dc403aa07b107208012c000607b7043e834a418ea01590984807cc0ebe037104e1826ac0b5a038303a5820ac11e608fb04828241c126e09b300278398c1e060eed03dc81c840b82043f0110838342396029b03d083be420ae0f608110c1cd421ba021f81e481064138901f38008828a4000201e500f381dc403aa07b100ed81ea40d860d850370839040096000300ac84c2401ba0ee700088000403b607a900f281b0c1b0a06e10720828a403ce130900ac81dc403aa07b100258000c01ba0a5d069481edc10fa06c1036f81bcc0ef60b09071882ce41666070d06e880a6c1eb20a9b006a800e406c20c7501b980dc406d611b500d58146c01be043900f481ee4172e0f5d0856844bc0e420735089b80e5c0892010108b88173c1ad6101502d7817d203d307b70124826640e42131503ca4037e059a05a702dd839dc019500dd83b881edc10fa06c1036f81b840de6077b0584838c4167206c3059981c341ba2029b054d8048414520d29041582414120e0119008b803f402020103039a8028c0e9600d903dc82e5c225e0f48806cc1dc41502024b0079802fe19d607208051c241410560a2901b081b040dbe06e1037981dec16120e31059c81b0c1666070d063a82cec1c82077100278398c01ce07b90390802861c860b9700f44012e01be00d9006e81c340ebe074b01b883ada00070011037081b7c0d8606c1059d836141c82000100ed81ea40ef606f30584807540f62077100ac8079c03ca1309000181f4c1162036f0051825241d6e00bf03dd8012c1cda09a3021b81d7c25e602c103dc8028403e607a1047482584090a0e5701ab81cd4173e0fe9056784434213609f880f9c00440ee2000100ed81ea403ce01e50361836140dc20e4100ea81ec40006036f005183adc0e9600bf03dd84c2402b2004b04d181d7c020a00a10527803940e4200eb0681839b4086e12f303dc80b040dbe06f303bd82c241c620b39036081f4c189e0cc10002822c418ea0b3b0438807cc11de08e90473840940e6a00310567809fc103a10a706498086c169e01530836407ce0ee207bb00828293c01ca0721068180b040dbe06e1037981dec16120e31059c81b040d8607d30627822c418ea0b3b072080f4c0f2a07fd0095807cc102e082508538086c02c6021f01cf82e7c21820734810fc21c406de07d306d680d5c02ae048500ffc069c033501f3843881dc4020a0a4f01b7822c40fa60e4f08de81cd4073e0e5706d68368c1a1202e308a6402860022077100008076c0f5201e700f281b0c1b0a06e10720807540f62000301b78028c1d6e00bf00ac84c24009609a30736810dc25e607b903dd81d7c058206df037981dec16120e31059c81b040fa60c4f03a583304000a0949017080d04229202b9015780adc014207a1047482584090a0e5701ab81cd4074a0fe905f88147c186e0c1304dd402860682016100938048c0f76077103af804140e960949036f81b841b0a06f303bd82c241c620b39036081b0c0fa60c4f03d880dbc18ea0b3b072081ea40142015303ee804ac0fc6012f03ca8397c17860543027d82594154201ff024c81c8411de085b007283a8403e6084b08538404c232e0c92810ec09e41f9101f3843881eec0ee2010503618393c15b6073501cf8395c1a260485094c838920143087101a080584024a07bb03b881d7c020a06df037081bcc0ef60b09071882ce40d8206c303e98313c0f62036f063a82cec1c820da3010f8395c10260735042b809fc18220c93019a8020c04420869082c8429c0ff20e4e8025c1eec0f5206c30370839040f62036f075b81d2c129206df037981dec16120e31059c81b040fa60c4f0458831d4167607710415823cc0096075f021580e8c19e6116306d683eec0f420005043880284159e0abf039a81c8403e607b9010e815141a120d47008c8045c208a083f00868399a03e700e90159849ac149e00a7042e843ec05ba09d704d68109a0143074b03b88049c02c20157010e832cc0f71004b849b824d411f6082b03dd81ea40d8606e1072081ec406de0eb703a5825240ee2010500258293c1afa0acf0850803ac0f7207350390840941cae054501c682822009707bb03b88041411e607a9036181b841c8207b101b783adc0e9606df037981dec16120e31059c81b040fa60c4f0458831d4024a016101a08012c0f72021d0050800141d66023301d1833cc1b5a01f303d0408ce0e42054503dd80b04120e08f303d880dbc0465) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70d00f28079c0ee201db03d4839040096000303db821f418ea015909848028419820e6d09738436406ce07b903a584a6c00460121016d802c405361083054d81e54172e04fb0061810e4014600eb050b8167405b200c500544028e149e00bb0057402860dbe06e1037981dec16120e31059c81b040d8607d3062780dbc1162070d03db821f40ee2) (ReplayFast.packedGroup 0 0xa183e98313c000201d503d880dbc1162))))
def a16 : List (Nat × Nat) := [(1,0x78838018009904001e40b2038), (37,0x3801b00d706a82641100790300104072018), (39,0x70030015009904302000f2059), (80,0x15a01c00c00540288132092045021c100079030016406e00a), (95,0x7603801780b505802140c002c), (108,0x2800e006002d416008504001f40e206d03000f4070020), (111,0x9b03fc1f20ee06f035c1720b603f01e40b204101c00dc04c016), (232,0x14106a832015a0a804a0230110085034014009203801800a4010007), (244,0x2e00f0070035416a094044021410007d03681a00c0030), (255,0xa483380bc050027812808c00e), (270,0x1c0c0fe07203781a80c804f), (271,0xfa05f02f01760b905b82bc15a0a7)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c103e98313c1162004b063a83d642162007503ca81ff402560243056d8368c02ae0813072b83d4c06ae089b039a80534173e080d00a882e4c1f4e007d80468034a00eb0771069480a940f6e087d07ac82a6c0d8606e1072081b040dbe06f303bd82c241c620b39063a80dbc0fa60c4f005081ee4172e029700b08049c0246074b03d4813ec015e072103fd80394005a0f850053801d40572007d050b81cd408a6039f04a6841aa015f06df037081bcc0ef60b09071882ce40d8206c303e98313c06de07b7043e81dc41a520c75072081ea4128a00ad03d08464c0e6a08e701cf844e41cae0d05086e812241b4603cb0496804bc1d560bc28056c23a41ef100a1815281d2c0f6e087d03b8834a4041e0c0108aa80bd40f42072103ca8204c1ef1007b836181b841c82036f075b81d2c0dbe06f303bd82c241c620b39036081f4c189e08b103db821f40ee20d290025831d4105608f3048280284022e0abf007481c840f7200ad03af810ac205a03a3067983eec06ce035703d0802bc054e0ec106d181e540aa2007a8057c1edc20c211e88056c20ac0ee20d29008c846f40202119103dd4028611e607d303db821f40ee20d2900b080a94052e00ad06d180d5c014213008056c20ac0e96087d03b8804ac03de079503dc8365400f500a18483823cc105608b103db81dc41cae0f53039a81e8420ae0273072481eea00f70907047d804ac025e099d03ca401a6001a000100088079403ce077100ea81ec403b607a90361836140dc20e4100258000c0f6e087d069481b040dbe06f303bd82c241c620b39063a82cec02b21309051482ccc06c2102d03af801ec14ba0ee300f18493c086e074b00578340c014202a9014f80a74054202a7006182074102e084b08538404c1616006903dc802b40e4200e505278041c02020105039a80374017207ba806ec04040e6a093f0390820fc053a02a9051481f440d8206df0370836140de6077b0584838c4167206c3059981edc10fa0c7503ca8474c049a0a3900628054c09020b6501aa8012411de08dd07f983f92018b11d705d3402e6249e0ee701b0837bc09f6047901ca80e4c1cba0f4106cf83a0c1d4e0ea105988132c048a101d0596402b6107e036103db821f40d8606e1046f80e2c128a0caf06d0837bc02ae092d03ca81fac015a104f01268475a015b11cd08a381cd4079e008780808021a00d302a1015480b940e96075f036081b7c0dc20d85037981dec16120e31059c81b0c16660a2900ed81ea403aa07b103b88056401d202b306be84bcc17be11fd0080802e4028a013f00a981cd4015a07a101ca8146c0aea0a8506f7801a201870771068181b840dbe06c3036082cec0ef606f30584846f402320117055f81eec020201030073803a40e420735072181ee411be038b04a283684107e11ff08a3402860ee20d03069481edc0dc206df036181b041676077b037982c24153600a103dc82e5c1ebe0a4f008b80404214e0735041f824fc2256079507ae83d241bde04fb023c82a840f4208f701d88344c1c7500af83a581d7c0f52036103db821f40ee20d29036181b040dbe06e1037981dec16120e31059c831d41c82012700b080a9415360a67014b802840f720b9707af803140e421007006182704015e059d091381eea018b0b9703a581f440f6e087d03d481dec0de610ad012281e541eba0def023c81e84072a013f013283a0c193e01568061c1b0c0dc20e4103b8834a406c202a503db821f4153600a103dc805840ebe06c1036f81bcc0ef60b09071882ce418ea0b3b01c5832bc1bde015703ca81fac2256100f041f8429a014307b7012482664014100af83b881edc10fa02a5054d81ea406c200af03dc82e5c1a520f5905de805840252075f01c5832bc18520da106f78055c08fe0795009f81fac1e42112b03d0847641e1a04a9054181464092213110779805ba015f0771069481edc049211550050c1c8426520794803dc1b0c0dc20e4103d4828a406c2102d03af81b040dbe06f303bd82c241c620b39059981edc10fa077106948012c18ea082b0482801ec0e960eb706f9810bc0722127d01b981e54202e048108ec81eec01420119008081cd4015e02a700ab804fc0146057503d0402be0f6e112d0054c26640f7100a183db821f402c202a500ab83d640145007b849b824d4120e08fb041581ea406c207d103db821f40ee20d29036181b040dbe06e1037981dec16120e31059c831d41c82007b00b080a94153600a103dc82e5c1ebe0f4908e9844ac06aa09c10240816740b2a01570913804fc0f760ef90051c241c11e6013f07a3402860ee207b7054d834a403d2004e803dc241411f6082b037081b7c0d8606c1059d81dec0de60b0903b88340c02320117055f80404020600e7007481c840e6a0e4303dc80e2c239a083f06834013e0ee20d2903db8092422aa024b039081e541da6133e8006c0004002201e500f381dc403aa07b100ed81ea40d860d850370839040096000303db821f41a5206c1036f81bcc0ef60b09071882ce418ea015903868013c0fa608b101b78313c0142075f056881d2c2536002300518048400f2029b0660839b425ce029701b380d74085a1083003d81eec04d6099b039a800340f41007b83dc81e5409f6077103db821f415360b97069480a5c0e1a0023045881b0c0dc207b107ac816b4136600af040e846ec025e00a9024c823f411de08e3039080394149e0075078c801ec125a0735005dc0ea41ed900a983db825740f420ea90054402be0ee20d2903db83d640f720795027d82a6c172e029703868398c0232011703908409c065a00eb047183d84142e07a1025d83aa4093200a9862d81cd20147082b036081b0c0fa60c4f03d880dbc0e1a0771069481edc1ee61291073180484053607b9008c8028c0f76099b08c7812140f4100a383db82a6c172e02970390824141056070d036181b840f620f5902d6826cc204e032d06a383d840e6a11b903d040286002206df0370836140de6077b0584838c4167206c1036180284009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x92d03f1820fc1cbe10a6803ac1edc0ee20d29043e80a94052e07b103d4801ec1346075f01b781b0c0dc20e410025801d40f76026b08ee802360e6a07a102428395a00eb07b703b8834a410fa02a5014b8299c15360161009481ec40f52007b04d181d7c1cda0437036181b841c820cc101ae80d9c06de0eb703a581b7c0de6077b0584838c41672) (ReplayFast.packedGroup 1 0x9d85cf83aec0b5e00d1004e80b620143074b036f81b840de6077b0584838c4167206c1036181f4c189e036f063a82cec1c820735047380e7c127e1139072b83db41b46))))
def a17 : List (Nat × Nat) := [(6,0x3801800a804c82000f2059), (39,0x3c01c00d506803001680a904e023010a08003e81b40d006002800e006a020), (52,0x38018009904302000f2059), (58,0x5041e00e006c03201800a9051026410e08003c81a00c005602a0124040018), (61,0xf007003601ae0d506002a41440a104c821c1000790340180092018), (62,0x13605b01cc07c03801b80d404c016), (67,0x12e057010406e03001780a804c00e), (70,0xe006b82a412c088043818009c02e), (78,0x5e028213607f83e01ee0d705b02a414e08404001e40d004d02480f807003701a8050010005), (80,0x5202680ff07703801ae0b4054828814009c04c821c0d0060028012408203801b80b8042014), (81,0x7f83b81c00a1030012408e007), (84,0x2e00fc0780380100071034018009a030), (86,0x33c19a0ad0548280110087), (93,0x7702ec16e0b0057823810e02e), (98,0x14c06601b00b6050026811005a00c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x947021d833aa00970765036482a04175a01190393803a401e612f7046f8251c0e9e000985f580e5c175500038000807540cc601db00ac8079c03ca064d0008836142612077103d881b840d860b09037981b7c0d82077b03d4839041c620b39063a8012c000602d5016480b3c13aa035101a980d34069e0681033e81eec0f72000904a48023400f607d3045880dbc189e0eb7079981d2c00ea0cc104d1808bc06ce075f07f580274022a00a10045823dc11920e470034402860a86108d07964022e0dc206df036181b0416760e4103d88330406ba084b05908211c1346075f01b380dbc1d6e074b04a481ee40de6077b0584838c4167207d3062783ccc0f420f29063a83a440f2a012b005083a940a42008b00a0836b409aa0fe902f9816320117081700ab80624034e015d00558022c214e016300cd8039e1102017c8050c1b7c0dc206f303bd82c241c620b39036081b0c0fa60c4f045881ee418ea07b10662830bc16460b2703e282bd401420da30513812d41d0900a183a581dec16120b05058082bf41c5e015d07ab802ac0e42008b021f82c7a013b06df037081bcc0ef60b09071882ce40d8206c303e98313c129207b9063a839040ee2009d008e8377c01d60fed039083a540a8a09ec804ec0d740f720f3303d880dbc1e520adb01188204c0256079502a183a4200eb094903dd81ee40dbe06e1037981dec16120e31059c81b040d8607d3062783ccc0f62036f004681e841e520c7504158241c126a0937003a801a4198a073504b88391c10ae081107378122c15ba079500958055a00f70d8503dd81ee4011a07a1032e825240d12067f032081b0c0d8206df037081bcc0ef60b09071882ce418ea0e4103d4819c40cca062703368195c14520b3301b0840b40c7e075f003d829741dce0ee300f18493c0c46063d03a58402c183e1211009f8194c013a0647064c800e4009200430317818b40c76073500508247411ba0ecb06d0813fc0c720e5d0034823dc12ca0d0503ca838d40cb200e707678174c0bba0bd306864039e00d20965032d819a40ac6067901b0818840fa2094906d981a140d1e067b033084ce418be062901aa814d40a660e9502408387c0d0605e9032780f5c09620633032f818720143056304a4833142656045f04968270422be0a8302cc801a41de608f7068940276129207bb0083804040e6a0563099583a541dfe058c8046c25240ac20e45079d82b5200f707a9051480d840d8206df037081bcc0ef60b09071882ce40d860b3303dc825241e520c750479823ec120e0935049b806f4198a006904b8812ac0b2205a9072e8457c1dca0e6f064a814041a0e08c3024081e54129e095700ab830bc228e018905cb82e9a00d30949077884cbc0b11000983dd81b0c0d8206df0370836140de6077b0584838c416720c75072081ea40f62077103868217400d207d3045880dbc041a0c4f0438801ec19820e6d086c80d9c06ba074b021c840ac0e4201dd0004401ee0e1a085d03dc81eec0d8606e1072081ec4105609050799801d40e6a10e7040881d7c146a0ad1094d401d6126a093706628241c22d2132b07678117c13660d068034c1dc40e1a085d03dc81eec0dbe06e106c281bcc0ef60b09071882ce40d860e4103d481b0414520b3301b0801a41dc601e304d5806ac0ebe096102b08146c17960039006a844dc1e8611688034c1ea40f720a2900b480d840fa206c1036f81b840de6077b0584838c4167206c3059981c3410ba07bb063a82cec1c8208f3047d82414120e0935049b806f4198a000d00ad8055c0902035506cf83b9409520e610683825e4107a0e3d0811839bc14a6058902fe81e540e420f0502918200c242212df03d0400360e1a085d06e88383400b6075f0020843ca0007001100008079403ce077100ea81ec403b607a90361836140dc20e41002581b7c0d820b3b03bd81bcc1612015909848000c0f6e0d29043e8003400d2036f075b81d2c00f60cc107368268c06ba043703af801d41a06009d04258429c2026083f058580234069202e5005081eec0582010508a48324c01a302af015b8030e04be026307e4402860022000100ac807540f6206c306c281b841c8201e500f381dc403b607a900258000c0f6e087d0006801a406de0eb703a5801ec1cda0cc101ae8268c0ebe1309003a8340c0dbe06c1059d82c240ef606f3069480274214e083f004680a8c05ca043701b3822c40fa600a103d0823a4090a10a3028d80d5c149e0e0305cf816bc230600d08050c0a9c054202ab06c281dc40e960d03037081b7c0d8606c1059d82c240ef606f308538205c103a07d303db821f41c8200c3039a8028411ce039f02ba809c41b5a00d380cc82224032900c3815380a7c0556083f036f81b841b0a06f303bd82c241c620b39036081b0c0fa60c4f01b7822c40f6e087d03b8834a418ea0e410080809bc1afa0a4f03dc803940e4209450061805041cae0f5300418231c01a500c383db821f402ae00c30095823a401bb0f7903ca4034e0e4206df0370836140de6077b0584838c4167206c1036181f4c189e08b1063a839040282015306d682f1416ae08ef0496800c4079e11468061c09bc21b600b9844480662011b036f03b8834a40f6e0297004681dc40f6e0a9b01b781f4c1a520f590858835f4149e07b90072803ac172e072104a2802e41d5207a107aa823a4090a08ff01ab80ec407c900b9836181b840e6a08e70057c0e7c22720f6d0496402760ee20d03037081b7c0d8606c1059d81dec0de60b09008c8045c157e11bd008380404020600e7039081eec1d4a073507218239c073e083f086e824b200eb07a903d8801ec1cda0437036181b841c820cc101ae80d9c1346036f075b81edc10fa077106948012c054a0297003a80274011b07bb01358266c0119009d817080a9402c20129009381d7c0e9606df037081bcc0ef60b09071882ce40d8206c303e98313c0f62036f045881edc10fa0c75072083d64216200a1075481e841eaa08e90242825740a36035703ca802741c05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbcd05078373c02b202d306c8818540b7a12390635814b409de04ed0287848c424c20c53003dc251c00eb109b02c34012e000201e70001824ec03ca09ab01c38076c1e9e096700ac800441b0a0ba1036481c4c0eca110705e5804840302004b040e8205c104e126f07b58054c009a052f029681e6c09de04ed030a805dc1c02092d093083a5c0a96) (ReplayFast.packedGroup 1 0x4ec027405da02e9050240286116604090207824b411ba0bea804ec1be40666033500cf8426c223207068045c0044000201e70001824ec12ce))))
def a18 : List (Nat × Nat) := [(1,0xe006002640f2059), (4,0x3841b40d505e02d41600af056828013c092046022810a02c), (6,0x9403fc1e20e005402380d006002080e0010007), (37,0x7f03c41b40d506002a013c09904a022010c08003f01f40f205902080e0060016), (52,0x10007f83f41e40f106802a4144070), (58,0x8003c41d00d005801fc0e006f), (61,0x8003c41d00d005681fc0e006f), (69,0x5f81f20f106b83541800b905b02a013209704282000fe07d03c81d80e005902080f8070020), (70,0x2000ff07e83c41ae0cf05482880fc070), (78,0x2fc0fe078830016c0b205802a014c09e04001fc0fa07603901980c804201f00dc06803301700a0044012), (80,0x3841b40d505c82d41660a004f024810a033), (87,0x3fc1dc0da06b82c015e0a90500270132092047022810e02e), (92,0x14e06701b80be05b028013c08c00e), (97,0xe0607f03901c40de064), (104,0x1c0c0fe07903a81c40de035), (105,0xa703380dc05b028013c08c00e), (110,0xe006782b41520a004702200c004c), (115,0x14c066017c0b6050026812808800c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba5002d80b640fbe07db0014828bc1922003b00c984b2c05f202f7084d835d413e60843052c404b605820de103f98000402b201e709848478c1ba207e9041380b6c02b60157016c8496c025a047b065c4044e174201050232803ac143202c107de8371c1f7e0d7b05178012c022608470425804a4237e0b3303e182c8416460b2703e282bd41bee01930527803b401e60a0701e58069c067200d5019a8329421360c9108594069e10ba0059002d800ac1922041709658167c0b26019b82af8387a03270105042e804840682005b019a8324402df109b0965404a600720dd1006a8329202270ba106bd828bc020a02c1042e846f423b211e300908058406820c9108df8016419ce12cb03f181f6c1456109b04388314c02ae010380c982b6a01d7085d06be8048413720bcb08df4022e11a60ba100828378410ba0901047881fcc1c820929046d8236412420049050c826841742010501608119400960d7b05d282e7402420339016d80e14149e0431016c80be4066a109b013f83a4a00970a2f0200810140abe0a9c8024c452c006f012106be40026000201e500ac8000c00220dcf00f3824ec141e011d04b382f3403b60d85098483d3c01160861002584a5c1eca0361077383b8c06ee0037037e80124022a0169007e80024128612f708e381caa00130377007e822cc125a0431036781ac4167606e903a980d841276000904238212c02260b21071782c8c16560bbe8024c24ec1dce0f6501bb83b8c06c20f4f04b382f341d2e00eb0081400de0006093b00008079c06c201e300f283b9c1eca03770771821f403b60f4f00088259c179a0dcf00ac83614020a016f02188045402d212390123800dc128e05830930814ac0a5a00ed02648489c149e125b00c38120417a10037849d8259c06c20115021880ddc10fa086105e68373c006e081d04118211c10960048801bc4bc4020a02c1043e8218419aa11d9009480b84019e02d9005081684056202ad001b405be020a02c10000807940006093b077383d9406ee0361043e82184002201e705078373c12ce0159074b80b4c1b220615091c8311418d6052d0123813bc0a1e120d08f7803a422e9004b80008079402b2000300088373c03ce093b0507804740116086104b382f341742036107718078c0095011d849d81bd40dc6071103e082e8c10ba124d07b283b9c06ee11b503b14022e000201e500ed8000c1e9e001106e78259c1276015906c28022c06c2129705d04022e000201e500ed8000c1e9e001100f3824ec12ce0bcd06e780e1c1356037f07688022c103e082d04148217410ae085b0864827dc0dfa09d3038981be411be011d074b80454072e014d84968027607920a908045c000c1276000100f283b4403ce037f04d58078c070e01db07a78004412ce0bcd05078373c02b20d85002584a5c1166008b04238212c013a06fd036781ac40ea606e9059d803ac1d2e01150496803f416420b23059381f1415ea0b2b0717805a40226094304a384bdc1ffa12610091c04841afd011383ab82bf416020b17017582c140f8e06fd04138208c103a0123015880ab402de011300a681cac24a20199813b809ec1f91016f80fe805bc24c20257018380c3c0632005b00bc800fc0313016707e4405be11be043b091280e5c1842048106c04048e15fa0b01058b807f405d606fd0091805bc01da00f300a681c5c19d60ffd02a584c8202df01fd037e84aac149e1229018d80c7c21f6005b016c8499c0652032b062081d6202d30def0274810541c150123857e82c04162e06fd009080c5c1ffa005900a682fbc25560def0589403ae0d9e08b3035882cec1046093b04b382f341b22061502dc8311418d6052d0277813b40a1e04c9007e8130409021114804ec022c1096084704138208c103a07d10001824ec000201e507688079c06fe09ab00f180e1c03b60f4f00088259c179a0dcf00ac83614020a011d074b80454009208fd04a38498401da12270527816840246018705ea813a42472025700754012625e2093b04b382f341166011504968041405820dcf002483bd41af611b300a68489c149e05a10156804840252018700d282f542286005b002c8033c09de04e9001e80e6401421239020b810ec013a126103fb8058e04ae017880a6c03b401e61261046f80e5c154d00498978822cc125a083d0082824ec0f9607c903e6846d416760b2106f8805340b4202b1015680124149e00ed00798498411be039700aec0fb402a30957020b40126020a02c1009480d04194a00cf005080122029b02eb008280b04244e02d90911803b4069612610199848940a92054b04408120425861238808ec0414058208b30001824ec000201e507688079c06fe09ab01c38076c1e9e001104b382f34141e0dcf00ac80b4c1b22061502de816e424720c450635814b409de04ed028781324125a04c10461822f40902123b09308251c14da058708f38152c255e0a4c8045c000c1276000100f283b4403ce037f04d580e1c03b60f4f00088259c179a015909848022c0dfa0103008a803f40136000904a181caa022b08dd027682fac08260bd4807ec22cc01f90009837e822cc0136072b008a82a04022e071700798237c00110115837e81fc40fa2012100b08016c00b207eb03f382fbc1bde0757043b8055c15b60481040280d520207093b04d581bf40fe208b304b383a5c0e760d91030a8398c01d20757063581c5c022e087702768237c03a200fd8894824b2011707d10001824ec000201e507688079c06fe09ab00f180e1c03b60f4f00088259c179a0dcf00ac80b04020a11bd08ec8048c02520187017080d04019e008b060183a5c05b205a1015880ab401420bd50276813a424720877001b823f4128e1261012b803b401d70bd105638120407320354801bc214c237a034100d28048400920ef503f8800dc007a0059075880e64082e009d8418822cc0fa2092d08d9820f412a2094d004a8101419ce110b05bc8204c21360f7a8024c20c410a60105016081f3c236a004700248010c0139) (ReplayFast.packedGroup 3 0x45c00441b9e0009046982e841bc2000100f28056403ce093b05078047412ce0bcd06c2804140116092704898243c1222091703548247c070a00eb050c810c40852001106c28000402b208d306f082e84020a00eb016083ef41b8e0fbf0480823c40fe60003049d8079c261201130096846fc166607c300ee82074104e0847042582c8416460b2703e282bd41bee01e9097d8293c1e3600ed0079807cc067202db00c080ccc05b20c1704448220405fe004d00bc832e203e70a07050c8217400b20ba50015828bc1b4e01a680f4c2e8402420ba500c9828ba03bb0ba1008280b0410ba0fbd06e383b141f7e11bd009080b8400b2))
def a19 : List (Nat × Nat) := [(4,0xf106b83541800a804c822010c08003c8164082038), (27,0x94830010007d02080f806e035), (36,0x1800a8049021810808003e81e40d004101f00dc06a030), (37,0xf105f02d81600aa054028811c08604200dc05c029), (69,0x3c41c20d706a830015009904a021810007902c8104070037), (78,0x5d82d41600af056829011802c), (126,0x6d02d813c09c049021406c006), (129,0x14102f814009e0470180080018008), (138,0x1c20d806b83541a00b905a828013a09704a02140c0054), (142,0x1fc0fc070835c1aa0a804c82180f80790340104070018), (145,0x94830010007d02080f807002d), (148,0x2d815007f03c81a008203801b80a402c007), (166,0x6d02d41600af056829013c09c049023011402c), (168,0x7a02f01760b50558290128034), (174,0x3d01780bb05a82c015a0a404a023006802c), (177,0x14c06601f40b8050026812805a00c), (180,0x1c20d706a83341720b504a022010a054), (183,0x1fc0f106002d81600af053027811c07f037810406e02e), (196,0x1c0c0e4066032016c09a04b), (201,0x2820fe078830016c0b005782a013c08e04202000fe07a03b01a008203801b80b8052008), (204,0xe0607f03901bc0c802f), (205,0x3c81e20ef075039015e0a2), (211,0x4a01fc0f107503541800bc05b02d41640b005782a014409e04a023810806802080e006e03401700a4010005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10903948239c075210ed0202800c41b39001f845a822c4005a042d001281abc0d9a08b701ae824ec12ce0bcd088e82ce4166a092d041e82cec0e7e06e706e780d9c0126085d07a580dbc11a2001f0076803cc01e207150590800ac0242033900c08022402b60a93040e8205c104e0847059182c9c0f8a0b1b057c838bc15fa0b01058b80bac02c203d3008e81d0c119e03af01d48107c1c06012b00fe81ca40a12015700be80204030f018d03a24058611d208e703a281ca40436107e808ec234407a6011d0092c04ac0e85002b838a81cfc0dce085d045883d2c00b2005b03f1800ac075e012505498205c104e0847059182c9c0f8a0b1b057c838bc15fa0b01058b80bac02c208ef04748239c07da0745039480f3c0436027f01988020e0676008280b0c23440fa60ced06d680f4c023a074503a18086c19c10125838a8049402c2011d0409823bc11d208e701f681d140e52002981e7809fc0105001f835781cfc0d9a06e706e780d9c0126085d01ae824ec141e08b107a580dbc12ce0a4f009080584030e031701a08016400b607e303ed8007c0056002901d781c54023a08ef04748232411ce0aaf03a284c1c0e52054902a5821c404fe0ccd028781d0c02f608470425837e41bd20c7d06a94049e05b202bf06b64047611a207d30676836b407a60f2300ab4043610ba0421020e80434174a07290473802ac022f083b0569402ae0d5e06cd0458822dc116a092d088e802ac184d010d808280b0412ce0121019c80b6c023602d9017c80ccc066a0c17084d8067c18ca07448055c217400b20ba5000f81ca40e2a08e70560400961b9e036700498217406ba093b04b382f3411620f4b045b822d401d202b3092284bc4255a0025008b8046c253e0847087d8042411ce03a9056981014125a03c908424009611620f4b015980d9c14660025001384ab4248a035d049d8259c179a0a0f01b78373c0242012700b08069405c20317063c802ac17ae03af094680afc02fe08ad045883d2c06de08d103e9822dc116a092d08428102c084a094d04aa80fac189a054902a5823bc1cd2030b0676836b410ee032101748055c178e086b06984029e000201590001800441b9e000904688079403ce093b01b78436419ee036700ea80e04005a009301ae8259c179a0a0f045883d2c1b0a043908a880b3405a60d91030a816dc18d60c450296813bc095e0f2302878143409ae048b00538250c128e12f7097a83c9401d20abc8053c2324119e048b0791822c41e9608b7045a8242c21d600a7036681abc223a073b03a181d1425ea0b3900828425c18660b350526804ac06860da28053c2174116208b7045a803a4255a0e6908b980414241a054b0123816120127085d045883a8c2546074f0011800be016202868016c0d9c11620dcf079581c4c0df600e9015980474005e094304a381be40dee0109001682834149d002f86e781c4c0df6042d0978803a411620f2b01ae80d9c1276096705e680dbc11a208b7045a800bc01260a4f042b8432421f210fb008681be4119e08c905698362201270713049d82f3406de08d1045b822d4022e011b04238433c21f6010904678232415a606f90485824b4080a003181e48255c21d60425026780132005f06fb015981c4c12ce0bcd05078049c05c203170053802ac17c6002d0017800c4115a128d015f8024c125a017f82868269a012706f7038081b2c0dca083d02058024c140602e9018580c2402fe054b085c81c12023b06fb06e781c4c11620f2b07a580dbc12ce093b021c81bf41b22061502db831ac020a0d7d0382812bc02c208770095800fe1b4604d68004c000c00220dcf04b3824ec000201db00ac8079c03ca0d85098480024143a06bd036d81bc40d7606d903bc8396c0e1207af046983b3416760c75001f81eb41ade061108d5846a41836052b0287814340f3a121f0496813e409e20871009f820f40f22011d03ad80dc4135610d9045f80d8c1172074700ca81c7c128e016c80cac217415660803091680604034212df015780adc22660195010e81f1a02db08d3036d81af40476071e808ec28741d9a079d009f821c4243e0709042e81af40d7606db072d831d411a607af049d80b04020a0dd109438425c00c209e300d08056c06e60731084d8302402ae10d904a183c4402da074702a283a2a007f0709042e81af40d7606db072d831d41d9a08d303e88373c0f5e0967049d8022c0eb6037104d5843640702035b045f80d8c11720747063f810b401d2122d051981c7c004a094708e1808ec155e054902a581e4410ee003f087d804240e6208eb047681e740226030f016d849b40615011382a5803a410ba0967063c83274245e0d550295814bc0afa0505054a8442a007f00e90384821740ef206d9035d81bc4149e120d00908069405c2031706aa831e417be0c770185814bc0fd6003f019080c8c0a12103103ce4022e0e12085d00828374402420d7d03a38436406e211b48004c000c00220dcf049d8000402b201e700f283614141e011d0004823e4120208d306f08022c121a036701b280d741c820a1904948236401d202b3091681144189a0a068045c00241bc2085d0001800441b9e08d305d08240411f208f103f98000403ca015900f3824ec141e011d04b3807541b0a008b04e880dc4133e0385050c810b401d202b3008983874124e0911048b8114403ba1045008b8293c102e082704238212c21f60109078d828bc03e602db00d0848a417be0d550442822040652052f0284834fa03e70a1904e88217415660059007583274140e002701e581094241e05b102d5807a60a820e1e80eec247c122e0a190159803a410ba0ba100908069405c2031704dc831e41566005905ef846fc140e002709468483c1d86054902a58143c0a120f230185828ac025b032106204044e143202b30074821741742096704948246411b20451007580484061e02db09148293c17be0d55087d80424064a052b0517810040616057d00bf844fa01d70ab3002c8281c004e03ec8045c022c0005) (ReplayFast.packedGroup 2 0x93005380094003e094304a3800ac0d9a06af088e81ca40e2a0b390084803b4166a0a4f053b804841915002b845b822d4125a085d007480acc248a12ad084240096107608e5028682b4c0a5e041b04d24007e12760dcf045883d2c12ce0bcd01ae800b406ce0093021680094021a06af036680dbc11a207d3045b822d4125a111d059c8007c21f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8e302a4800b6025e0498800fc000c000201e500048234419ee035d01b38004403ce093b04b382f3406de0381086c822c41e9608b7045a8373c03aa015906c284c24005a) (ReplayFast.packedGroup 0 0xc6023200e5040e81c9416a2))))
def a20 : List (Nat × Nat) := [(4,0x3c41ae0c0054026410c08003c8164082038), (15,0x78835c1aa0c0054026410007d03c8164082038), (18,0x1c20d806b83541a00b905b828013e09604a821c0c0056), (20,0x4b81760ae05682ac0fe04f01f00c005e00e), (21,0x6d02d01580a804f027010e07d03c81a008203801a80a4028008), (22,0xec06e034019a08c026012408a005), (23,0x12905a01f40f204101a80a4048014), (24,0x5002520fc07883701a00cd060021010007c026012408203e01e80e006a0300120050010005), (31,0x14807b03601ae0d204b021c0d00560280124088008), (65,0xbf82b80dc03e01800bc05400e), (69,0x3601ae0d406002a014009904402000fe07d03c81a00a804101c00dc030007), (73,0x3f81680a804381f80fa0790340104052014), (85,0x2500da05f02d01600a8053028813c09c04381a008203801b80d0052008), (117,0x2500bc05802a815008c04302100d003801a80c0052008), (137,0x2500fc07c03c41da0e106c035c19c0c005f02dc15e0ad054028013c09c04902280fe07d03c81d00d0060027810407003501700a4010007), (139,0x3841ae0be05b828013e08e), (146,0x1980b40248114068005), (147,0xbe05e01f80f804001fc0fa07903a01b00d006402100f007002200f007002400a), (150,0x29c0ce03f81ec0ee05e028013c04e007), (182,0x1fc0fd07083601ae0d406803001600a404e026411808504001800a802c), (191,0x7b03841b00d706a834014009f04b02540c0056), (195,0x19c0b4037812c08e034), (244,0x3c81e20ed075039815a0a2)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd29070481d5c0f2e009705e5821f402b6029b054d83d641802024b038e8237c072e1225053684864090208f509448055c028a0bfe8023c007c0006093b0000807941da201e701bf826ac03c6038700ed83d3c000a01590008836141d2e02cd0169816ec0b720c450072813ac008e06f5037182e8c01e3124d093c802c6027e07a48023c039409d612ff0072813ac1b86093b062283c8c0fe20d290023823dc11fe0909004b802c4249600cd0924845c40e7500e582618132414f100cd84cc80a6c063a08b30275813bc09c204ed04968485424921259094081ca407920a8b05e7402c61b8600970459824ec199e0baf02778138409da092d005884a0c0e7500b1879181fc422e200b1090a8266424921259014d81ca417e610dc8058c1cdc0f460edf069284a1a012f08b3070481d5c0f1e013f09424011e11660dc3049d831141a520bcd063583ce41e9a052d0277813b42472050f0264824b4098211af024081efc2412074e800fc000403ca01e70001824ec070e000506948076c02b20011098481c3c13a60ef5043e81fb4003e004703888333c09d6059b038982f541b0e095f024081c1c027e0c0b004ac0a9c02ad004780008076c0006093b00f28079c06fe09d3000f805a40e0a0431077a81fb4000a070f043e826ac070e0d2900ac84c241332029d01538011c11fe095f0383804fc02ae048106f38489407320063837b8017601da0ac68023c000402b2000300028079c127601e504d581bf406fe09d3000f810c403b601690382801741a52070f04cc80a9425f602a3015480b94048e087d07a781b2c0d5a06ab059d83bd40e0206e507688078c070e001105e680454125a0063038980b04020a0cd5065280b64149e00cf040e8211c10960047015880ab4060200a1004a805e41702016705014018e12760bcd038281c3c048e0d2904cc821f413a60ef506c28142c199e052f02778010c0df20097037b824f400c50097869481c140e1e0999015284bec055202470372803b41502080308988360c108e01790590801e611160df08031c1c140e1e087d046f80e5c23fe043b06f3849cc07d90043815480a940fda010104048010c15260b65040e8054c02ed005d869481c3c1332087d04e983bd4056612f108aa8096c0e2608170080847f40df20145009f8008e1a460706800fc000403ce0003049d80794135606fd077a800140e1e037f06948056400220e97037d80b4c0b760c45090e81c1c027e001f03888333c1aee050f090b4007e1b8607050387824ec04b6010503898333c24920bae8002c000c1276000100ed8075402b201e700f2800441b0a130904b3800140d6a06d306cb81dbc0eda06ff081e83904179a0773000f81f4c1162036f0660839b41b2610d901b380d740e7a02b300118491400ba04390012824b400c60877009581ff421060b5500ab826e410aa0d01065381cb200c7071904a381cf40dfe096703b4813a411c6054904e78330c14d9005d81b381f4c1b26076f01b7822c41b2e0967049d836440c2a05b7063581da4095e0877009581ff409ae003185aa8368a003f0005000180044000201d503b78373c0eea01db081e81dcc03ce093b04b381db4179a06b506c281b4c1c8206ff06cb81b440dd6015900f284c241c3a07d107b280d841dce0ee306c98078c13560751001c80b041af6072d04a18007c1d2e011500b4824b40ed2083d00188017405b60181006a80b64019a05a101568028417aa009502778025c00c60819042c82d7c0e320153021d834ac19d5006386cb81cb400ba007900c081da410ee07d106c981bfc00c6090b0409823b424de009f809f81daa00c7083d03b481acc0dd60805046f822ec0e3210cd012b803ec12a2007300bc8229c00c5005d83e88364c0dfe003905e58017410b20399038c8237c0139003181608300c05b602df002e8027c0199001f83e88364c0eda036106cb8259c12760d91030a816e40ed20c45029683d8c10ee076b02648202c09820b6306cc8055a000b0003049d8000403aa015900f38079400220d85000281afc0dba12b3038583904141e085d03d98007c1462003101b280d9c06ba0749094e84aa2010302b30956400c6000a000100ea8004403ca01e700ac8000c256606bf06c281b741c82001f0518824ec141e07b3038581fc412ce01db01c3826ac06fe0b9d04658231406d2075d0018810c4010200b1085781ed422e2010503998250c21da12cb02b58159c0ab612bb03cf84aa410e200e5060b84b4425b60a4d0079825a412d6033900d381044098500e58385824ec009a052f03c9804ac257900b18518824ec141e07b3038581fc410ba06dd035f8259c19a2060903cf84b741b86052b0296821c4255207930277813840a2a07fd0095824b4256e00a783cf821c40eba070b03f8821742572056302b283a041f1601010408828dc174900818518824ec141e07b303858217412ce00e9097881ed419a20609096e8370c0a5612a902708008c1b520a75003c81ccc21be12d88018c0014000201d500f38000c127606bf0008836140dba0e4100f2826ac0eba015909598007c1462038701b48231411960b9d050781ecc0e1607f1042e8259c26120e9703a480b341b2206150635845c40f2604ef0270813b40e660877097184aa4125a0943087683db4103a0da90095801540ad60567019c8060402b6015703da840e41b7a079e800fc1c2c10ba0967049d80d84070e09ab09458498c00131009030482722000b0003049d8000403b6015900f3807940022000904588234406de0cf7086c8007c1e4e070903a383f6400460f8f0002835bc0162028703d64007e001208d10001824ec000201e700f280dbc070210d9067b822c41e9607d3045b822d400220dcf04b3805641b0a0a0f05e680d9c06ba001f037a81b8c0efa06c5038881f040e9a0b07042e836940f8e0e31059c82cd400460da9084181e6409d20d910026810e40a1a092d00188041421f60109039c8239c07520d9d026781094128609570202400c6210607990090800c40235) (ReplayFast.packedGroup 2 0x10d04cc8091c0552029b014e8450c00b2005b06e882e94224e11b3008c80e64007602b101568054c127a011c80a9c20f4209a00ed093a8200c00e611330435804be0fea03d506b040476086208df0912810ec23fe0481093a80fb20233043106948485424e208df01cb8489408fe093d0919404360f460edf0084c04fc250d00fb8459810c40fe2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11cb0405804fc0536029d015381cac24360157002c8117c0082048101cc848941e0212710402823f411de00ed00b0c01cc02a703d502024047610ee08b3049681fc41a52) (ReplayFast.packedGroup 0 0x8ec24b4086207f10694804740ec2112903ac82664048e))))
def a21 : List (Nat × Nat) := [(2,0x78830015009904001e40b2038), (4,0x7f83c41c20d806b034016c0a004b82140c0007), (15,0x1ae0d506002a0132094044021810007902c8104070028), (17,0x3fc1c20c605782a009c028), (24,0xd7063821c108068028012408802400a0030010005), (33,0x2e20cc06002180fa06c02e01640a004d024810407003701800bc02c007), (35,0x1ae0d506002d015009904a022010c08003c8164082038), (46,0x9602b00fa04d02080c005a024), (49,0x12c05602a00fa04d02080c0050024), (60,0x5a705402880f604b01d00a004401e), (64,0x5a02a00fa07903400f007003501800a4028005), (74,0xb883200d00500248118088008), (75,0xce06602d815009204302140d004c02480e0052016), (79,0x19c0c0024811c080007), (83,0x7f83c41de0d606702d815006802f0158092041), (88,0x1f80ce03e012408e007), (102,0xf007083741aa0cc05a02c015009e049023010a08003e81e40e8071034014009a04101c00c005c008), (114,0x4001e80e106e03601ae0d504b82500c0054), (120,0x7e033816c0a804281f00d0049020808802c012), (125,0xff07803841ae0d506803301900c005d82e416c0b5054026412e092044021810a08003e81a009804902080e0052016), (132,0x2a010c068027812407003701800a402c007), (134,0xf006702a010c08503801a009203801b80c0052016), (140,0x3f01e00da06a83301800b905b02d415e0a804f0270132097044021410007d03a01c40d005c0280134082038), (142,0x7f83f01e00da06b835419c0cc06403001720b605a82a014009e04e026412e092045022010c08504001f40f206802e014009a04902080e0052016), (151,0x2ec15e07203501980c804201d00b8056022), (169,0x5f02ec1600af053023805c02b), (176,0x2580be05d82c015e0ac05302380d803c01800b805a00c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90d01b080d9406ce035d070e83d2c13a60a2d050c8248410fa0041048182404004e0ba30667846ac23520ba10287828ac190e0269015580a6c1372005b0620846fa004f090d070e8236411aa0929050c8274c056600e90922828cc140e0c4d001380fa40bbe04508020c0004000a001f01b0828b410fa001106c2824341c3a08d9046a80d94143209d307a58422c06ba036706948000c1276015900f38079400820ba3066782e840092090904b18257c14360a2b074d8321c205e0d408024c24ec199e0ba105168274c1a5211a905158321c04d20349015580a6c234d004186c2824341c3a0921046c8235c11aa0929050c8274c1a5202b3007484914255a0a330503846fc004e004104848032c1899004185168274c1a52090b049e828bc25da11cb0667846a41455001f8002834a40006093b00008076c03aa015900f38079400220d85000f8240c0fe608f90469833741bc2087d002082e8c199e11ab08d482e840a1e050d002c828ac06e20c8701348267c0556029b050c826e400b60ab306208281c22b611be8020c337410fa0de1046981fcc12060d29049d801040092038504cf810c413a2005908d5801340a5a052f030c832e409de04ed04cc8091c0552029b06e882e94145e113907b8846fa00b3050b028781424236e0ba08024c378419ba08d30480823c40fe609030694824ec121e037101b58390413a20929046c8012419720999014d8016c174a0c910517810141a0a0d188024c13a400e6059705ea4010611a60fbd06e383efc1276090305e68378419ba07f306948286401d2004901c28028408720059070e8249c12260911048b8247c1e2a00a5065c82664054a02e5014d8046c17be09b9002d816cc01920b37002083b0c084a050b087d4029618c204e9068e81764098500598469828641bc20cdd0480823e40fe60903049d824a4123208d90052832e413320e9b014d8016401d600270065c350408a100a58630813a4009a0d1d0285814240bb60ba10515841e401d500a181598234c120605bb063583ce425c9004984698240411e2090f01b88390413a208d9002480414020e01010023c2e840043113d05174007e000a0d290001824ec000201db00ac8079c03ca001106c284c241e9e038700f1826ac06fe0ed1000f8011c08620021070e828b41f6209d1048c8235411b200a103638333c09d6059b05d082f541b0e11b504848258c237e0a1b08b7806ec1a8100a18516821f411b2091903f8834a40142090904b18257c14360a2b04cc8328421c602a5017280aa4053611bf05178016c02560c91001d8355a014309190516834a413ee0073050d8266405360dd105d2846fc145e116f06a1401ce18c204e900bc834720043004700008007c0fe20003049d807941da201e701bf826ac03c6038700ed83d3c000a0d2900ac800441b0a13090459805a40042007304178257c01120ccf02758166c1382124b06c38230c090200cb08838310c0b3608b30218824ec125a043d08948449c190e02c1008280b940546029b016c8033c00b200a5005084332019707f1006381d940eb20c87009f80252018f0129008481e9a011306f50371803c200e708b305e680454125a007302758166c17a90073837a81b8c0f7a076303cc848d4249a0bcb001c80224053610ad054d81c94049e08df01cb810ec24320d6b039c80f3c007b0101082f40086000201db0001824ec03ca01e701bf8011c02d208b302188007c0fe20ed104d58078c070e0f4f0002834a403aa0159000883614261200cb0417823fc12be0097008e8008424960999015280b940552029b01538016400b6039906718120402ae07eb0883800ec01fa0beb06218104c0c3200e4801dc091c05820105066a80b640236081d06074008612be0097047f820bc0fa2043103f8834a41276050b05d7800f410720beb00798104c088e0d4b0240800840d9e06e903b081c5c1332024704018413c054a029b014e80a9c03fa0d7905278016c00e6015704238219c0fd612b48010c03cc0fa207f106948043413320247015280b940552029b014e80a9c25f60d7905278450c00b2005b06e88055c103a08470063800ec10da017700bd8410c05b201fd03fb801cc004202ad052d8229c0283100d084f400f6105e07f10694800f40ec20999014d80a9c00b2005b01cc8338c0902015703f5803f601fa092b0770400f6121208f70417822cc0fa207f106948043413320247015280b940536029d015384bec00b2005b06e882e940732003d06718120402ae086d00c0824b4107e04a9026180ad405b205af0063813741526014104238212c1e2d01818495846cc08be10dd02028413407aa00ed8076828fa023b095f004b8242411fe082f045981fc41a52093b0275813bc09c204ed008e824b424960999015480a6c00b203990671811fc09020c310930810ec1a3500cb80008076c0006093b00f28079c06fe004700b4810c4003e0ed104d58078c070e000500088045401960d1d00bec14ac02f305d905ea4032e000201e500ed8000c1e9e001100f3824ec179a08b30496810c4000a0d2900ac8361409d600cb091c8492c0c3209990622814b40536050f08d78441c01f70bcb03b24032e000604ef02758000403ca01db07a78004403ce093b05e6822cc125a07f10002834a402b21309007d821dc023a00cb03b0844a41332029b01538016400b60e0d07fe80e640fd60041022f815d411da015701ff80466090208fd07804032e2612000100ac8000c1276000500f28076c1e9e04eb0277804740a1608b3049681fc41a5201d500f380464058e1171006583b7c2366099901238117c0aea08ed014d80a742176005b0826800f401da0803003980f5407f900cb83f8845c41a520bcb001c80354053600cb04cc8041c0e6e0d2502ba823b424ca10bb0076849c202330877021881fc41a520179076f826640232029b05d2846ca02f3087703f8834a41796030f016d8056c05360a3b016c826640e4605af091281204095a015700b3c051409b9011d843b822cc0239) (ReplayFast.packedGroup 2 0x3049d8056403ce01e5000884c24070e01e304d580dfc0eb60fff08da800e401aa015b014d81ebc1eb2050b006f8009c0f5a06030622804240f39002783d5821f40d7a06bb036d8396c18ea0ecd0469824ec13320c0103c881c7c12c612250297811f409260157009f80514150a079c800fc00141a520003049d8000402b201e7000883614003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5cb02fa400e6143a0ecd038480dcc06e2075b07ff846d424ca012103d7804fc028a0a4f03ce8348c1f51002780008076c000a001f03d5821f4143a0ecd046981c241a52) (ReplayFast.packedGroup 0 0x24c24b41dda09a908e58467c061e029b077c80c240083))))
def a22 : List (Nat × Nat) := [(15,0x35c1aa0c0054026410c08003c8164082038), (16,0x3fc17c0b605802a81500a2047021810802e), (19,0x35c1800a804c825010c08003c8164082038), (28,0xe106b83501800a804c825c10c08003c81a00a804902080f0070030), (29,0x5e029814007c033018008003f81f40f2071034014009a04402080e006e030), (30,0x12e057010406e03001780a804c007), (32,0x7f83d81dc0de05f02ec0fc07b), (35,0x2f816c0b005502a014408e04302100fc02e), (36,0x1fe0fc07b03c01bc0da05b82a013c09c049022810a08003e81d00e206802e014007803801800bc052007), (44,0x7803841be0d705b028810c08403c81a0082030), (57,0x7c03c01c20d806b83541a00cd060028012e09404001f40c0054), (68,0x1f80ce05b02a010a07c0340124082016), (99,0x3f819c0b605402180f2068024810407003701800a402c007), (118,0x12c05601f40d804d02080c005a02a), (125,0x2500fe05b02a00fc06801c00c0052007), (126,0x2d813c09c049021406c006), (140,0x1aa0b1052026410a045), (160,0x7203501980c8013), (179,0xf606f03601ae0d202b012408e007), (190,0xfd07083701b00d706a834014009704a01f40c0054)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x93093b028583d342356052f02dd8355424820439047a824f40b5a10ef0909801240e61
def a23 : List (Nat × Nat) := [(36,0x1fe0f007083601ae0d406803001720b405682a014809c04c825812408c045021410007d03c81d00e206803001580a805002080f007003501800b0052007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2476 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2476 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2476 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2476 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 36, outRef (256+i.val) < 2476 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 292) : outRef (i) < 2476 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 292 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 292 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 292 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 292 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 292 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 292 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 292 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 292 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 292 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 292 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 292 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 292 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 292 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 292 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 292 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 292 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 292 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 292 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 292 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 292 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 292 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 292 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 292 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 292 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 292 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 292 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 292 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 292 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 292 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 292 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 292 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 292 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 292 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 292 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 292 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 292 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 292 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 292 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 44, newAt (2432+i.val) < 292 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2476) : newAt (i) < 292 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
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
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
          · by_cases hp27_28 : i < 1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7818
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7818 < 292 := by omega
    have rr := routeEq (i-7818) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7818+(i-7818) by omega]
    change Replay.Sat f (wantedMask (i-7818))
    rw [ne]
    exact good _
