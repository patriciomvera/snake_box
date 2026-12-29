import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x50dd3114c842f21910d94d0a1650bd250ece3bb1e70f047f43f71f90fc47ea87b1fa0fc29263561ab8d606e035e3a621e90f0877a4920c45488324082038e8473e3c79e3a91c78706f03681b00d412b89604d425d2db15bcadc465232131c9900b005602a41500a7 else 0xa4b99d4d0c68333daca8db69fd4ff2c7963a6d85901b6563863731ca5c0c7898531b2b6cc70b584beab5a96cb8430523611aeb8130ca3a11ce61546b23856aa8e059593b964c5b22c11668b00a662cca05cb48581569168d040a572caa0554acad024fa878f3a4d3) else (if page < 3 then 0xa77d3969954bea4db9b9908440225110488ae2b71553ba9c83da6598f707c83de2008ff87fa4006b80ff199b4eda71d2f29323781bd0e186fad6d64d35adad54e2a63d2ee9302e56a03255992cc8646335d9a4cc766103f81f60f807b83d41e94d8a68531a9754ac else 0xa82d4029f34f1a73d34e9974bfa58d274d6e6bb3621af9e20f3c6fa3ce4c86dfc31f37e9d6e64075ab7cddfedf8759bc5db5e61e73d368cc48f14311b6b4c3adab73c9881ceeda277eb6a5ce65c62ed1765a6e5c52eeb4e8baee65a783ac19724e1270137c9c74f8)) else (if page < 6 then (if page < 5 then 0x5483a0dd04e818495442a17506a80d3ea9e54e8a66530293c9fb507387dfdea0d7f23871fc6fe67f126e93449b6704268604a9b5702b811224929488a499b76910805a495b749247fe3fa0f808434212155a9e840429352d0a2d4a7e5a1050a8d4d429b531fa950a else 0x7d9b18df6f07e88c546aa2f513a84d4129fb4eba61d2d6942f2a5d72ea9751518a8b544aa114f4a75530a940f075bb2dc96e2b855c4bc7d70eb8a852ad3d6bb001782400212d511a4fac5966ab2d59a2cc9dc4b33771bfcd5d4af4761bafd5e4ebd84a28cd50ca85) else (if page < 7 then 0x57cabda4d126b982499e607364981294548ca3d51fa9064a525554e4bc64a3250977cbba6c49c74e24c0538d236457a2c25da7ef3ec1f68fc87de908c8425c47b097e4be65f07639744b965c852b29993b64c724c62dbebd88cc49626315df571197d8b1398b2fad else 0x6b1b596436d6290c4ece790cec9e4b3ae78d3c56584ee195d3b6953b069818c0960430158d6c6863931a58dec6a9594e56562bb35e6cd117993455e7cdfe686b7b5bd2de572732f5c84cc97253719972d2d68b31893e49ea6df31493dcc5a62736a563ab05572abf))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x7863c99e493f7792cfe1e4f4249fb50dddad28a9484a267c928d943cf868453e0947ca227c742ba104f7e83f42ca153b2e4df272938bb324daece9e9508e842e5b7293951cb125a92fc966780e8b92bc96e830ddc6eeb79dc293ce6c63639b88dc26e0b445a30d14 else 0x8164d2a8153488174d3e819029815cd2605f350a06cd3281345c9a7502e8d346f801c05202f33799a404e02d33680dccf67fd01899ccfea8a933599e4ff67f92ac7c63e2df12fbc7dcbef5f752b87dfbeee572fc095b3f0687b4347973d1de8d407a16d015e1cf0d) else (if page < 11 then 0x9cdc5422a939a8ab4e7624b12ba3f4e2221910688544229070b29c1c2f617f3829c250be189387a19430a70b430a40c26a6e942685542b26e7375a12c2c26f1428a2bcdca15d376a13d1ea6a5069833c22610f08e844423e6bb414846cd6e8dd022810c08203f01e else 0x9cf2edd6f938958dcde66d2a539b04cf92bd328461cc90fe478539ac9d0ac326025f914ea3951d8bec5ea7513a98c44eb28933ada254ebe8994769d7512e76144da3bcec689d478a42c5a22cf1739cfce827473a4a234e9a2e51759d14e9e2891438a1450272f152)) else (if page < 14 then (if page < 13 then 0x4a3a2a8fdd22f38d152245641573e36c5b60da56a433418b4c4d625b115888c41616b0ad854a294c823f11f28ee3d2522a2ff489a43d21a909117a4142ce8ff47583b408e8db006a305121f4cf32a1e50cddbb429757398e82b4006f74fc5b353eb9eccf11912c22 else 0x4b5a5a90048c837015c8ae06102b198d0ace3ec1f513447ce61a713284cde2a0a3721b5862030d1838eb87423942028fec7dc3011c58fe47d63e904b025012431206f82d015e095048821c10a08301754f6a63158899c31e06cf5974a3761b12d2063faf7d568a38) else (if page < 15 then 0x959c9de4ed233918c8ba45b1ea9abcad255b21e90bc83c68523291848aa453216907483239d1a371c4255c6d0934402209aeafff7eabf4ceb4fcc7e54262004d716b9b8cddfcefc70cb4d5a68da06cf34b1be0def698366d0fe87c43f2d5d0faa02407a34d1a47f6 else 0x68b30660bad191b01f14a7e553557b3fe0cd0685370ca8a6055b5d3a178bc05d49b2d0766cf47d9b351e68d5466982cc227af3079eb51765e52f59e1cbd2785455a2f515a8a744fa074f7a7bb3f49f9cf6a8074029edcfca6ad312988ccb665930d9a0cd0261f329)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x218c520868d9941412489204b64d415d07930563b91969a4cfa3823c105e2ce885a8c4f05190d7192452e0da72057f4648d8c5393b634696d8c0e42d3c60ab26a37682f9c4be2110ff9771d2094181a374deb07ea212109e1c237f228b91c84cbdd3f39c198091e7 else 0x100882040c1fe106011408003d01d80f008803e020810c07204701fbf20e1e63330615596a4ef977dd4f2a75539a9c54dea67532a981ad1f286b90fb08111ca2073329fc4ee872433342d13586525f4c3c21e8a4408a26a583c31f5f643b4fd2dcb64541260b2707) else (if page < 19 then 0x5d0c4e974abf8404afd4b36ec15cd1c9e6467235fdbe092fe8e273aa9012006122b489e94c09754563d0dee83bc46d889c19e25919abb1580ec012a21db8ef10ce3388e11eee31c47f1ad85204c0899455cf0c7ab88d347ce087023801bf8dfa32d19600bc412200 else 0x37db05140ca058fc10f86ec0b205894c406c94e81998a4c507dd7268485aa8e9e3be1501a1a2400f9abadc2e6a92294359aa485c10f88a13a00b98f5b44d836e5701ab0861a31012b32ffe6be3224d192517e114a3ef9f816c05474f2bdf0517074358acc60de0bc)) else (if page < 22 then (if page < 21 then 0x51a282e0bef7e4cb41b1412a4572b3611c8c67325912c44a61fc0fa0f88cfc56d2ac349517713003309d854a0aa679ba843f506135637321e72a842ead7df0ca706e8bc89c2ce717300d8d996d014b38fa1a488a268e16e936e889357c635afa3bd28d4150f647b4 else 0x4d5b1d4ed2b15302a4a123a0bb2b2b6564687b61ac9080fd8d783f6b009800c1860bb03cde6c11192c3b17390e073fafb8b56c32571a33a0c0e805721554d30bab08ea3a8d6b2a247f8df86c26cf2bbaff1ecabe67852e3807022e117af6c6eec3311301560e021d) else (if page < 23 then 0x691884010504f03c13ee0e410112807edf8e063839a2b5b1422c01a1c222b4e87299393e5acbe88f3017c0bc8dd6a9b73518b137066a24608043372e83301de229046cb784422e883117fe597193966cb725b72da76431e18ef2d765eb2151cc215567822528c983 else 0x4e8c660eda8582231a6a0ae6974e702d879a55710b3fac13ee1b018409de711f9064c5bd2807b9442215c6e303d672ab815beae51f0ac18634b4e3eac0f0cec6c882e4659a1f09789b3f19bca086284a31ce3862f2ff233d9ea9dd4b2031c7991591f3029556e097))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x3999e0e61244f25f49cdbae9429b6b4a26552be7283be0e1630f9600dc820ae973eb414c62807f9683d5c8346a48b70c6de7b14996ca364e4a8ed47c223179c4fa27f2d30ce0e243dd14589f25172a0b60d27e65942cbf9d9ec7c866b153c11ec1f2b04a9156c537 else 0x9553e158a12d836709ec1fb04d2d32655f2c773045096d202a6a6de3b12697039185bbb848a21e1ba88a83f261b49a0c15e22a15712af2a1700ff5dec29c80eba05ed0aa59f46681a6a3cc9706aa223ae757dabf18234330a066f537a410991cc748389ca2316731) else (if page < 27 then 0xb29dbbee156d0b075622ddb597b3a55f2af227980e03e8fd056c4e5b170a6c69e353b8e8130b2955e146526311b0758b05c46f3b6e735719946883544d785da64c69eb9e11e264559102b87703501ae1534fd60573c230da276bef355a7fc1840902ec08380d685b else 0xbcc5fa310f7a4b9b5d9aecb86cb9c60b30ad83ec235ef2f4574ebfa5e96f2b8a9c3fe283083786be35f1ef2d7e2b565ab6de16f6b885866dff5f5b0c5812c4368ab58d832c4570bb61588eca5669b32dacedc56e1b26d8eacaf6bcb5edbf2de7709b2f5bd2e3370c)) else (if page < 30 then (if page < 29 then 0xce1e7db38b9a8ce2644f1f99bdcf9e4fb251922c936527231843bf561af08b7e3c0a61e6fd3857bdb5f030b388bc1a606b0a57c9bcfe0230b7791bc85f4ee9b888b9e61f6f7b7bbc38e062f6381cc1bdebf0a77babca615707b83aba2e0b6e63783be260ef05382a else 0xcd9e5f32fb9e4c92646f163993cc6637f1918f3ca466d7365973cc8e5c325793fc8ae6c32839d2ca3e55b32598dccae75318990bc6ee55727b9c1cfa62cf3819caca8e2df2158b6cfbe44b3e59b6c7964bf2858c7cdfe3c73379a7c9d66d32d18dbc71e6c72c1961) else (if page < 31 then 0xd876877437aadd4fea3b497a22d11e9b363dafdd226a5f429a7bd0aea1b67bb07d7c6c3f60db21d1be983665a5fd4668f755dae1d32e89b43da25d2be85f435a3ed256a6f52ba19d02681f669b33d46e81b59ba30d7ce8af1c38d8cd7e36735d908cc862cb2f1971 else (if page < 32 then 0xd79eb83473a79d7fe9eb555a54d536a9f5e1b04d756af742daacd4ee8235b1aa8d976aa75b3a05d4f68ef4bdae5d4d695745ba75d7aec73585a31d8fea8f4efa3cd086bb34b9a78da0e8bb427a36d6eea0f4ada41d906ce7515aa4d2eea83443a1cd37e89363bb1a else 0x368ba7cd6fe8eb4ffa34d64e8cf5afa88d1feb6f4d3a68d0febd35cdad1d48e8bf527b16d4cec63539b2a))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x320220d20682520150002ce06982544301413501000400301a01310200249b05742256c24806210810300108f66d0c46054b829544f0c203e00e0c102e02482405600945c13d0f10b806b05e0af0770b60c903505f15104807d1201fd2a600c else (if page < 2 then 0x1fa4a233611681d05c13823f0a708b0920b51560ba81f0d715c07804d1910a813900614c1060f40db0f50700710255a802712517915814802f0d30760171501140d604621d08c81b14009581a8192bf17c12c14f00703c06f09900d02b0e9016 else 0x10912a0330e715e0fe0d903a11c11504f4990ca0977030a612104e05310c0550bc0310500b01d62575df52b6c10cd0541c104006c2110d043f1280ef08d01e08601b0370650cc0c618915a18600b04c09f82182017e1850d501f0830343950ee)) else (if page < 4 then 0x3b8160c00c703f1334d42c10361130490dd02c0520050ad09602026d06307505b0790110a40392ca1ee0e80f003808e09115b14e1110a108a11b8221550c88230b409080518a11704104402d02802103d1c201804212421b09a49a06405115d else (if page < 5 then 0x1c00a1180260671691776de14777f2a91c004505811a0c30ce06d05904a07209307407307a04b0190080a00bb0470b227d16042e0bd05d51702a18005a45201214222921512d0610600be0e20aa49d0e02410bf1811410230cb32a03017d0e1 else 0x6dd06a64b81c043)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x7d86994467fae1cce149bdc10825e8fd53022d05d9af3214668acc2fcf0c216828f996ee4225a8b3f4a0be4ac82b900743417455d032a28648600464f82724239a5e231180b04639 else 0xa2d140945a2c9dd26e05961d729944acc46322d165c9d0750c6e3c9dd1524c27609a210f03836367a7545e5b321505156a056bc982a85aab8da8b934b1ea059094e66cea031d9e9e) else (if page < 3 then 0x8443a38aa911ca8a0fa2828e8d4a2c828aa706515e145a2c328a6b3bac28ae7a2d15b723455168b45a2b108945593bc9d45951d5bed3113812e513b36a8b45a2a568b4541d168b45 else 0xa2aea8b45a2d168b45a2d14c866a2d1420e24c2028b45a2d1482e35e5168b45a2c36010aa2d15e94532d157345381510b452c8f68a9ba2cbd4291822cc12d67e2428a209806c30fd)) else (if page < 6 then (if page < 5 then 0xa2d142345a2d14d479a2d1467457d5168b45a2d162249a2afa8a99a2d14bcc6a2d155e03a2d168ab76ccc68b3d681f16c557b515b945a2d168aaca2d157e25a299e8b45120b68b45 else 0xa2a1e024aa2d14bb459cd168b45a2d168b45a2d168b45a2d167545a2d168b45a2d168b1ea2aed806f6f23a8a5ca29cdaf45a2d140c56243768a68a2d168a5b9bd168b45a2c520c4f) else (if page < 7 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d14d945a2d168b45a2b451f45a2a350d45a2d160f18 else 0xa2d140545a29fe8b45a2d168b45a2d168b45a2b928b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2a9a8b45a2d168b45a2d168b45a2d168b45a2d168b45a2b253f34))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3c5168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d162745a2d168b45a2d168b45a2d14a54562d168b45a2d162545a2d153945a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d163f45a2d168b45a2d168b45a2d168b45a2d15db45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b4552d168b45a28ee8b45a2d168b45a2d168a27a2d168b45a2d161345) else (if page < 11 then 0x25d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d166b45a28068b45a2d168b45a2d168b45a2d168b45a2d143b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a28e28b45a2b968b45a2d168b45a2d15f145)) else (if page < 14 then (if page < 13 then 0xa2d168b45a2d168b45a29f68b45a2d168b45a2d168b45a2c0e8b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45) else (if page < 15 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d150345a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4d5168b45a2d168b45a2d168b45a2d168b45a2c768b45a2d168b45a2d168b45a28a68b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168a12a2d168b45a2d168b45a2c5a8b450e5168b45a2d168b45a2d168b451ad168b45) else (if page < 19 then 0xa2d168b45a2d168a1ea2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a29fa8b45a2d16174515b0d6945a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168af9a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45)) else (if page < 22 then (if page < 21 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b4551d168b45a2d168b45a2d168b45a2d168b45a2d168b458d5168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168a28a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45) else (if page < 23 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168a60a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45525168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d143f45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d144345a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a15168b45a2d168b45a2d168b45) else (if page < 27 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2ce28945a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d154545)) else (if page < 30 then (if page < 29 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b4558d168b45 else 0x9b5168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45) else (if page < 31 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else (if page < 32 then 0xa2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45 else 0x5146c156ab61128838d14f741281349945a2bfa8b45a2d168b45a2d168b45a2d168b45a2d15a545a2d168b45))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x7701c80dc06735097c101e80e406b3405a01d007003501900900293405a01d007803501900900293405a01d007803801a80900296a07501c80d7901b80d4067d80dc06a0339784665c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de02f007ef01f80bc01fbc05e027007fe02f013803f780bc05600fde03f01780aff01780ac01f780ac04e00f9684665806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120033680f405a025da03d01680af580bc05a02bec05e02d015ca4233e40d2039014ca015003801800a404c0240045481a4072029a903480c4053a4072031014e901c80a404ba4062029012d481a4052027d2039014809e4e117dc05e029013d280d404a005a5016809400ba80b404a005b4052025002c60130038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c81640720199901c80840336407202100ccc80e4032015b203900c8057901b806402f5c06e01900bd501a805400b5403a015002d500c805400ba806402a005e806402a005,0xe9b0e6d0e570e290dc50d610cfd0cce0ca10c740c5e0bfa0b960b320ace0a9f0a710a430a1609e809ba098d0960094a08e60882081e07ba0756072806fa06cc069f0689065b05f705c80599056b053d050f04e004b2049c046f0440041103e403b7035302ef028b022701f801c9019b016c013e011100e300b500870059002c0000) else (0x282119a0020008203e01e00e0060020a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c104081040738204101c808704082039018e0810407a031c102080f40730204101e80e6080f4072021c102080fc0730407e039010c101f80f4073fc07e02f00fff01f80dc03ffc07e037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03ffc08203f01dc101f80ec05f0407e03b01bcf4257820bd02080f6780bc03e010007a03a01a0072f407a035016fd01e80d405b7a07d02080f7e810407a01dbd02080f405bf408203d016c101e80b403b0407a035016fd01e80ec05bf408203d01dc101e80ec05b820b902080e6700b803c01000720360140062e40f204101cf902080e40330407202900cf901c80d4033c80d4052019f204101c80d6080e406a0198203901a80a7c80e406e019e406e02900cf902080e406f0407203700cc101c80dc053e407203701af203701a8067901b80d40530407203701ac101f80e406f3605b01d807c03801b809802ddc07e037019f701c80dc04fc80dc04e017,0xcd20cbc0c580bf40b900b2c0afd0ace0a9f0a700a410a1209e409b509870959092b08fd08cf08a108730845081707e907bb078d075f0749071a06b606870659062a05fc05cd059f05710543051504e704b9048a042603f703c9039b036d0340031202e402b60288025b022d01ff01d101a301760149011b00ed0089005b002d0000)) else (if page < 3 then (0x2aa149aa8506aa12faa84b6aa119c205d02c8156a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b005502200539815c0aa053b605702a814e9e149a785069c06e02f014009e04a023003a9c0ce03701780a004f025011a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e00fde04f023803ef813c08e00fde04f025803f7817c09e04b9e04b023803ef813c096047a685269a141a684b69a119a601b00b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cda05d026812ee8134096045d604f026812ed813c09a04ba485069212fa484b692119a403200b00500248118088008c90348164093a40b2049022e481a4092047d2059024811f4812408e045cf063813c08f8e057027811f1c0ae049023d7027812408f8a05502280171409a045002d5026811400b8a0490228016a812408a0059a049022801682137a084d68212fa084b682129,0xcd20cbc0ca60c900c7a0c640c360bd20b6e0b0a0aa60a420a1409e609d009ba095608f2088e082a07c60798076a073c070e06e006b20684066e06580642062c05c805640500049c046e0440041203e403ce03b803a2038c032802f902cb029c026e0240021101e201b301850156012700f900ca009c006e00580042002c00160000) else (0x2c2155b0853ec214db08526c2141b084d6c212fb084b6c2129b08466c008003081780b80580280082c00e003081780b80580280082c00e004001840bc0580280082c00e004001840b80580280083840c205f02ef0837c0c205ffe05f02b813f7c0fe06102fff030817c03fbe06102f813f0817c09e01ffe06102f813f7c0c205f02be102f815c03ffc0c205f02be102f815c09ffc0c205f02de102f816c09f840be05b02bf083740c205ddd03e817409bf40ba04d00eee81f40ba055fa05d02a8137740c205d00eee81f40c205dfa06102e8077740c205d026e102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8137e81840ba05bc205d02d8137081740b6055c20590248067c81640aa019c205902a8067081640aa049b20570248067081640ae019c205902b8126c815c0aa019c205902b8156ae149c205f02c815eac0d603b01780b0057029011bb815c08e017be057023805eb814c08e017be057029805eaa14d,0xb7a0b640b4e0b380b220b0c0af60ae00aca0ab40a9e0a3a09d60972090e08df08b008820853082507f607c8079a076b073d070f06e106b306850657062805f905cb059c056e053f051004e204b304850457042803fa03cc039e03700342031402e602b8028a025c022e020001d201a401760160013200ce00a00072004400160000))) else (if page < 6 then (if page < 5 then (0x1f40f207501afd03c81d40abf40ea07302af903a81cc0abf40f2075039dc42c3710abdc42ab710a7dc429b710a4dc428371097dc425b7108cdc01e008003881b80d80500187881c40d2031f103881a40a3e208103881a6040e2069018f881c40da069e206d0348146040e206d034f881c40de069e206f03681a7bc0fe06f017ff037813c05fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0d604fed036813405bda07d03680b7e81b409a02ded03881b405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da06b016fd03881b40d70207903881a6d00e803c01a40cc06402400a3c81a4092029e206902480a7c81c40d2029f2071034812748194092029f206903280a7c81a40ca049e206903280a7881a40ca049f207103481974819c092029f206903380a7c81a40ce049e206903380a7881a40ce049f2071034819ec2157,0xaf50ac70a990a6b0a3d0a0f09f909e309cd09b709a1098b0975095f0949093308cf08a008710842081307e407b607870758072a06fb06cd069e066f0641061205e405b605880559052a04fc04cd049e04700441041303e503b70389035a02f602c8029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (0x2040fe079030c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0b8dfc2c37f0aadfc29f7f0a6dfc2837f096dfc2537f08cdf81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f42f37d0b8df42c37d0aadf42937d0a0df425b7d08cdf01f808003e81e80e806c02e5f01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d036817407bf40ea06d01efe81f40f605dfa07b02e80f7e81ec0da03dfd03e81ec0eb7a07d01f80f60720350168075f607f03d80efec0fe07b035ff03e81ec0b7fc0fa07b035ff03e81ec0e7790b0de42337807c02000f207603a0160071f207903480e7c81a40b20398103c81a4073e40ea06901cf903a81a40b3e40ee06901cf903b81a40b3e40ee075034fb81dc0ae037f703f81dc06fee07f03b815fdc0f207702bff03c81dc06ffc0f207702bff03c81dc0e77407a01f00f00750390190069ea07502a80d7e81d40aa035,0xc020bd30ba40b750b460b170b010aeb0ad50abf0aa90a930a7d0a670a510a3b09d70973090f08ab0895087f08690853083d0827081107fb0797073306cf066b063d060f05e005b20584055504f104c2049304650437040903f303dd0379034a031c02ed02bf029102630235020701d801a9017a014b011d00ef00c1005d002e0000)) else (if page < 7 then (0xf705b829c06f6e0a704b80dfdc16e0a704bfb82fc16e097f705f82dc14f7e0b7053825fdc16e0b3053fb82fc16e0b3bf05b82cc14fe80bc05c02d41640a401a7a02f01700b50590250069e80b805a82c814809401a7a02f016a0b20520250069e80bc05c02d414809401a7a82d414a095f505e82d412b7a0b505280d7d417a0b5052de82d414a095b905a829412bea0b50598296f416a0b3052f982dc16a0b3ef05f82bc05fde0af05380bfbc17e0af053f782c415e02fec05e02c015a0aa0520232f01600ad055029011802cec05802b41540a404600b3b417a0ad052f402e01600a90530290051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051720a90528226a414e0a5044dc82a414e0a5b7057829c04fce0b7054829f9c15e0a9053db82bc1520a7b5056829404bca0b505482979415a0a9052da82b41520a5b8050026412c0940440063601700a004c8250110018d705b825c02fae0b704c825f5416a09904ac04102071020c04102071030c081c40c20418103c81840830207d0308106040fa071020c081f40e20618082040fa0798103e81e40c30207f0308106040fe071020c081fc0e2061,0xe0c0ddd0dae0d7f0d500d210cf20cc30c940c650c0f0bb90b630b0d0ab70a880a590a2a09fb09cc099d096e093f091008e108b20883085407fe07a80752072306cd0677062105cb05750546051704e804b9048a045b042c03fd03ce039f0370031a02c4029502660237020701d701a80179014a011b00ec00bc008d005e002f0000) else (0xd90648314093b20c90638127641920c7044e4831c18a049c90638314113b20c90638317641ae0c9063eb832418e047e706b832418f9e0c9063811f9c19e0c9063eb833c1920c7d5066831408bca0d50648317341920c5022f283341920c580030417c0bc05c02c01410006082f81780b80580102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c10508107041720a1020c041820bd020e082f4142041c105e82e4083820bf0508106020c105f8286020c105f82f70417e0bd050ff02fc1740b6057027807dfe0bf05780fffc17e0b7057e082fc15e03fff06082fc15f820bf05b80fffc1820bf05be082fc16e0affc06002f41740b404e00f3f01800bd05d02b013803cfc05e82e81680ac04e00f3f417a0b501efe82f416a0adc105e82b407bfa0c105e82b70417a0b501efe830417a0b5c105e82d415bf20c105c80e7041720a901cfc83041720a9c105c82a4133720b50548267e41820b905ae082e416a0a9b905b82a4133820b905b82a6e416e0b5054e082e416e0b5f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036,0xdec0dbd0d8e0d5f0d300d010cd20ca30c740c450c160be70bb80b890b5a0b2b0afc0aa50a4e09f709a0094908f208c2089308630834080507d607a60776074706f106c2069306640635060605d705a8055204fc04a604770448041903ea03bb038c035d032e02ff02d002a102720243021401e501b601870158010200ac00560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x7e03741b40d406602700b9fa0dd0668177741aa0cd02efe83741aa0cde106e83340bbfa0e106e8337841ba0d502efe83841ba0d5e106e835419b0107c83841b3c00d906b035019009802c7c8364192099f90708364133c20d90648267e41c20d9064fc83641aa099d906a8324133f20d906a8327e41c20d906af083641aa0c9f906c835c133b20d70648267e41b20d7064fc83841b20d7f906c835c1abb20d706a8327841b20d706afc83dc1b20d7e106f83641afee0d704b815fdc1ae0c704bfb837c1ae097f706b834c12fb20d7063815f641ae0c704bef83641ae057df06c835c18ff20f506c8357841ba0d906afa03701b00d506902500a9e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095f506e835412bba0d50628257d41ba0d5062ee83641aa055d5069831412bb20d50698257cc1ae0d5069ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809dde0df067813fbc1be0cf063ee034019a0ca0620230099d80d0066832818808c02676837419a04ded066831409bba0cd0628137a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048,0xde30d8d0d5e0d2f0d000cd10ca20c730c440c150be50b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b061505bf0569051304e404b504860457042803f903ca039b034502ef0299026a023b01e5018f01600131010200ac00560000) else (0x1fe0ef06781bffc1de0cf057ff83bc1ce0cfef075833c15ffe0ef07581bffc1de0eb057ff83bc1d60cff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0eb8083f41e20edfc07683a81c80cc05601b3f41da0ad036fe83b419a06dfd076833415bda0e506682b7c41da0ad036f883b419a06df1076833415bfa0f107681b7f41e20ed056fe83c41da0cdf107683940dbe20ed07282b7c41da0e5066fe83c41da0e5ed075833415bfa0ed07582b7f41da0eb066f883b41d60cd8003841bc0dc06c03401410007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060808384142061e106c82840c3c20d90688187841ba0a1030c041c20dd050f083741b2061e106f82840c301070837c143c20df06c8187841be0d9050f0837c1ba0618083841be0dde106f83741b3fc0df06d035819c09e02f7f837c19e05fe106f833c0bffe0e106f833ffc1c20df06bf0837c1ae0cffc07003741b40d404e0173f01c00dd06d033013805c,0xd010cd20ca30c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b30984095408fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b00559050204ab0454042403f503c6039703670338030902d902aa027b024c021c01ed019701680139010a00db00ac00560000)) else (if page < 11 then (0xfd07a83b417b0107e82f40fb0107e83740fb0107e837417b0107e83b40fb0107e83ec17bfc0fb07903a81b40ba03d7e83ec1e607bff07e83ec1e70007c83d81e80e806c02e2000f907b03d01d00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041fe0f907bff03dc1e40e606b02d80edfe0f706b82dfe41ee0b703bfc83dc1ae077f907b835c16ff20f707382dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835fe41ee0f303bfc83dc1e60b7f907b83cc1af0107e83e41ebf80f507903901a80b403a7e83d41aa0b5fd07a83941abf20f505a81d7e41ea0d503afc83d41aa0b5f907a839416bf20f50728357f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8397d41e60d505afc83d41e6075f907a83cc16bf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0e806802c00e10007883b01d00d005801c2020f106881c7c41da0d1038c041e20ed038f883bc1a20718083c41de0718083c41de0b18083c41de0d1f107783b40e3e20ef07682c6020f107783b7f81e00ef075039819c06efe07803bc1d40e605701bbf81e00ef075033815c06efe07803bc1cc0ce05701bbf81de0ea073033815c06e,0xe440e150de50db50d850d550d250ccf0ca00c710c1a0bc30b6d0b160abf0a8f0a390a0a09db09ac097d094e091f08f008c1089208630834080507d5077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f043803e1038a035a032b02fb02cc029c026c023c020d01de01ae0158010200ac00560000) else (0x6fc17dbf01f6f4079b905c6e4071b705b6d4169b501a6cc165af0576bc05dad0566b4059ab0556a4051a70136940499904c6640319704b65c02d9500a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e03681b20d706b03541a80d306903301960ca4041fc0fc07c03c01c00808083f81f80f007003001010107883841830107c83841830107c83c41030107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83bc1be07fff077837c17ffe0f706f82fffc1ee0ef05fff83ec1de0bfff07d83bc1bffe0fb07b82fe020ff05f81fe020ff06f81fe020ff06f82fe020ff07d82fe000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83d01d80dc05e01f3f41da0dd05efe83d41ba07d,0xe830e6d0e570e410e2b0e150dff0de90dd30dbd0da70d910d7b0d650d4f0d390d230d0d0cf70ce10ccb0cb50c9f0aa708af0858080107d107a107710741071106e106b106810651062105f105c1059105610531050104d104a10471041a03c3039403650336030702d802a9027a024a021a01ea01ba0163010c00b5005e002f0000))) else (if page < 14 then (if page < 13 then (0x15c08b01756022c0595008b01451822e2c0473008b00c49822e2c027da0e106a81b40c2055f507083340ea061026f8838419a0710308137841aa0cd030815409bfe0e106481fc0c2049e1066831c0c204d023ff83c418207f0388107f41c20c103e8184083f60e106081ec0c2041ef07083040de061020f6838418206d0308107c41be0c1038817c083fa0cd06081f409a041f106683040e204d020f083341820610268107ec1c20b303d8184067e20c105781c408202ffd06082b40fa041016f0830415a06102080b7241820ad024810405be20c105381c4082027804201008203fe0fefe83f3f60fafc83e3f2078fb83dbee076fa83d3e20f0f881c3de06ef683b3da06cf483a3c20e0f08183be05eee8373b20d8ec8163ae0d6eb815baa054e9834b9e0cee7813b9a0cce68133960cae483238e0c6e2811382040,0x9dd09bb099909770962094d092b0916090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803df0396034d030402ed02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x1c406202f82031017e202f014e202f016e1020808708084033040420198202100ec201d00cc1010807e100f8066f807c01ff807c01f7c03e017f805c01f7407a01dd1028d880c684043440634404388086880271004c2009a200dc401b080368803f1007c200ff004f8036780bc01f3c03e00fbc03e00f9a00d002da00d002f401a00589004c501280162805400b2805400b1401a005a803400b1401200594012005a802400bc00bc08ddf7e8bcffc08b03f7e022c0f9f008b03c78022c0e1c008b0306b022c0ad9c08b02766022c0999008b02445810f00116040b604580dad0116034,0x71906f806d706b70697067606550634061305f305d205b20591057105500531051004fb04e604d104bd04a904960482046f045c044804350422040e03fb03e803d703c603a50384036403430323030402ef02ce02ad028d026c024d022c020c01ed01dd01c501ad018b016901470125010300e100bf009d007b0066004400220000)) else (if page < 15 then (0x3841820a1e1050826704142099db045dd822e7c1173a08bd0058028011c08c0446882c744143620a1d1044d88226841131600bcb045d5822e3c1171a08bc9054822724132089a904c82262c10f16085f6073029fb03b81cfa81cc0a7ec0ea073d604b015fb03580af781ac097ec0de06bee069033ef034819f4819404bd40d2065da069032f981cfac0d76c0a604bbe05b025df02d814fd81740b77c0ba05be2061028f1028812708144093c40a204dc2051026d102681278814409f840a204fa204f024d10278137d80ec057d80cc057f80ec057ec07a03bf407602be2041018c101880a7880c405b0406202dc405a029,0x786076407420720070b06f606e106cc0683066e06590644062f061a060505f005db05c605b1059c057a055805360521050c04eb04ca04a90488046704460425040403e303c203a10380035f034a0335031402f302d202b10290026f024e022d020c01eb01ca01a90188016701460125010500e500c400a400830062004100200000) else (0x1d00d5068032418c0880247e83841820b805a82c0081fa0f107603a01a00c105801c3a01b00d50668324110048a082b00d803c01800b404800cf105c02a414c08803480a3e41c20b804c8258110018f907082dc15209904b0062d810c08401b640218108048ff07883b01d00d005801c3f41e20ee0740340160070be03f010007d03c81b00c204d01e00d62e05a01d00780380120056c02dc14009904a0220031b00d705b82a414009900c5841fc08003f81d80dc05e01f4001e20ec06802c00f2069014eb027813009704902180ae019b0038010007903081780a0019f306982cfec1e60d3f707982cfec1ee0f3f507982cfdc1ea0f3fb07783afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0a7ef073831fdc1de0e7e50628297d41ca0a5f50728317b41ca0a5ed0728317d41da0e5f3073f98397ac1cbce0e5f10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdf106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0ad,0xc890c330bdd0b7a0b240ac00a6a0a1409be098f0960090a08b4083607df0789073306cf066b060805a405820560053e051c04fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02e702d202bd02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x7e02d010007d03a01b00b803c01a80c8048014fd81fc0fbf80b404001f40e806c02e00f00700350120053b01b80cd0650310099cc0b6054029c14408601b80a7801ac08003b01840bc05802b814009e049010005b801ac08003b01840bc05802b814008c02000b5841ac07602f01600ae04600b5c01e008003881b80d8050017c001820be05c02c014002100ccb815c07f03880dc05e0260077f83c41d00e105802bc0e12e05701c409e03e017809a800c004001f40820380168083a01b00c906303100910007083781b80d80307c83c41d80e105481c3e41e20ec07082c0152070dd06a81840bbf80e006e83681a809c03e815725188417403a8003f41f40ec06e02d40f91804c01840ae03801b80640110007e83e41ec0e805a82a40f1fc0fa07b033019008402200f007002400afc076839c1980ac03eff83c41dc0e807082c00e12c05601b007802d0150092800c0040010407c03c01c7202d01580a50430212c00ff06f833c10006102c0140041aa0b8050026412c08800c7802b8100071036014009e03e01800bc04df20e806a83341920880245f01f808003e81e40d806102a80f3fc1e20c105f02e01400408003f41e20d005681e40d2029fd06e81840bbae0c905b82a414009900c5801c008003e81840b004d0105801c008003081780b80588003e41820be05802640816104c016007002000c80500112c09402b015006c01c00c005e02d014809001e00c0044a40a00300100038018008d404e026012a0920420154033ac086042015ab810c084017780218108070ce043021009dc00860420183c41ca0b805a82a4110028e006a02000fa06102c01540a004401a8080029c00d404001f40e806102c01540a00440100052000f907403541920b805a81e2980cc03e81c40b80500268110019a80b404e0254108014d404302100a9c00d404001d00c205c02c01540a004401000530010c0840207402e016a0ad05482200517503901a80cc064021008bfc1820bc05c02c0140040d00580280116088,0x17071670164d15b6156d150a146613cf136b130712a3123f11e91192112e10e5109b10520ffc0fcd0f6a0f380ee10e7d0e190d900d470cf10c9a0c430bfa0b890b330aa90a5309e2098c092808f908a3083f07e80791072d067b062405c1059205630534050504d6048003e9035202ee027d02340205016e013f00e90092003c0000) else (0x12f02800c004000e0060022c2050018008001c00c0045340a003001000380180088c814006002000700300117f02800c004000e0060022e2084022009002800c004001692084022009002800c00400166a084022009002800c00400165a084022009002800c00400165e084022009002800c0040016c2084022009002800c00400166e084022009002800c00400169a084022009002800c0040016aa084022009002800c004001632084022009002800c0040016fe084022009002800c004001682084022009002800c00400178183a81cc0e403501980c9798b7a0a20115bc2d3827803d698afa09c00e5922be8260031930c460ba01d6ee36283680b5b1c1b405addc6c7d8c69fd8869dd3c677d38675c445fbc405f9bf05d1b003800fe079030815c0a0020ff070837019e0c10305241c006102f01700b00500105601b00a003c01800b404802000700300114102800c004000e0060022f80fc04001f40e806102680f005b4f02800c004000e0060022800c004001fc0820380178083c41920b805482980512e05701fc09e041017809a580ac03e81340780300168092800c004001fc08203c0178082000f907403601700b703c01defc0fe04001fc0f407602f00be800c004001040700350168083fc1e20c105b8264081fe0f907a03c41d00b805b81e3fc1f20f4074030416e078fd07a02e016a0ad05482500691606b82dc0ac03600f005c024006b803c00fe07d03881b00a002f80030417c0bc05c02c40817c07e02000fe07d03601980c805c02100f004401e00e00480150007b83041700b7058029c140040ff07c83a01c20d805c02dc0f1d00b805b82bc15208801468033c1940c604701fc0e206f02753819c06e02f01740a004f026811808bfe0fd07883a01600af05681c2000ff07883a01a00af0385ec0e406a0330190084022,0x150514ae1457140013a9135212ee128a122611c2115e10fa109610320fce0f6a0f060ea20e490e170de50db30d810d4f0d1d0cf80ce00cc80cb00c980c800c680c500c380bd40b8b0b270a9d0a4609d5097e091a08d1087a081607b2074e06ea0686063d05da0584052104b0044c03f5032902b8025501ff018f011100ae00570000)) else (if page < 19 then (0xbf03f810007f03d01b80ae03e8003f41f20ec06e030416a07cbf03f80fe07d03b01b80bc03efd07c83041700ad05001031c15c0a8053828810c02f014c001820b705a82b4140040aa03500fa05c02c015408803500cc001f20e806c02e00fe07702bdf81fc08003f81c40ce05e02b80fa580bd05281f409a0300168093e81dc0ec07583281552c05601c409a03c01800b40490006082e016e0af0500102000e106c035c19e0a00305f81fc08003f81f40dc05e01d80bef80fc04001fc0fa06c02e00ec05b7c07e02000fe07d03981b00b8055f405e02dc16a0a404a00d2980cc03881700a004d02200b6580ac03e81b006002d0120076f207f02b80bc03e0198c02600b005701c007c032008d980dc06b7e07f037c10007f03b013c06e02fec05e02c015a08b01670837c0fe05fed07083781b00d006683141400609702b80fe03001780a804c00ebe03f010007d03c81b00b8035016dc40a004f01800bc04000c0044b015806c01e00c005a024002c6013005802b807c0320140047d03901a80cc06402d010807a035011007802400afe070037c1b40d604f01fc0affa0c105f02e01600a00204001820bc05b82c0140040d7064830416e09904400625c0bf05701fc0dc04f01800bc04d2e057021810807102780f804d0007e83e41d00d505c02640f140060020008203c01b80c00414c07e83841ba06c028013408800c8003e41c20dc06482800c1a80cc06402b81540a604201d008803c01c009002a980cc03601700a004d02200b69a08003081780b805802800823009802c015c08203700c80225c10801800bfe021810807cfe04302100fd4e084014009ea414e084013c0418208103ccc82240916903901a80cc064021008a9607203501980c80420114e40e406a03301900840229581c80d406603201080452703901a80cc064021008a8a05a01d00780380120054ac0b403a00f007002400a840280110060024010005001c00c0040016e2050018008001c00c0044b40a00300100038018008,0x16f0168c162815c4156e150b14b4144313df136e130a12c1125d120611af113e10cd105c10060fa20f3e0ef40e900e6d0dfc0db30d840d140cb00c3f0bdb0b770b130a700a0d09b70960090a0899083507d1076d06fc06a50602059e053a04d604a704780449041a03eb03bb0399034202eb0294023d01e6018f013800ae00570000) else (0x19407b03901980c804e0258108045fa0f906082f81700b00568102980f107682b40b804d02200c7c0180041018f083341600ad0500238111f80d404001f40e806c02e01600aa04401e0053f019808003e81d00d805c028013408803c0066c02e014009904400d402a005f906a82e014009904400d402a005f906a82e014009904a02200319008402c0140092046022009002800c0040017fc1600af055029811c02efd07883a01a00cd05802040e1930afa0ba051027813804101e80b404401ec9857d05d028813c09c02080f407402d011007ba016e0b00548290110028cd064831410c0549302980cc036017009c00dfa0f107703401600790348127d81bc0d706a831812c056ef05f82d814e0a2043009ac915f41b00b80500258110018f106c03241880a90440122c205002680b40520200070022600c205802780e006001900a0038018008d605b029c13c097049015c06f6007001fc0fa06102e01600ae050b0038010006102c015c09e020d405e829412a09200a4001fa0f9074036016a0a903c5c02c01520a404401e40d20498003c41d60d005801e40d2029a0813c0920300178080018008a081c409e0300178080018008a003000f206102080f8070030d105c02d013809904b021006a018002f083401820b00470230111d00d706803241880880247c83841820bc05c02c0081e60dc06c035418809402a5a02100e804401e00e006a02400a00300100058003f41f20d106082d40810007f83e41d00d706082640f10007c83d01d00d706a82e00f16104f017809e03e01b808003e01980030417c0b50580280081f40f607a03cc1a40b2fe07d03d81e40d2049021008803c01c009002a000ff07883a01a00b0037813c05fac0ce03b01b80bc05802b813c08c02100b4001fe0c105b82a4140040fc07083741b40d406602700fbd00c105c02a41480880147883241700a905202200517e0be03f81f808003f81f40e606e03600f80795208900c5c01e008003f81c40d804f0184001c20d806a8334140060e004c02000c205702780e006e0190044001e20ee07603a00e16007002000fa07903081540a0020b805802a414c08803881a4073fe0f1074033c1820708c02600ae0350148080032005,0x196118f1188e182a17fb17a5170e1677161415a4154114aa145413f1136412ca1274123811e1117e112810d2106c10160fb20f280ec50e540df00da70d430ce00c7c0c180bb40b500ad30a7d0a2709d1097b08e4088d082907c5075406fd06b4061e05ad052304cc0469041303bd03250303029f024801cb0181011000ad00640000))) else (if page < 22 then (if page < 21 then (0x8003f41f20e806082e016e0b5054829014007801a5801c008003081700b0031fd07883a01c20cd05801c2000f9070835419a0a003053819c07f030814009e046017fe83c41d80e807082c00e14c06601f40d605c0278134063e80c105a82b415209401a7a03701ae0d506202500a9d80dc06803281180860420133f41ea0b504302100a9fc08003f81d80dc05e02080f80780380180082fe0d603b01780ae055023005aac0d603b01780ae055023005a500a801f80e006002f014809001e008b0818409e03001000380180089802c0140070030010006402c00e00600229c0ce03701780ae04f024803bf818008003f81d80dc05e02080f80700300105801c0080030817809202000cec035416a0a90500264031f20d8068032418c0a90247602f015a0aa05200b3c41da0cd04302100f92805400e00600290130054010005bf05201fc0c804001fc0ec06e02c015c0a004902200f802e0089b82a00700300148098048008d40430210032015002f4035c1aa0d0067833410c08402a0123d81bc0d706a833c19209602b6601b00b8050026811006002000700300110007e83c41d00cd05801c2c00e004001fc0c20580278083781a00ca063023810c0840274001f20e806c035c1820b703c4001c20de06e03541a00c90507f83c41d80d005801e40d2029bf05f01fc0fc07082000fe07d03d01b80d806101f00f2000e106e03641ae0d00500182f80fc04001f40d806102a80f006ba20c9043021009dc20dd03e8176c00e003f81f40c205702a81435810c08403081640abee0f406e03601ae0d506383100a97f05601b00780300168090019ac0ce0430210092047f10688218108048b803c00fe07103601840a0030017c6013005801c008003e019007f4035c19e0c904c8123f41600aa052023010c0840167c83a01ae0cf0648220091fc0e004001fc0f2076037018409e03e00cc001d00c104302100fe06f017f602c015408c043021008203d0165801c008003f81840b804f0105b02781300970490218109d80b4051025410c08402a81325c0ae01d80dc06002f016809801d7e0b8053828013209404402100310007883a019e0b005781c3a01700b0054828811003401700b0051d00b805802bc1520a204400d0058028,0x19a018fb18a4184e17f71793173d16d91683162d15ca158114ea1486142213a4134012b6125211bb1157110110ab106210190fa80edc0e780e2f0db20d4f0cc50c6e0c0a0ba70b430adf0a7c09ca096608f508b9088a082607dd076d070906c00684061305af0566050304ad042303bf034f02eb0295023201c1015100fa007d0000) else (0x17e07f02000fe07a03c81840ae02fc460da05d01fc0fa07b0214b815c07f03700ec05e02d0135e01f008003f81f40f207302c00e2de15f41820a100f0072000f1074034016007d03680b6f80fc04001f40f407402e00b6c207d03080b404001d00c8016c207f030815c05e02000f8067b01aa0d0066832811804caf808bf1066830416a0b004580b00512c05601f406002d01500900196103e818405a02000e805264112028f10688138099a00b00500264116028ff07c830416e0b00500103f41f20c105a82c01400408003fc1fa0c105b82d41600408003f41820be05b82d41600408003fc1820bc05b82c0152040e803c01c80d40690330190090042014008bfc1c20c105b82a40817807c02d010007a03a01a00780380120054001f20e8070835c1700b703c5f81fc08003f81d80dc06102b80fa000f907a03a01ae0b705a81e2000f9074035c17007d03a81a40abfa0f106082d41520a00205e01f008003f81e40e805801b8066c008003081780b80580280106fc0fe04001fc0dc05e02b810406f7007802000e206e028013406002dfd07c83c41d00cd05801c2000f9074036017007d03a81a40ab7807c01fc0f207402c010406fc20c905c026412c018fe04001fc0ec06e03081780b805802800f80417e07f03e41ee0d704001fc0dc05e01f49810806601b00a004e0220034001820b805802800fa03d016d800fe07d03081780b80580280082000c105e02e016e0af05058419806c02e014009a044016d8419806c02e014009a04400658415806c01e00c005a0240065801c007f03881840b00570104d816c07902b80f80700370130066000ff06082e015e0a00204001c20d506682640c1fe0f906082f81600990205f01f80c105e82000fa07403601730417a07d01eea02100e805c02c015408802400a00300100058c83801980c803081700b005002781340920440100030011600a605201c00cc06401840b8058028013c09a0490220080018008c105f02e01600a004302100f8040a603300be05c028013c09a0470220032c00e003c81840b80580280106c205002780c005e0200060022100a004401780b404802000a0038010005f907883b81d00d006081c3380e205e028013c08c0300178080018008,0x198d191c18c3185f17ee17a2173e16da1676161215bc15a4154114dd14861464143513ec1396134012dc12781214118a114110b710530fe20f7e0f0d0eb70e460de20d710d000caa0c390bd50b8c0af50a770a1309af093e08e70883081f07bb075706e6068f064505ef057e054f04b803f9032002b0023201ce016a00e0008a0000)) else (if page < 23 then (0xe806a83341920990244b02500ac05400f007003001780b405202400780300114c06601b00b80500268030012005ff07e83c41d00d005681c35010807403081600aa04d01a8090010005fd07c01f80f205802480d40310007f83c41d80e806781c2980cc03601700a004d02480178010007d03081600a004d02080b401c008e004001f40c205802801340600200070030011c0c1d40e605682a414a06a03301933010807d02e014009a04401a80b4028008002c001fe0fd07883ac1d0070fd076030416008b0167e83b01c20d0045813292050027810405e0200060022b010806c02200f006002d0120050018008002d9306d02e814409e04e01080450007f83f41ec0e6072037815e0a203f4001fa0fa076035418a07c02aeb82e014009904a0220031fa0f107683981b80d806a831014409402a7f83f41ee0f1076835c145fa0f106082d4132040e106482c013208b0445c410804d0248090028008002d0410804d0248090028008002fa82d01580a5051021006a02d8003f41e20cd05801e40d2049ee068032818c08e043021009d2c05601ac09a03501800bc05b0007f83f41e20ef07603901b80d505101f3001580800360104070035016808000bfa0f10768130059fe0fd07903c41d00d005802880e13405a010407603801b80d4048014fd07983701b00d706a82500a9800ac04001c409a04101c00d405a020002f202d01580a5051021006a005c0040013c09204101c00dc05e02000600230015808003601040700350168080018005fd07903c41da0e60517002000c205802b814009e0300178080018008a403200be058028013c0960490220023fc1fa0f1074033c160070ddc57d051016808403a0110078039fa0f5075039816a0a2e406a032018a0860427c83dc1de0ea07202dc145fe0f207883bc1c80a2ff07c83dc1d40e40517f83f41f60e6072028b981ac0ce0638218108057cec64d021674325810bc81d40e6072028b981ac0ce063821808dc80cc0640314108044be03f010007f03e81d00d603c016c640a004f01780a404000c0045e01f008003e81e40e605801c00de5807203601a80cc06401e00e806002e016808802a00c00500170416e0b0054822c05d7e07f02000fe07d035817807c02f,0x198c19431891182017ca174016dd1686162215981501148e13f713a01357130e12aa121311ad112f10cb10750feb0f950f4c0f030e9f0e3b0dd80d740d110cad0c220ba50b690af90a880a25099b093808ae082407db074406c6067005fd05b4056b051504cc0483043a03e403bf039a035e031502cc025b01f7018600ba00710000) else (0x10007f83e81ec0ee067830010007e03081600a004101c00c3f41e20ed06a0314109fc0e005701fc0f206e030815c07c030017809bc41b00d0064831811007903480a7801a808003e81e40c205e02c0154088014fe07002000fe07603701840bc05802800f8041fa0f1074034019e0af0387f038010007f03c81b80c205702800f8041fc0c003f81e40dc06102b810407c0380185c02d414009904b02200aa015002e002b80f206e030810406e03001780a401daa0c905a82a414009900c5840a003f01800bc0560200060023601a00c906302a411007903881a75010807402e01600aa0510220090028005ce06601840a35c084037011007c03001780980480140070030010005f107781fc0dfdc0d6068031811c07f030817f341920c1056828011c088c005602a010005002080e006a02f01680a4040005ef07503981be0ce05701fffc19e0b7054821810802ee805c02a411008604200d805c028ff07e83441720af05682a815202e0167883601a00c906202200f2069014dc02580f005602000e206c02800fc07803001780b40190007e83c81e20e6072034019e0b005101c3a01b00d70680324110069023ff03bc1c007f03c81840b004f02080dff81c007f03c81b80c2058027810406f7e07f02000fe0790370178082037a703380fe071030814009e0460075001fe0c005f82000e206102080e3901a80cc06402d010807a035016808803c01c009002b4f188c17404201d7403041520a404c8220051fe0fd07d83c41920b005101c2c208002080f80780380180082c00fd070037410006102c0140041fe0f1074038415e070e406a033018a084e506c03541a00c90548220091d40e607202880e70007f83f41e80e607203701780a203e70303901a80cc064ff077035c19e0c9047013a680b401e00e006a0320048017b81bc0d80680288132092044021810804e00c5c01e008003881ac0a003001780b65c12c05702b008203c01d80c005e02d01300928810c08402d010407a03500f57d06d02e814409e04e016808403a01100780397007802000e206b028013c06002de807303601ac0c9062022010c08402b8122e00f004001c40d605002781340617007802000e206b028013406002fa703380e406e03301900bc050027813408c03a00e00169c0ce02f014009e04601f80bc04e00e8003fc1fa0f6072037817c0a705101fa9c0ce03881b40d205e02e814009e04d0075501a807403081600aa04d00a0017fc1ec0c105b82a414c09601b6602b001a005,0x1c851bc61b7d1ae61a7619ec195518ff187517eb177b16f1169b162a15ba153015011450142113be136812c4126e121811a8112b10bb10090f7e0f1b0e9e0e210db00d3f0cce0c1e0bdf0b890b260ac20a510a0809cc0969092d08af0870081a07b6071f06ae061605b3051904a8041e03ad033c028a020c018e01030092002f0000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x3901680ac0528210049cc0b6057029c10c026f006002c415c0ac0546a027013009504200535816c09e04b821802dc00c00508278138098e106b834019208b0277f03c41800b605802a014408b04300bbe81e60d706a82dc16be20e706c035c1a00c90620123e81e20eb06502bc15be40f107683981c80ad0517983701b00d706a82d4128054d8a0da03901a80cc06402d5d02be828813c09c0115102781380860420124013e40f107683a81cc0ad05153019806c02d814009a0440168033301900c5052821009a005e706f03601ae0a704b015be41e20a90520264110028f107603a019e0b005781c3901a80cc06402d010807402f011007002400f0056002000c204f02080e006a02f016802000be40ef075039018e0a2c905c02c014409904302100c1f80f806603241820b4054826412408604202000f2074034818408003800c0052c00e004001f40c205e0268083f81c20df06d035819c09e03fdf81fc08003f81f40ec066032017808402f01100780380120057f037c0c205ffc06082f41740b405602700fbf60f207683981c80a2fc06602000fa07402e014009a04401a80b7f015808003e81d00b804d02080c005a024fc06602000fa07402e014009a04402080b6f80fc04001f40e807102e010405b7c07e03341600ad055029011808003e81d00b80410166082fc16c03fc905c026412c0860420150068018d706482e01520a004c821006c018c420da05d01c80d4066032016808403aa003000fe07902080e006e03001078033810c084028f402bc132088043021006c028d806b835016e0a004e02641100860420063601ac0a004f02641100860420150068018d806b035416a0a004f02641100860420063e41b00d505a828013208800c7603701a008b0430210099fe0be05b02c015e0aa054028811c08604200ba800c003e81e40820380168083f41e40f1072034015e0a203c81a4053fa0f106802c00fe06f034f4032413208604201fc0c205f0247402dc15e0990440218108028c9063821810804f023f0832417009904a0062980cc03601840aa050026803000bfe0fd06082dc16a040d5064830416a09900c4001fe0c105e02e015e0a0ff07883bc1c80be05c02dc16a0a204b00db6016a0a004c8258110018,0x19ae1965191c18d3188a184117f817af173216e91686163d15e71584152b14df1489143313c2136c131612c0126a11c7113d10f410910f920f2e0ecb0dff0dd00d6d0d240c9a0c100b860b150a630a3409c4095408d40863082707c4073a06b0062605c3056d04d6047203f5039f032f02cc0283023a01c90180013700e000560000) else (0x8003841bc0d806a83341410007083781aa0d00500183fc1fa0f107083541820bc05482880c2041fb07b83a81cc0e40515801c007d03881840b00550106a02600f205c02c015408803801a8080032008e806c034019208802a811400b0007883a019a0ad0385581ac07602f015c09204601b80669c0ef06701780a004f02300bfc41c20dc06c03401820609702fc14e071027810405e0269781840a003000c8038018005c804c01600a0049023011007002000c80500114c06601f40b8050026811005b800a804302100720358003c41d00d005801f40da04dfe07b82d80ee0578003c41d80eb074034015f0007c83c81e20e8073034015a0a2038510218108029004f883000f2059ff07e83c41d00d006602c00b8050026811006002d01000380110007f83c41d00d006702c00bc050027811806002f0100030011f80cc03e81e40d805c028013408804101a80330010007f02781340820380178080018008c004001fc0a004101e00bc04000e0060022f80fc04001f40e806c026810403b600af054822c0fe04101f80ba8811608604200640130007083781b007d0300177c81740b605980cb8019c0cc028e082fc0fe03ffe07b81e40efa80c50228016fc08203ff907a81f40eb7e07f032810007f03e81d80dc05e026012c08401e00e004afc10007f03841b80d005002000fe079037015c07d0007c83a01b00c105b82c014e0a003c01030015008002080f006e03001780a40480088003bc1d00e106c033c1920c40500180091e00e004001c40d806102c015c09e02f0107002000c205c02c014007801d00a0032f80fc03e81d00c204d02080b6ac0d603b01840ae04f024805ac007f03c81840b80580278082a80d403e81e40c20550220052fc0fe03f81e40dc06102b80fa000c105a82b41520a00207f83e41820be0548280081fe0f907883b81a00a90384001f20f606a82d4132078e105c026412c0780240062540aa03500e805c02b0114a815406a01d00b0056022f907883b81c20b005481c2880c40320150098048022d2819406a02d0138096042f107703a01c20c10387682d014a0840168093201500980448218109c80ac0540294108024,0x18c4186d1816178c174316df164815e5159b152a14c61470140c13a8131112ad1264120011c4116d10ef10b310840fb90eed0e560dcc0d420cd10c6e0c250bce0b920b630b340b050ad60ab40a8509c609210896080c078106f7067a061605b2054e04ea0486042f03d90383032c02d6027f022801d2017b012400db009200490000)) else (if page < 27 then (0xf107582d411602c8003e41d40e806c035c16a0a204c81e3c41a00a90500264117648afa07902c815e800c004001040760380180082980cc04301b00c205502480b400db80d806a831012807d03c81d7f41da08603881b400de60d505c02dc16a0a404a00d2020f106081e40c004e002dc02c01520a604400a004a0058c02600b003801b807c032008bf03f81820bf04001fc0f407603774035c1a00c9044013408a005e806082d415a0a904400a2c00f807002000c205c02480800334003f81f40c204101d80e006101078830410c078020d922be835c1700a004a02200316007002000fa06102a81240416007002000fe06102a813c041e80dc06a831012806102c81533015807d03601840a004d02080c005a024010003800be207902080e7cc1ae0b805b82d414c09601b7083401700b0051022010c08400c7b41e202dfa82d40f3a501680172015c07f02c015c0a004f024811008202f01300238019008604201477c19e06102ff703981a00cf065032011c086042013b981ac0c80638218108049cf0638218108049023d0017a0b5043021010004101f00f4060020a4838010006102c015c09e020fa079835c1aa0b705a82ca900c802c015409a0490230022800c0040010407603001780b4041cc0d6064031c10c057024f6034019a0ca04601840ba055fc07002000fa074030816009a041016fe038015808003e81e40d806102a80f006002d0120083c419208403c8104073c008003081600ae04f01800bc040015002d841f80e806482b014409e04e026410c08403c81b00c204101c809804800eb083fc1fa0f107003241880b805a82a414409c04c82180aa05002080d806802f0140060019f80ac04001f40e806c02e00f006002d01200335c1aa0b70548264128018f107382e016e0a904400a29209802c0140070030010006401c008002ff83981820bf053821804d6007f837c19e08003081600a00418003f41f40f906e030416a07cff078830416e0a90500102c00e003f81c40c20580278083f819c08003f81d80dc057027812407c031e004202000c205e024811006a031012006400b4c06603140d805c0280134018005b002000fe07d03881840ae05500ce001e40c205002080f807003000700300111804c01e40aa0380100064010005ff07883ac1a00c105801e40d2029,0x1a741a3819ba1971193218ce185d17fa17b1174e16f71694163015bf155c15061495143113e71381131d12b9125611a51176111310a31080105d103a0f960f5a0f2b0eae0e580e0f0d840d200cca0c660bf50b9f0b3c0abf0a0e09c5093b08480721068a063405de055304fd048c042803d2036e02e4024d01dc016b00e100700000) else (0x1648afa0c10508062f81600a604580bb901a00c804581f40e206db0038010006102f0124033f20d506082b415208b00c805400b1805b026011605801000640280088c02600b00370100064028008b003801820a104581f40e2055b005301c00d0062022c10007d0388124040019002f783801ac0d0067822c10c084027012408fde0e006b034018c08b0276a83401940c9046022c0fa06102e81334419e08b0265801c00c904582000fa07102c0082c00e004001840b80500248066980cc04581f40e20610248017841a008b03881bc05f69c1b40ba05102780fe07d03d810804401ed806b03041700b60458220031f20e6070836418e08bff06c033c18208b0304001fe0f607683ac17c07efd07082b411604cff07c83dc12e08b00b7c83981c80b8050022c1100810388184080028e605b02b814e08604200a2c915f41b00b80500250110018e1066822c0e206d016f603901a00c80458133b01aa0d00458133e41ec0e806c035416a09903c7f83e41d00d706082640f1e40ed073039019a0ad0515801f20e0066832416a09904582000fe04f0107f83e41e20d806482e016e078d806b028013c099044021810806102c80d00316007002000c205702a813c04192811601e9b02d80f207301f00ec0700370137e83e41820b8050022c0e206d0268102b01160710368136800c004001e408203701800bc0412e06082fc16c0ae04302100e204f013708324160099045d8028013208b03881465c0c105f82dc10c084038813c04dd80b5058022c0594006001fc0c204101c00bfb816e0b0057822c05d00068033c1900b0057822c1080700274001f20f107403601a00b805b82c01440780384001f20f107403601a00b805802bc1440780385e02c01540a4046022c0596208b01700b2e00f0070834011608404001c40dc05001800b7841be086042017c09f600a604581c40de04ffd07c83a01c20d805c02d40f1fe0f907403841700b704c81e34015e0a90500264117c20d004582100e206d016ff83e41d00e106c02dc132078f207783b41cc0e40517f03f01f608b,0x17b51776173a16e4168d161d15ac154814e4143f13b5135f12e212b3124211de117a113110a410410ff80faf0f580f1c0ed30e3c0de60d800d370cee0cb20c4f0bf90ba30b0b0aa80a1109ad09880917089a085e07ed076f073306ea0679063d05e6059d051f048703ef0399036a02d20289024001dd017a013100db0078002f0000))) else (if page < 30 then (if page < 29 then (0x2000d706a833414008b0307f03cc1ae0d506082f416e0b5045c001bc0d50680280116060e6067032018e0860278126000ff06b83541a00a00458182000ff07003201820a004c022c11208002e01600a004000a58416c098045816004001900a0023d01e60d806b835418809402a6803241820b004c822ec00e004581f40f204d0105001e20c004581f40f20290128082800d006482a414008b04001f4070019b005001920a9050822c0fa0790388160033a009904582181080400145801920b5054822c10007d03881600a8018ec068031011604cff058029811602efd07503981c80dc06c035c1aa0c40510153f41aa0d0064822c0997e07e834415208b03c81c40c204f02000e405d60070032414008b04001e409e04101cc581e40c2059ee058029811602eff068031811604eb003fc1dc0d004582000f205002700834015208b0440184043fc0ee070034011604ee106802dc16008b03881be2c0f2059024df81fc0d604302100fe079037018407dc20d006402c011608403881bc09da00c10500264116028fd07082e011607902000e4033fe0f907b8218108036ff077038411604ed806b83541800a804580e4031b00d505c02c415e0a804580e40316c0b404580e4053fa0ec066832810c08402a0130092045002f0834015808b04201c40dbfa0af04580a404a005e1068031811607f030817ec00f906c835411607f0388082c00e006b021810807f03881840b0020f906c8354116056a904581f408203da0030015208b04001fc0780300105802a411607f02080ff4411608604201380994006002a411608003e80e0060020e006b03401940c6047022c10c0840275801c007d03881840ae0550107c835c16e0b5050022c110018ee06f032818c086042013b4019a0ca064823010c07d0308174099b80d0066832819208c04301500992c056022c0fa07101e00c0052005e106b834011604e024811e580ac04581f40d804101800a4018005aa03500e805c02b8154088014b8830015c08003f81b808203c01800bc04dc20d0064822c0a804cd5068033419408c03e81840ba04c022ee03541a00cd0650230098045,0x1862180b179b174416ee168a15cb155a14f714ae145713e6136812dd128711fc11c0118410fa10b110190f9b0f6c0f300ef40e760e2d0de40d8e0d5f0ce10c710c280bc50b7c0b400add0a6d0a3109a70951090808b2084e07d00794075806e7069e065505e40567050304a0044a03cd035d02ec0296021801b4012900e000630000) else (0x3c41de0af043021009d4007883401800a904581fc0f2030fd0788384116041018c001fa0f907403841aa0b803c4001fa0b804581e00b204900cf083401700b0054822c0314907e82c011604401a8050018008002fc82e411604101cd001800b0054822c0fe07d01c4b01e20b104581f409a041002cb01580a804581f409a041018003000bc008003f81840b805002780c005e02000600222c0fa04101e80a3b81ae0d0045813bf81e20ee070022c10c0840277f03c41dc0c004580bbfc1fa0f1070035c15208b02080e7b817c0b004580ba800fd078830016008b04000e006a0300105801fe0ee064822c1000790280138041fa0c905e02e016e0a9045815006802800c7f03801a008b03f81c40de04eb0038019208b04001fc0b80500107c83d81d00d805c01f40f0075e805c02a414808804200a004fd80a9045810407a02cb605a022c08203980036015208b03c010407a039ec064830015208b0380134073e20ef076836017008b03c5042580ac0360140078030016808001c00c002d041fe0e10580284116070026810401940064830015208b03f01e40e004d01c0017c41600aa046022c10c08403e010407a02cb003801a00c904582000fe05802680834019208b03f81840bff20d9064830014208ba6046019809803601700b005002680e0040019006002000bac08604201fc0c205ffe07703801a008b03f81c40dfc00c0058029011607902680e006002cb883601a00c9045822009a02400a002000b29070030011607902c013405200c9483601a00c9045822009a02400a002000bd208bce04580bc01fe20d006082a413208bff078838411604e9483fc1dc0d004581e40a004101800bc04000c0045001800b0054822c0fe07902080e0060020d0058022c082028010cb015808b03e8134082030014803000bf20d904581670010007f027812408203c01800bc04000c0047602c011607d02080f69c0ce057021810807f030814009e046b003e41ee0e005b822c1000610248083c41a2086042013a000c8058022c0e004e0175301e20e405802a011607d0308124058005a6033011607d03601840a0049002c001900b0057822c0e004ebe03f010007d03a015409a03c016df01f80e006a034011608003e81e407802d,0x19ae196518f418ab184717e3178d170f16d3166f160b158d14f614ba147e141b13d213621326129b121d1193113010bf105c0ff90fb00f740f100ead0e570dbf0d410cb60c2c0bae0b650b1c0a5d0a1409b1093408a9083807ad07980769072006e4063f05b4056b04ed04be042703de036002e202a6024f01c4015300fc008b0000)) else (if page < 31 then (0x64026011606102cd241fe0e0060822c0fa070026805400b0007e82e011607801a805400bfe0f1060822c05dfa0f1060822c0592c07e830417a08b03881340600248003fc1e80d5064830416a08b04081e40c204d022008001100064830413208b03c005400b00064830415208b03c005400bf20c905c02801320940440062000fd06a83241820a904581e3fc1e20de064822c09d0007f83801920c104582000e005802b81400600200060022000ff064822c062029ff064830415209804582040c20580268090028005ff06082a411606102c8066920ff070030413008b040016009a02500a0016c00e0064822c10007f02c0134041fa0f907b83c81e20ed05b828a000f907403241700b504302100f0054fc04581840ba04dff060826411606102cfc83a01820b804c821810807c03c0153f41f20e806a830417009903c608264116025002d3019807d03881840a004d0220033c41920c104c822ee20e006482e01600ae054828013208b03881600a00410180032580ac04581c409a03c01800936413208b026811400b7e08003f81c20dc06803041700b7058022c10007902b810005f0007b83c81cc0d606082e016c0af05001d80811804c01e40b005701b8064029f20e106c822c02a00598045815402a00595045805400b600a604001c20d806a834014008b03e81e40d8050026811003200cd806082d414008b044006002a005fd07c01f80f205802480d402a005d8063022c09a045002c6013008b03c81840700140045e02d01600a804580b29810007083601600a00458134088031014fc83d411601900a8016000f906082c014008b042013408804001a00c0048014006002000b3008403c8160088035012008003200c0040017841920b00548280117a00c905802a414008b9604001f20c105a82c014008b0268100060024a483f41f20c105802801160440200050018008002c001f20e806c03041600a7050021810807802000daa80d404581d00b8058026806400b0007083601a00a003e817409bf20e106c030411607802c813408802500c8017841b0099045813408a005c104580a404a005c104581c40da04da9052822c04a005c1058022c0e206d026f0830413208b004ff83f41c20d804581e0082039b883601700a004c822c110084022009003000c0040017bc16c0a9053822c05ffc0ee06002c011602e,0x1ad71a9b1a1d19b9197d194118d0181117ad174916e616821639157a1530148c1436139e132d12ca124c121011c7114a10e710ab103a0ffe0f320ece0e850db90d210cbd0c740c380c090b300ac00a500a0709a3095a08cf088607ad071606cd068405ec054704a2043103cd033602e002a40268022c01e301a70144009200490000) else (if page < 32 then (0x1fa0d0062022c0990007f83f41820b7058022c0f004c0204b02000c105e82dc16a0a004581f40e204001800a400bb00b805b82d41160780308164033fc08b030817c09ff20cd064822c11006102c8067bc11607103780bb401820b00458027801a00c1058022c0e206f02700bbb81c00d006082c015e08b02700ba000ff07f03f41f80f807b83c01de0ec075839c1c80e3070037c1bc0dc06d83681b20d706b03501a60d2066032c194076031012a08b02a0133341920c105802a411606102c81534011606102f8138092047e006082fc116079038816009e031d8060828011608802a806002a005ff077030416008b0177e83341820b004580b26011607902a81100820380120030010005d0060828011607902080e6800ff077030015208b03c81c40c202e8003fc1fa0f007503981c80bc05a82b014407ca003fc1dc0c0058022c0f207103080bad811607902080e75010807402e015c0aa0440120050018008002fe03c419a0c004580b2580f106482e015808b03e81b0082005fe07883b81c00d0060022c10004901e00c001960070034011608003f81e40b8058020f882c015008b02600b2580ac03781b006002f016809001e00c8003c41820b8050022c0e204c0248114060019002c0019a0b005482801160590248067f41e20e10458133841820b7054822c10207d038c001e60d506802e016e0a4050022c0c004c01a5501c80d4068032011607d03c806400b0007982e016e0b504581e2000ef06082e01600a7050022c06202d8003341600a9050022c0c005900cf0834011604c024811400b820b905602a413008b03e81b00920190040017541a00a904a822c098048e006802b011607f03e81b00c205802881300780240066803041700b004581c00c205900cf903c41de0ea072033c145fc0fc07a83c41de0ea07203801820b805a82b015208b04401fc0d806102600f8032005fc07a83cc1c00d005a822c0c204c0120064018005c105c02a4116088016809400b7c07e03e41ea0d4043021010007d036018407960070035010c08404001f40c20490107883bc1d40e4070030416e0b505982a411608003f81840b002d00c80338010007f03081600a004f01800bc04000c0044001ec0f405c022c0f1ee0ef07503901660a29604001e20e406a834019a0c105e02e01600ac053825011607002680d006002d0130093c41a00c1058022c0e006d02680b6980f106082d416008b030813408802c0066082d41600ad05502a411802cc1058026411608103f818402a0058003f41f20c105c02c014008b03c010002a005f9064830413209400c4001920c104581e002a005f907403541820b804c821810807c03c6c03401820b8058022c0f0070,0x1ec91e8d1e0f1d5d1ced1cb11c4e1c121bd61b661af6193218c2186c17fc178c174316fa1670161a159c15041486144a13b3136a12ec125511d7118e1110106b0ffa0fbe0f5b0ec30e450dee0d700cff0ca90c120bbc0b0b0a9b0a45092c08880825078d070f062a05930549050003e6037602eb028802180180013700e000630000) else (0x1648afa17107c03c01d00c0045821810808003c81c40d205802080e4060028002cc822c0c205f024007efc0fe07c03c01c20d8064830013208003f81d80dc06001f5c41f20f0060022c10004101c8016800f907083601800a904582000f004101c80c00417107c836413208b04001840ae0500100017e41ae0c005b828011604101c80d6e20f906c835c116080030814009c020002df01f20d806b82dc16a0b004582000e206903081040736007e03801a808b04302100e206102c00822c0d00058003f41b00c0054022c0f0039fe06a02000fe07a03a01b80b805702a811007c014a083f81a808003f81f40dc06d02e015c0aa04401f0053841920b804c822c0aa015002f083541a00c90458133e419a09904582040e2041f907b03a01b00be05c02dc16a0a605281e006d7c0b7058022c05c027b882d015808b0420110032005f907402d415a0a904400a3f01c20d006002c0116071036fe03b01800ba05a02c013808b01e00b3f81c20d006002c0116071037f602f016008b0167e83e41d00dd06c02f4170078,0xc3d0b3b0af20a3309c2091d08920822079706e5065a063805d40530047e041b03d2037c02e5029c023801e2017f0102009f00630000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2074 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (6982+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6982 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6982 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6982 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6982 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6982 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6982 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6982 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6982 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6982 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6982 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6982 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6982 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6982 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6982 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6982 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6982 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6982 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6982 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6982 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6982 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6982 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6982 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6982 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6982 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6982 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6982 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6982 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6982 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6982 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6982 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6982 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6982 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 26, refAt (2048+i.val) < 6982 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2074) : refAt (i) < 6982 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6982, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2074) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6982, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2074
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75905418147c065e081906c14330e0d220ea703a981d441c0d0c978233840a20fc3069303c9803d401e600af075381a1c0ee60775033c81ddc0cee077905ae82bac0ea6075107c083d6c0f4e07a503d081e6c0d320691034481a2c0d1a0f9d06ab8283c11aa080d00d883e0a02eb101f0151813ec015e0ea7034381dcc0eea067903bb819dc0ef20b5d05758325c02ea077f02e4815940fc20683004a8024c011608d5033d82b8c0d02031f01b18265a0fc304fb00578325c203e02a30753805d40b9205670076803c404ca068703b981dd40cf20777033b81de416ba0aeb03a981d440fc208d503f880274043e068103f6836341b52069703c58383a0fe3068703b981dd40cf20777033b81de416ba0aeb046a83a9c0cf60ae303c781fc414af037b019d41f860ea60751027d805d40b9200af07538407c05460acd04118325c0ace055d02b281dfc1eb60699007a8039c04ea027101798029c013e0f29033d81a040f1e0b030791836340a7e053b012081a240d2e080d016d804341a0e0e0904a68330a02eb04fb080f80a8c192e0f5b034c803d401e600af013a80b5c0ea6075103488295c0fde017500538027c0cf6068103c783fe420460e2880bac1a440e4e02a307ad81a6401ea00f30073802bc04ea0ea7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea208d503bd81f84013a021f034081fb4122a0c13070b83b4c03ce0175061141f860d0e077303ba819e40eee067703bc82d7415d608d503bd81a4404ce0275075381d4c0ea2067b0571839040f1e07e1019d8222c1046091b049982a84103a019503cb81fb214af0691027d803d401e600ed00788099404ea0ea7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea2009500498022c11aa067b034081dec1e9e0ae3052b839041ac6080d033e8355c12d20e1e87adc02bc1d4e068703b981dd40cf20777033b81de416ba0aeb02d98159c0aa2054f034180254012608d50783c2b8c1bb50c97880f80a8c09f600f50079809d41d4e075303a883a5c192e06910814819d4012a009f03f781a0419b6091d044d810d40a661020866dc1a440e4e0e97013a82a84147e102503474325e1d2e04fb007a803cc01ce026b013180bcc0ea60751033c8114408ce0463022d83cf420960823033a81a24101a081d06628029c012a010d039281e64003a067b03f7804a4030e078f008c806241c920e51016d81a6209f7026b080f81d4c0ea20cdb014f81a54192e081f018980c340606081b048f824741e0e104b040e838ec0f3204fb06ec83942192f101f066d80a7c0d2a0ef1075381d4c0ea20679012d8171c192e0699017e80c14123e081b08268119c0cea00a7004a8027c0cf607ef03408217c1f6e0f5b0428441360f4e06950753840740f22085f076281fa2192f101f014f81a540b8e025b0778809ac04e20ea703a981d44207a081b03d383a842096056704468402c0d0604db00498325c0cf5104b83a981d440cf20e9702288119c08c6045b0411819d40d12080d066284126021a1036881ec407c053e069502e38096c1de20ea703a981d440cf2030f048f82d9c1dfe0e970805815ac086a0533029a814bc0a4a080d034082c740012098905c2840b60986068a8805c3bc40d0e077303ba819e40eee067703bc82d7415d60551058d81a0c012a00930045823540cf606810571820621dff06950753819e41b7b056502b3836ee0a5e0b1a866dc09a4203e075303a8840b41aa2069507788336c0d2206f7081e8402c0fda0dbd0053802540cf607ef03ac841041b76091c86dec1d440ea6100b03f681a440dee0d51034a83bc404ea0269075381a1c0ee60775033c81ddc0cee077905ae82bac11aa0915082181fbc1b7606990609840fc0d021041082381a5c208a0c49045381a2c0cfe0ee106de83bfa208f069502dc84072208b0691037b81a5c01760c4907e781a2a20830d51034a83bc41d4e075303a8800e417a2104104534410e1aa20695077881d4c0ea2009300448022c0cf60995034080c8c0cfa0703007d841061c4a0ec902dc8247a20170691037b835440d2a0ef1013a809a41d4e068703b981dd40cf20777033b81de416ba0aeb07ce8235420820567074781a0c0126008b033d82b8c0d020ec90805441060d0e077303ba819e40eee067703bc82d7415d6027507ce823540d2206f706a881a541de20269075381d4c0ea205af02dc81a640d2e0d590406840fc0d020dc3074781a0c0126067b0571838942017100b049781c0c0cf9103f875381d4c0ea20ce1004e8022c00f60991045382f421f3b0691037b835440d2a0ef1075381d4c0ea20095004f81fbc0d020e8f02b3815a40b72053b07ce81a5a207b0cdb034881bdc205a0d51034a809d40ea60751074b840a40cea00a7081d819ec0b5e1039034c81a241a860a3f0759c37e4204a0eb28814c1a440ea60751022b811a410460d430814440ee0d2206f706a881a541de20ea703a981d44014e0095004f819ec0fde0681081c81a241c0f0e8f0703815ac086a080c881cc1e440eba075b03d281d641d6e07708703c1a440d2a0ea703a981d441d1e0d5904288247a19b7102d06a881a541de2026b01348407c1d4e067303a981d440ee6067902e18336c0cea0cc503798029c012a009f033d81fbc0d02079105668208c1c0e0e9702318116c1e7a0689040682094021a1033081b83a840d320e210711838941a72091f07df814cc169a0f0d01b2440de022e1035838b804a22067068903c881d4c0ea206d9012f81bf402520c8d033f813b414450e0783c8835440d2a05c303d383bc41d4e067908158097c1b350cdb86a881a540b8607a7077880b5c1d4e075f03a981d440ec20679023381df40aca056706bd81f340cf60ce1080e81c1c0126002d034081a5c0fde053b029f814e4111a0557040681a641b020b1106bf802ec1d06068b0259825ac19b60bdd070382082205b101f075381a1c0ee60775033c81ddc0cee077905ae82bac0ea60751040f827e4205a06950150808742065) (ReplayFast.packedGroup 2 0x91b0499828ba02eb04fb007a803cc015e026b013a809b4203e0ea703a981d440cf202a300ba81a4c1aba079303f08325c0cea00a7004a8027c0cf607ef034083edc1b060689066181e9c08b6104b064382174101a081d027182cb40f92010d066c81a5c1622067d025e813040d16071d0703c06f4124d0d83833d81a4c0f260ea7033c81e94115a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x68703b981dd40cf20777033b81de416ba0aeb03a981d4409f600af0073805d40d2a003d00548025c1aa2067b046a81fbc103e078f04c881dec15be021b04c28222c0fda) (ReplayFast.packedGroup 0 0x175834681a2c039a0da50417824ec1ead00af81338407c1d4e))))
def a0 : List (Nat × Nat) := [(87,0x1710458104072005), (186,0xb004b81c00ce06603041700b7058028011608604202000e206102c015c080026), (1008,0x16007c836018208b03c01c0082039), (1016,0xf907b83841820b805b822c050018), (1323,0xf707402e016e0b0054825c110028), (1633,0x2c010007c83801b20b805b82d415208b04001e0092020), (1645,0x2e20f9070036411608003f81c4040005), (1729,0x4001f20f206483041700b705a822c0e0028), (1757,0x3fc1fa0f907b83d41d40a2), (1758,0x2000ff07e83e41d40e806c02e0144078), (1795,0x14c06601f40d8055028013408802d), (1881,0x1710b003e41c00d9045821810808003f81840a004e0248080032005), (1919,0x8003fc1fa0ea06c02e0116078), (1923,0xd806b03041700b604c822c050018), (1965,0x7f83e41b00c104581e0082039), (1998,0x2c00f107003601160800248104072019), (2053,0x7f83e41ee0f1075022c082039), (2070,0xfd07883b411604c), (2073,0x2900f907883841ac0c8054822c0d20580220104062008), (2074,0xa403200b004f0248118088008), (2075,0xa403200b00570278124088008), (2076,0x3e41e20d9064830015208b), (2077,0x5802000f1070036418008b0400104072019), (2078,0x15407f83c41160810308104072005), (2079,0x5001800b804582000fe04101c80d4040018), (2080,0x2800f106c030015208b04402000fe06902080e406c020), (2081,0xa003c41b00c9060022c11008002080e406e020), (2082,0x2c00fc078838018008b040017808203d), (2083,0x7e83c41b00c0054022c0f0039), (2084,0x14806401600ae0550278124010005), (2085,0x5201f20e106c822c09e005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x699034b825c405f20cbd072180b6a110f059d03a981d44103605c903bf83a9c20960f810256812ac12ca0dd702458400410460699034b825c405f2023f042ec32f405b5059d83a981d44103605c903bf83a9c0eea077903468412c1f0204ad02558159c1b22059d080081a64091e0697017c808fc197a0ab08422c1dcc0ea6075103ba819e40d120c61040481e3c04d60ea7034381ddc0cee077905ae82bac0eda076904cb80cec1e1a091b008f8206c0b92079903cf81a340d16104b05a6815941e720f2906e54047e0ee6075303a881dd40cf2068906308202404d60ea700098047c0d2605c503d081e6c0d16068d05a68042c1e721037034780494000a0f2904d482032023f076d034481d4c0ea2080903c78099c108a079503468047c123a05b3056e821741931084583b981d4c0ea20775033c831841012026d034583784169a091f02de83e22023f030103448004c0ee6075303a881dd40cf20c610135809d403aa084505a68379c023d084583b981d4c0ea20775033c81a2418c20ea7035683ce4206e068f0092837e41e5205c9025281592024b076903b681a1c0ee60775033c81ddc0cee077905ae8356c15d5011f811f807540dbe077303a981d440eea06790630809d404de101f05a681a2c0f3e0d0f036481b0c11ea011f00ac4004e0ed206df03b681dcc0ea6075103ba819e418c2026f080f81a1c0eee067703bc82d7415d60e9700d080494024208d507aa80c7c0d320f3905a6823d40d1606bf03ca81e840d1a0bbf040f4003e203e003903a981d44015e080903c780384073a02a3013a809bc1d4e067903ac8265c06760f0d048d821140eda06df03d281e8c0f2e079d040f81a440d1a068b035b82b641d2e0afb06628004c1ec2000f047a81a641e620301011f807541da60c0f044342bee203e0127074b81a340d220275075381a1c0ee60775033c81ddc0cee077905ae82bac0ea60751046a83e1c1eaa0f39034c80c041826023f057d8355c18920f52857dc1adc0d1a026f03a981d440d9e06c3047a80564181e0f30856cc1adc0d1a069103a981d4410120267013a83a9c0d0e077303ba819e40eee067703bc82d7415d60ad9036781bd411aa0f87023483ce4169a08f5008883cc4101a07c7060783d44161e069706e080c2c036206990609820ba15b3069103a981d4410120d0f049d8247407ae0add042ec2a741b550845880f800e40ea6075100578202401c2039d075381d64132e0f0d03c780a8c04ea0263073783fc410020675036d81dfc0d22085d040f8227c12760f6f06f981fbc108a030b01808247c123a0f6307fe424ee0d22031502de837940d2d089f807083a5c001e0ff5075681a2a10bb075303a8802bc1012078f03ac820040efe0691036d839bc0cea0ff107538407c007200e101ce80cec132e02a3013a809c404c605c507b78078c04b6084503418023c1be6068100ce83d62108b075303a8820240f1e0759040081dfc0d220727036d839bc0cea072b06f28079403ce091f075c83dac123a080d00d483ff20e570ea7074b8065c1476068e80f1c17141cde067507f883a9c0ea60751033c83e041f520a83028f811741be607c103e481ed4101a07ef058f82c440ad60fb7029582114170a01bb867881a2a01c3075303a8802bc101202650133809d405e6101f075382bac0d0e067703ad81de40ec20777033c81a540542029f001e80a640cf6078f01cd821740d26093b03f782c0c113e00a503408078c0eb207a504568265411160d6304008246c1e1a067d036d81dfc0d6a0691011c81a64147e0f5d075c820741c96068b04178228c09de072b057d80b6c119e00e104658231c162a08d3046181a6c11b60af700dd806b41c21023983a981d441012078f0581819f40df206930753816dc15b207eb056a81a5c04720b51854a8012203c7069500578407c007a067b03a981d441012039b042e81a4c127607ef044f802940d02078f058180a64053a029f013a80bcc05ae0ea703448251403c6081b03bf8172c15a20e3f04d2824e412ea051f034c81a5c076e0a95033e808e41426097b016182534145f0a2d02574078e04ea00af080f81a54053e003d033d821740d26075303a8824ec0fde080901cd8227c0d120945005281a040f1e0b03014c80a74054202f3016b83a9c145e077f02e582b441c7e09a5049c825d40a3e0699034b80edc152a067d011c8284c12f601e30161428be0d120723037a809d40cf60945033c81d4c0ea20cc5040481e3c1606026b075381d6c0ec20df906b0828bc0eca0d63033e81ad40df20903035e829de1fce012900858043c021a068b0406811ec081d0a2f834481c8c0ea60751040481d6c0ec20d11056281a640d2e0a3f00d88356403720fe70345820341c02012884a2c1d4c0ea2080903b681e9c0f360d110348837e41fee068c844fc1d4c0ea2080903c782c0c04de068703b981dd40cf20777033b81de416ba0aeb046a826440ef60f4f07a583a8c113e0689036f81e9c0f42079b034c831840d22068b0346829dc169a0a23079c82d5a1277085d03498407c007a067b03a981d44015e0809013683a9c0d0e077303ba819e40eee067703bc82d7415d60091004d81a0411aa099105a88358c1e960ea3034b819f40d1206df03d381e840d22068b049bc042c126701b10671421760ea60751005782024203e003d033d80e6c0f1e026d075381a1c0ee60775033c81ddc0cee077905ae82bac043607ed03ac821740122009b0340823541ac60c0703bd8369c189a0e6f033e820340f3a06b5034583c2c1815085d83a88407c007a07530057820240cf6078f01cd8086c0fda075904c28246c053e02a10133809d404d20ea703f782f440dfe0175005281a041ac6067d035a813041002077f073381a44123e072703ec8302409f70eb9034c413060cf2075303a8833140dbe07a303cb81a440d1a06f504a2405d60cf6075903a981d441012078f034381dcc0eea067903bb819dc0ef20b5d057582354126e077b056f836a4189a082303cb81e7402e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x689063081d740ec20d3300de834ec02d60417065a8275c06ee0f9684d4c1d6c0ea6075103b0829b4081e07b3059040eb60d2e075103a9820340eb6077303b081ddc0d0203ad04b9806fc037a068b05368103c099e0b2084b8c1d4c0ea2080903bf81ff412f2100c84b2c1d4c0ea2081b02e481dfc1d4e0f810256812ac12ca0dd70245840041046) (ReplayFast.packedGroup 1 0x923080d0086825c40d2e0a9501d68326c0cfa06b5047a83c340682091b055881a2c13520491020a810640f820dd88558c1d440ea6080d03b981dd40cf2))))
def a1 : List (Nat × Nat) := [(7,0x2e20c9054822c072005), (9,0x5c41f20d106082e011606102c8124048005), (112,0x17107c022c072005), (143,0x17107c83441900b8054822c0f00610200098048005), (146,0x1ae0d105c0250116018), (186,0x16009703241700b704582000e205802000a004c018), (221,0x4001e20e8056822c0e004c), (241,0x2a811807c83c41a00c906082e01600a7052822c0f00700308080028005), (284,0x9603fc1a00b705a82b015208b038010004800c), (470,0xaa03f01a80d006402f416808b02c0110078019), (584,0x2e21540a404001f20e807083641a80d006783281900c105f82f41700b0054828011c08b04302100f0058027012408002800c8050010005), (608,0xb8834419208b01800bc03200c), (637,0x1fc0d0064822c0c205f), (718,0x2fc14807c834019c0c105f82f41700b004581e00c0005), (917,0x10007c830416e08b03c01840b2019), (1058,0x5c41f20d106402e015208b03c0100050005), (1070,0x17e07f030417e08003f81d80dc05e), (1091,0x2fc14807c83401820bf05e82e016008b03c018009e005), (1103,0xb8834019208b04401840b20390120064010005), (1177,0xa603300fa061028013408802d), (1179,0x14c06601f40c2050026812405a005), (1181,0x2c010107c83801920c104581c40b0020), (1186,0x2c00f106882dc15208b0400124080019), (1202,0x5f81f20d8068033c1900c105f82f41700b004581e00c004e), (1208,0x5c41fa0f907082e016008b0220100032005), (1236,0x3701a80d0066832011604c), (1303,0x8003841bc0d005001f40c005d), (1339,0x148068032819008c045821810806102f81740b00500270124010005), (1368,0xaa05202000f906a034019e0c805f82e014e08b03e81e00b004e026811004c014), (1405,0xb883e41c00ce064830417008b03c01c40b20500268090030005), (1448,0x2580c105e82b00fa06c01800b404800c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79307c08116c1d4e0a8302e28147c0f920ff103a981d440ef2077303bb819e40b060697051682a5418820af5023f812f400260f0d01a08246c13ae07c107db82c420027067d035a81a240ea20753022d82034021a0f3d0477823cc0092104b037c83a2a001f101f03ae81d6c0ea6075100578202401c202a301ce8003c0026081b03bf8099c0d26079303d381dc41f02046302338320a04cf075303a8802bc101200e100098206c0b92077f0007819ec1e220679066b80e74203e02a307538087c0fda046303d183e1409560565013381d9c0f160401033e8108c0d6a07ce8133c1d4c0ea20013040d8407c001e067b010f81fb40f4600af040481dfc01c205c90231812ac006a039d0151809941d4e0e6f04d9819d420020099005181a5c0fde0ffb03404004e203e000f033d800b4006a075303a8802bc10120f11007080e74054602650133809d400260727010f81fb404d6076d03b781e8c0f2e079d034681a2c05e6031502de816cc0d2e069900d880754141e082f037a82bea05e7075303a882024073a03d7078f836941c69026b83a881d4c203e000f033d8004c043e07ed0057820241e220679066b80384073a02a30135809d405e60ea703ad81de40ee60761021b81d9c0f16067d035a8136c1f0a08f5044f8028c0d0208130406832e419e6011104b2824d60d16040f07ff82296035e0482844fc1d440ea607ed075381a1c0ee60775033c81ddc0cee077905ae82bac11aa0f8702348159408020429065c4136e0ea6075100578202405e6027500708407c0546000f033d8004c043e07ed021b81e2c0cfa06b503b3800d41e220679066b809941d4e068703b981dd40eee067703bc82d7415d605bd034b8383c01860681026d823541f0e0469060383ce4080207cf865c823d209b7075303a8802bc101200e102e480bcc04ea101f01518003c0cf60013010f81fb4086e07670788819e419ae06f5044f824ea086f075303a882024073a0e6f033a802640dea00a303f781a04086e05c9049d83a5c1ff1043783a981d4410120e6f033a81bd40e4e0ea703958204c101a012301da80ecc076e0699041083ae40602024100f380b6c0703046304524048e0ea60751040480f5c15ae077f06f881a5a0027101f0007819ec005a003503a981d44015e0809007080e740546026b0133809d41d4e067303ba81a4c0f2605c5000981fb41e9607a5033a83e041506051f004c8028c1f520965022981f240fde0681041181f6c1f6e0553034c82f7404e204e502ab81f040f7e082101c0824d41bd50013807081d4c0ea200af040481a4c0b8a0793080f8003c0cf600350788819e419ae039d01358099409b6012303b681e94002607a103458042c169a0f1f081b83ce40d02068f005180492024704db0391803840ea607510057820240d2605c503c9819e4001e067b066b80e74203e02a30135809d404de026d075383e041506051f074b8412c0f920525033a802640dea00a303f781a041f6e0553034c810dc04e2012302728138c1d2105538753819e4113a07b1058e414961d2e075303a883d2c08ae0461041184124101904db807081d4c0ea200af040481a4c0b8a07930007819ec073a101f0151809ac04ea0ea7034381dcc0eea067903bb819dc0ef20b5d0575820740f36098307c082a0c0a3e0699074b8259409ba04e30138823541e9604570411834bc1bd5027183a981d440cf20099037a8028c0fde068107db82cb416220697025e80bec1062068a8007c1d4c0ea200af040480384073a101f0151809ac04ea026d013180bcc0d3e078f001c8003c0d120845024881c8c15b20bbf033a81bd403420b0f01388302c086e043b034b80bec1d65043b834983a9c1506075303a88207409c605c5028f81a240cf20a4107bb812ec098e0bc906ba81494101a0f9702278325c1bd50437875381a4c0b8a051f03b981d4c0ea20775033c81a2418c2069f051f80bec123e09e707bb8131c0d160d75008582034206e0e268138c003c0d1200af00708407c0546075303a882024073a0039024881e3c108a0bbf033a806840dea077303ba819e418c2026f013183a9c123a05b3013881a4c1506098303f583de409b604eb027081a340d7a027303478153c0ad60f2903d8837cc003a0b1103f780c740f9e038581da80e1204e701cd052e409c601c2075303a8802bc1012091d02d98407c0546039d001c8003c161e0689024881e3c108a0bbf033a8068405e60263013582b640ee60775033c8318404e60275013883a9c086e0e51021d83e5c1136044902a981a0c1046000d0651410ee0ea607510404816cc0cea06f5021a83ca4101a0df3067b81fbc123e0ffd029a82e12086f075303a8824740b660689033a806840dea077303ba819e418c20ea7064b815ac086a0f290406811ac1be60cf7021b810ec0fde091f05c180ed40a5e0b88864bc1a240ea6075102248325a161f0689024881d4c0ea2080903c782114177e067500d080bcc04c6026b056c809d41d4e0f8105878302c123a05b302b38153c192f07c3069e4302e0d1201a1037a81c8c0ee6075303a881dd40cf20c610135809d404da03010687837e41fce012900858043c1ffe0def034b42efe0ef60ade8587c1d4c0ea2080903c783e040ee60775033c831841d4e0b0f036d81dec0cea01dd048e816cc0aca05670794815441be90b0f83a981d441012078f07c081dcc0eea0679063083a9c0eba075b03b883904132206f500ee824740b660add02b281a0c1e520df280eec1bd40eba075303a881d8406020d0f06fc8207403ba0418856cc1dcc0ea6075103ba819e40d120c61040481e3c1d4e077f02e483bd41c8203d7037a8068412ca0f8102b28159c1e520df303f782b740ab203b70724815740aae06990411834bc06020e2d016d425960eba075303a881d8420960499040e81054083207bf06ec41246108a077303a981d440eea06790344831841012078f0135809c405e60ea703ae81d841036077f02e483bd4136603d702ce8221c12ca0e97022d83cf40921) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68903a881d4c1f02045b0406804340eb6075d03b88119c19060f3d03b9831e408a20ea705418147c0f920ff103ba81de40eee067d035a802bc095e059f034c8311c197a041306ce8138c07820821037c8038411de026707c883c7c002600c503404099e1352068a8070c3a9c0cf20023078681a0406820fb701b782c440f6203688057c19f40d26) (ReplayFast.packedGroup 1 0x31608ce0675074b83a9c0b8a051f01ea8031412f2039f01d3833c4099a069701d681a2c037a01810135c1adc01c3071d009d403160d26079302e280f5407ae))))
def a2 : List (Nat × Nat) := [(7,0xb8822c072005), (9,0x2000f907083641900b0056022c0e006c01e0090010005), (87,0x7c83841ba0d0064030417e0bd05c02b015208b03c01c0050005), (98,0xf907883841b20d406803201820b8058028011607803801800aa0490220100050005), (112,0xa603300d805c026812408800c), (145,0x5802000be05c02dc16a0b004581c40aa040), (238,0x5801c00d0063022c0fe0710308160092019), (307,0x1b80d4068032011604c), (309,0xa603300d805c0268124088005), (312,0xb004001e20ed07503981c00b804581fc0f006102c00e4052019), (313,0xa703380dc06102b813c09200e), (377,0x9704b02000f90580280116071027813408003901800a404c024), (448,0x10007c83a01c20c905c02dc0f0077), (450,0x7f83d81820b805b82c812c036), (541,0xa603f41f20e006c83401900c105c02c0116078038018409c006), (584,0x5c41f20c805c02a41160780300100050005), (658,0x5201f20f106c830413208b0278124010005), (681,0x1fe0f907903c41de0ed05c02dc116078), (1103,0x8003e41a00c105c022c1100780240114030005), (1106,0x7e03801ba0da06a02700c2055), (1178,0x7003681a80d0065031013808c04581840aa04c), (1202,0xa403e41c20d9068022c0c2005), (1388,0x5f829011807c83841a00c805c02a41160780308100050005), (1503,0x1a00c10580264116028), (1541,0x2e20e0068032011607f0388184032005), (1611,0x1f20f706c832018e08b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56502278208c039a103700fc823cc03d209c90001806c401ea068104d68247a0a570691037a81a240342068b008581adc0ee6075303a881dd40cf20c61029883ca40d2e08eb04798239c03620a8e8229c0bec073a002703b4804bc0d2607a5034481e840d16010b035b81dcc0ea6075103ba819e418c207a7034881b7c0eda05c503c98407c05460ea7023083d440aca0697029d814dc0362068104f882da411d608e7033e83a240fc20b710266800e40fea03d704c48246c08470caf04eb40bee073a002703b4804bc0d2607a5034481e840d16010b035b81dcc0ea6075103ba819e418c2079b034681e9c0d2206df03b681714203e02a3075381a1c0eee067703bc82d7415d6080d00cd806a403c608d5017d80c7c0aca0fe30407814fc152502fb834381dcc0eea067903bb819dc0ef20b5d057581d44004e06df034981e940f4e07a1034481a440d16079b034681d4c18c2039d03b4804bc03c608d500d48066c021606b703b6817140f26045702928208c03f2012d047980734105e000900f4803d40d0206d5078f4078e0352019b008581adc0dea000501fd823cc11ce0a8b0699404be203e0ea70019819ec1e1a09968013c1a4c0b8a079301ce8407c05460ea703a981d441f020a83028f81f24025e06db03b281dfc0ef6067500f18009c0d160abb025e81a5c022e018f85908160a022f075103a98350c0d120691074b819e4089e043504118120c1f2e01cd008b82c6c163e0699066e81a0c05f6000d04394009e0ea2075306a181a240cea069103e483a5c0f260ff102e280e74203e02a3033c8042c004e080d0227810d410460483021d83e5c039a011700fc8063c0f7a01e900d88247c09760b2d058f8153407eb0cef03414009e0d12010b03a881d4c1a860691074b81e4c1fe201a900138113c10460483021d80734117100278348806a40cea000503448042c0d6e075103a98350c0f920e9702e281e4c073a101f015183a9c0cf2046b0224815ac0f620027058e82c440d3207c1027181a3403aa03fb0019835ac0cf50027800280e741d4e07510294814ac0d020a9300518009c132e067a80f1c04bc0efe069103b281b6c203e02a3034981e4c073a0f81074b83a9c15060ff102e281d4c0ea20f85022981174101a0423040e837ac130603f5034c83ae40b0606b7038f8078a0b07075103a9820340d22075b03bc81dcc0ec209348211c1d440ea6101f015181a4c0f26039d07c081174101a04530411804bc0efe0691036d83a5c1fe205c5075381c64039a0423048e83de40d7a0583034582aec19e20697033e806ac0d6a06f9047e807a20b07075303a88407c0546069303c980e741f0204530411804bc0efe069100e681c6408ba080d02e283e140eca06db074b83fc41d4e06b700f1c06a407f601e90019807b403fe067b04568078c132d042383a981d44203e02a3034981e4c073a0f8102298208c025e077f0348807340e32045d0406817141f0a0765036d83a5c1fe20ea70211819ec132e0f0d02c181adc07f5058383a881d4c101a0691034983a9c0eb6077903b981d840d160abb067881a5c0cfa0859051581ad4081e0cb904754108e0ea60751080f80a8c0d26079301ce83e0408a60823009781dfc0d2201cd038c81174101a05c507c281dec0cea06db075382a0c0a3e07c9074b83fc40cf200390788800d4013200a303f781a041f6e018301fd81a2c157604bd034b82c44035602fb027283ba4104103fb80d48044411d601e880c1c1adc0d6a0fc68097c407c0546069303c980e741f020e97075382a0c1fe205c503ae81d6c0ea6075103b8804bc0eb2046307a580fec08a6067b0348819d41bd60823001a81bd4014e0099005181c6407ae03d503f781a04076a039f01d982b6c0d32067d041081a5c0d6a02fb0595404be0eb6075d034981e4c0ee2101f015180e741f020e97075382a0c1fe205c503a981d440d12018303488350c0846067b064183c44006a002d022b811841046080d0086810ec02ca01f900978120c022e01cd02bf833b40cfe0f79027881a6414ba06bf0361823cc1f160db682bfc1a240d260793075381d4c0ea209830502813bc0d32082106a281af407ae0cbd00324136e0f7e0d2e8241c1d4c0ea208230344820741bd604e30697410ee0ea6075104118350c0d1210370094837b41039042380c181a440eb6075d034981e4c0ee2101f015180e741f020e97075382a0c1fe205c503a981d441d460991037a8108c0d06009500478003407ae03d5034080e840d2e043b026d8203408d60483000282b1c003a017705c24136e0ea2075306a181a24089e043507cb8325c09b60dea8241c1a2c0ef207730241826a209b70691074b81d4c0ea2044902cd8208c0d3209cb008b8073419ba0870821dc1a440d120e9703ad81d4c0ea2076100d5806c40372080d03458103c089e043500878208c1f2e0c9702cd833741bd60ca300c7840da08470183034881d6c0eba069303c981dc4132206f507518407c0072075103a98350c0d120ea70541817140a3e07c9015180e741f020ff1034f819e4160604db0078803d4013e0681066183edc084601fb033e81ad411fa06bd040e810ec09c60697058882bd4097a0e86826dc1a440dea075103a98350c0d120e9702e281e4c203e0ea701eb80f5415ba06990257815ac086a0f2902bf8203408d60697008680bec158e08148257c1f241d4e0679058f80ddc0f6a034080c1c1a240eb6075d034981e4c0ee2101f015180e741f020e970753817140a3e0a8307f8819cc0eea075303a881dcc08ce0451022d83cf40cea0c7906418208c101a003903ed8043408fe00c504b28127c0e4606f50095805fc03f2026706f9800740d6e01a903f783c7402e20add034b8060c15560698823fc1f241d4e075303a8819e4012a009f03f781a041f6e0383058881ed40f62034107cb810de06e6036881c1c155c0f82056b01c180d5c06810423834983a9c0cf20323066c80eb60f8203408062c1a240ea20753034981e4c1f02045b0406804340189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf70340819f4064e0705017d82dc4028a01fb04b48013403d201e5007680e8c0e1601d100e380c2c159d02fb83a981d440cf201b100da8247c1a26097d03e8830fa004f039d080f80a8c1d4e077503a981d440ee60679034981714004e06df03b481e940f4e07a103cd81a240d22068b0346831840d6e010b009780bec08a6067500d081bd40a56) (ReplayFast.packedGroup 1 0x453821a80e74203e02a307cb8009c043e067b03c7826140f8a0ea704cb81d4c0ea2044f04118116c1e1601a1037a81c840d6e067103b1800040006))))
def a3 : List (Nat × Nat) := [(19,0x1f20c104581c0072005), (98,0x1f20e106803201820b8050022c0f00700300100050005), (139,0x2000f907883bc1d40e407003641aa0d006402e011607d03c00e4040019), (151,0x30417008b04400e404a005), (193,0x1e20b0054022c01a005), (199,0xe407003501a00c8045821810804c), (241,0x1c00cc06402100c2055028013c09a0490120064010005), (381,0x4001f20f707303901820b504581840ba04d), (449,0x2000f907783a01ce0b805b82d41600a904b01e006c028), (470,0x7783a01ce0b805802a4148028), (506,0x2ac0d605b022c0ec05e02b812408c019), (509,0x1c008403081780b0055028013404802000a0030010005), (529,0x4001f20ef07403601820bf058029c1440a004301e0080026), (539,0xf707a02e016e0b50538290128034), (541,0x2900ef07003581a00c80458160088008), (553,0x8003e41b20d506603041160880308134092039012006402a005), (575,0x4001f20ef07682e01600a904b025011607802080e4050019), (577,0x7883bc1c00d6068032011604e), (599,0x3e41ee0ef07682fc1700b705802a4116028), (621,0x3bc1ac0c806382180ae049), (661,0x7c83d41c00d506603201160500278090032005), (703,0x25c100077833c1900c105c028011607002c015c0a004f02200c004c008), (705,0x1c00d4068031011604c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x655078581cbc0276053d012c81d0c11d608f30472823bc11da066d046a81dec05e5066d83a881d4c101a01a9075381bd4033a0f1900f2812940cda05648179c0e7407ae075103a982034035207210179839040f9e079d03cf8378c0d1102f383a981d44006a002d010f80bcc0fda081d03cb839ba0f9f0ea7033981d440cf60ae304cb82614138e0a0683a1c009c073a101f015181a1c0ee60775033c81ddc0cee077905ae82bac0ea20f3907c2800140d1208d5010f81dec105a067b05718281c1309072f808881adc004e101f015183a9c0d0e077303ba819e40eee067703bc82d7415d6075100a28239c1f0a0005000481a2411aa0681010f81dec0d7e067b05718358a0a7b002700078053c0d320655078581d440ea6008d04068044403520721035b80e740d0e077303ba819e40eee067703bc82d7415d6053d009d823ac04b2000506ff80f520cab072103a981d440dba079303c581e140cfa082101188287a0a7b0699018081c84073a0f0b009d80964136603d5036d81dec1da60f7f00f24096601e20253834c80c040e42075303a8819540ca607ce80a7c1d440ea6008d04068044403520027039081adc073a101f01518053c01ea030b012980964123e087104778239c0a7a0f75009d83a5c1526053507cb8065c0b2b059501eec224c07b9019782c38102c0b11014f83a881d4c011a080d0088806a4004e0721035b80e74203e02a300078065c123e08710475823bc11e6053d025283a5c03ca0a7d036d83dd4029e06f706d84053e0ea207530406806a41d2e0111035b823ac0e4208f30252807940db608e7009d8053c0f2606550401414f60ea20753040683a9c0aca0567029a8153c1fa2082280a7c1adc0ea207530406804440e4201a904738050411ca08eb080f81a1c0cee0761074b814f4152607390417829f402e2072f013081d2c0e86073d00a7821fe12220c888438c009c073a101f015183a9c0d0e077303ba819e40eee067703bc82d7415d6067303a981d441f0a0005000481a2411aa0681010f81dec13560533033d82b8c1046089b03c78261417da09cd0341414f60ea20f3d047981292032f075103a980234101a011100d481adc073a101f07538065c0cea06f500ce80014152608eb047982ae4106204a5825282592032f075103a980234101a011100d481adc004e039d080f80a8c1d4e077b07aa8065c0d02053d054983ce41f0a000503448087c0cf60ae303c7826141ac60f350503819f408ce0a9901ef80e841a55053d83a981d44203e02a30753826ac1046077b008881adc004e039d033981dd41572053f02348226c0d120683010f819ec15c6078f04c28358c139a06bf05f6823ba032f028105bb40236004e072101ce8407c05460ea703a981d44032e046107a881a5c061601b10115821c40aca0567029d814f40d0208b9043f824741356055103418023c011a0f06845cc1dec0d6e101f03a881e4c1e960689010f8042c177e0ae303d0827c411ce0de0843fc1a040d2e077b00078407c112a067f047a81e140d06008b0046801c407aa0ae3054a827c410fd0871801383a9c203e02a301ce8065c1ea20697011580c2c0e42000f03a981d440b8a05b3034c8225411ea06830438819ec0132008d010f81a04180e07ec8438c1714001e002707538407c0546039d00cb83d440d2e022b0390816cc0d320895033f817240362030b023081dec0d6e075303a881d541b1208b9049d820740f2a079703448042c10e20de1018f83ce411cd093b84c781b54141d08b9880f8003c004e072102e283a9c0546039d00cb83d440d2e030b02d981a6404560895047a811840ef606b703a981d4403fa08b9018f8376c1e7208eb008583cc40fda0a1b060980fc40d1a098f011f824d60d8a0158845cc407c001e00270390817141d4e02a301ce8065c1ea206970185816cc0d32022b044a823d40d0605c900d8811840d6e075303a881de40ee6001104388023c11d607ed05bf81a040222011302408114e0a76042b818c810aa032f0027039081adc073a101f01518003c1d4e075303a8819d40dea045303f681174117205c502e480c540b7a05b3034b81a640362022b044a83b4c0cfe01fb03c2823d40d06008f004c81a040cf6053b03ac815a4032e083d035682042032f01ed034b806c40cea06f5035b81d440ef2077304758044402260f3106f98065c1fd2068f02408289a11eb067f03c282c0c1b3e067b0121800d404c108b983a881d4c08a607ed022e819d40dea0027039081adc073a101f01518003c1d4e056502b383e1410260531034081a5c013e00a30047806c40456067b03f781e3c0eb2072b051d8154416060985041181a64195e089500e781dfc13a601e90089823aa08a70675037a8009c0e4206b701ce8407c0546000f075381d44021601a10229821c40aca0531079481a5c11d608e70185806c403d6083106f0807840efe0cfe8438c407c043e067b03c783c2c0342010b037a81c840d6e075303a8817140b92031502de816cc0d2e06990418807ec11d60de106fb81f860cfa070503e7c0984131e0243040e81e541c95045380138407c043e067b03c783c2c0cea01a1008581bd40e4206b701518003c0ea60751022d815341bee067d03828114c0b8a031502de816cc04c20697034c8090c047e0831040e8392c03f6079506f04114e00060681080f8009c043e067b06fb81d4c0ea2044f041181174086a078f00d08042c0dea039d015183e5c192e045303b281da40d7e01f10096838ac206e0e51048e41afe0cfa070504b4803b41e3d0453822e810d4073a101f015183e5c192e0027010f819ec1bee067d03828000c0d020f3903a981d44089e082303c780684021606f5039083a9c0eba0761033c8265c130a045301938246c0f8a02fb035f807c403f20969081b803b40746081d01b580f740f2a0d3f01b98275a0d7f075303a88113c1046045b01ce838ac03d201e5048e8073401ea0e5103b68373a0a9b0435033a83a9c0ea6075104758238c1c560df3048e8226c0fdd) (ReplayFast.packedGroup 2 0x50004823540d02077b07c381a24043e067b072082b8c130a012505f682734104502f3811581a64022201a9039081adc0ea6075104758239c1276013b040e81e541c960243013081b541da60d5903444053e0ea20753004682034022201a9001381c840d6e039d080f80a8c001e068703b981dd40cf20777033b81de416ba0aeb00a781a640602))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39d00078407c0d0e077303ba819e40eee067703bc82d7415d6067303a981d44011a080d00a7817140b92031502de816cc0d2e06990115822540caa08f5034180bcc1e72) (ReplayFast.packedGroup 0 0x53e11ea0e728046c009c0e42))))
def a4 : List (Nat × Nat) := [(70,0xf9060822c0c204d01c8090010005), (167,0x5c02c20f0060826011608003f81c40d806902c014007202e0100064028008), (203,0x8003f41f40f406682f00f804d), (297,0x5c01fc0cd060822c0e206c0308134082030), (300,0x5c01fc0cd060822c0e206c0308134082039), (494,0x2000c105f02f0170040), (533,0x7a03701b00d506202d4132054), (553,0x7c83701b00d506202d4132054), (594,0x5201f20e106c822c0c2005), (678,0x7c83641aa0c104c022c0f007102c011004802000a0030010005), (714,0x8003fc1f60f706082f0170040), (810,0xb8030416208b03f81c40c204d), (863,0x12c08003e41820b505802b014008b0388134072024), (929,0x2000f906082c011605502000e402a005), (1008,0x2e00fe078038019a0ac045821810808003f81c40d8050), (1087,0x19407203501980c805a027012c084022), (1116,0x1e20d806082e013208b03e81c40c204d01a8090010005), (1146,0x170078030416e08b04001fc0e206c034814007202e), (1178,0xa703380dc05e028013c08c031), (1181,0x5c02c00f007002000fe07103601840b804f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39d03a981d4400da081b02e483a9c004a046702b283c4c1e9e008d03bf81adc004e00110473801fc002a021f005181fb4122a068103d1824ac08020539020382eb2002b075303a8801b41036008d00128119c1e2606b707a78004411ce08f3000a8005c073a05c9080f80a8c1d4e0567001383c3c0efe0721033c819ec15c60e4103c782d3c130a079f03cc81a240252091b03e2804fc0d1a0a2300a682b34120a0683063e81c14011e0a00803fc0e740ea60751040d8172405460ea702338159c0aca0f0f03bf81c8415360531029d804ec0d2e0681078b8023c013e00a303b481dbc0fde082d033d80ddc1309002583a981d4400da081b02e480e74203e02a30753819d4004a010b00888044c0fda080d03d18118c0802081303ac81a040146067a8012c407c0546039d03a981d4400da081b02e4819d4030a008d03bf8009c1d4e067303b981ddc01e2069700128116c08c604510406820940d12021f033d81e3c02f20cb5014083e5c0d020a71033e82ab402da0f0d01a080da4123607c501b981f4c19820683063e801fc012a0f4080bcc009c203e075303a8801b41036046303448081404220697022d82034037a0451041183a5c0546039d02e4806141e1e008d039081adc0d0e067703b082a4c1e32012f0169805fc030207690825804a402820119072881a6405f2095f04ff80b22004b00f1034b8407c0546039d03a981d4400da081b02e4819d4030a008d03bf81adc1d4e0565065a80094030208e70019804bc1e2a067b03b481d9c1e1a0f1701a083c640a7602588012c03c40d2e101f015180e740ea6075100368206c0b920ea702b2832d40cea0185001383c3c011a077f039081adc02f20a2d009d826340f3e040702058203404f6002503b381e3c025e067b07e88087c0d1e09b503f6400960cfa075103a9820340d2e101f015180e7400da081b02e483a9c0aca0cb502b380614004e0f0f004681dfc155a016d0019800941e2a067b01a0827d4123607c5007a80be41f7a03d7048e80ee418f9027b880f80a8c073a075303a8801b4103605c900c2802340efe06b703c5809ec0cf60f11001a8029c01460f26813dc1e2c0ea2075304068206c011a077f03af81d6c1f660a93078680d140692002301cf81a0202f3101f015180e740ea6075100368206c0b92067500c281dfc004e0ea70495812ac02f2068903b481dbc043e067b04038261404b3068100478027c1e350185875383ca41e7a056480bcc407c004e006d03a981d441036077f02e4824ac0d12021f033d81e3c01e2069701ce819f4155a07050102808440cea0f0f004681c840d6e02a30753819dc0eea0aeb033c81dcc18c608bf046081a1c0ce6077903bb805b4025e0f0d001181da40682068102558246c1d2e045b022882034104a082300de8050402f2004b03a3809641c120185065a823241f2e0369046280dcc0fa60cc1058981c4410ad025983a881d4c1036045b04068407c0efe05c9049581a24040a0211034b81a1c0cee07610169805fc2096081d045d81a6405f2095f04ff80b12030b0e0900b8809ec0e620c6480bcc1d440ea6045b0406806f408a20823074b81a240cea008d02e481dfc00a601790096805c42096012900c282074003a0ab10436405b60cfa0705035b81d4411de0f468078c19d4004e0f0f03a981d4400da081b0046817240efe0721035b80e74203e02a3075383be40e5e080d0002823cc11ca08ef04738238c125a092b007881a24037a0811010f83bdc0cae067b04b9825e40f1e06bf0340403c60ea60751040d817240efe02a3049581a24043e067b03c781a240e42008d033a81724073a075103a98247c1dee0129075383be40efe067303ba81d740ec2014f06f981fbc159a0823051181f6c206e011903cc803c4082d014f836a81bcc1eea09b28078c19ec0ea2067303a9820340cea077304128247c073a001d06f9806140fde016d0581814d40dfe0f7501ea811fc0b09008d834381dcc0eea067903bb819dc0ef20b5d057581d4c0ea20cc507848235200db06b7001380e74203e02a3000783a9c0d0e077303ba819e40eee067703bc82d7415d6075303a8801b40d9e06d106628335c18c206a10352823540cf607ed078481e3c1e960e6f023481e5c1f0e0f0b03ce81a34011a091f02de83d44138a080e8046c1c840ea607510185806c41022098f00fd824741eaa01e48036c009c0e4206b701ce8003c203e0ea703a981d440cf2008d001981aac0d5e0f4f0097819ec0cea076503b383c340eb206f5078580d040d12091b01028068405e6072f034b8053c0616091d00788096415ba03d7054e81a0c186609d70410837cc1c76006d043340966004e0721004680e74025e076707858407c0066067b03ac81a24040a000f035583d3c0cea01a1017981cbc0d2e030b03a981d440d6e06af078683a9c0682091b00a78247401e201b1015183d6c0ca604a500a48204201e3069700d883d3c0cea101f0019819ec0eb2068900d081bd40eca06af035581cec0d6e0687033b81d8410620e7507af80b5403f600f10076804a4028208fd016180b14029a074904ff4053e036207670785819d40eb2068900d080bcc0ed20765039080e7405460301029e8053c04b20663073a414f6060201b1033a81a2403420f0b037a81c840a7a068306f9804ac028601ed0094804ec03d606650716414f6060201b1078581c841d4e075303a882c0c159a08950411819ac039e0925040840966060201b10785819d40d1201a1017981bd40e42039d015183a9c0ea60751029e8097c106201ed00ff807ec03f208fd06f9804ec0282012900a681fbc04b2081d0725832bc07ae0ab10227810ea0e5f101f0019819ec1e1a039d009781d9c0eca0f4f033a80a8c1d4e075f03ad81d4c0ea20a19001181a0415b60a7f0336c02540d05053d818083c2c0e42075f03ad81d4c0ea2014f048f828640e0a026104c783b52029f0301033a81bd40e42014e8179c19d40dea072102e281724062a05bd02d981a5c0d32014f844a8053c1061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x773064983e1c0886080f06ed80d8406f203da8008c009c073a101f015183a9c0ea6075103b9801b41036077f02e48009408ce056502b380044002e021f033d82b8c0fe2031f05db81fcc1bb60f3901b181104101e042704304005e0ea60751040d8119c0b92077f075381fb4122a0f8703d1824ac080204270203800560f6e0bac8008c407c0546) (ReplayFast.packedGroup 1 0x25834c8208c0d2e0fd101ed80be405760d66800bc24540ea2075303f6817241d4e046702b3815940efe))))
def a5 : List (Nat × Nat) := [(8,0x1f20c10458134072005), (10,0xf506a033018a084), (11,0xf9070835018e0c105c02641160780240100030014), (18,0x2fc10007f03f01ac0d406082f01700a0045821810807603a01c40dc055022010007a02400a0030010005), (70,0x708304116009), (167,0x12c07e83e41c20c105c02c01160710268090042019), (182,0x15808b038813408803c0120050010005), (194,0x10007c838417008b03c006402a005), (822,0xb60458104072019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6210038818a4112a098f02f5819fc11ea0bd1038281c24065a05f5063b8254c0bce067d0300839e4024a04570192818141e72080f030e8175405de0b11025c825ac20060a0b003b8275c152a06150319815a40bfe05fb003e401c6002e069102d981a640022068b034381dcc0eea067903bb819dc0ef20b5d05758407c001e039d0013800340b8a05bd00d0823540ef60039072081e540d1a01d50310808fc0c5a075103c780a4c0d0209b904908175c13220985048d817840c22079d03448181c0bb605f306c0818f40c82063f031880c2c0c860f0d02ef8178c0c4a060b02fc80a8c0c720ea7031381d7c0bca0761030481d4c045e022d03158179c0cfa100301d380f3c078a05fb0300817fc00e207c10281839e41116034f0302817d40d060c7702f58254c024a0457079c8203c1416061d02ea8185400ee063302b4801f605220445021f818d40c2e061302e983fac07ce0602803bc10a4084e08788038c009c045e078f01168400c078a03cf033e80e9c001a032501138407c0022068b034381dcc0eea067903bb819dc0ef20b5d05758003c073a001702e2816f40b6601a1046a81dec00720e4103ce81a24040a021103a880a4c0d0209b9049081e540d1a099104c28246c0d320d81078680a8c1d4e075f03a981d841dba096b035e802b400e2037d063b8049408ae0f39040780bbc162205550196815a410d60cb5003e801da05df05490169c149c0ad100ad8343819dc0ea60751033c81fbc015a032f05d48243a0343068b03c780a4c0d02069906c081a4406160039039383a9c0d0e067703af81d4c0ea20761033c81bd4011e07ef058181bfc112a0241039b808bc045a022700c0819f40ed2079d03ca80c94130a088b034481a341236032f0102806840d7a0d0f00ea8140c05e201f304b1825ac12920b11064781cd412190293834c81a440616072703a981d44064600e703f040036203e003903c78009c002e06910393800440d16039d01518003c1d4e075303a88265c0682076503b481ac413220ae303ac8246c0dea068900d0800340b8a031502de816cc0d2e069900c08063c0526022f044a823d40fde008f06f981a041e520027000881a2c002e101f001c80e741d4e099703b481ac413220759034880a8c0f1e034103b281d441236000d018a816f40d2e05b3034c8063c052605c50344806840dea0ae303938003c01ce0895047a81a0c011e0df3079c837dc06ca067d01e281c141dba02bb812180982052706910344806840dea072700958050c03da0a590687837bc1fce03e70094409ee034206f500028356404b301ed06f94063e0d2e075303a881de40ee6080d042c8099a0303069703a981d440ef2077306e28307410b2080c8073c08bc045a0da28006c1a240d2206f503c780e741d4e077503ae81d4c0ea2077903b0806040aca0f9702248325c1046018f03408003401ce00f5004a81fbc16060cc301958226c03e606990433824f41479000d81ce8063c0d02075303a88208c0f8a069100d081bd40e4e075d033c80f5c15b60377068b81a5c0d0609d7034c833740616000d072582f6c10e9018f83a981d44011e009f044781fba03030ea703a981d4400da0681004781fbc00fe009f021a832ba00ff075303a88160c0f6e0b208036c1d4c0ea2053b029c8063a002f001103458009c073a101f015183a9c0ce6075303a881dcc0cf2077f02e4802340f3e0017033a8061400da067b03c783c8c0d120fb107e0801fc08b6045104068099c104a0823023a811dc0d2e0181034180254011e09b301eb81a04152a0c9b033e81c141b0e0193078680d04123609d7012c832d401e20e09017c805fc123a104b071d409660d02068303a981d4410460f9701b480a4c0f8a07d3068b8158203030011034581e7c0efe006d033d81e3c1e46007f022d8099c08ea0697023b81d440ce6075304068005c0cea07730412817240d120fc107d88407c0546039d00c280234004e000f075382c0c1f7a06ff00c0803b4013e00f10340829c41f2e067d06c38064c1e1a043701a0406060cf6078f058181bfc0d16079f03bf83c8c04ce0475034b83ef41c92047703a881d4c101a068907d881c94011a05c90753826cc07ae0a95007883e5c06ee034107868060413ea0261014081a0414e20ae900c9c1ad416bd018183a88361c1bf601798192819f201e3069703a881d4c101a0cb504fa808bc1bf607b70730401fe004e077f0036819ec0f1e0f23034481c94002e0675000881a2c0f3e05c901ce8407c0546000f075381d4c0ea2077303bb819e40aca056703e6801fc14f20dc50298814ec0a6e06970340837ec0616008f004f81fbc13660b0307248155c188206ff06348098200ff101f015180e740b920ea702b28005c0cea006d033d81dfc0f1e0011034583c8c0d120fc103cf83ec4004e072500c2802340ea6075104068099c08ea0477034b832d402d602ef00bb805fc0252007f047283c34068200f1034783834159a0683004a82b641366088701eb403c6073a05c907538159c0f8a06890392802340252056503e681dfc0eba075303a881d84206e0119040e8383408320e51020b8122c0d32024301478158412f600e70657401fe0b920ea702b38407c0efe078f079181a24040a0211033a80614011a0687033b819c40ec6075303a881b240d66001d06f981fbc16060acd0446815741f7a0823034c82504030e0c448036c407c0546039d02e48005c0cea0185000881a2c0f3e008d03bf8009c1d4e075303a883c44006a021f005380264014607ed03f781a0408c60e05080a82b34111a0d8d04ba8159410460699034b819f40a7e0193011680be40d6a00250549833cc0ece0aad068f400960f3e01ab023b812aa002f0011034581e7c011a05c903bf8009c073a101f015183a9c0eba075303a883d3c08ce0e4102b28159c006a021f03f68245408060b7f06d483dc41c0a0bd903c2833cc0cfa0821035a8361c1bbe08ef04708012401da0017004c8028c0fde068106c282b340aba0d8d029f80e8c0049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101f001c8178c0f1e07270312800440d16060b01ce817e405460639000783a9c0c4e075f02f281a1c0ee60775033c81ddc0cee077905ae81d840c120aeb03a981d440b8a05bd02d9818c40c7e0d81032081a640c7a029302f981a04034205db046a826440ef60e4104c281e740f2a09b9048d8181c0d1206110346824840bc2023f00ea8175c0c5a) (ReplayFast.packedGroup 0 0x71800b81a4406160643000683c340bbe))))
def a6 : List (Nat × Nat) := [(6,0x3e41820a9052022c072005), (11,0x1f20e1060822c072005), (18,0x8003841b00cd05001f40ba055), (54,0x7c83d41c00d006402d411604c), (56,0x10107c830415208b03e81c4072005), (59,0x3d41d80d5066832812a04c), (63,0x3d41c00d4068032011604c), (115,0x16a0b004581f40e206d), (120,0x3f01f20f506a034019008b04001c40b80580260110078014), (188,0xe5054829411602c), (192,0x1f80ec070034011604c), (199,0x3f01c00d4068032011604c), (201,0x2b010806c02200f006002d0120050010005), (208,0xb803f81f80f007003041700a9052822c0fa0710348130072019), (300,0xb082600b00370100064028008), (317,0x38013008003e81840aa04901b8064010005), (329,0xb803f81e00e006682d41600a9052822c0fa071), (349,0x17007803bc10007f03881b00a0030), (361,0x7c83d81e60e806c0354170078), (375,0x7c83cc1d00d806b8354170078)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x990051806ac19ee0cb901f081fbc0d02080b047583edc196a06b507cb819f40aae0dbe8047c01cc0d2e002700088005c0d16075103a98407c001a067b010f81fb40f3a0181011781a4406160035039380e740546000f0753815940ace0cb503d881f34011e053b04068160c03560cb9005681bd4033a080a8056c1d440ea607ed034381dcc0eea067903bb819dc0ef20b5d0575823540ef60e6f048a83d2c180207850130824841042024106e882472011f075103a981fb41d4e068703b981dd40cf20777033b81de416ba0aeb03408151401460b7f046a401ce0022068b03a881d4c203e00270006819ec043e07ed03ce80e7405460ea703b9816f41cb60f850039811a40aca053303408203c01460f868039c16f4073a075303a881dcc0cea0c79005380264014607ef0340814cc07420f9701b5801c606e203dc8006c009c002e06910393800440d16039d080f80a8c001e0ea703a981d440cf2078f0006801c4123e05bd07ef81c1400e606a1035683ce41f0a0f7b034080c9c138a053301d0821441d2e036b022481f4c1046008f06e3808d4096a04c3058882c6c1f2a07c5034c8287c1ca5008f8344816f40d22079504d681a3401e600f5017c401ce0022068b03c781d440ea60071048f83f7c0d6a05bd000683c34073a101f015183a9c0eea0773033c8023c18c202f30479801cc0f7207bb02b283e5c1ffe0e97022481e740f2a0823081b81a3200e700ed03a881dcc0ea60775033c800440d16078f00388247c1fbe06b5004783184001a0f0d017982394015a0027080f80814042205bd015183a9c0d0e067703bc81ddc18fe097d04e2814cc07420851023c811f41d2e0589040682a4c02e207d1003981d2c050a0805039982c6c0ae602b1034c403b60ea2077303a981dd40cf20011034581e3c00e2091f07ef81ad4011e0c61000683c3405e608eb00568009c0e0a05bd000b81a44203e02a3075381ed4046a0c85025a8064c138a0851058d803b41d2e0449034c82b6c10460301836d82a8205e70011034581e3c0ea2075300388247c1fbe05bd000683c34004e039d080f80a8c0ec2067900868043c101a0fff0298811e40ed20f97043c826140f8a07b50642812d419f20d128056c00440d16078f03a881d4c00e2091f07ef81ad4011e07610268802b4021a0e328056c003406460681000881a2c0ea2075300388247c09a203a5019281dcc0eea067903c783f7c0d6a008f0630816f41e1a101f001c8005c004e039d04768238c015a0dc703b681da40f2a097901ef826140d1a008b048d806861b4a07ee8056c1dcc0ea6075103ba819e418c2068b03c783f7c0b7a069101ce80a8c1d4e079d0093839bc0eb20e5b0324839340b06067506f98261413fa03ff03f780ddc0acd008f83a881d4c00e2091f000881a2c0fda079d072d82034002e069103c7839bc0cea019d00068160c0f760cb9080f8009c073a075904c2839341fe205bd0786800e40e4e02a30753819e411d608e306f981fbc17a206ff048281af4103a0a17041182a84123a055101da83ff4171200f5068a401c6001a0f0d03c78005c0022068b001380e740eba075b03a981d4400e2008f01918039c0cfa06b5005682034034202f303f681e740eb20ff102c181dc4197208eb06f840bce0cfa0705035a81dd40ea6075103b9819e418c2010d00c9823ac1be20aac80d0c1d440ea600ad04068009c001a008f0191819f40e0a06b503c78039c00e20f0d000b81a44203e02a307c281d0c0d1200ed00798066c009201f1067b402b6004e000d004780c8c0cfa0705035a81e3c01ce0071000b81a4406160f0d0393800440d16039d080f80a8c1d4e077503ae81d4c0ea2077303b0819e41026053b0344815941f2e0c61074b81184089e0c97033a8208c0dea00ad03568068405e6076d070d80be61a6e10368179c1dcc0ea6075103ba819e40d120c61033e82004155a0795002481a340503012d081b406860d2206f503b981d4c0ea20775033c81a2418c2067d03b281da4155a004900f8804b414b209c907f3804a2015b001703488407c0546039d003883a9c011e053b02b2811840cea06f5040983e5c192e0e9703b981d4c0ea20775033c81a2418c20027000680c8c0cfa0705035a81e3c01ce030b078681c9c0022068b000781534015a076503b480cd41f86029301308363c1ca100ad800881a2c203e02a3001380e7400e20ea70047814ec0aca0461000683c340646067d035a8005c0d220675037a81dcc0ea6075103ba819e410260689063083a5c0a9a03e702278208c1f2e070503c78039c0616003903938003c0eb6076104c28246c015a076d0207811ec1bc601ed00f8837cc009207ef007680e8c06ee03dc8056c1f140d2206f503b981d4c0ea20775033c831840646067d038281ad4064e078f007380c2c0e4e068b07e1820040526026103ca8345c163604f7034682cac1db9008f81ce81a1c0ee60775033c81ddc0cee077905ae82bac0ea6075103408023c1e7200030004823541322080d03bd827b2011f068100138005c0d22030b0393800440d16075303a881dcc011e080d0407806ac050200ad037a806741016010d065c81fb40f3a05828056c1d440ea6080d00388009c002e0691018581e3c0e4e039d080f81a1c0ee60775033c81ddc0cee077905ae82bac11aa099107c381dec130a031f03448281c1d2e010d01eb803cc102d008f8340801c4001a0f0d03c78005c0022068b001380e74203e02a3000783a9c0d0e077303ba819e40eee067703bc82d7415d6075103b0802b4086a0527029b814c40ace0c7f01138023c11aa099103bd82614063e07c506df801da011f039d03a981d44011e0e3d00d04089e0d1607a1026480602015b007100138005c0d22030b03c781c9c073a101f015183a9c0d0e0677033881d8c0ea6075102b283e5c1d2e04610227811740cea0823034481bd4011e0211010281fbc1606089b02ae83a3c0d3202f105778073c114602af015580ab4109e093f00db801f60d660ca68038c01c4004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf03a981d44004e001103458005c0d22000d033d800d4043e07ed03ce801cc0d2e01810185808bc01460f8500474028e0d22072702e2816cc04c20699004cc090c1d61008f80138005c0d220073034b80c2c0022068b03a881d4c203e000d033d8087c0fda079d00c083c440cf20cd7039380e740546008f074b811a408ba067504068160c0dea) (ReplayFast.packedGroup 0 0x8c12e40f9204b304c7819f41c9606b503be80094202e0fd08006c407c0546))))
def a7 : List (Nat × Nat) := [(6,0xf9060822c072005), (8,0x5c02000fe07683ac1b00d406803341920b804c822c10808003f81f40e8071036015c0aa0440180090010005), (56,0x8003dc1820bc05c02dc166040), (62,0x1c008003081700b005001e0074028005), (76,0x3f81c00d004581fc0e206f), (81,0x5c02020f9070034018208b04001c40d8030), (208,0x12e06082fc10c084038813c06c026), (275,0x1f80f107002b411604c), (320,0x9683200b00570278124088008), (380,0x38019008003081600ae04f0248110040008), (384,0xb0038014207f03881840b0057)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f3004f805f4130a034103b481d641e1a0689002481c94020601f100968388c1986091d0825839241d42026080bec1a140de6067d011680c340d6a0e970384819ec1d4e075303a880cac104202b102998214415920551041181a641c42024107118040c02fa01f70174801241c56097f035581abc101a02b7015e805aa0563075103a9819ec06560821034281bcc0cfa022d018681ad40e12077303bb80ebc05620f9702a880dcc0d32036d071183c340fed02b1834281bcc0cf2075303a8833140cfa022d018681ad41d2e0709033d83a9c0eba075b021a814fc1e52080d00df81dc4067206df0786801240326010304808044401f606bd003082b8404c101bf83a881d4c101a076903ac81a24021a09f500de806fc04cd0189805683a5c001a06850384800440cf60ef1080f80a8c1d4e075303a8819e40f120323040380d040ed206b104c882b8c0eb20e9b004f802540d1207ef07db80cbc06560821015881a5c061a00e700c48229c01f6091d065b815440ad60435029f814e41e52080d059082c44021a0dd504fa806f41cc102b18191814cc0752085101b980db2031302e900fb804c401fe0689039283a5c1d4e075d03a981d440ec2030d066182b341bb20f3d08258116c1c920823072880074103a080d034c81064021a0e210245804a40312097a8056c00340d0a07090008819ec1de2101f015183a9c0ea6075102b28159c1d9200ad033a81bcc013e0095034081fbc138a053f029d815440ab20697040681a641046030d07118040c03ee02cf06838206c04220243033e81e24100e00e703b480b0c050b01bf02554090e0d2e030d0741830dc004a068a8108c19ec1d4e076503b58201c01ce0339033e83c34128500ad8008819ec203e02a3000681a141d920ef107538159c0aca070903aa802b40d0600950045802240d0209c5040381a5c0cfa030d035a808b4033a06db03b580ce41e1a07f7007d406760cf60755075381dd40ea60751060080c7c12420c7701b1815540672033d03c183732015b0011033d81d54203e02a3000681a141d920ef107538159c0aca000f034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea20c1102a8815740ab20821034c8208c04820303005681a04013e019d04f882754063e037b040780cf4130a05370102c1e241665019d834281a6401b206db03be8229c0d220115817482b2a01eb075303a8808ac045e0e61060e837140f6e058102a2402b60d0a0ea702b3815440d32030303a881d4c0cf607550608820840482055904118155c0aca07cd0384819e4138a0807029f814ec0a72069706c0819f4101a0b110116802b401ea0895036b81c840e4e0725045381a2c103607ed00be81df4202e002506798382201eb067d035a819ec0eaa068506bd8315c0db60f0d0076c1fdc114d00ad83af81d840dbe0261028d8145c12d50011800681a141de2101f015183a9c0d0e077303ba819e40eee067703bc82d7415d6075303a88024c014e009d03f7823540d02001100568087c0fda091502348204c0aca0567029c8155c0ab20bad05c98208a015b000d0342802740d02068703b981dd40cf20777033b81de416ba0aeb0053823540ea60751004981fbc203e0039077880a8c1d4e06930056803b4123e101d02998119c113a06910079c0c140d3100ad8349800440d16000d0342802740d02068703b981dd40cf20777033b81de416ba0aeb0053823540ea60751004981fbc203e0033001a83bc405460ea7005681df408ce0d8d03d3815940d2e0d9b065a83c5c0f1a0c3b033e402b60022068b000681a14013a068107788407c0546075303a88024c0fde0fb7034381dcc0eea067903bb819dc0ef20b5d05758029c11aa0cd7075381a440e3e00ad034b806c401e6056502b3832d40a76053902ab8203416220111061c835fa01e7068b0348806c40e3e06f7035b83a9c0ea60751074b811a408ae0f45041881a24104602f900fd807c4103a013b077681e6c19bd00ad800681a140d2206f7000881a2c013a0681034381dcc0eea067903bb819dc0ef20b5d05758029c11aa075303a88024c0fde101f001c8335c1de202a3075381d740ec2101d029983a5c08d2045707a283e5c113a0689064b8208c05f20699040e824f40f3604188008c00340d0a009d034081a1c0ee60775033c81ddc0cee077905ae82bac014e08d503a981d44012607ef080f800e419ae0ef1015183a9c0eba076100088247c203a0931029983a5c08ce0469022b820341f2e069103448325c10460551037b8087c021a0699034980c14127a07a1017c828f20023000d0342802740d020ef1080f80a8c0ea60751004981fbc1f6e068703b981dd40cf20777033b81de416ba0aeb00538235400660035001c8003c1d4e075f03ad81d84002200ed00568087c0fda091505bf81e7408d2080d02008159c203a040301f0815440aba055702ac81a641b020b110411825ac162e04110121813e4104200d9007a81a440e4e06f70696803ca01eb069903ce81df4004a04ad039381bdc01e70191075c82aca01db0ea703a981d44061e02fd040d8362c123900ad83a981d44001a0685004e81a04014e069300078407c05460ef1001a800cc012607ef034381dcc0eea067903bb819dc0ef20b5d05758235400220ea703d08147c0ece076b070b8208c0f0e08210678819f40d6a0989001c8335c015a046706c6815941846031f060f832d4004a0f39061d83f44022a0e608056c1d4c0ea20823034381dcc0eea067903bb819dc0ef20b5d0575823540d0a0ef1075381a440dee008f023481594203a0c23065a8060403220d2a8047c1a440ea60751041181a241a86048300ca82caa00230fb7034283a9c0cf200110349833c40f4204c30265812f409660fcf058881ad40176055700248159c192a01f1074b8119c08d2069100c7801ce0dee00178187820c20023075303a8819e419ae101f07538087c2026022f03f6824540f3a0b7f0234810040806080d02b3832e407c207c3055c815440ab20b11034c800441045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17d80c4802b40022000d034283bc40ea60751015b8025402fa07ee815bc19f4045a06b50384819ec1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d4411aa099102338118408ae033903488203410460f0d037b80ac615460e1880bec06240cfa022d000681a14061a06b5005681c240022067b07788407c0546000f075381d4c0ea2) (ReplayFast.packedGroup 1 0xbf60e4e0a1f01308247404920245040e81bdc082a084300fb807c405e70bcb007d40af608c60ddf034481c9404c1))))
def a8 : List (Nat × Nat) := [(8,0x2000f904580e4052005), (11,0xb003800fa06102c0134082020), (57,0x5801c007d030816009a041), (71,0xf107783801ac0d0064022c1000300178080018008), (86,0x4001f20d804581c4072005), (118,0xc005602000fe06c02080f006002f016809004000c), (121,0xfe04582040c2041), (122,0xf5079034016808b03e81d00e206d), (138,0x14107f02000fe07603701840ae03e), (190,0x4001f20b5058028011607d03880f0072005), (196,0x10007c82d415a08b03880f0072005), (206,0x7c83dc1ea0d805c02d816a0a004c822c050018), (223,0xfc06a02a411608904001f40e806c02c00f0028005), (258,0xe405a02c41520a5051021006a005), (264,0x4b01700b5050822c0fa07101e00c0050005), (289,0x17c08003f01c20d8050022c0e807102a810407802d), (322,0x10007083601a00a003e81800ba055), (344,0x1c00ac03e81c40d806102b8154078030016809004000c), (347,0xf906c82e01600ac04581f40e204101e00a0030005), (350,0xb803e41e00e106c834011608003881b006002f), (377,0x1700a004b01e00c005602000e206c028010407803001780b404000c), (382,0xb803c01a00ca06002b011c08604202000e206c030816008203c01800bc05a00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe30762805f41c4607030182c368c200d017d80088170c0d2205b9034b800340b5e05c7000e81a240d0a067b07128038c0a220ef1080f80a8c1d8a018100d881dcc0ea6075103ba819e418c206f7034c81a1c0eee067703bc82d7415d601f706ac83e74141e080d046a82644103a0483062b81fd409da04e307868246c18fa0b4b079c8347201c7077303a981d440eea0679063081a140d2206f7034c83b840dfa0fcb074a83a32003b06b7035a8089c0cf90011800681a141de2101f015183a9c0ea607510008819ec003a069300718066c033a069100be80c14061e091d048f82d9c1dfd019d834981e4410be0ec506464066e1d4e0567033d81a4c0f22075303a8819e4115a07a5048d81f141b360d99063e405f60d22000d034283bc4203e02a307538038c0ace05650008819ec003a069303c881d4c0ea2068900ce805f403360195040681a3c0a7605590765405f60ee6075303a881dd40cf20689063081a440dee067b034981e4402fa0823017c805fa033b0693075381d6c0ec2010f008581a2c0f42040d00c3c3b140a41017d834883bc41d4e056702b2819ec0d0e077303ba819e40eee067703bc82d7415d6075303a8815640d0600950045823541322068106be82064138a053b029f806741afe0b21034b81db41a5605828071c00440cf6001d034981e44001a068507788407c05460ea703a981d441d2e103900be81a441a8600e3037b8061c061a068f022b8113c089206750406815ac013e00050340814cc0a7e0815034b40c360d22077303a981d440eea06790344831840d26075d03b080be4103a017f03cd80c0e087a0283821c81062030f000d0342805f40d2206f7000e81a4c0022067b081c81a240f220ef1080f80a8c1d4e075b03a981d440ec2010d00878042c101a068b023081e841576040d0259812f40cea0521008b81a5a02ff0693075381d4c0ea2081d03cd8120c0a41017d8008819ec003a069303c8800340d0a0ef1080f80a8c0ce6077503a981d440ee6085f023383cf408b604510646819d418f2082303ed811fa01c7077303a981d440eea06790344831840d260791075381a441a860305018782474123e0edf0593840f414820a2300bf81a2c015b010b0094400760022067b000681a141de2101f0753802b401c60681000e81d940ed60eb704038261406720689033e80c9c0e4a017d034880c4c0231017d83b981d4c0ea20775033c800341d6e06890630819ec1d4e0685077881d940ed60339078681db40db6075d03b083cf408b60d4d024b82034012a010d03f782f44150a032f035e837641479011983b981d4c0ea20775033c83adc0d120c6103b681b6c1d2e075d03b081a4418ea0461022b820341642082300868160c05f201a9040e8079403f20129021d803ae023204168071c02b41d2e0011033d800340d0a0ef1080f80a8c1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d44013e008b046a8264408ce046902308115c0d22068906a182034104606f7018983184021a0009040b80be4123e081d0040815ac0506052f040582c8403520de702c1402060d220313037b819ec0ea60751075382f440fde055101818019e01b20698800ec02b41d2e000d034281c240022067b07788407c0546069f075381a1c0ee60775033c81ddc0cee077905ae82bac0ea6075100be803ac00f600e9007183894123e0533042880eac08920823000e81a440e4e01870127835c41d9a0585035a808c4008a0047041a81a2c03ca047900f98203403120099073080cf40d060cb903b381e0c012a082100338235400d606c10040823ac18ee0bec80c4c1a440eea075303a881dcc0cf2079d03ca81a240d1a0c61008680be2030f075303a88112410460e97033d800340d0a0ef100078407c1d4e067900c381da40ede033904c28246c0f8a0303078680dfc03120a01063e40c0e0d22067b075381d4c0ea207ef05e8815440aba069905508073e039e024103ef406260d6a0769034881d4c0ea20449041183a5c001a0685077881a7c0d0e077303ba819e40eee067703bc82d7415d60673004a80dfc139a08d5042080c8408d2080d079c81a24021a0c61017c8239c103a079506ba4061e0d22072703a981d4408920823074b81c240d0e077303ba819e40eee067703bc82d7415d6075d03b0802640d060095046a811a41af60d89064b8098410420249012282d120133069102a8815740d320aa100e780bc4013202da800ec1d4c0ea204490411814cc1d2e000d034283bc40eba077303b0819e408ce0463079e8116c0cea0689064b831e4101a0cc5004a81c9411320365008681fbc0cfa0f0d02a8815740d6a069904718238411e6001d0825804a4103a018703cc8222405b5017d805683a5c001a06850384800440cf60ef1080f80a8c001e0ea703a981d440312067d035a805f4123e085102248208c0606030d01a280c8c15be0801074d819d40d620759004a81a240fde072502a8815740d320e210711803fc0206013100fb80ba400920cc3035581abc1c920a4d000e40c8e0ea6075102248208c0cfa06b5074b81a140e12067b075381da406720f0d0024804b406460799082581a32064701f1008181a140e12075303a881a440dee0aa1019140d160ea60751041181ad40d0a0709033d8407c0d3e0ea703ba81dcc0cf2025506b8808c40d160dc9034881bdc067a076903ce81e540d12068d063082724165601f7049782f42067b067b056f820041b8a0759023540c361d2e068503848407c0d3e075303a881dbc0f220783041080c3404aa0d8706b8808c40d220c1d037b820d403ca01f7071180c8e125e0e3d048e40c0e0ea60751018980c0c1036091d023381544062b066d033a40c360ea6075102248208c1d2e0685038481d740ec202bd034881c9c0dee0a1f065480984123a081d012481544082a06830185c210c05fb01f70497405f60312067d035a802b41d2e000d034281c240022067b000781d740ea6075103b080c34045a017d03b781e440f060821015e80bf40d21) (ReplayFast.packedGroup 2 0xec5021d8042c03010313834883a9c0ea6075106ac83a3c1b86080c8187c1a5c046e069100d881a141d260693000e81bdc1d4e067703b181d44114e00fb033f8034418aa068d050780b5403e208eb065280b140e9202ad0582405f60d12001102e1816e4003a000d034281a440dee069702d781a640b8e0ef1080f80a8c0ee60777033d81e441c4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6810189823f403f2003902d781a641de20ea703b0838e41b86082302ab824f41a5e0321077081af41c290321834481a440ea607510411806540ee60775033c831840a22) (ReplayFast.packedGroup 0 0xc86013a))))
def a9 : List (Nat × Nat) := [(8,0x10007c822c072005), (14,0x1f80f1070022c01a005), (51,0xfe045810407e02f), (64,0x7c83dc1c00b804582200e205802b810406c028), (76,0x7c83dc1c00d005b822c10007102c015c07c020), (86,0x14806401600a004d0248118010005), (113,0x1fc0f1077038018008b040012407800c), (117,0xee068033c19408e02b8138092047), (140,0x1f20e407003641800a104582000a0005), (190,0x7c83c41b00c804580e4050005), (191,0x8003801ac0c8058022c0e004e), (195,0x4001e20ed07403601a00b8058022c0f0070), (196,0x1c00d1066822c10005802b8154040005), (205,0x10007c83601920b804581e00e0028), (206,0x7c83841b00b8054822c0f0070), (231,0x2c20fe04001fc0ec071030815c07c02f), (321,0xd906b834019e0ca06302380ae04e), (382,0xb0830010004101e00dc060020), (385,0x6c835c1a00cf06502380ae04e), (386,0xfc07603001740b004e022c07802c), (389,0xff06f833c18008003081600a004101e00dc060020), (390,0x8003801b20c8058022c10007002c015c088020), (391,0x5001f80ec070030016008b04001fc0e006603201340880300168090010005), (393,0x16007c83801b00b705a826411608003e81e0092020), (394,0xb604c022c082039), (400,0x4041f80f907883801b40d806a83201800b704f026411608604202000fa078034814009204101c80c005202000c0030010005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd706308077e0e7e011b83a682b4a0167075303a881e240f02067b0410800b411550063800680044006a00d1034280c5c001e075303a881a5c00c6068b005981dac0ede0767008d808bc03be069102e681c9c0ac60223033d83384012600a7010981a040fde02ad870b81a3a044701f100fb81a140e12075303a8838940f120783007d819f4104206b505e54084e006a06910393800340d0a0011018b83bc4203e02a3075381a1c0ee60775033c81ddc0cee077905ae82bac0ea6075100538087c11aa07ed05bf811a4063e080d02b483ce419e601ab00c8832d4101501df834b800d40236022f005981d9c0ede076b00fb80034002200d1034280c5c0e120ef1080f80a8c001e0ea7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea2046d02d8840ac0d32067b06708263c19ae003300538087c1dca08d5061181fb4202e0cf3047581b340d6a089506ca4046e0166076703b781dac00c606970100807fc03ee000d034280044006a0317038483bc4203e02a3075381a1c0ee60775033c81ddc0cee077905ae82bac0ce6075303a88398403020c1d06e2832e408da05b10249828b4101a102b034c819ec19c2009300538087c0d0207ef046a8324c0fda0e1705cf8405c1242040304118077c02360e09053280a3c1da100b3803181a2c0d2e01f7000680044006a00d1034280c5c0e12000f03a981d44016602190749808b401f60cb7076e80364123a05b10348806040e4e07950130809140d1900b3803181a2c0d2e01f900fb8003400220035006881a14062e070907788407c0546000f075381dd40eba075303a881dcc0ec206790117802cc0cf60e25007d8388c196e091d076e816c40ac60691039380984048a0061040e81e54082e0ee504118084c18c20d3b00ca823f40d6a06a9033e804a4097204cf01fc80ff407d60b1101698160a0427067b034b807c405aa0ea703a981d440fda0759041e82004101a02078108828c40d0100b3834b800d4045e01ff016a80034002200d1034280c5c0e120ef1080f80a8c001e0ea7034381dcc0eea067903bb819dc0ef20b5d057581d7c0eb6075303a88024c014e009d010f8081c042607ef046a81a040fda091505bf811a41b520c4d03ce82034204605cd03938100c08020cf300d58208c0ac602ad013081ecc03220569065a814a4186e02c30164805cc0cfa00b303a0805a402ce04b9061a82204056a0b1101ab8163400f707c701c34018e0d2e01fb016a8003400220035006881a14062e0709080f80a8c001e0ea7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea206b70390808ac04c2007b03488173400c601b102b180c1404460093005380274043e07ef046a81a040fda091502348408c1b8608230406804440322013b00c48102408010223839e81a5c05aa01f7034283a9c0d0e067703ba81d4c0ea20773033c819ec1c4a02c5007d80b0c0e820cb7039c81d241dba091300308088c18c208fc8182c08ac0e4201f100fb81a140e12075303a880c140cf60e2503c481e0c01f6067d05e582082060b076703b781dac1de202a3075381a1c0ee60775033c81ddc0cee077905ae82bac0ea6075100498029c013a021f03f7823540d0207ed070b811a40ad204010610814e408120bac803dc00d404560721035b807c403ee000d0008803440d0a031703848407c0546000f0236816c420560699033d822541d32067f03c083c0200c7000d034280044006a031703908003c0e1200d1034b808ac04c206b700f8807dc1de2101f0151817340ac603050187823f400c6067f03c181e041dd5006383b78158c0d0a0317038483bc405460ea7034381dcc0eea067903bb819dc0ef20b5d057581d7c0eba075303a881d84048a081d0728810540b1e00610031803ec00f60e25005d803040d02067b063d8294c012600a7010f825dc0fde08d503f6811a42021030f838481d4c0ea20679066b81a8c0cf60e2503c483d1a060b06970348806c404560721035b807c405aa01f7034281c241d4e02190749830dc01f60cb5065b815a41dba0e9700308016416de06a3002840ab60eba075303a881d84143e098f02c981644103a0edd03b78105201a30685018b8407c0a3a025d02d7814540b86051902dc8392c0d320ee1019181a4403020697000e807540dee00d10624400d60022000d034281a1c0ee60775033c81ddc0cee077905ae82bac0ea607510349816bc0b8605b902e381a640d220697037b80074006a0e9701068144c0a22050b00c083a4c106201f700fc808640e060e23033d8335c014e08d502348115c1e8a043a810cc1a5c0d0a0e9303b981ddc0609020d834281a440dee0699077080c8c021a00d100bec1b7c0e320e4a8086c1a440d320a3f041882b841c9500358349800440b8605b9000e800340d0a0691037b81a5c0b5e069902e383a9c0ea60751008681e941d720035077080c8c1c9607190068841141aae0c4900718332c101a068b0358820f201a30685037e81d4c0ea2067900fb823f4114e0cd70773400d60022069302e181a44021a07a502d781a641d7205b9000e800340d0a06f7034b8171c1de2101f015183a9c0d0e077303ba819e40eee067703bc82d7415d6067103b181d7c0ea60751028983b1403020e930763806c41892067b0670807dc05aa01f1001a800cc012600a703408229c01f607ef046a8368c196e00db0068808dc194a0dfd016280144196a02af0156815a41922037b0483830c4000e0ae48086c1a4c002205c302dc80074001a0685034881bdc0d2e05af034c8171c1de2101f015181a1c0ee60775033c81ddc0cee077905ae82bac0ea6075103448350c18c2017d001a800cc012600a7004e80834043207ef046a81a04062601f7047e80c84101a010d01918144c0a220ec500c780c3c1b45032383a981d441dc206bd077140c86002205c302dc800740ee6075303a881dd40cf206890630800340d0a0691037b8350c203e017d001a80a8c0b8e0697004981fbc0d0e0777033b81de416ba0aeb005380c8411a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101f01518003c0d3e068703b981dd40cf20777033b81de416ba0aeb03ad81d4c0ea2076103b581dbc0ece0e4b04c7808fc0e6e0d710059819f40d6a023105ca83ffc14da0dc5065c820d40426067f03c1819ec19ae003300538087c11d608d503f683ce41ed90213834881a6403aa0ea70343819dc0eea075303a881dcc0cf200d9077480b6c05ba) (ReplayFast.packedGroup 0 0x22381788003401a20685018b81c241de2))))
def a10 : List (Nat × Nat) := [(26,0xf904581c0072005), (49,0xb083f01f20ee04580e4040005), (61,0x7b039c18e0be05c02dc164036), (89,0x12e05882b411607f034813c082039), (104,0x4041f20f1060022c0e2005), (134,0x2c00fe07883b81c008b04001f40b0020), (141,0x7401ec0f007703501a40cc0640240108050022), (190,0x1fc0ee070022c0c2051), (239,0x3a00f607803b81a80d20640240108050022), (259,0xbe04b01f80b8050822c10007d03881b00c205501e00c0050005), (262,0x1fc0f1077038018008b04001f40b000c), (265,0x2fc0fe070022c10007803701a80d206402e014009e04101800bc04000c), (268,0x1f80ec06002c011602c), (273,0x16109704041fc0fd07c83b81c00b104581fc0e206102800e4040005), (342,0x7c82dc16a0a004582200ac018), (401,0x3f81e20ee070030011600f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x685018b81c240b6205a7034881a5c0e4e02610116808bc024e076f010c402ce04920ff28031c003400220035006881a14062e0709000783a9c0eba075303a881d8400c600e5034881c9c0dee00b302d381a5c02c200fb03b781d9c024e026101228207404aa0ee5020a8203410460d410421831241d2e0195034581fe40fd90127834b808ac045e0180807dc0584002200b302d381a5c0ac6000d0342803940d2206f7001a81c9c00c600d1018b81c241de2101f01518003c1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d44044600390712803ec0d0203b1004f8022c11aa099103f780ce4130a032f07868049c048a02610116808bc2005012783488407c0eea075d03a981d440ee60761033c8207404aa080d015a83184024e0d3f03b681e540d160de1035b8042c13de08e68093c049c1bc902b583a881d4c04aa080d040e81a441d4e075d03f682dfc1bca0ba303458208c031b018d0624409560ea60751040e81a440eba0d59070c81fb41746068e807dc1a5c0d0a0e25037b81c9c0e120ea7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea200e701308091403320339040383c340cfa06b500248040c059a00fb003082404198a08d5015b815a41b860f9e8111c1a140d2206f7039381c2405460ea7034381dcc0eea067903bb819dc0ef20b5d057581d740ea60751033d83384014e021f0340823540fda00e706f2811a404c20dc3012282034103a0ba30514406660ea60751040e81d740ec2076904c881d641dca041503448208c0332084280b0c0044016605a7034b800340d0a00e5034881bdc00c60035018b81c241de2101f075381a1c0ee60775033c81ddc0cee077905ae82bac0cfe0121076e8367c077e0683004a8024c011608d5033d82b8c0d020e25019c8280c1e1a00e70403803ec0d6a07f68090c1a140d2206f7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea2076b03b381e0c0cf60ce100498029c043e068103f7823540fda0e1706f2811a41b7100b3800681a1401ca0691037b8018c00220035018b81a1c0ee60775033c81ddc0cee077905ae82bac0ea60751034c802cc0cfe0f0103c181dac0ede0767033d833841c9600a70340828fc1aae08d5008ec3a5c183e080c8059c1a64001a0685007281a440dee003503938018c002200d1018b81c24001e101f03ba81d4c0ea20773033c8287c023a00b3035a808c40d16079d03ca81a240d1a0c6100ea828fc02420a808059c04740ed200b3034f80034002200350068803940d0a031702e681d4c0e12069103938003c0d320a1f06b88151c0dee006307788407c05460ea7034381dcc0eea067903bb819dc0ef20b5d057581d7c0eb6075103b0819f420060a1906d1815d40d02096b06708027c011609850192823540fde032f0588826e40636054b0411815a41d2e0aa0808ec02cc0d3e000d0008800d401a200e5034280c5c0b9a0753038481a440e4e000f034c8287c1ae20241037b8018c203e077503af81d6c0ea20773033c8392c03aa06bd051f8355c141e0e970406837140d6e0231009c828441b4608a7066581a0402c60c61067082e1c02c207ed008e829520167069f000680044006a00d1007281a14062e05cd03a981c240d220727000781a64143e0d71037b8018c203e0751033c81dbc1c9606bd06ab820341b8a06b70118819f40f1200b3033d8335c11fd00e983ad81d4c0ea2076102bd815f40456022d053681dbc200500e5800680044006a00d1080f80a8c001e05bb02d881a5c01ca02b5007480954044610088074c1a640d2e0685018b81c240eba075b03a981d440ec2098f044a820740dbe072103928105c082a00e9034581fb40926049b020780fdc13ed02b5801a800440b620699007280904001a0685006c816ec0d2e046d006880c5c0e12101f01518003c1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d440ed6076f03b3803a40f120781033d8338419ae002d00198024c014e021f034081fbc11aa07ed02008307c184a07e3065c8203410460f39015a80ae4112a06cd036382f7a057302b9015f80b04203502b5834381dcc0eea067903bb819dc0ef20b5d0575800340d0a000f080f80a8c006a0011018b803440b7605b1007281dbc01d20789033d8029c11aa046d03b581d9c0ea60751004981fbc0fc60f39067081a04183e0c250411820341d4e021f03f68100419720033066b81a64048200d9034b81c240ce6075b03b080ad404c2022b0117829b409260a2d05cf84064016608a70364823b2056b06cd036b8237c114d00e9834c809040d0a00d9034b81c24203e0ea70343819dc0eba075303a881d840cfa06b50116802ec131e0895040e83b940dae0725020a8208c114e048b008180b3c05d20b010707801241326096f039d82b4a01cb001102dd81a5c0b62046d000681a14006a070907788407c1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d440cfe0f0103c181e040ed6076f03b3819ec0cfa0cd700198024c014e021f035a808b4017607ef046a838dc0fda0401002481f8c19720f3904774018e001a0011001a803440d0a031703848003c203e0aeb0343819dc0eea075303a881de40ee60777033c80bc403e201f3003181b5c0dee06f3037881bb401d200e5040d8235c11b2046d02dd816c411b60697034c81a6c11860afd015a819fc1e02078303c08383c0cf502b5834b8088c0d32068703b981dd40cf20777033b81de416ba0aeb046a81a140ce6075303a8822541bbe022d080480b740cfa076704a6802cc173d0223834c81dbc0f3e0f0103458084e045608948031c0bc403ee000d0008800d401a20685018b81c24203e02a3000781a7c0eea075f03ad81d4c0ea20773033c8018c0b4e05bb034c81a440e4e022307808229c04820a1f039b835c4142206b50118808a40d16021303ce81e540d12068d063082a1a0427069103ad81d4c0ea207610725829b4106a02128111c00d40022006302dd81a440e4e05a7034c807cc0445) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68703b981dd40cf20777033b81de416ba0aeb03ad81d4c0ea207610116808ac045e067d0345808640f12078103cf81dac0ece067b06708208414da0e6105768335c005a003300498029c043e0681006c828b41972080d03f7823540fda0e17080b8208c05721019045381b240d860bde807dc1a14062e07090348817340e4e057700748098201cb) (ReplayFast.packedGroup 0 0xb0c02cc01ca00fb02dd81a640d0a0317038483bc4203e))))
def a11 : List (Nat × Nat) := [(49,0xf9077022c072005), (89,0x77822c0e206f), (114,0x17008083fc1f20f0060022c0e206e), (116,0x4041fa0ec04581f40e206d), (125,0x2e010107f03c01c00c004581f40e206e), (142,0x3e416a0a004c822c11008604201640a8018), (144,0xb003e41c00c005882bc11608003e81c40d2039), (147,0x1f80e0068022c0e206d), (176,0xb804041f20f0077830011607d03881b4072005), (198,0x16007002000fa06102c815c09a020), (204,0x5801fe0ee054822c112080030814009c020), (265,0xb803c00fe07d038814009a02f), (346,0xb003fc1dc0e004c822c10007d0388138090020), (348,0xfe06a02000fe07d03701b40ae05502200f807a014)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9004b802840e1208d505e881a0401b202410403800440cfa023501308263c0e420c2903938392c1dca0417020a800e41c0a0ab502328208c07da048b08178248414cd0033834c8407c001a0695001e819ec0ea20753010d81fb40eb2029f000783a9c0d0e077303ba819e40eee067703bc82d7415d600b300088143c0f9200330342827e4015600a9004b8028411aa07ef03408222c100e05050283819f4143607bf011a82f94131e046506f5400ce0166003d033d81d440ea6021b03f681d641d4e078f01cd839bc130a067503e08026c0a0e034f05e8400460d32101f000681a54007a067b03a881d4c043607ed03ac80a64053a029f015081a1c0ee60775033c81ddc0cee077905ae82bac0eb60761001981a2c14da0e6106e2832e413be00630348806040e4e0e4d075c820d403d2080b05fa80bc4000a001107328235200c7068b03a881d4c001a0695080f8086c0fda0e6104ef837141972075b03b0829b4007a067b03ac80a74053e02a1034381dcc0eea067903bb819dc0ef20b5d057582d8c00720477034b81a141c4a00ab0054823541dea101703c4838c413e90033880f800340d2a003d033d81d440ea6021b03f681d64053e000f0390800cc007206850693802ac01520709077a809840f120dae801cc1d740eb6078f04db400ce0e4206b7034c8407c001a0695001e819ec0ea20753010d81fb40eb20299014f80a841d4e0691072683ae41eba0bf50178807c40022080903c780e6c1e1e012f073783fc40cea009b005282f440d0206ff06b18368c005b0be70026400460d32067b075381d4c0ea20bc100558036417a1000d80078407c0d3e0ea7034381dcc0eea067903bb819dc0ef20b5d057581d4c0ea202a3000681a141de20011001a81c24062e00d10031802cc01ca069900168247c0b760547034881c9c0dee026106b88022c0ed6076f03b3800e40cf60cd700198024c014e021f03f7823540fda0c130234815a4063e00fb079c833840ab2068703b981dd40cf20777033b81de416ba0aeb046a81a440ea6075104118308c00d706b700c880fea0073008b03b781a7c0ea2075300168247c006a000d034280044062e006300598003c0e1200d102dd81a440e4e026106b88407c0e6e06f7007281a640d0e067703ad81d840072078903c1819f41042022901188036414da0835004a8371c1d720ed300fb80bc403e608a7016e80b6c008a074d039f801ac121600830557402560f5201188045c1a7c0ea2075300168247c006a000d034280044062e006300598003c0e1200d102dd81a440e4e026106b88151c01ca0ef1080f83a9c013a0689010f819ec023a008b04c88027c012a068103f78368c0522023101a08371c0f82032b008cc1eac0a0d008b808e8407c006a000d034280044062e0063000780344016600e503a881d4c005a091f02dd8151c0e1206910393809840d3e0d71004e81a24043e067b037b81a641de202a3075381d740eb6033904c281dc40f82029103408027c0116103f03f7807dc11160e8f0283815a40f5601188148c368c064e022b81188371a023b000f000680044006a00d10031802cc01ca069903428407c062e075103a9800b4123e05bb02a381c240d220727013081a7c1ae2009d03448087c0cf60e21037b83bc405460ea7034381dcc0eea067903bb819dc0ef20b5d057581db40ed20985011581a0c1e06009500458280c11aa0681011881a2c0f2a068d00ea8047405e20abf016d81a3c0522028f822b815a2023b068703b981dd40cf20777033b81de416ba0aeb046a81a440ea6075106ab80474147d022b80318407c006a000d034280044062e000f0068802cc01ca075103a9800b4123e05bb02a381c240d220727013081a7c1ae2009d03448087c0cf60ef103b4826140f820ea7019c83c340eda077303ba819e418c206f7034c81d7c0eb6088b028181e540d160c5b0118819f4129e0a1106d1815e41c46068100fb82d2c204e0f3900048208c101a0d550550402760d0a0691037b81a640e120ef1075381d7c0eb6075303a8808bc0456079703ce81a340d16023105088368c0d020ce1004e8022c1c46098505e881fbc020a032b012ac24641155022b8342808bc0eba075b011581dc2045f075703ac819d4045b00a7033d408ae0d220699075c81a140dee00b3038483bc405460ea703af81d6c0ea6075103b283adc0ad200fb0118828441b46068106708022c1c460e2103f780ba40447055d016d403ee0f7a0691034c83ae40dee0727005983bc41d4e075b03a981d440ec2068b07ff829b407c209df041a83b4c05e20089041180644157e00fb004082c5c02c3021f0201402260d32055902ad81a0c011202da807dc1a640ea60751033c80a3c157e02db03f780364163e04f9033f400b6001e000d0008800d401a200630059803940d320685018b81c241de20ea703a981d4401f6046d00b0809840dbe06d70390830a40e4e0725034581fb4005a019506d4819d4014e009f033d81a041c4a0f2307118040c0421019583b581d9c0806040102088252a005b000f000680044006a00d10031802cc01ca00fb034280c5c0e120161013081c840dbe075103a981c940fda1015061481b4c0d32098f07788407c0d0e077303ba819e40eee067703bc82d7415d6075d03ad81d8414da0e610249812841972041901fb81dc4005a067d005d806540cfe0783033d800cc014e0193046a83ce418190195833e800340d0a0011001a80c5c00c600b3000781c2401a20261036381b5c0d9a00e5034c83bc4203e0ea703a880364069608a7063d8040c020a00390024801941e1a0ece8016c1d6c0eba000f000680044006a00d10031802cc01ca00fb034280c5c0e120161013081b7c0ec2075303a881c8414da04a1073081c940fda0c29034c8263c0926041901fb81dc4202a0cb9070281b1c0da606cd07788407c0d0e077303ba819e40eee067703bc82d7415d6078903c0819ec1042002d00198029c01b208d500328405c11d9016180088003c001a003500688058400c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21b03f681d64053e02a1075381d740eb606990019800441012078f01cd800e41cde0ff103b881a441c960675036d81c9c147e009b005282f440d0206ff035e8201c11fa06b5033e4004600660699080f800340d2a003d033d81d440ea6021b03f681d640532029f000783a9c0d0e077303ba819e40eee067703bc82d7415d6075d03b08349c0156) (ReplayFast.packedGroup 0 0x19c16dc07b90011880f800340d2a003d033d81d440ea6))))
def a12 : List (Nat × Nat) := [(6,0x7c822c072005), (8,0x1fc0d004581c4072005), (22,0x16109602b00d805001f80c005e02d0120080018008), (25,0x3fc1e20c105f02f0170040), (28,0x1c20d006082a4116088), (49,0x7603841a008b0388130072005), (53,0xe004201840bc05702a814009a0240100050010005), (68,0x5f81fc0f907b835c1160800370178082039), (74,0x1fc0f0077839415c06e), (176,0xe806c03401920c604401c40d2029), (202,0x7783b41d00e106c034019e0cd06482c40c0048), (273,0x2fc0fe07c83dc16e08003f81b80bc03e), (277,0x7603901a00c804581c40da02d), (278,0xa80458104072019), (279,0xc90458224082039), (298,0x12e05702a414e08403f813c08202f), (327,0x7c83d81e80e806b82e0132078)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d033d81e441fe20bbf033a8026c0fde00a5034082c0c006606f5004f81adc0df200a9034c80a7415d60687033b81dd40ef2077303bb819e40d2e083100d880b5415e208fd05798235c0d720ddc8054c1d4c0ea20809034983a9c13060c09034681a5c0d7a0b6c804fc001c203e000d034a800f40cf6069303c881d4c0ea20d51040482efc0cea00a503408025c0dea0033004d81fbc1606039b07f880a7c05420ea7034582ba40d6a06f900498130c09920697004f802a413060d11056a81a340eca03a3035e804bc116d00a987538407c001a0695001e819ec000e069303c880a84053e075303a88354410120ff105df819d4013607ef0581800cc0dea00a5034081a2c15d206b5037c8024c09860697004f81484097a04b3033c81a641b020f9b07cc8207409c60b1100548261c117a080d063781a3a01530d81034c81a5c203e000d034a800f40cf60007034981e440ea6075106a882024177e0675004d81fbc160606f9035a81bd4006600a5034083fc4053a029f057581a1c0cee077503bc81dcc0eee0679016a80bc415e208fd046b81ae411b208db034d8230c15fa0aff057981a3c03560d3504064027e0b6e050b072582a1c02190093834983a9c01250097834983a9c00c60f9103458132c012707fb00c04018e0cfa04cd06d1401660d1604cb06e2400ce001a0695080f800f40cf60007034981e440ea6075106a882024177e0675005281a04013607ef01cd80a7c05420ea7033c81b340066071f038c81c8c0d16081d03f682ba41306075907d081a6400720d1b0403820641c9604dd07cd82c4400c60dc502658016200c7075103a9800cc0e4607ed0003800340d2a069306a8820241d4e0719040e8260c0d320eb9080f800f40cf60759001c80e6c0f220bbf033a802940d02071f034582ba41f4206cd07f880a74053e02a103ad81d84101a05830002832e415260bf70528834b200b3075103a981c8c0fda0759001c81c7c0d9a0681072d83eb40a5a069701b580e8c1f550033836c81b34203e000d034a800f40cf60007034981e440ea6075106a882024177e0675004d81fbc160600a5034080e6c053e0ea7033c8206c190e0ad1001c81ff40efe05cb03ac81a5c12ea0939028f81a240cfa03a303e481c740e2e0af5034582074097a04e30588800441cfe046f07dd8208c1e860f0d0512400460d2e101f000681a54007a067b014e80a7c0542075303a882034000a01be8003c407c001a0695001e819ec1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d44043607ed03ac8004400660d2700548235400b20801000381c8418520727038d81a2c10360e3b02328065400c5000783a981d44001a06950019802ac0d0e077303ba819e40eee067703bc82d7415d600a9046a8025c203e021b03f6800f40cf6005906178208c0142068105f4820340106075907538201c0cfa0bd103848349c00220203010780a64053e02a100078318c117e08c103ae81d84173a00a7034883934013e01f70100834c410ae0b13046282324000e0261065480924103a0e51020a80fb401250007880f800340d2a003d033d81d440ea6021b03f681d64001e029f00198349c0e1200ab07538025c17a200a103408201c0cfa00a7034883934010602a10008801640d0e077303ba819e40eee067703bc82d7415d600a9046a82fa4101a009f00fb834c403fe0b9d06178208c0d6a0203010780a740ce2076303ad81d84046202350345839841a5a0cb900b5805cc0d42000700b48059c18a608fc8053c1d441bbe0d92804fc1c240ea20d2703ad81d4c0ec201e5072b806a4035e0ed90536802cc013b0235013040166001a069500198020c203e003d033d81d440ea6021b03f681d641d4e00ab005081a04100e067d004b81fbc11160bd1034381dcc0eea067903bb819dc0ef20b5d0575802a411aa0709014f80a840db6076b03be80ce4130a0c4d0786824640e4e005900f3807941bca103103948247c119e08cb046382c54011608d7046c8236c0d3608c30469834c401620103008282e6a0117075303a8806cc035a0e5b04064016600660709080f800340d2a003d033d81d4c0156075107538086c0fda0759004b82f44001e00a103408201c0cfa029f0693819e40d0e077303ba81ddc0cee077905ae82bac015208d503b5831340e4e0b9d04c28246406720f0d03be81b6c0d6a0011014e80a840eb6076100ff8022c0d8206a103528016404c201270118808d40d160a6d073083714106a016b04ef401660d0e0777033b81dd415d6067903b98318c117e08c1014f81c24007a067b03a881d4c043607ed03ac83a9c015600a103408201c0cfa009705e88020c03ee0d31042b82c4c118a08c90100807c40fde077905ae802a411aa0203010780a640542075d03b08093c049202450026801241a460ee5040e8394400b20d3904118105407da0ed70049c35040316016900b383192011701f103a881d4c001a0695080f8086c0fda06790019802ac0d0e077303ba81ddc0cee077905ae82bac015208d503b5831340e4e003d033d81d641d4e0339078681b6c014206810403819f40d6a009705e881c241a4e029f0007823f401160fc501304022e0ea60751000681a54203e021b034381dcc0eea067903bb819dc0ef20b5d0575800cc015208d503f683a9c007a067b005581d64012e0bd1036d802840d020807033e81ad40ed60c4d039381c2411fa06bd040e8286c104606b9014f8020c03ee0d3100ff8003c1a4e0b9d019c83c340efa0203010780a740542067103b181d6c0ec201270118808d41ffe0e5b0345829b4197209df041a823ac02e6000704944020e0d0e077303ba819e40eee067703bc82d7415d600a9046a81dec1fb5003380088407c001a0695001e819ec0ea20753010d81fb40eb2029f01508003c1d4e075d03ad820240f1e039b0097800e41cde0ff103b881a440cea06db03938026c014a07ef05e881a04076a06ff0403830240cfa0697009381ad41bca08fd00f882b9c0422005b01d1800cc04c1) (ReplayFast.packedGroup 2 0x2ae0cea06f500198026c0fde0b03005281a0407360ff1014c80a7c05420ea703ae81d840cf206f9005481a641f32081d07258138c09ba04ef005580e840b820ac505918147c15ae0765059680edc025e035305fa80dac18860eb9079c810640d120d3b007dc042c13d500ab880f800340d2a02a1014f8001c0d260d5103a981d441012))
def a13 : List (Nat × Nat) := [(3,0xd004581c4072005), (8,0xfc06a022c11206c01e00e4032005), (25,0xd00458144072005), (44,0x1e20d5068022c0da04c), (49,0x1e20b5058022c0da02c), (65,0x1a00c104581e4082039), (69,0x3f41a00c904581840ba01d), (73,0x7603801a00c1058022c0e004c), (75,0x7003401820b5058022c0e006d), (78,0x17007803b4100071037014006002d), (79,0x3801a008b0308130072005), (83,0x5c01e00e1068022c10007102800c005e02d), (84,0xff07002dc16a08b04001c00c205802801340800300178080018008), (85,0x7883801a00c105802a413008b04302100f2070034818409a04001c80b4018005), (125,0x6402100b0050026812408c02400a0030010005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21501048086c0ee6075303a881dd40cf20c61075381a1c0cee067103b1817041eee0a4105f98276c0a3e002307c88208409c604c50792823bc11ce06f905968064c0dd606ef05a1831740e6a0bba8004c1c54010e0689008581adc203e021b03b981d4c0ea20775033c831841d4e003d048e8260c0b6e0f79035e808a41eee00230004835ec0fd6067507928000c0dea01e88004c008c0ea60751048e81a24021606b703b981dd40cf20c6100038407c1d4e0769001981a4400120ef305428238c025206f507978288c16ea039705db8153c08ae097905a4815b20013068703b981dd40cf20777033b81de416ba0aeb03a981d440012000307998203411aa039904f7408a61a22068302db8407c010e0689010d83a9c13060715008581dcc0ea6075103ba819e418c2068703bb819dc0ef20b5d057581a5c04fe022903b4800cc0f4206910183808d41e720f7d0001804a411aa039705ab8288a046b069100d881a24021606b703b981d4c0ea20775033c83184000e068703bb819dc0ef20b5d0575808d411aa039707a780f5404830a9504d7408d60d22071503448042c0d6e077303a981d440eea0679063081bd41bc60a91047583d3c1be50229834b83de40d7a008703448042c0d6e101f010d81dcc0ea6075103ba819e418c200070753835ec0fd6067500018087c0d1e022904e7806c41e5e06f900a1827ec0cf90229875381fac0d2e05b703a981d440ef20773040d807a40046067d0678805941cee0998810fc3cfc0257012b081b400f60e2a008703448042c0d6e101f010d83a9c0eea075f03ad81d4c0ea20779001e8206c0f4e003902e58321c1322051f0001807a41e1a0023033e83ddc19e204cd01a381a5c152a027f017b827cc037e0a2d073d80594129a05a102098123a03d3075303a88206c0b9607a7038a81a24021606b703b981dd40cf20c6107538239c11e61037034780594081601b7034b8337c145a0b7080dbc131c1259016582e581e9c14660cea804dc1d7c0eb6027f003a82a5401860d968043c1e941e41003d835b8001c0ebe075b03a981d44007a0d7b07f8819d40dea0f250001800641e1a002300f6828641eae0ca0801ec075405fe0715035b8407c0ce6077503a981d440ee6067903b4800cc0f3607a5034483184007a0683005280e5c1e9e07f500438026c104609cd04dc40296000e0675037a81f640006082a8043c1a0c0516077303a981d440eea067903d281a2418c2101f001981da405fe06b7000383a9c0d0e0777033b81de416ba0aeb03fa80ce412320f0d004d8235413720125049083ce411d608e904178021c03620cbd05464026e0fb200918001823aa007b077303a981d440eea06790344831840ed201d5075380e34160609e1035e8092c1e1a000f0347800f40dea0d0b07cc400f60d0e077303ba819e40eee067703bc82d7415d60751046a80c6c1371000f881b8003602ca02728003c407c1d4e068703b981dd40cf20777033b81de416ba0aeb03a981d44001e000d034a80a84053e003d014c819ec000e076d036f81da40ede00330348805a41aa2079b03d081e941012068d034581a2407360997008581fd403220699004d80754035a06810048802940fde08d504dc82484063608230511806be133a087280d6c1a2c0ea60751040481a4401560ac5034b80656046e01b10097c2a9c105d009b800681a54203e003d033d8001c0eda076903b78003c02d2075303a8835441012039b07538265c0fea0191034c81dcc0eea067903d281a2418c207a103458042c0d6e012f03cd81a3400660691014e80a840d0e0777033b81de416ba0aeb012582f7417a20edd00488026c0d0208d505628281c0d2e0f39018c806c41526080c80c8c1d4c0ea20d51040480e6c0d0e077303ba819e40eee067703bc82d7415d6083906888200c0d060091004d81a0411aa016b81ad8281a02d30695001981dbc0ed206df001e819ec0532029f015081d4c0ea2081f010d81fb40f2e079d034681a2c02d2016b0123809141dba067f01dc80ef41fa6068480b5c1d4c0ea2081f033d83a9c0ebe075d033c8027c01420261037f81c240cfe09e9040480cac0736068300488280a02d3075303a88207c0d22076f036f81db40d2a0699011f80754013e00a104c781b540dfe0709068782fd4101202f1065e80e6c1cb2011d82e780f5a01430f0b011981a141b4600a103404027e0e0a0abc8019c1d4c0ea207a703d180046103e021b03444001e203e000d034a800f40cf60299014e80a7c1d4e067703ba82bac0cf207730631822fc1182068703a981d440ef20777000381a4c1aa20791040480e6c177e0675004d802940fde06810581802ac0d6a06f900198206c15a2003903fe81dfc0b96069903ac81a5c134a0c9b050982ab40d120af501db8004404120215073d8253405b602f5017382c2c058e004b038980abc05560c2c8019c407c001a0695001e819ec000e069303c881d4c0ea20d51040482efc0cea009b03f782c0c014a0681005581be40d6a003301cd83fc4053a029f075381a1c0cee067103b181bd4013e0ad1001c81ff40efe05cb034c81d640d2e09a5064d8284c155a0689057a80edc023a0f0d002480b3405ce0901051a80b0c0d7201b704d040476203e000d034a800f40cf60007034981e440ea6075106a882024177e0675005281a040156009f001c80e6c0ffa05cb075381a5c15ea077f055680044190e051f03e48026c0fde0b03056881a641426096704d2836040eb60761033c80d04065e037701b781404023a068b025e811bc1622040f0296835bc083e09a2808ec1d4c0ea2000d034a8407c007a067b000381a4c0f220d51040482efc0cea009b03f7802940d0200ab004f8172c0efe09a501db800e40eb2068901cd81ff40d2e0aad058182b440d320ea7050981bd400660ff1014c80a74053e02a100d8822cc02160ab30168838b402330d3b0094402ae0ebe075b07c6819f2013f009f035b8407c001a0695001e819ec000e069303c881d4c0ea20d51040482efc0155) (ReplayFast.packedGroup 2 0x3040081c74021606b7072381dcc0eea067906308001c0d0e0677033881d8c0ebe075b07428337c104201e907868008c0cfa0cf101a382a5413e601bf00d88070c03820e7b040d833ac090a045b041180a24054a02d904ab808a6134202c680f4c09fc000e07510478826bc01360a95019b80f52007b0675000181e6c0e3a010b035b8391c203e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x69906bd819d40006003d034b80bdc038205cb06b6802940dea0fe7067240706203e008703448086c1d4e075303a8820741306069903cd835ec007a0697017b809fc0cea) (ReplayFast.packedGroup 0 0xf60f36))))
def a14 : List (Nat × Nat) := [(3,0x22c072005), (4,0x3c41820b405802a414008b03c816009e04d02000d4050005), (6,0xa483380dc06102b813c09200e), (7,0x33819006e03081600ae04f024811001c008), (8,0x3c019008b04302100f2069), (25,0xe1068822c0f2069), (30,0x1fc0f106783201820b405802a414008b03c81600a004e026812408804001c00d4010005), (67,0x1e20c905802a414008b), (72,0x161042011006a02400c8030010005), (77,0x9a03041680b0052022c0fa07901c00d4048014), (79,0xb803c0100071037014009a02d), (80,0x58022c0f2071036813407202c), (82,0x70026011608003c81840bc05802800d4010005), (85,0x1820b505802a411602c), (140,0x52019e0c806382181080580280124088008), (142,0x7f03f01f00f0070030417c0b80580280100040), (149,0x8c83200b00570278124088008), (151,0x70033010006c03081780b8058028013408802d), (178,0x3c41c20dc06b8304140060), (180,0x5c01f00f0068822c0d2039), (181,0x2fc17a0b805a829c14a0a004c8220108018), (200,0x3fc1e20b0054829c14a0a004582200f2039), (202,0x38019808003e81840bc058028013408802d), (214,0x1e20e006602d41600a9050022c10005e02c0140088040), (215,0x1c00d606702000ec06e03081780b0057028013c08c016), (219,0x2980fd07883b41c20dd028013408800c), (271,0x6402600f205802b813c09204401b8064028008), (276,0x17c07e02000fe07d03c81d00d8069024810807802200f007002400a), (288,0x1820bd05a02100fa07402200e006a02400a0030010005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc61005581ad407220007036a81b641f6a06f901a0819fc1ef20b03078680d6c09da04f1027280eec1d0a0699034182c4405ee028b068681a3c04ba0e7f040683ee402ee0d02812ec1a6405ee067503a981d4403d201d5000282acc101a01b9012dc112c18cd008f800581a2c0f420d7b033a82004010e068907238407c0436077303a981d440eea06790630800240d020ac5034b802ac0d6a0391000381a441a86018f00c080c1c0dea04b3025e8023c0b6e003d01258142c0d320e4b0178807b403f20af101e2832f403aa0f2f035683ce402520247047e81be40cfe0e53019680cd416220249829680d92048f06990343819dc0ce20763035d80554134202dc8047c35ec0cea0691037a82b140d2e030703a88021c0ea60d4303448391c0ee60775033c83184072200ab075380f5407ae0521006f81be4011e0247068882c740b3605990781814b40836034101aa8268a048f0351034881dd40ea6075103bb819e40d320cbd07cc80f04103a0e7d07d34037e0d22067f07bc82c0c09e203bb074281a64048e06828005c00240d02039100558407c1d4e06db03b281db40efe077b03fa8002c01be03c701e18092404be06f9029080d340cfd0249834581a441caa067507f88407c0d02039103fa820641d4e0d6300558001c0ea60751012d807b400360d030406801641b8a024902598130c0436029f02904096e0d160691072a8407c1d4e075303a880a8c148204c3012d8097417620c1c8151c1a2c0d220e550340802ac203e0ea703a981d440d2e0181018382bd40966029f02908086c1bca07ec814fc1d4412320675034881a040722075303b9819e4069a09d703e082084076a03b701b782c440d320d8107d282f7406d60bfb079c831e41a6a068e806fc002c0d16077f0348839540ef6067503b683fc40012068101c8802ac0eca0fa107538358c0db606b500038407c0eb6075303b08092c07ba03a301d081a5c060e0af5014f8086c0e460521006f81be41a5200490029807c4025a09010797837e41bc606bd035683f9c03720e1100944037e0efe06910183839540ef6067503b281b6c203e0ea70343819dc0ce2076303a981d440cfe0f7905e8813b409e20699014581a34142a01d5051f8037c05e20af10150c268405c1029f834881a5c060e0e55080f81fd41f4206b5075381a1c0ce2075303a881d840fda0291036281b6404be06f90290819fc1ef20bd10276813c40d32028b034683ae417ea0a3f006f80bc403fa0af1014cc32cc02b5029183a881d4c0fda0ea7034b82bd40d2203070345839540eb60761069480124101a09df00f881ffc136a040f06f281f1c1046047b029082c5c105e04e7027d4092e0d220ff102e0816dc007a0181028583b741c9601d3837c8015e0d7a0a608005c1dfc0d220e5503a88407c0012068101c881d940fea091903bd819d40eda0ff1075380ce401560fa106b181b6c0d6a000703a981c7c03a606970736808dc036201ed00fd807c41e5e001b068181ab41e72080d009d8092c052207ed03fc81ffc07e60823000581fbc17a2088b037c82b9c11fa096d002b8016c07ba05b705fd81a620523101f000481a04072200ab03b283e840efe06db035a81db40ef607f503a88246403a606970736807c4000e0691072a83fc40cea01ed000d83cbc1e7207530681820340e3e01b100fd808dc0d5a013b01258050415e202a9017880b54060e0ea7019c8358c0d0e067703b080824042a029101ee817140b6e0699057c80a640df20ee90573823f413fe0057002d80b24053b0295016f40a660d320307072a819d4000e101f075381a1c0cee067103b181d4c0ea2067f05e883b7409da04f106b480a2c0d1a09a100ea80b8205230697011b81a1c0cee075f01d1825b405860849016281be404ee0747038980946121a0c908125c1d440d02039103b281fd41232077b033a820641d4e0d6303bf81db40156075301e380f0c0492021b029083e4c069a06f90410409260ea20919034883a9c0ea607ed03fc81ffc07e607c704118345c0016069903f782f44197a0a13044581be417f501d3833a81a441fe20681080f83a9c0ea60751033c81704074203dd00e9807a41e72000504068150c06d6036f0341830cc13ae052104ed8094404b607ed03ff81f1c1a2e069907258091e05160a1480f4c001c0ea208e307974074e0d22071f000383a9c0ea6075103568042c02260f2f03f6826d4080a01ed041181f1c117a0d17048e40026000e0ea703a981d44001206db03b281db40efe077b07f881a440cea0e55000183cbc03da00c3035b839b40e3e091f07bb8008c1e4a010b008981fb4136a0823045e824741ec601e704e48074c1ed100c383488001c1fe20675000183cbc03da003d072a8407c0ea6075103458030c1ffe0f7705a381ad4004607ed01f183c920187068b03488001c0cea0003079780b2c1caa075b03a881d840d2e001d011380604060e067d02658008c0186094707928380c1d01003d834883954122e05c102db81a5c021a0e6d0285806020013077503a981d440ee60679004381a2418c20e470004802ac158a0697013f8030c007a030902e5816dc0d220d43034c807a4021608b300d880b4405aa0c3d0417804a40f4201d507f3407a60d320691034b80c240d1607a106bd8060403d200a4801ec002401560ac5034b8030c004606b501c88407c010e0689010d81dcc0ea6075103ba819e418c2000707538326c07aa035f04e180d040ed20ae304c882bd40a42000307da8064c0092010b07d88014c1e5e06908004c407c010e0689010d83a9c0012068b001e808d60b820a40801ec1a2c0f420d7b004381a241c8e101f010d81dcc0ea6075103ba819e418c20697001e80c240b9605b703488350c014a0093034c807a603aa01c182858392a007b069703d0835ec0cea077303a981d440eea0679004381a2418c20ea703bb8147c19e204cb062083ebc07a90009804381a241c8e101f010d81dcc0ea6075103ba819e418c2000707538042c0e3a0009040e8260c0079) (ReplayFast.packedGroup 2 0x6ab0786800641f76017707dc404b60d7a012c8151c1ad411f20901000c81aac0091012d834c832f40d120e4703b981d4c0ea20775033c831840d6a0ea7033f82c0c069a068301a080a2c1e1a00490173804b4120202db014fc054c0251025d880f8021c0d12021b075381e840b96051f025e8321c0f920d7b033a8391c0ee6075303a881dd40cf2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x775033c831840d6a101f0343819dc0ce2076301558064c00920005000080b9c101a09a1073d80ade129a02dc8155c19d40d120e4703b981d4c0ea20775033c83184000e) (ReplayFast.packedGroup 0 0xafe0ea2))))
def a15 : List (Nat × Nat) := [(4,0x1e20c105802a411607902000d4050005), (5,0x1e20c105802a414208b03c8100050005), (30,0x16008083c41c00d0060822c0f2020), (43,0xb0818409e0300178080018008), (71,0x3c41c00c105802a41160790260100050005), (97,0x7883801a00c1058026011607902600d4040005), (111,0x4001e20ef07003201820bf05802a411608003c81c005c019), (150,0x7f03bc1900c105f82e01600ac054822c10007903701b00a004f02200f006002d014008001e005), (224,0x8083f81e20ed070034011604e), (233,0xb0818409e02f0168080018008), (244,0x13008b03c818408802400a0030010005), (282,0x3f41e20e80668304160070), (291,0x2fc0fe04582000fa079034817809e04902380f803800f), (292,0x7983541780b805a8290128034), (293,0x10107883801a00c105f02c011607902600b404000c), (296,0x15407203501980c804201d00b8056022), (301,0x7983841b80d706a82d4128054), (302,0xf107083341820bf05e82d41600a9050022c0fa07902200c4050005), (328,0x4001f80f107003401600ac053822c1100790260120078030016809004000c), (332,0x5f829c0fe067032810007f03e81d80dc05e028013c09804200f007002400e), (334,0x2fc0fe04001fc0f407903a81b80d203e), (335,0x2900c802f81600a004f024811001e008), (336,0x17e07f02000fe07d03c81d80dc06902f012408402200f007002400a), (337,0x15809803601600a003c01c00c005a02000c8038010005), (341,0x4001e60e406803201700b7054828013008b03e81e40c004c01a0094040005), (347,0x17e07f03841be08003f81e80dc03e), (351,0x4001fc0f307203841a00c805c02dc1580a9050027013008b04302000fe07d03c81b80d8060026012408803e01e00d006002d0100078032005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cb034b80074060e006500f4800140002080d04ef826d4081e0823023d804d405e201ed00f88214c12aa07ef0581808e40d3201ad842782bfa026b069103d283a9c0ea6075104e4820bc103a0eb9006fc260c12390065834880c1c0cfa068b072a81d440ea6101f011081fb40f4a0217033c8335c000e0ea7033881d8c0eb60761035680f8c1e5e058305e6826d4081e005300f6810841046047b00268256400920c8b041781c2c005f01d100e3824220017075103a98407c0012022103f681e940eb20039034883954010e06db07a5800dc1e22021d033c8335c000e0ea7035b81c7c001606ad06b283cbc104601ed001e822f4123a0f6307b34002e0d6e075103a98407c0012022103f681e940eb20039034883954010e06db07a5819d41e220679066b83c9403d2068100028203400160917017f80c1c123a091f02a183dca0017075303a88407c0012022103f683a9c0f4a075907a5819d4007206910788819e419ae06b700f480014101a07ff000380874042e020b00008021c0db60e55079281a0401560097000581a34181e071f0017800dc15d60687033b80194123a05b707bc8220c1ece00a904cf8340419a20521035e81a3c0d0601c900eb81efc19ce08b100ae826d41412013501f282c94011f08dd034e40196000e101f010e8085c0416075103a9808840fda06b707a5819d40f4a0759001c81a441e220679066b807a400020087036d839541e4a068100558025c1d4e0005040681ffc0016068d079c81c7c006e0f5d07cc807ec0cfe0b0303418262c0d1e09b502268277c07ca092700d88216c123e0c67060b4002e0f4a0759001c81a440e3e0e55004381b6c1e96067503a981d440cf20cd7075381a1c0cee067103b181d84130603e901f681a6410460eb9017f83d74051202f100f6807ec040209d1042982554031607ef058181af41146084f03a78247c13fe05c10520804fa00130007080f819dc0eea0aeb033c81dcc18c608bf046081a1c0ea6075103bc81d840eee00090340802ac0d6a000b004382b140d12069706308391c04120215003281c7402160237004781714122e05cb02db81a440d3201b1006f835ec0cea0de3016a80bc4055201fb00fc8258415f2014100948215c162608c50464804b4103a0e4b04ff83f9c09de02c900bdc0a5405c1012d809a804cc18c900df834881e6c0f42068d00ea806b2011f00090340802ac00160ac5034b80194046e008703448042c0e3a0e47035a80e44203e0ea703a981d440ef2077301ea82ab4011e0769001981e6c0f420339034881a3418b6035b01ae80c1c036201ad00bd81204039a080d053781a3a011f000b000481a0401560ac5034b80e44155a03d701ea8326c00ca0237004381a240216071d07238407c0436077303a981d440eea0679063081804000e0ea706bd814840cea008f07bc8260c0df2068d009681af40d2206f501514023e203e008703448086c1d4e051f029081f241af606750340802ac0d2e0237008580e440d3202f7004783ed40df20341006f80c9c04ba04d68047c1a5c0d3202f706bd819d41d4e101f004381a24043605210340802ac07220aad011b81c74042a0209072381dcc0ea6075103ba819e418c200070343819dc0ce20763004781a4401be06f500d880a8c1cda06b9016a82bc41121008f834c832f40bfa0697017b83a9c203e008703448086c0a420bdd03208147c0f920d7b02ee81a04015603910556817ec0bd2010b0301808dc0e3a0e47030d818bc0ee6075303a881dd40cf20c61031f8181c1a960d47035a835240be205e30003817dc011e060d04268135c0f62032701a082464069a0c7d02f0817b40a02037501bb80dbc0bb2063702f780da41e720c7902ea805ec0c2a02cd00e180afa059b0697034c80bdc046e06b500038407c13e60927014a80bac0286097b079780b06129a0cfc815fc187c17ba062d043e819141d4e062703af817940ec2060900d883c5c0c460cfd00b28116c083a094d0209810440c32063b0309818840c1e060502e8405ee037a027d04f94023e0d2e0699017b83a9c203e008703448086c0a420bdd065e836040a3e07c906bd819d410020681005580e44155a0237008581c741c8e077303a981d440eea0679063081ad4097a040b004781aac1e1a0341048c81f0413ae0b1101bb80dbc02f6080d013e806fa02f70699017b81a040ea6075106b7839f40a5a082304d1832c4083a02eb017883cda011f0699017b808dc0d6a075303a88064c0092000501738051403e2080d065883cdc0896068e8032c002c010e068907238407c04360009034082b140d2e0391005583a9c0d1607a100478172c190e0fb1064d80f5407ae0aad057a80974025a0699017b80192025b05cb01eb835ec0cea077303a981d440eea0679004381a2418c20007075383a841ef20d1102cf81c5c0d7a0f03015180d040dea0f0d067e829240325006583458407c010e0689010d83a9c0f4205cb028f812f4190e07c90340802ac0d2e0af501c882ab41af60675035a81a1c0cee067103b181d4c0ea20679034c832f417ba012d036181bd40dd606ef04d080afc00920f0d01a082464069a07c104eb8208416220fbb0032805ec1f7102bf816680b9c0557029d0163404b61d4e101f004381a2404360c87034c82f74197a068b03d08172c0a3e04bd03e481a0401560697057a80e44155a0fb106bd819d41c8e077303a981d440eea0679063081ad4000e0777009681c5c0e46081d07428138c07820b11015580afc0326004900028014c101a0955073f81a3a025b0ea7080f8021c0d12021b064381a6417ba0cbd034581e840b96051f025e81f240d0200ab034b82bd407220aad07d8835ec0cea0e4703b981d4c0ea20775033c83184000e07770151804b4103a0e8502718208407820b11035c80afc058206ab07978339405c60e0d072240b060d32077303a981d440eea0679063081a5c0d6a101f0343819dc0ce2076300c980124000202cd017382684146902bf834c81a241f62067503b981d4c057d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91f02e08396c182a0ad7038f832f417e1003787a5819d40dea0ea702db83de413060f65069281a3200170289057f80b840cfe0bdd06cf40026000e101f075381a1c0cee067103b181d6c0ea6075103b0819e400120cd70110808741e220037010b8082c0fda07a503ac83d2c010e0039033a81b6c0d220e55000581a2c0186009302648130c0d02) (ReplayFast.packedGroup 0 0x17080d03f781a04006e0699075c8002c109e))))
def a16 : List (Nat × Nat) := [(4,0x7883041600a904581e4080005), (5,0x17e07883801a00c906082c011608604202000f207003481980c806102c015c0a804202000d8068029011008003c01c00a8048014005), (23,0xa281840be05701d007002400a), (71,0x1bbc1d40e607201a80cc064), (111,0x7883a019e0c104302100fc070), (150,0x36283680e4066032013c09a04b), (154,0xb003c41c00c9060822c10007002e01600ae020), (189,0x2fc0fe04001fc0f407903a81b80d205e), (214,0x17e07f02000fe07d03c81980c806102b810805e02200f007002400a), (341,0x2fc17c07f03f010007f03e81e80f206e03601a407c03c), (352,0x8003841aa0d005001fc0c005f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13500a0819e40ea607510662802a40d0a0311037b81adc203e0033072a8001c1d4e075f03ad8203408b201c3040f808740cf60f2303ac8128c0952049d03ff810041756011300fe83a7401ee0bbd070e8247c04620b19011b81a041e4a00b7078682862046f054301d58161a046307bf03e18168a03fb013503a881d4c101a0459075380504203e003300e18207c043a067b03ac81004022607f90791812a4094606790662802a40d0a0311037b81c7c0d6e0e55000382bac0d0e067703ba81de40ee60777007f8040c028e0269045a83cbc143a06ab0001800040d0208d7046c8236c0d3608c300f48247c0a8601eb00d28233c119608c7058a8234c03fa02330130804fc02a300b300a8838ea03fb075103a98247c1b4605850118802c40752004880f5c04ec12b6023306d1407a60e3e0f4c80e8c1d4c0ea20679048f82c640a86058b02c3812dc07560f4680e1c04d40ea207530406811640cf20cc5005481a140e3e06b7080f800cc1caa0007075381d7c0eba0ea102da805340cfe09e905d7813a4043a0257033583f540a460d9f033d803fc028e0683079180cb41e5e0923025181ab41e7200030347804ec0d0201b1063382cb4123d014d833c81d4c0ea20cc5034280c440dee071f035b83954000e0aeb0343819dc0eea077903b981ddc0d7a08fd045a8273c1a0a0d7700008035c11ae08d9046d81a6c118608d3058a8231c119608cf00d28052603920ac080a0c02a40d0a06b700038407c043602210333819ec1d7e0ec10791404d60cf2075303a88331401520685018881bdc0e3e06b7072a8001c203e0ea703448086c0216069304348212c1d42082102738138409d606bd059881bf41cf208f9000781fbc1a06001b034780c740abe080d005ac121c13b100a9838f81adc203e0033072a8001c0d3e0ea703a981d440cf2077f0046820040152067b05df83c8c13220689037a8086c0d2605cb0004802d40a3e0efb03298196c1eee04c5009a83de41d4206bd047d80a8c1aea00c9067d82032026b077f0054819ec1e46075103448042c203e021b0349800240ca60ea700198172c0a3e080104c881bd4016a04bb05868321c0f920661032d819741df60bbf004681adc000e075303bc81ddc0d320e21009a83ce4000a0003040681a0408e2039101d08150c06d60587021681f5c0cbe0572809ac1a640dea0689038f839541e5e0ce501718050c11f20c9d009f81a3c029a0e0c8054c407c0066077f0400802340e3e06b7072a8001c1d4e077503a981d440ef206790110808740fda091503498321c0cea05cb037a827040fba00a903568044c02220f2f0406807b408b20f3103df804d40d320eb9017f807ac038a0f1702588247c082204bb072e8311a026b008d07bc82c241d4100c3823882d520153101f0019808740d2605cb03ee827040efe08010110824540cea06f503a881d4c0fda075907538321c1e22008d035b839540ef20777033c802a403d20f25040683ce40d02045900638030c123e0837023880e840a8604bb02188161c19020bb503ea8257406ce0573032883302018705cb038f839541d4e030700d88337c027600c300fd83d94019704fb00f54031e0ea20753040681fb41d4e067904ef812f4081609b106278218a0187008d038f81d4c0ea2013b0521807ec03d60eb9048e83de40d7a0ea0805ac3a9c0f4e05cb034b8337c0362071f035b80c1c011a077f072a8001c0cf60bbf000483c8c0ca60689008582dc4199e014300a4807ec0d020f2f009482b04015606ab07f38054c0e06064b06a9402a6203e02210788824541e7601e88032c1a5c203e075103a9800240cf6022103f681e94001605cb03ee81dfc1e960675037a8082c042e0f11010e819e419ae0183000383a9c0d0e067703af81a2c1f8e0e05080a833c4099607010002806ac04fa0d030165800fc00a60177041d82bcc0076004d00b782a54016a074503a7824e4121a06830014832420017075103a98407c0012067b011081fb41e960675037a81e941e22021d033c8335c0306000707538002c0d1e00c3048e828dc0b6e0f7904c1834041eca05210346813840e320b09035e83cbc1a0608fd041383ce40006080d00f2800ec0d02044d042d800a418ce07ef0596802a400c900c3800581a3c0ea20753080f800240cf6022103f683d2c0cea06f503d28082c042e0f11010e819e419ae018300038030c0b8a05c1001e81a5c03da02a907978340c15f206ad079c8000c00020681004b8031c0d160093025980192018f075103a981fb4101a044d00fe807ec05aa069703d283ae41e960675037a819e419ae0ea7038f83e3c036209d1009d8050412c209df05238218c0d1a03f100a882e320187000b034781d440ea6101f0004819ec044207ed07a5819d40dea07a50788808740cf20cd700c18001c1d4e067703af800dc03da01fb00f7807c41e5e0d0303568000c0002080d03408025c0186091f041b83ddc1cb603a1052081c040e3e013f001d80134009209d1038581d1c00aa00c70065832420187101f033d808740ea20753011081fb40f4a0f4b033a8001c0cf20cd7037a800dc03da0f2f000181a04012e0d03040681ab403f60ea7006183ddc1cb60a41038f806c4124d00c3880f819ec043a075103a9808840fda07a507a5819d4000e0679066b81bd4006e01ed07978000c0d020097068182034089a0001079c81ab403f602d503ee827040416021707888060c0d0e0677033881d8c00ca071f07c7806c413a2013b050e8277c0816084f06b980b2200cb075103a981fb4101a044d03d2819e40d1604bd04ef831b416220fa30738400de0f4a0eb9075381d6c0ea6076107ae800dc105d000b83a881d4c203e0009033d808840fda0f4b033a81bd40f4a021d075381d6c0ec2000b001e82724026a081d04c181a641eba00378345829041c2606968005c1d440ea6101f0004819ec044207ed07a5819d40dea07a501058085c043a0679066b8001c0d0e0677033881d8c05e201ed07978340c10a6095504c0800040015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f7038f81adc1caa0007057581a1c0cee077503af81d6c0ef2077303bb804d4022201a907ee8340c000a00ff00a1805dc03da08f9007c835dc01ee0ac103738011c193e0cf500b88247c0d02072d04678232c118e0b1504698230c0d3608db046c8235c0172067d019482862008f01a9038f81d7c0eb6075303a8819a40276066f002382842026b) (ReplayFast.packedGroup 1 0xa0c088415bd0135834283a9c0e1206fd04fc821a40cfd0047833c81d4c0ea20cc5005481a140622))))
def a17 : List (Nat × Nat) := [(5,0x3c41c00c1058022c1000790308160080005), (27,0x16008003c41c00c9058022c10007f03801840b0020), (35,0x3fc1c20b004c022c0f206102680c0032005), (50,0x7e03c41820b004582000f206102c0130080005), (84,0x70830416008b03c818409a005), (90,0x7f83d81c20d706a831812c056), (97,0x3f41e20ed07303841b00d50620288128054), (99,0x3c41de0ed075036019a094045815009a048), (101,0x5801fc0d0064822c10006102e01600a0020), (154,0x1fe0e106002c0116031), (160,0x6802c014009904581e40d2049), (164,0x16004001840b805b02c014009e041), (166,0x30013008b03c818409e04d01800bc032005), (168,0x3fc1c208b03881bc09600f), (232,0x4b02000ff07583981c80dc06a82d411607c0388134060024), (244,0xa603300fa071030813408800c), (245,0x5301980b5058022c0e205c028013408800c), (280,0x4001fe0e706f031c17c07e), (283,0x8003f41f40dc06a82d40f803d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68e801fc1a140dee002b036e8407c0066000703a981d440cf2078d03c881e1c0cfa067b041081ad419ae0221001081fb4008e091f07df81c7c00aa067500a683a8418e6069904118368401b20bef0080800fc1169005583a881d4c008e091f07df81c7c0b7e101f001581e440cf6022103f681e340cfa0021033c8335c0d6a0787041081a140dee06dd03b381dac0066000707538119408020bf9002a8143404760bfd0238812c400be069906d080404020600658414822d200bf01e103a981d440cf2067b066b81a140dee0ea1074f812240d7a0c0f001d822c417160d04802ac00ac0ece0791033d8407c0066075103a9808840fda046505fc8011c123e0fbf078981a140f1a067d03c3820840dee0311000381c7c17ae068102df80084043a0679066b81ad40dba076b07538262400aa049502388017c1d4204eb035e82fac150a07ef079c829240fc5005583df81d440ea6091f0258821540b2e041103e582f540d31004783a881d4c203e002b03c8819ec044207ed03c6819f400420679066b81ad40f0e0821034280c440dee06dd03b381dac00660e55000383064017601010081822a400920cad0027800ec0d160e05080a8132c0fde005500d5809f4183a0e61045a8127c07c60be307ee83ce4000a07e28015c3a9c0056068b0023801940d0a07090381827e414f60fce8032c011c0056068b072a8407c1d4e077f00bb81a4c14f605cb034b833c4060e067d038180192008f002b034583954203e0ea7002381dfc02ee0693053d81a5c060e00a90032405de0ea60751010e8086c0cf60f2303f6402a6203e0033002381dfc10020141033a81bd40cf2075303a883314005600070054803fc02060f2f068181aac0d4e00030406838140d020dc50641802ac0cb60e2503258012201530311080f800cc008e077f0400800ac0d160141033a81bd40cf2075303a8833141caa00070753802a40d2605cb028f833c40cb6067d035a805dc0cf60c8307058381400a60d0280bbc001c0cea06f5033e802ec01fa077f033c81d4c0ea20cc50734838840d12091d039183de41d42015f835e80a8a01530007080f81d4c0ea2021d010d819ec1cd207ec8023c407c02820675037a800ac000e075303a881a140622015f034b8011c1c3a00a880afc1d4c0ea2015f048e81a140622002b03458407c02820675037a819e4198a0033000383a9c1f7e0fff06e982d8c0b56081f03d9819f409a604b5010e8086c0d6a0b3f033d81fb40d020f2303ac8381407c604a705f283f741a060f0d007f80cfc01ee0e1d03e380eac1fad015f83428407c02820675037a819e40ea607510662800ac0066000700af83efc103e021d010d819ec0fda0e9d0702805c601fe0d0280afc1a140622101f00a0819d40dea002b000381d4c0ea20697002383a7401530865033d83f1c00a3021d040f4011e0d2e0685001581a2c203e0141033a81bd40cf2075303a88331400660007007f8040c1e5e0d03035581a9c101a0e0506e281a24043602210349819ec1f9e00590264838940091002b880f805040cea00070054800ac0d0a06f7072a81bf40e0e09f9009a819fc1e02067b077d81a6409da0697034683bbc036201f70650400ae0cf2075303a88331401520685018881bdc0e3e06b7080f8050400660e55000383a9c008e069900158129c094604a9002881a2404360221008581a4c0a3e0521033d83bf417ba0e21007f804c405d208b505f783cbc1a060129034783ce4000600010406805c40d02014d00a98091c18ce067f048f8035609ca0b2c8028c00ac093a04a902518129c0eca101f00a08011c0d32067903a981d44198a00a9034280c440dee071f035b800cc1caa0007034f83a9c0ce2076303af81d6c1d72005f07808036c02ee0c7305e38035413760d0505f78296c01fe010300b1807dc05d20a1d065d80a2c1e5e0d03000d82b0405ba07ef03558000c0002080d044b80c74034a01b10340829140fca091f00af81c4c0e1a02b302a1804e400a2058702c5819f406860a18806ac19fc1d720311038f83954000e101f075381d4c0ea20679065b8388401aa0dfd033d81fbc0f82033101108087403fa040103498147c1582040903d98137c036201a905d682c44123e0b37071783ce41d52003a80bbc3c040cfe069903428001c203e0ea703a981d4410460bef065b838841bfa067b03e080884043a0403034982814162d00db834c8401417ba0692802fc1a640d0a0311037b81d740ea6075103b083334115e00d9040e831cc082a02e90411809341939002b880f80504008e0699033c81d4c0ea20cc5005481a14062206f7038f81adc006600070400805dc1e46067b001583334115e00d90639803fc020202e9045a8208c1e5e0c9d0355800fe00be003a8015c407c0066080100bb83c8c0cf6021d034980504008e0699075c819e40ea607510662802a40d0a0311037b81c7c1caa0007075381dd40ef2067f0770831c409da04e50015803e401ee0cb7006d8403c03fa0ac100e280694036201a900e182e64123e080d024c8123c0d020a75071782cb400760c67001f83ce41e5d01fd833d8001c03da01ef052783cba0387075303a880714036201a9048f820340b7e0a388015c407c0066080100bb83c8c0cf6021d0349819fc02820047005483b8409e204ed033c81d4c18e2020b034c83ae40ea20cc5034280c440dee071f035b83954000e069f033881dd40ef200ff0080807dc05d208b507978340c00360ac105e0828740d56080d00e2806c400760459048f80cc413ba100f02df800ac196e04b106588225c091d0177880f80504008e0699033c81d4c0ea20cc5005481a14062206f7038f81adc00660e55000383a9c0d120c83010d8042c1d3a0e210349803fc026201f70174822d41e5e001b00948000c0d02017100a68328402a60155081b819fc1dc201b105e081a3c09ca091f03f780c7414ea032b01c58353c16590171834c81d740ea6075103b0820741c1a0d3b04118105c02870bdd064e4050600660da903be805040d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f03c781e4c00a2067a801fc00ac0dba101f001983954000e0aeb0343819dc0eea075303a881de40ee60777033c81a140dee0311001f8207c043a021b0393819ec0fda078903c1819f4104200a70134809d401f20d77007b8035c017208d7046c8236c0d3608c3046982c54118e08cb046780154158201a500d18381200ab01c900e38011e18e6) (ReplayFast.packedGroup 1 0x14d862e8065c163202528054c3d1c00920e5b00934017e016200fd0027c1c3c009d003f83a981d44034e01a5072d8247a0057101f03a981d440056))))
def a18 : List (Nat × Nat) := [(21,0xe104581e40c2005), (31,0x3541a00c904581840ba05b), (35,0x1c20d0064822c0ac04e), (39,0x12c05600fc07803b01800b404800c), (40,0x1e008604201e40d2029), (42,0x3841a00c904581840be05b), (47,0xa004b015808002080ec070030016809004000c), (50,0xa084b02500ac05401b00a003801800bc05a0290120080018008), (84,0x12c07003541a00c9056022c0e203c01800b404800c), (106,0x3f41e40f107783b415e0a2), (109,0x7f03bc1c20d006002c011606f), (160,0x1c20b004c822c0f2069), (161,0x17e07f03c41de07f03c81840ae03e), (166,0x5c029810007e83d01cc0e406082f014408b03e01c40d806102d814009a04402080c005a00c), (175,0x2b013006c02c014009e03c01c00c005e02d0100064010005), (184,0x14104c01e40aa0380100064010005), (187,0x3841600a004581e40e2069), (225,0x1e20e106f03401920a004581840ba04d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9880f81d4c0ea2021b00a683ae40fd90079801181d4c0ea2081d03cd800ac1d4e075d03b08392c082a0983032c8053200eb075303a8820740f360793003c819fa00b7002303c9800ac1caa075303a8801d40016005b037e820740cfe079b003cc13b41fd90075801181e4c0ea60751018880c1c0012091f033d81c041eed005b836c81b540da2002303c9800ac1caa0007000581c0c0dfa07070077819f41eee0f79033d8089c0d2e0699005582c0c1cda01d5034081a0c055201f500fc8029404fe0f4b07a781dec072e0ae3055b801d40d12052504f84008e00560e55080f81d4c0ea2081f010e8086c044a0727033d81fb40f1e005b03cb81e740d1a068b07878008c0d32023f003c8263c013e06d5037f83f940cfa00ab051f819fc1dba0dfd034080b54065a050903e48400c16ca03a703f381a5a00f3075103a98407c103e021b03f68016c0f2e068d001181a6403aa023f03ce81a2c0d6e076d010e819ec0eb207270112800ac1caa068703b981dd40cf20777033b81de416ba0aeb0137809d403ce082f03ec81b3c0d8601a9046a8056c101a0f4f01cb804dc08be0f048011c1d4c0ea2081f080f8086c0fda005b03ce81a2c1e1e06b703cb81a340eda021d033d81e3c0e4e0225001583954000e01c5001181a5c03620079013080b5c04c6026d013a807a41bca0a89035281ab4022206f507978398c072e068104018021604fe0a96803cc1d440ea6101f040f8086c0fda005b03ce81a2c0046069700d883c3c0d6e0797034681db4043a067b03c781c9c044a02030107800ac1caa00070343819dc0ce6067103ba81d8c0da206d5038281bfc0e120fe5053e802ac16060c99016a807b4055201fb00fa81a040d060a7300f4804f404fe0b07035781ab4026602c3003c80a941e5e093f00428312c206209a68011c1d440ea6101f040f8086c0fda005b03cb81a3400560e55006481c241fca00228064c16b40ea60751040f8407c043a067b03c78086c0fda005b03cb81a34038a079d034583c3c0d6e076d03938089400560e55034381dcc0eea067903bb819dc0ef20b5d05758098404ca00c904108130411aa0f4f01cb806ac1eea03d48064c407c0ea60751040f808940e4e021b03f68016c0f3a068b0787808740cf6078f03cb81a34038a0261013a809a40d6e076d001583954000e068703b981dd40cf20777033b81de416ba0aeb01dc8008c0dee00c9035e81304120608d50351806aa004705ad002d81db4203e075303a88207c043a067b03c782694004606808064c1e3c1606068301dc816b40eda0e55057581a1c0cee077503af81de40ee60777033c81bdc151201e70394806cc03ae08cf046b8232c11b208c7046d82c540d3608c304698033401fa00c9005880f7c179e067c80e2c02cc048a0fe080d5c0e5c0e1205ad03c7809941e920f7506024008e0b5a075303a88207c203e021b03f68016c0f3a068b078781e5c0d1a076d010e819ec0eb2078f03938089400560e550003819e413360683005480e5c0cea0cc5037a8000c014a098b0797807640d1e005300f68098c03ca01a904068113400460e5f06c7821ba0047068f02d6819ec1336075103ba81d4c0ce60397050681e3c0ebe075b048d80ccc18b20a19068b81c1400460f7501ec402a60cf6099b03c781d4c0ea2081f075380cec07ae0a9d048d830cc1fca083f04104016e203e075303a88207c043a067b010d81fb40eb2078f03938089400560e55000381d7c0eba075b07f882efc1c9a067500548016c0e0a06ff033e802ac0cfe06810001802941e5e0eb900f6824741bca09e901dc8247c0b5a0a1901d280ccc07b9005b80548407c0ea60751040f808740cf6078f05df819d4043607ed03ac839341fe207270112800ac1caa0007034f83a9c035606b500e283cbc1a0606ad03558000c101a068103ff80e441ac60339019d8246c0f8e005b034c83ae40fb201fb013a808cc123e0e5b07878027c143e098f07f7408e61fda067e8119c1d4c0ea2081f0149807a40d15005b87f881d4c0ea2081f068b807840d2e012706f2807c404ea08fd00268098400b601fd805983b7203c305ad00e8c0e8407b901c583a981d44103e0727072a81d6c0ec201ed0131823e403ca07d906f283ae4123e091d041a8055c013e026106b8829b20357101f03a981d44103e021d033d81e3c177e0675010d81fb40eb20e4d07f881c9c044a002b072a8001c015606810001802941e5e0eb900f68098c123a0de5048f83f7c16ca068b01198074202af00b300ab402a6203e075303a88207c043a067b010d81fb40eb20e4d03ad81d740f1e077105df83fc40e4e02250015839541d4e068703bc81c2407a603d101e680ce40676014d075c8247401520a8906f281ca4123e08cf041a8022c119608c7058a806ac01fe026300e2819f41fbe1003026a81a2c03a30261035b802cc11f2015780ab83b62038b03d1033a819ec000e0ea70575819dc0ea6075103bb819e40d6a01a5057b8236c0d3608c30469802c401fa00cf006682f420357075103a98247c0cea101f010e819ec043607ed03ac83934000e0ea7033c83cbc1a060003040681a040ffe0543019381f1c174d01a7807f8014c00bd01a5837281ba414bd00a983a981d44203e081f010d81fb4029a0eb9048e808740cf60759075381e3c0eb6075d03b880f4406720f0d019d80f3407a6070905df819d41c9a0ff10393800ac000e067900f6807ec03e20f2f068181ab40d4e0003040681a040ffe00ab06b180c9c0f8e00a907128247c1fae0e5b02a182c6403a2019700da807aa029b101f010e819ec0ea20753010d81fb40eb20ea703c781d6c0eba077101e880ce41e1a033b01e680f4c0e120bbf033a839341fe207270112800ac1caa0007057581a1c0cee077503bc81dcc0eee067903ec8029403ee01ed00fd807c404ea068107978340c01560d63019381ab40d4e00010406823f411ae07ff050e823640f8e08db034d8230c00be08d3058a8231c119608cf005483894123e0e5b02a183c3c0299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c10520804fc0d15013380158008c00ea0793072a8002c0ea60751040e801e409ce0699006c81bdc0f360ff1002d8001c203e0aeb0343819dc0eea077903b981ddc0cf20eb900ed8072c0d1208cf011083f9c1196067b05df8231c162a0133007e83894123e09e507bb404ce0ea2002b03a98350c0d120e550003803fc02620f2f0077c1ab40251) (ReplayFast.packedGroup 1 0x26f01e705fa819ec177e01f70178807b403f602870052803f405ba0f2f04ff81a041c4a06ad03538025c123e))))
def a19 : List (Nat × Nat) := [(17,0x1e00c104581e40c2005), (45,0x18208b03c8184062005), (58,0x1e20e0060822c09c02e), (60,0x7703041160790308138082005), (66,0x2f80fc06082f410007d03c81b00b8035), (84,0x10007f83c01c00c105c028011608804001e40d8058028013c080028), (100,0xd0060822c0fe0790388184082005), (119,0x14806401600a00490230054010005), (153,0x60822c100079030817c09c005), (155,0xfe07883a01c00d0065030416008b043021010007f03c81c00dc06603201840bc058028013808404101f00e00600280110080010005), (166,0xd0060822c0f20710308178082005), (171,0xb003fc19208b04001e40e206f02f814004000f), (210,0x2600be05802800e006002000f8064018008), (211,0x46415808002080ec070030016809004000c), (226,0x3fc1820b004581c40de04f), (232,0x4001fa0c105f02e016a040), (240,0x3fc1fa0c105f02e016a040), (254,0x17c0b004581c40de02e), (284,0x7703801a00c1058022c09c02e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f7001583954000e068703b981dd40cf20777033b81de416ba0aeb00f38272403ca01c900eb81a3c035201b30467836d4101a08d7046582c4c11b208c704628236c162a08c9034d823441186069d0469835dc020e0109013482e44174a00cd04de833140d4206a3046a820cc17d20683059c81a02019b067b03af81d740ea2067f04f48246c065606830066836ca026f101f000881a340ede06df03a981d44000a091d000081a14062206f7001583954000e0aeb0343819dc0eea077903b981ddc0cf207a103d281a2c0d1206b700858318404360221033d801e403ce01e507368072403ae01b3048f8233c11ae08cb046c8231c11b60b15034d8230c11a600c90099c35dc01bf08b5009880a7a01930ea7038181bf40cfa0885033f401e60d0a0311037b83a9c0ea6075100fb8006c0cfe04e9076e832dc137608470381838940cfa0885048f4006e0dfa0a868002c00040d0a0311037b800ac1caa0007080f81d7c0eb6075303a88006c0ede00110346828fc03ee0005033d8388400f1001183a981d440f36079700084006e00020685018881bdc00560e5500038407c0eea075b03a981d440ee60761033c8006c0d120d4306308086c04420693033d8016c026201f700f3828fc14ee0fc88052c216c081d005b834281e441c42075f03ad81d4c0ea20efd07778016c108d001b800081a14062206f700158001c0ebe075b03a981d440036067b0011807dc1b42067f03c18331c00f30e9d07778211c13f2005b838183af200470eb9018881bdc1caa075303a88079c1d760fc9039381a2c0016002303494006e00020685018881bdc00560e5500038407c0ea60751010e81a4c003607870410822bc03ee0ebb07e481a2c00160023848f820d409860c1c800dc407c043a0693000081a14062206f70015839540eb6075303a881d84000a0037075d83f240016091f026c820d414d9000b834581d6c0ea60761070940016203e021d0349800040d0a070703a981d440cf20cd7018881bdc000e01f700f7803e41d3a0da10615832dc0cfe07ef0807800ec1c5e0e6b034b4000600560e5500038407c1d4e068703a981d440ef20679001181e4c00b6001b038c8001405fe01d5000581bdc147e02d500f6807ec03e200790064804cc1fe200df07a5819d4014a0f2f068181a040d5a06a7000082034012e0f99047e819fc0d760db505898231411920137010b8082c02960f8f00aa81704148207e9028f804fc09ca0b2d00adc1cd4025901558343819dc0ce20763034b806c4109e014d805d80b120297079303458024c1cb604c9070581a5a026f0793072a83a9c0ea60751033d81d64010e039105e880f4c178a0520806fc008c0f26013307f8801e400560005017f8006c1caa000b037b828fc03f201ed038c8016c000e101f0344808840cf60bbf079781ab40d4e012907cc8037c11f90133803c800ac000a02ff000d8395400460793000581bdc147e01f9038c8016c203e077503a981d440ee6067903d081e940d160689035b8042c18c2022107cc804a411fa067b006fc055416060bc303414032600460793001583954000a02ff00058407c0ea60751010d8288401910079801181e4c00560e55000280bfc00160663003c4001600360719001181e4c00560e55080f83a9c0ea60751033c824740b6e0f79035e8001400160079010e8086c0c9e067b03f681d64010e07a501e880f3407920ff100a6826540676065900e68191c0d1e09b503dd803640b460b89028781a5c03020b6f0801403660f8a055f063e401e600460793001583954000a000b037b8006c1ef206bd02db81c6400b60007080f83a9c15d60687033b81dd40ea6075103bc81dcc0eee0679003c81da40f4207a5034581a240d6e010b06308088416c208fd0480823ec116a0129033d8079c1cda01e500a58072403ae091f00d4806cc036a013f046783ddc101a08d702638232c11b2098905a08231c11b60541058a81a6c0b0a08c301e580e9411a60fa1002f401e600460793001583954000a000b037b8006c1ef206bd02db81c6400b60007080f83a9c0ea6075107f881fac00f206890110819ec177e0675068c80364123e0f7705208131c0d6a068b047e823ec021601e70594804fa01b30675001181e4c1fe2002b072a80014001606f7000d83de40d7a0719002d8001c0ea60751006c83894003a08fd04808273c130e0e6d035582034044e00590024819f200f3002303c983a9c0fd60ff1001583954000a000b037b8006c1ef206bd038c8016c0eb6075303a881d841e960079006c8007411fa09870736807941bd2080c806cc19d4000e0f7703268131c017f00bb0151401e600460f4b033a81e4c1d4e07eb07f8800ac1caa0005000581bdc00360f79035e816dc0e32005b000381d4c0ea20679048f83ddc14820b79026382ed40d6a02a30345823f411f200b700f28340c00f10005800d8008c1ef206bd02db81c6400b60793072a8001c203e0ea703a981d440cf20225018880c1c0012091f033d8060c1eee0a41066b808840d1607ed03d283d2c176a0b7907c8819d40dea09cf015181ab4000a00030669801e6101a068100da808da00370023080f83a9c0ea60751040e8006c044a02ff006f4006e00560023003a81e4c0ea60751040e81e6c1fe2005b072a8001c001606f7003c813bc09c604e7034c8036401920133009b83d2c02b60697000e8006c0e3e009301138142c0cfa0037005d82eca00370675034c81bdc00560e55000381a7c0ce2076303a981d4417e201e705fa823f40d1e01f70178807b405160a1d007e8357c05ba001b03f78225c017e02af03f24056e00460f4b033a81e4c00560e55000581a64019206f707f88001c1d4e075303a8819e40b820a41028f800dc0d160b2d0178807b40e3e0bc1064e80b741a0600a503f781a3c0ae2080d063781a02026f0133001181d4c0ea2081d03cd81e4c00560e550005801e409ce06990064801d401b204ef037b83fc400b60007080f83a9c0d0e067703b081a241a860221010480854026d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7080f81a7c0dbe076f000881a34026e081f04fc808740436067b03f681e740d16013f00fb809d401ee0155070e8052c123d01558059809141fb1014b83a981d44103e075f03ad80984013e0d710508404fe0ea20753080f804dc103e021b03f681e740d1606b7010e819ec0406020f000081a1413f20011034681dbc0dbe076d0002824740622) (ReplayFast.packedGroup 1 0x13f8343819dc0eea075303a881ddc0cf2067f07ea82f44065a04f500698237411b2069d046d823340d3608cb05dc8230a026f075303a880014123a0001034280c440dee))))
def a20 : List (Nat × Nat) := [(0,0xc104581e40c2005), (2,0x8b03f81e40c2005), (5,0x34019208b03e81840ba04c), (8,0xd1067822c0f2069), (13,0xb0814009e0410178080018008), (17,0x160070034019208b03f81e40c2041), (45,0x2800f1068030015208b04001fc0f2038), (60,0x5841fe0f106002c015208b03c81c00c205002780e0018008), (82,0xd506803341940c404601840ba04c), (95,0x2b013007d03601600a004101c00c005a02000c8038010005), (100,0x7f83f41e20b004581c0082031), (102,0x4d81fe0b004581e40e604101d80e005c028), (108,0x3fc1ee0d7057029c10c026), (111,0xa083200be058028013c0920440180080018008), (153,0x64030010005f02c014009e04902201040760380180080018008), (155,0xd104581e40c2005), (159,0x169c2800ff07403901800b805802a414e08b04401e40e206a03301900c204101f80e805c028), (165,0x17007e83c016008b04001b80a004d02080f4060006), (166,0x17c07e02000fa07a036017008202d), (170,0x2800ff06002a411607903881bc0c204f), (173,0x36283cc1b4066032013c09a04b)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67703bc82d7415d6075303a88035c0d7209bb0682807dc198a01e708188235201830043009b81d4c0ea20005048e800040d0a00070753819e40d6e071f0060803340d260b7903c881e1c0cfa067b0410802c419ae003f006b81ae41a0900cd806081d440ea601a9040681c7c0d6e004303b5804dc00020685018881bdc000e101f034381dcc0eea067903bb819dc0ef20b5d0575808740cf6078903c1819f4166a0821005881a04007e00d7035c83414198a0be9046a403060e3e06b7002181d4c0ea20005048e800040d0a0311037b800ac1caa0007080f803dc020601f701348079c00ba081f010e819ec0f12067d07a38027c0d460157045a4017602060101000381d4c0ea2067903c881e1c0f1a067b0410819f419ae00210022c2df411690043809b81d4c0ea20005048e800040d0a0311037b800ac000e0ea7033c8010c0d2607eb0022801740176091f05da82de40fd20b2702d48131c09860835033e82e0409d2068d0345832fc165e082100d481a040d7a080d011b803dc02060ec28024c1a8c009100bb80d88002a00bb0045002181a4c026e075303a880014123a0001034280c440dee002b072a8001c203e077503ad81dcc0ec2067903448350c18c20221033d8017401ee013100fb8079c01760697000e806c4037208b503458103c021e012900a983f9a0177077303a981d440eea0679063083a9c0d2607eb05bc81fa4164e04c305c0813a40d1a09bf041040176008a013703a981d44000a091d07538010c0d2607eb000081a14062206f70003819e400ba0e2505bc816a4167604c70261820d40cfa0b8102b781a2c165e00bd00d481a0414d605868022c04dc0ea607510002824741d4e0043034981fac00020685018881bdc00560e550003801140d120d4300f2807dc03f600f7002e8131c09860b710345401160086069303a981d44000a091d000081a14062206f7001583954000e0045007b807dc03ca082f038c801be103a048d07b440116026e075303a880014123a0ea7002181a4c0fd60001034280c440dee002b072a8017416f20b2702638130c008a067d05c081a3417c2068b0406802c4027e01110552401760086069303a981d44000a091d000081a14062206f7001583954000e075f03ae819e40d2e001d0712802ec0182067b033e83f1c1d5e0f2d066b83aac0e3e0e6d0194823f403ee003b007c80174196e067f08078306a008b0ea7034981fac0dee075303a882de40fd20b2702638130c1cb60b81027481a3417c2082100f28006c03f60b7a8021c04dc0ea6075100028247400020685018881bdc00560e5500038407c1d4e077503ae81d6c0ee6021d010d81c9c0cf607ed03ac81dc418ea0043040e801141aee00f9007b83874123e006f001f8079403f6027500848203416fe0e5b022f803340d6e0401012b834220213075303a88407c04360001001581dcc0eea075b03ae804dc0fda021d033d81d640ee20c7507538010c103a0a1b041181a140dee00070188801141aee00f700028247401f2006f00838071c1caa0727001f8079404ea020100fd807fc1c3a091f072880fac07da067900b3804140316045f05d580334051a0b1902d48139c17fd0107833d83a9c15d60687033b81dd40ea6075103bc81dcc0eee0679046782e6411960681046380e54100e0b1504f1819f2020b01c700b38062c052a00d380b781ab402e500cd83a881d4c0fda101f034f83a9c16fe0e5b022f81adc02960401012783422007f0aeb0343819dc0eea075303a881de40ee60777033c81b8411ae08d9046d81a6c118608d3058a8231c119608cf001f8068c1019006f83a981d4401ae00d305e981fba008b075303a88407c04360001001581dcc0eea075b03ae804dc0fda021d033d81d640ee20c7507538010c103a0a1b041180014123a0e5101f581c9c0406020f034280c440dee0e55000381a7c0d0e077903b0807dc04d201e700f28393c1bca103100e38139c09fe04f3027e8247c1b6a02610410820d416260d710462829b41192009f05c7823440cfa0eaf05b581a7200870001001581dcc0eea075b03ae804dc0ea20753080f8086c0fda021d033d81d640ee20c7503938080c041e0005048e81a14062206f7072a8001c0d3e0ea7034381de40cf200430084807dc04d201e704e4807941bca01c900ec8075c0d1e091f06da8286c136a0455009f820d41626040305e38231407de08c9046881a74008a067f006682e9400de00cf82d4813a40a4604bb05a982d6a00df023d03a981d4404c20b9106b883072008b083501348058c0e4e069f03ad81d4c0ea20761035e8091402ba00450130835c402720a6c8022c1a14019e01070082819ec0dee000703a981d440cf200450341806d4072a068105cc801bc174209bd062881adc167a0c1c80dac1d4c0ea2091d02d4819ec0eb2067904ca822b40f76091b067483c0c009b0b1902d2401160cf60759075381d4c0ea20c1101c78219c123608ac8021c00040056077303ba81d6c0eba013703a881d4c203e021b03f6808740cf6075903b8831d40e4e0203010780014123a0685018881bdc1caa0007075382bac0d0e067703bc81ddc0cf20d77007c803dc1c3a091f009f807c4008a0257076d816a40d02039501d58201c132a0819033e83c340d6a00b900268235c035608d9046d81a6c118608d3058a8231c119608cd046781a7403660dad000d8010c0fde0cc5035081a94174a0d1b076b834840e6a0279059682c6403460b590405406ce0cfe04e907ea406ae0cf60ea703a981d4401ae00d305e8404fe15d60687033b81dd40ef2077303bb819e403ce01e500e48075c00d3008b05cb401160ea20753000081a14062206f7080f808740cf60007070e8247c000a091d00aa803dc01f20d77001581dcc0eea075b03ae804dc043607ed03ac81dc418ea072701018083c0d3e0ea7057581d7c03e6027501308052c1ae2068b07ff8284407c20b950450802e4008a0681046b80e540676091b009f836b40d7a0c270034404fe0cf60ea7019d804fc0d09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1034280c440dee002b00038407c15d60687033b81dd40ea6075103bc81dcc0eee0679041a8022c11ae00c10345830741cb604d102618134c101a067d040f8068c0d6a021d010d81c9c119e067b046581e0c118e0821058a8033411b208db034d8230c11a60d77005880104009701030025403360d0a0311037b839540d0e077303ba819e40eee) (ReplayFast.packedGroup 1 0x60c1c7c0e320693034582074016305a90045c130c16e5006f83a981d4403ca082f039381c6400de06928020c010c026e))))
def a21 : List (Nat × Nat) := [(31,0x68032411606102e80f407401e), (32,0x7e83241160790308174060005), (33,0x16008b03c8184060005), (34,0xa084b02500ac054014007803801800bc05a0290120080018008), (36,0x12c05601b00780300168030012005), (37,0xa082b00d803c01800b405400c), (38,0x2000ff07e83b81cc0e406f02f814407e), (46,0x2820f1058822c0a003c0180080018005), (52,0x57d07e83681a00c905d028813c09c04581840ba05a02100e804401e), (55,0x2c00ff070032411608003081700b0020), (69,0x8003fc1fa0f1074033c19a070), (88,0x3fc1fa0f1074033c19a070), (93,0x1a00c904581f40c205d), (96,0xff07e83a011608604201c00c2051), (102,0x700300116079030814009003801800bc03e00c), (103,0x7f83f41e20e807303781ae0d005802bc14407e), (105,0xaa03500e805c02c01540a4005), (130,0x2ac15406b03500f206903081700b605802b815408c005), (131,0x9904582200b404101e80e805001e), (159,0x16007e83801a00c904582000c2058028013c074020), (213,0x2e011608802080fc05001f), (217,0x2800ff078830016008b03c81c40c202e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x675066281a5c000e101f033e8382c1876005300a280a6c1d69001f834b800a40d260ea703a981d440002081b0643800ec01ee00dd02e581dfc203e0033073d81a64129a02f705ee8337c0a3e07c9040080504001209a5033d8320c197a0217010583c4408b2006104c68006405b6028b014481fbc0d1e097501d981214109a0bd4800cc1a5c05ee06b703e4819e40ea60751033a83314000a069300038407c0d0e0677033881d8c05ea02e3017380bac027606ad079880064003e07bf014d81b8c162202c9025f8213c12b2067c807bc1d4c0ea20001040d8172c0efe101f0019839ec0d32094d034b80bdc17ba0ea7066f81adc10020141033a81a1c0cee067103b181de40de606eb037780024134a0db5033d8320c197a0b1301108085c04160459003082314109e098d046480b7405ea02eb0164804f4027602770089804b41956081c806ec1d4c0ea20001040d81a4c0b96077f080f800cc1cf6003b034c8253405ee0ea7064382f7419be06b7028f820040cf20141033a83314000a0007047e823ec120208f7047c80334001209a50641832f408b202db079b80a5c01af06ad000c403360ea6075100008206c0b96077f080f800cc1cf6069904a680bdc17ba0ea7066f81adc0f920141033a819e4178207ef01c4802dc131a0f17079b82dc41e6207ed03df8317c1f9900b7834c820040ea60751022c8112c08660c830411838841961003b87538407c0ea6075100008206c0066069302e58337c0efe0e7b028f8321c0cf20141033a83314000a0007034381dcc0eea0777033b81de416ba0aeb075083de41cee059f058e81c540d7a082304d2812fc1af206f3005f819f2005306b703a981d440002081b03498172c0efe101f0019839ec1d4e0c87033c805040cea0cc5000281a1c0ee6077503bb819dc0ef20b5d0575819cc0f5a0029075083de41cee059f038a81af4104609a506bc81f6c0de608f9049181fbc006303890601400a61d4e101f03a981d440002081b001981a5c0d2605cb066f81adc0efe0e7b0643819e402820675066280014000e0687033b819c40ec6069905ee80bdc129a0029033d80084010e06f30710838940d120a69007e8391c0e3a0295007f80b3c116a02c70664828741341002983a981d440002081b03498172c0efe101f0019839ec0d32094d034b80bdc1d4e0c8705ee836040f5e07ad039a8337c0d6e051f03e4819e402820675066280014000e068703bc80884042e020b078881fb41e46045900308263409ae003106398121418de07150341821dc0516002906fe830cc12f602eb0176804ec027a0f3100968303c11920159046281aec16260db48014c2544005202e5001d400c6073e0001034981d4c0ea2081b080f800cc044207ed022c833ac0efe0f23078881a640a5a06b702e5839ec1d4e0c87033c805040cea0cc500028001c0d0e077303ba81ddc0cee077905ae82bac10460c4706bc82814195608210089810940062097501c480d4c0de60f2501b5400c60cf2075303a8833140d060029006e8292c153d000583498407c0ea6075100008206c00660007075381dd40ef20679036881b540dba0141033a800140cf60221038381c040df6003103f6820240cfa0f7707e3819fc0efe0c8702e583de40d2e0cdf0272813b409be04f103ee81a6405ee068d025f82c4400c2000301cf825d407aa068301c9802f4101a0e7b06c88311c083600b6805ec0bdc033e027d0681802e6054e0ac28001c1a5c0cfa101f03a981d440002081b00a0819d4000e06810796809fc000603a7043d402de0ea20753080f808840fda0001040d811640d320707040481dfc0e02067d036e81d7c0eb609a501cf825d40a5a0c3301ea80d1c0d0603590145810bc12f60113017583caa00c3075303a8806f41e2e04590406400160dba069303a981d440002081b001083bec0009002183a981d44001208088002c1a5c0d260005034c80bdc1b02101f03a981d440002081b036e805040cea06d50368800cc000e077503bc81d840cf20703037e819f40cfe0c6b00108335400b6021907e783b8401fe013100a3812fc0d1604e50285813b400320d03058881ab41e7200030406827ec0d02052d02398018408b20c6706238218200c3075103a9820340db206d1034482c3402520a6f0511400860dfa067f0381819f40d2e0e250349800140d3202f7080f81d4c0ea20001040d81b7402820675036c81b440d960033075381dfc0b960039005582c0c010e0e85028f833c40d0206830344813340d16027f00018391c021601bf010f8333c1cf6068f022383c5a000b06dd03a981d440002081b009a800240dfa0f788000c001c203e075303a8800ac00020685037b80c44000a091d001081b7413f2025f038181bf40e0e00c907e7819fc0cf606970345813a41c4a0e6d076e8014603ee0043865b8211a0043013703a981d44000a091d000081a14062206f7001583954000e101f0021801040fda0021034b802ec00de01f70432838740cfa067b03c6801420083021b011081a4c0f22067a8010c1d4c0ea20005048e803040086076b009b800040d0a0311037b800ac1caa0007080f81a1c0ee60775033c81ddc0cee077905ae82bac0082006f00fb809d41aee00f9007b80084043a021b01078080c0cf6079103c481e0c0cfa0821035a802dc017200bd006682e741b5a0681046b823640fde08db01c581a6c118608d3058a8231c119608cd034e82e9400c20cc5035081a9411aa0ed705f4809e41015006183bc81a1c0eee0001034281bdc000e0311072a800ac0ea607510002824740082006f00fb835dc0cee067903b982bac01ee0043080f804dc018200f90010808740cf60789033e802e411ae0775035a8086c0f06082100668236411b6069b04618234c162a08c704658233c0f2202750100807fc11fa001b0030820741ca2009f01f480fb41cb60823008282032004301ef000383a9c0ea60751033c81a4c16f2079103c3819f40cf60821035a8335c00420a63047e403061d4e075303a881c9c0181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x190641838841c4a00fd00818051c03ee02e9006640066003e0697001481a4c1d4e075303a88000410360c87001d803dc01ba05cb03bf8407c00660e7b034c8253405ee0bdd066f8147c0f9201410002819e41e4604590030819ec131a0217010583c4400320bc103f780e2400a604bf01cf82c44155204e307528208200a706b7033c81d4c0ea2) (ReplayFast.packedGroup 0 0x33077f04008321c028200050003803dc003e))))
def a22 : List (Nat × Nat) := [(0,0x4581e40c2005), (1,0xfc06082d01600a804582000f206c02e00b0048005), (2,0x8b03c81c0062005), (12,0x7f03f01e40f107683a01c20d5068030416a0b0045821810808003f81f40f2070034814009a005), (16,0x3c41600a904581e4080005), (20,0x3f01e60d506082d416008b03c81c009a005), (24,0x3fc1e20ef072030417c0b705a828812c036), (29,0x7f83c81aa0c105a82c011607d03c81c009a005), (32,0xb104581e40d2049), (33,0x5001800bf0400104078038), (40,0x5841800bf0400104078038), (48,0x10007083401920a004581f40ba04d), (91,0x5f82000fe07083641aa0d0058028013008b04001e40dc041), (92,0x11907c02000fe07903a016006e019), (94,0x7c02600fe07d03c81540700370100064010005), (96,0xff07e822c0c2051), (107,0x11804c016008a0380100064010005)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x198014800ec0d3202f703498407c0ea6075100008206c00660ea702e5800640a3d
def a23 : List (Nat × Nat) := [(12,0x7e03541820b5058022c0fa079038014009a005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2087 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2087 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2087 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2087 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2087 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 5, outRef (320+i.val) < 2087 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 325) : outRef (i) < 2087 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 325 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 325 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 325 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 325 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 325 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 325 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 325 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 325 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 325 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 325 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 325 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 325 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 325 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 325 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 325 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 325 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 325 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 325 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 325 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 325 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 325 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 325 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 325 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 325 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 325 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 325 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 325 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 325 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 325 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 325 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 325 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 325 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 39, newAt (2048+i.val) < 325 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2087) : newAt (i) < 325 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 6982
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6982 < 325 := by omega
    have rr := routeEq (i-6982) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6982+(i-6982) by omega]
    change Replay.Sat f (wantedMask (i-6982))
    rw [ne]
    exact good _
