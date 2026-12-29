import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x24500f505c090e05bc16e243068b14584b5135c6f013646f25d3c23a1bfc6121840660182466319e4167059466519901611984160057c61d184c61f02ec0b802dc61618540b518440b402cc60f06841a50c281b314743aa038c14a0ee83b10e94147051014305042910a20281020012e else 0x2a0cc982a30c1e1c5099d1c4c98b1c3c98a1d0c998265d77e5db175318d48fd192c63618fc92219d4921248066719c891d5dad7635d485d523285db187061b2cb0b2a2ca576a5d4437d0e343840f783cf24683ce28489160f349155d8975027c49a0092029b267c8e10a588df244090f) else (if page < 3 then 0x5e497815dd976f5d583410d08eda3b657915e297805dd576e5d95755094825409542630974ddb3768e0f3748185060818138381803824e085df4df1375804d37800ca37780c9375d7895dfd7745db57645d508112b4081f206881721d8ce330d07e22a147de33a0a922a44c3230a87e1 else 0x22048801f60fca43847eb1f9cfc13f150dc3efcf6d1ee0f5d3d70f673d910745da469a1db4eb41da8ea93a9c7811daceaf3a9979e5e4d759380865219386515e085fb18b062818ac62a41ac629189ce2f16945a4168c5af16b059816cc5a016ace905e717570e3c3900e503ed386579b)) else (if page < 6 then (if page < 5 then 0x5dc575c31a8c7931d4c6b31c4c6d43fd2d243f9212313cc3d31390e630f0c4543892e631310e547e0c494b4d2cd2e90ba02ef0ba32ebcbba4214ba22eb907f2ee11ed2e84bb72ed90834aed7ad5ea57a05e557855de17705d6caf82bf0afe4914ab63f4cfd227149c427089e8270c9ea else 0x502462f54b1408519048617294fd0e7c3a10ff54f553c94f050f42a352214814ff54373614d6b3630d7035ecd7235f4d8735fcd894730d8d4c8d7bf5e60cd4333cccd33c8cf133d51525ef97ab5e897975e1d7725d74cb132b8caa32b112b488d22248857b55ec97aa5e857965e39786) else (if page < 7 then 0x2d1d61d2d1961b2948a692950a5f53e94fb51e49ff281c9fe2818a0528049fb28109fc280ca02242093351555d551515d4514d5d32211507556155c558d46d1b246ca1bac6cb1b5c6d11e6879454b54831e5d545521552b54a46541a28689551c68751294495511543512063054c062e else (if page < 8 then 0x402169554396a954416b65a98fa43ebcfd753fd6895a796865a14f383ca8f303ddced65a6d69a5a6547d39e4e7b3810e2a516d4583724dfc505cdfb5058dff37f941559c966f3364cfa56116075824cfb58155685594c8955996322fe0c062fe4bfc553554c552cb6f2dc561c2d24b48 else 0x57a95e957b15eb46e51a546c91aa46a11d5567959f5bd95a056756c444fd15e563d158562d6bd456958c5bb96b95bed6bb446d13b560513555f16af44dd57e5b816ab5be56de441910355c956b55b957043390cb5549554418104e415d05354e1537404101140816d15b20ff04031512)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4c7531c4c6d7255c997244b892de58d563858d16365bbd6395bc96375ce52c34b5d62a5b8d62c5b892dc5c6162b5b956e45cdd6174a612904a552934a492b04ad52b35b252b24ad16ca5c8d72148dd23348d124d493d25349392515835254584d6c1583d71c58456bf5cad5e8579d5ed else 0x1c8c7221c847201c7c71e1c7471b1c687191c607171c547111c4070e1c3467019b866d19ac6191528548151c5461510543150453b14e453712e04ad0f603d60f543c34f6970a5c2d70d5c3170e4f053be4ef13bb4f2970559417065c216484e193824e053305911645591972e5ced63b) else (if page < 12 then 0xc0d2ff0c092630c042fe40fc2fd3e7c2fc3c802fb3a102f95344dc20c24d200bdcbf30bd8b680bd42f45330308532030712802ec27e09f727d49f427cc9e627909e2277c9de27709d7274c9d227449cf27309c9271c9bc26e89b726909a2265098f26149831ca87291c9c7261c94724 else 0x2d40b7a2d3cb4e2d2ca3f28f8a3d28eca3128b0a2b28a4a2228813b24db88c24c208c149b88c0434905d22f0fb23d14e8622e4d4322e08b72de08b54eb135e4c012694104f3f3a14d222dad51b11b446b11a0467117c4511134443129443d10f043410c842b129040b128d3ab0c1135c)) else (if page < 15 then (if page < 14 then 0x3e5cf953e4cf8e3e00f7d3c30f093c1cf063bd8ef03ba8e4c3928e48391ce4038d4e314efd38a36f532036f129a36ed05e36d8fb336c8f4b3a20dad3458d133440d0e3420d063414d033528d012f7cbde2f68bd62f44bcc2f2cbca2f1cc072f10bc32d88b612d80b5c2d64b582d58b53 else 0x2cd853825fc97a48b8cbe0d9ccbc0d908e70d788e6287435f2878a1123800c123788b422c88b119983c00f246144458c9e1fbc7bd326c7b50da008e0d6408c0be82f30bac175058c14b052414802e4190036980260053434be52f7497525a495d0aa42990a3427503440c903140ad024) else (if page < 16 then 0x53914a6534d4d056395875601579532957654714e5501940450094cf531d456513144b511544050294034f81457514944750f1413504140750053eb2d00b3f4070f733dc922847acf71487921c2868a1c286d22024ac93024bd2c148911fa4068dac36acb9432d4b93285ca153264a16 else (if page < 17 then 0x5cd96b35ac97305c5172857fd6a45a8d72c57755e0577d68e5c7571256d95c9571d6d95a7d6a1599d666599566455ed57858fd62758f55e454215e153694ec59314ea57454e7573d61953a561858014e857f15ce57e15f7573541157315c357095c1570158953dd54a55254f454d5534 else 0x49ec0a94df02624e30784082d47c3a1c1b9413483519ec65d2aa141f122c655379471209654be4460ca43424eab519947f466d1971960f2d2d94b694a795bc56ad4aa0f88a5b1248b734ea46b931608c929a957452b54c02e94a190d691a409a48981fc92882998b863068f4d5b7173a))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x509cc4441d510e1c052ce1b706b43718e9a1c104a6548522d412cc5e166928917706d31630740403853d29752712c0d29c46085632db04bc5fe5270162d16b469c6b717752991cc552332bc7ab1ac540f49e832e0ccced2400d2ba46c0b6e2994e801b0c6dd13153f916354b40799465 else 0x4d48b541db8d0022d930b0b7489f22708940b808d9234c8d623548d823503370cb432f0cc43360cd43750c94108043010a042c1090170063018006201a005e01748af1eb402200e80ef4780c933024d9d36a8da9443506341913c35ffd7fc5fb57e85f9d7e24c852cc0eed17d4650f4c) else (if page < 21 then 0x39b4a90204ccc92ee449a30986d22f553771b213ef0e4929128f147630c509f31bd5f349e542530589111b9d5bb339d5b856e44661194a891b404771970f614fb15ba49bca2619e86e44fb526429555b32d105d4176449c2b106ce526122f39c8e68318c6c72b34bf511b93664df5350 else 0x1ab4fec47711de4c5c1d852490592fed66310046c61008b5f266d26c57c035722945da2eecfc457c55bd3004dc130dd4220b68404492cb434a38a3a28e4a5c4a6d3fb1090e712978e6151e8e4549989891798df81b646bb31a0cad49e0cde2d30c534b3c34330bd3e14dad0d12fd8b41)) else (if page < 24 then (if page < 23 then 0x1aad3560acc6941fcc7f416714d73c54ce007d433d4fd8bed3a055ae1f1cf1b4a7d26503111a03a0d1f14dd559441553a611f847202a013f2eb412a2dec19e3dc027902612f64fcc3521c1d3b8066c2472d9c54e01b4f1749f4ca8468888b4a3c27509dc02456995a523405b52eacfa7 else 0x4e8145e096128d51ece591ae85d8201538b18347fe17300bc39801572d08c0e064424f52c980346580ac1a9c7061f186d61a58437034d4364da53fe2298da707e41cf495926a31d87f8098011652593f84fd0f8d56fc37332e53b420754772ed024c09180b02988a632dc11b6092c140) else (if page < 25 then 0x46b505408c4e702bb048209a024e4c2455f52e8ad74c60f3529cc1bf08d11a11464b6d47c117e466455e2b3d0422dd4b77202454013bc9b514f94702dd8b9c07bd3f1119080713a4eac51cc80320c099942e14b633ad30729386cf2b4d4783cc405b06c8223360cb661f0940008506c1 else (if page < 26 then 0x56b4eb0317cd75480c6ea338822739d400a54542d00b382cc0b0c0070b0800e00400190060014004800f12882c7010c65b367c88a34bca23064cf510cf0c5a0be07b22c8137b1b989131acd3fc089059e36088da07c4238070cce607c919a580cc301a4148f2d7528649dcd5615911ac else 0x1b340ec0fe06ed3e68056221d0a240884bf3ce812107092e73b2c09700a879d38c12fb4e743af45d949151b0d8b3c845ae2940f133c8880412d0ae0014003948f01d5379012615fcd194d14f102f99036076404e0fb01b80bb41d349b50040b192fa39d92fd49790a408acce452cc074)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x3e04ebc3ae9363462136d49a022d56a81d74580ea8146059b556409601ece2139453833a352594a143780734bf142c0bce34102b206bd3a44e9cf0f07d86f745ccb572f64a4c457d19c1ea0bc21efcc03290cf1d08c119d14543a83e50f001a4cf254d450ac23b8f1246191892f148c4 else 0x81413e02742283ea82a40298e6e01c059945c825716d0dc03c987c91580905459825f002003846d425045f007c00104bb1af4fe80c4128c193416649d52580cf9296081d02d2b202083b281f718c8c2949705963e3056107b864720bd02a3bbc0fc01501d2045d02349551b82b1d471) else (if page < 30 then 0x1e7cb6307d0473460015d0468e532f9142d48b12743eb0f4f4930f080154e3d02544f70508cb3164ce0d5324ddf228c19941707c3011c7460ac42a8120c49305ecbe703d88881e80cdf2aec34f29fc44a061cb1f190c496089519e194cdc807cd1870d347a20b70c410990c2800a5424 else 0x6dd1aad6a49a4868adb726c55a6b69fda106d2d9f167e1ae06d8daa0660d9456681925630997665098d163b186f67459c866dd87a668d8a6653989865199876081909610d8bf631185666d508b2ef852340dd40b45e80a002445e23d0c36002205e4136c094023c61e121503c02e80a4)) else (if page < 33 then (if page < 32 then 0x8189e2a787de0d7b6de397b7de0e798de987a65e647ab5eb17af5e097969e357af9e057905dc17785de3744dcda74f5cd0733dd3f73c5cce76a1cdd7399cd27519cd17329d27771ddb77615bf07299cb56f7dc446e39bad7315be87119c6771b5b2d68859e06bb99eb69f1a8e6c85ae1 else 0x7d71f407f91fd77c91fde7eb9f647bfe05681c60647d9def97f2def87bd9f027bddfdb8001f067d3df4d7f35f567f89fed7d8201c7ca1f2a8021fc07f61f4c8065f417f39f987f81f017f4df447bf5f0e8011f6681d1f7280f605f7e7e03e7f25f797de1fb37eb601d8045f227c66058) else (if page < 34 then 0x85ca0a984e6112854620085ae13c844614e87520f882920a682961e4841a096842614384be13585d6217843a0aa829e137859216586e212d849e20b833211a88061ad84920d6852619785da14a8872170856214884f60c98502095824612085ce1d7836e1a0878619684fdf837cf1f3f else (if page < 35 then 0x82c61a986aa1a8831214785e613e83a616e82520f687321f587da1ab830e1ec847a0c182ee20382fe0c08242088831e11c84661d08462205845e08c83ce0ed83220d3838619387f61d287f21b086ce18f8352166823a09785a213387c608d84b208f827219285f2138851a1fa887a21d else 0x2220846e20487e21288476121848e1b2831a19882c212982d20b582f608683960cd871a1ca))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x8bb0d21380dd0db0c40e712913f0781810081550eb15d0270410810201620b714015918602213a09311c0472bd1e10141163028d902803d14910510200e17e0ff13b2110640361710600f30ba03110621c09909c0de1440c80e40e007c00d04a else (if page < 2 then 0x1560bd02d1430090fa8d305308f09a09d0910da28c09e0f80d311d11e08916c02417a08809003413702b3c318f12f0630cc05601b0191a33bb2f016605917d0040171d60ab11f01c11a18c09b05010301204d15c14713111402c0e6115278035 else 0x2f12606612102e05c1452081200ea16015b0cd08b0aa06942706200a07900500710a0c202a0030330b30060c304c0100ce08e07a0940371180d916f17b07012714c1ae13519013311b0730381580260672510800234ee1c201618b09207d0a1)) else (if page < 5 then (if page < 4 then 0x1361cc1c90432560a300104f07108a09805800005a0020180960c512b0850151170a621d00f00b15a08725919412d08407f5450e10d40570dc0680fd0f90a70e55070250c619118813918d22d1341000511230d100c16e01a04b12a0450c7169 else 0x3010ee0b50f50bb52007713213d1080742790d82e706c2c50f70bf0fc14a29e2702461d150d1c520e0b815e1570a514603210106d14d20404813e07e03a0131703250c91990211f41cb0112af2b90f01282bf1c41920cb06a22906f14128f130) else (if page < 6 then 0x750838d50420e20d715f0a007b13c14805b03c08d1420fe1b010f10c0491610ed03005417f01d03f06e09f16d0fb12e14e18e0520460f103b01f0820df1760441bc08c0721540652f12430f60a93a812c1531825b81750290402c920603e04e else 0xe82861dc10e0ec1092100550391e50ef20f1500f408619314b06b26b21809501e05d14f209329)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xb2d043773ad45f228d4d844806652c7c19695faecfa443229e8a1c1822da66a4389e222dace12cc502eb14b8f02a211d6208b12a1ca07385c02c7732b4f6345528d5655533c5f2f3 else 0x6fc610202bba7558369ce6aff3547549ee9681d923b31c441560d9452f6a012302bb340fcd66b06baba3c8aef46d97b25683c575944c7c50092a162002d91a11d7185557e5f05f44) else (if page < 3 then 0x97668fd9a9d837352415e6a7b9a5266b359acd66b359a292c6999a6b3a6439a7d6690178b19c4ea08269d812f5cd3bf0a9c12a08e8673ba7ae553593d8d8687262dd8e0bf5605c88 else 0xadc1b12db09e9ae7097d36798c0766ab70bc7cfad595192db35991c90daa04cd5edba03ab81c78da1d9cd3333bd66b34dc378f9919acd27d665f8366a260560b49dc3a512a3359a)) else (if page < 6 then (if page < 5 then 0x1bc666f760a0999e3d32bfd24cc484e08d0030d81c34a76b0c710a4aafb359a64e6978b7289b4dc244793f349a7507c8445cd66b359ab765b356dcd2a72936cd02c339a258623ccb else 0xb3858ad9a4b9a7359acd55a8d9acd66821154c31ac46bcd669819acd163359acd0b2d6b5bcc8c62485a394528c911fc6751a4e6b358dc157e3894c4cb0357523c8172063e5c6042a) else (if page < 7 then 0xcd66b3554cd66b359acd66b359acd66b356fcd24f359acd66b359acd66b359a2de6b359acd66b359acd66a259acd66b34e2c541da291315799c4e41e6b34d0cd0a3359acd5206b9a else (if page < 8 then 0xcd66b359acd66b359acd66b3510cd66b359acd66b359acd66b359acd66b219acd668439acd66b3597cd66b359acd14f359acd66a519acd66b34fe87e69fb9acd66a4d08cd217359a else 0xcd66b359acd66b359acd66b359acd66b359acd6699b9acd66a099acd66b359acd66b359acd669d00acd66b3586cd66b359acd6682793c7497359acd66b02b8cd50b351bcd66b359a)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xcd66b359acd66a6841cd66b359acd66b352acd66b359ac3e6b359acd66b359acd66b359acd66b359acd669c79acd3ef359acd669139acd66b359acd66b359acd4a7359aa766b359a else 0x84e68459acd66a199acd66b359acd66b359a86e6b359acd66b359acd66b359acd66b359acd4af359acd66b359acd66b359acd66b359a80e6b3472cd66b359acd663359acd66b359a) else (if page < 12 then 0xcd66b359acd66b359acd66b359acd66a9e59cd66b359acd66b359a9966b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66a879acd66a619acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b019acd66a299acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd07a7f9a)) else (if page < 15 then (if page < 14 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359a2d66b359acd66b359acd66b359acd66b359acd66b354bcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a) else (if page < 16 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a31e6b359a else (if page < 17 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a57e6b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd21b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a) else (if page < 21 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b353acd66b359acd66b359acd66b359acd66b359acd66a4f9acd66b359a6a66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd669bd9acd66b359a)) else (if page < 24 then (if page < 23 then 0xcd66b359acd66b3547cd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a) else (if page < 25 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else (if page < 26 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a) else (if page < 30 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a)) else (if page < 33 then (if page < 32 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a) else (if page < 34 then 0xcd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else (if page < 35 then 0xcd66b359a1fe6b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359acd66b359a else 0x6683b9acd66afb9a3ce6b359acd66b359acd66b359acd66b359acd66b359a))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xa905380a404f26053019806c02e013808800d9c052027003e701b80a404fb80a404e007bc052027003ee02f014809e400a0030010004201e00e0063081040420118202100c80460808403a0118202100e80660808403e0118202100f8066321118c016007002000c80580280089902c80840333205900c80566404201900acc80840320179900c805c02b3209700c805e5c0ae03700bcb80dc02e007ae03700b801e5c06e01f00bd701b807c02fb807c02e007ae03700c805eb806402e007dc032017003f502a80d402b3209500c8056540aa03500aca815402a0059501a805400b5406a015002ca80d403a015aa03500e8057500e805400b5406a01900ad500c805400ba806402a005d403a01900ac40120030010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200c00448814404201191010804401f0e047013805c01e007802800d3c05e00f003c7813c02200f9e02f008803ef00f804401f1e011007801e7804401e007bc02200f003fc02200f003c9014806401324052011004d201900880269008802400b48044012007,0xd1c0ced0c890c5b0c2d0c000bd30ba60b420b140ae60ab80a8a0a5c0a2e0a1809b409850956092708f808c9089a086b083c080e07df07b107840756072806fb06cd069e066f0640061105e305b405860559052b04fd04d004a3043f03db0377031302e402b50251022301f401c60199016a013c010f00e300b50087005a002d0000) else (0x2080fc06e02ffe04101f80ee080fc07602f8203f01d80dfc80e4052019f204101c80a6080e4052019f203901a80a7901a80a403304072035014f901c80dc033e4072037014c101c80dc0533709acdc25337088cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b7701f80dc04f6e037019805edc06e033013f701b80cc04fb80cc04e017fc06e03300bfe037019809e6a1299a84666a1119a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d4048014b501a80cc02bd406a03300ad980dc06a033e603701a80cfb01b80d40672f094cbc2232e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e03f017803f780bc04e00fde03f017809ff017809c01fbc07e02f015ef01780ac04f780ac04e00ffc05e02b013ca423329088f482a40d2029b905480e40532803400e00600290130090011520690148026a40d2039014d481a4052025a90148094013520390148096a40d2029013d480e4052027,0xd1e0cf00cc20c940c660c380c0a0bdc0bae0b810b530b250af70ac90ab30a9d0a870a2309bf095b08f7089308650836080707d907ac077f0752073c0726071006ac064805e405b505870558052a04fd04e704d1046d040903a503760348031a02ed02bf0291026402370221020b01dc01ad0149011a00eb00bc008d005e002f0000)) else (if page < 3 then (0x5342834d09ad3425f4d094d342234c06601700a004d02501100194c06601b00a004d0250110019ac09e04d025db0278134097490a0d2426f4909ad2425f49094d2423349088d20190058028012408c044004520190068028012408c04400452019006802c012408c04400452019006802c014009204600452019006802c014009204400469028812408b640a2049022e9028812408fa4092047022e3813c08e007ce049023801eb812408e007c7027812408f3c092047003e7027812408f5c09e049023d142679a0c5026811688134092045a203100c80540260114084004c502a812408b54092045002e502a812408b34092045002d5026812408b4109bd0426b41097d042534108cd0422340060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00410204101f8086040fe04101fdf81fc07e037fe03f01b807ff80fc06e02ffc06e02f00fdf81fc08203fbf02080fc05ffc08203f017df810407e037fe04101f80de080fc06e01f,0xc7f0c690c530c3d0c270c110bad0b490b1b0aed0ad70ac10aab0a950a7f0a690a5309ef098b092708c3085f0831080307d507a70778074a071c06ed06bf06910663064d061e05f0058c055d052f050104d304a5048f04790463044d0437042103bd035902f50291022d01fe01cf01a001720144011700e800b9008b005c002e0000) else (0x7082040c2021e1030817c0435e06f01f80c005f02d015803dbe07f02f813f7c0fe05f02bff02f815c03f7c0ae04f00fff02f815c09ffc0be05b027ff02f816c0af7c0b6057027ee81f40ba04dfa05d0268077740ba055026fd02e815409bf40c205d026fd02e816c09bf40ba05b02ad6424f5806c01800b205602a0120031e40b204900cf90308164093640aa04900cf902c8154093840b2055024f902c815c033640ae04900cf902c815c093640ae055024d5c293570a0d5c2235606b01d80bc05802b814808d5606b01d80bc05802b814802d5606b01d80b0057029011802d5606b01d80bc05802b811802d5509ad501a807402e01600aa04400a7502e815402b740aa04500aea81640aa015ba05902a8057a81740b2055ea0550298056a814c08a015a803400e00600288138098048d10288124023c40a2049008e10288124023a205102680470814409a011a204d02480478814409e011a204f02480468813c09a011a204f02681269e149a784469c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f023003b7813c09600fde04f025811e9a149,0xd1b0cec0cbd0c590c2a0bfb0bcd0b9f0b710b430b150ae70ab80a8a0a5b0a2d09ff09d109a3098d092908fb08cd089f08710843081507e707b9078b0775075f074906e50681061d05b905a3053f051104e304b404860458042a03fc03980369033b030d02de02b002820254022601f801ca01b4019e013a00d60072004400160000))) else (if page < 6 then (if page < 5 then (0x2f2129bc8446f008003c81d80e806802c00e2f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f207502cfc82040f20758103c81d40b3e40ee075034fb81fc0ee037fe07702b80dfdc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07301bfc83d40f20758103e81e40ebea07502a80d7a81940aa035f503e81d406bf40ea05501afd03a819406bea07903a80d7d40f207502af903a815406be40ea06501af903a81940abf40f207501afd03c81d40cbd40e605501afd03a81cc06be40ea07301af903a81cc0abf40f2075039dc429f710a6dc4293710a0dc426b71097dc425371088dc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b00d00500187883bc0e206fef03f81bc05fde071037813ff81c40de04ff206902480a7881a4092029d206502480a7c81a40ca029d206702480a7c81a40ce029,0xc860c700c5a0bf60b920b2e0aca0a660a0209d309a409750947091808ea08bb088c085e0830080207d307a507770749071b06ec06bd068e06600631060305d505a605770549051b04ed04bf049104630435040703d903ab0395037f03690353033d0327031102fb0297023301cf01a001710142011400e600b8008a005c002e0000) else (0x6a826412a0859d04c825402baa09d04c825674132095042e802c01400910470230111600a0048823811808800868824411e011ef06782bc11f9c09e048023c1140860076702b813c08f045021801d9e0af047803f3c15e09f047e782bc12208faf04f824411f3e091047821ea4132089004e482a4132089a904c8244113520990448216a4132089043c04102071020c081c40c20418082040f20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0388106040fe079020c081fc0f20618103f81f40830207f03e81e6fe179bf8506fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81dc0de03ffe07b02f80fff81ec0ee03ffe07b03b817efa179be8536fa149be8506fa135be84a6fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa07b03a8177ec0fe07b035fd81f40f606bfe07d03d81aef2157bc8556f214dbc8526f2141bc84def2135,0xc3b0c0c0bdd0bae0b7f0b290ad30aa40a750a1f09c9099a096b093c090d08de08af08800851082207f307c3079407640735070606d706a80679064a061b05ec05bd058e0578056204fe049a0436040803da03ac037e03680352033c0326031002fa02e40280021c01b80154012600f700c8009a0084006e00580042002c00160000)) else (if page < 7 then (0x2ec16e0b3019f982ec16e0b3f305a82cc067e60b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbbc15e0a7047f782bc15608fe805c02c01520a60520223a4152089014f482e4152029b90548224053d20b105480a6e41620a9014f482a414a029a90528224053d20a905380a6a414e089014dc82a414e029b1054829c053cc0b6057029c14408601354829c10e027e7054829c10fce0b7054829edc1520a7043f382bc1520a7af054829c10f6e0af054829f84142099010f08284132091e10508274133c20a104f8267841b20a104cec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031720a104c80668413209500cdc8284132095a104c82541134209904b8066e414209904bd0826412e089d904c825c12b4209904b82575816c09e04b824810c016d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10faa09904a80575416a09904acc825410a015,0xde20db30d840d550d260cd00c7a0c240bce0b9f0b700b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508bf089008610832080307d407a507760747071806e906ba068b063505df0589053304dd04870431040203d303a403750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x3841a20c9028f883841a20c9e10688334123e20e10688337841a20cf048f883841a20cfe1068833c19bbc0d0067832818c08e0277703781a00cf065023809dde0df067813fbc19e0c7047f7837c19e0c7ef06f833c197de0cf065831f7c19e0cb063f603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099a20cd0628137a81b40ce065830811404aeb06d8334197d60cf066832f6c19e0cd065f403601a00c90630310111d00d806483181880880247403601a00c90620220091cc0d6067031c18408602367831c10e047d7067831c10f9e0c9063821f901980c80628308108044d5062821408bca0d506282173418a085022f2833418a085d5066831408baa0c90628117541920c5042f283541920c5d5066832418bfc0c005f82e816c09e01f7f82fc15e03fff05f82bc13ffe0bf05b82bffc17e0bb057df82ec16e03fbf05d82dc15ff20b90548266e416a0a904cdc82dc152039b905b82a4133fe0f705f82def81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0a704bdf82dc14e097b7059829c12f780b805a82c814809401a7a02f01700b50520250069ea0bd05a82cfcc1760b3019f982dc166033,0xe7e0e4f0e200df10dc20d930d640d350cdf0c890c5a0c2b0bfc0bcd0b9e0b6f0b190ac30a6d0a3e09e809b9098a095b090508af0859080307d407a50776072006f106c2069306640635060605d705a80579052304f404c5049604670438040903da03ab037c034d031e02c80272021c01c601970168013900e3008d005e002f0000) else (0x1f20e907282a7c41d20e5054fc83a41ce0a9f1074839c1530007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b00d00500182000e106e03601a00a00304041c20a1030c041c20d1050c041c20dd050c041c20dd06cc041c20df050f0837c1a20a1e106f83641a3fc0df06d035819c09e02f7f83841be05fff070837c13fc20df067817f841be0cf04fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d833ff01ba0da06a033013805cfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0e106e836f841ba0db06afd03781b80db06903280b5c20d904c8167e41c20d904cf08364192099e106c8354133c20d906b8267d81bc0d806b834812c056f606f03601ae0c604b015b7c1ae0c704bef835c1a6097f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b80d806a8310128054f506a831412bba0d50628257c81ac0d40698308124052f206d03581a60c2049014bcc1aa0d3029f9835c1aa0d38083c41c20d1f006883381980c80480143c41c20d1028f883841a2091,0xe610e320e030dd40da50d4e0cf80ca10c4a0bf30bc30b930b630b330b030ad40aa50a4f0a2009f109c2099309640935090608d708a80879084a07f407c5079607670738070906da06ab067c064d061e05ef0599056a053b050c04dd04ae0458040203d303a4034e02f802a2024c021d01ee01980142011300e400b4005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41ea0e98083e41ee0e9f907b83d41d3fc0f807b83c81cc0d603b7c03dc1e40e606b02d80edfe0f706b82dffc1ee0f305bfc83dc1ae0b7f907b839c16ff20f7073835ffc1f20f705bff83e41ee0d7f907b83cc16ffe0f907b83cff01ea0f20720350168074f506a82d40ebea0e506a82d7f41ea0e506afc83d41aa0b5f907a83941abfa0f907a81d7f41f20f5072fa83cc1aa0b5fd07a83cc1abf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41d20d1038c041e20e9038f883b41d2071f107683a41a3e20ef06881c7c41de0e9038f883bc1d20d18083c41de0e9f107783b41d3fc0f007783a81cc0ae0377803bc1d40e606702b80ddfc0ef075039819c0ae03777833c15e06fff07782bc0dffe0ef07581bfc41de0af037f883bc19e06ff1077833c15ffe0f107781bffc1e20ef057ff83c41de0cff1077839c15ffe0f1077839fc41de0eb057f883bc1d60cfff07883bc1d7f20e906482a7c41d20c9054fc83c41d20a9,0xe150dbe0d670d100ce00cb00c810c2b0bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09d809a9097a094b091c08ed08be088f08600831080207d3077c072506cf0678062105ca059b056b053c050d04de04af04800450042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1de0a904c81bc052019e105482640c202900cef82a413205f01480675c15209902b80a4033aa0a904c8154052019d305482640a602900ce882a413205101480673415209902680a4033960a904c812c052019c9054826409202900ce382a413204701480671415209902280a40337e0a904c80fc052019b7054826406e02900cda82a41320350148066cc15209901980a40335e0a904c80bc052019f1054825c0e202900be682a412e04d014805f2415209702480a402f6a0a904b80d4052017f105482540e202900afc82a41220790148047c415209103880a4023de0a904881bc052011e105482440c2029008ea82a412205501480473415209102680a4023920a90488124052011bf054824407e029008d982a41220330148046bc15209101780a40235209904880a4032011a904b8244052017008f882a411e071014803f3415208f02680a401f960a9047812c05200fa904c823c052019007c041e20e1040c041f20f1070c041fa0f1070c041fa0f9070c041fe0f1070c041fe0f9070c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83bc1be07fff07b83bc1bffe0fb06f82fffc1f60ef06fff83ec1ee0df8003f41f40f407603701790007e83e81e80ec05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfe07d83c81d40da05d01ebf41f60eb05dfe83ec1e60bbff07e83ec177fe0fd07d83affc1fa0fb079c001f20f607a03a01b00b8,0x113110e8109f1056100d0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06a4065b062b05fb05cb059b056b053b04e4048d043603df03b003810352032302f4029d024601ef01980142011300e400b5008600570000)) else (if page < 12 then (0xfc03e002fe0116078f803c002fc0116070f0038002f580ac00bd40458153500a800bce045813b3809c00bcc04581333009800bc804581232009000bc3045c5810f0c0178008b0206001000176c08b01b5b00d80176808b01a5a00d00175c02e005d1822e8c0172608b93005c8022c02120010005ff83c415207f03880a7f41e20a903e81c4053f20f105481e40e2029f707882a40ee071014fa83c415207503880a7f41c20a903e8184053f20e105481e40c2029f107082a40e2061014fc837c15207902f80a7c41be0a9038817c053e20d905481c40b2029e106a82a40c2055014fc833415207902680a7c419a0a90388134053c20cd054818409a029d306682a40a604d014ef832c15205f02580a7e41920a903c8124053e20c905481c4092029cd06482a409a049014f8831c15207102380a7c418a0a90388114053e20bf05481c407e029cd05f82a409a03f014fe82d415207d01a80a75416a0a902a80d4053e20b305481c4066029cd05982a409a033014c0415209904080a4033fa0a904c81f4052019f905482640f202900cfb82a41320770148067d415209903a80a4033e20a904c81c4052019,0xd540d320d100cee0ccc0caa0c880c660c440c220c000bde0bbc0b9a0b780b630b4e0b390b170af50ad30ab10a8f0a6d0a4b0a360a210a0c09f709d509b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036d032402db02920249020001b7016d012400db009200490000) else (0xc805a0120069860b401a5a010c069800b402000d2d816803601a7f02b80fc02efc05701f005df00ae03c00bbc015c0700176a02b80a802ecc057013005d900ae02400bb0015c0400175b02b806c02eb405700d005dfc0a303f7e028c0f9f807c011fc028c0f1f0078011f8028c0e1e0070011eb028c0ada80a302a6a01500479c0a302766028c099900a3024640120047800a30206001000476c036011da028c06968034011ff024c0fdf809303e7c024c0f1e00930386a024c0a99809302664024c091800930205a024c06946093fe04801f8021f809003e0043e01200780087802400e0010d604801580219c09002700433012004c008640240090010c3048004240086010c004801000216c09001b0042d012003400857024005c010a3048004240046010930480043f811607efe03f002ff011607c,0x9b8098909670945091608e708b80889085a082b07fc07cd079e076f0740071106ef06cd06ab0689066706450623060105df05bd059b057905570535051304f104cf04ad048b046904470425040303e103bf039d037b03590344031502e602b702880259022a01fb01cc01aa01880159012a00fb00cc00aa00880066004400220000))) else (if page < 15 then (if page < 14 then (0x3f819c07e0277e03380f804ef806701e009de00ce038013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267803300e004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700246b03200ac048ce0640138091980c80260123f818607efc06181f3f00f8043f806181e3e00f0043f006181c3c00e0043d40618153500a8043ce061813b3809c043cc061813320186048c8024010ff818007e0207e03000f8040f806001e0081e00c003801035818005602067030009c040cc0600130081900c002401030c180040c00218103f816c07e01b7e02d80f8036f805b01e006de00b603800db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b6182d806d6c04301b6002d8080036fe05a01f8069f80b403e00d3e016807801a7802d00e0034d605a0158069a80b402a00d33816804e01a6602d0098034,0xad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a070806e606c406a20680065e063c061a05f805d605b405920570054e051f04f004c1049204630434040503d603b4039203630334030502d602a702780249021a01eb01c901a701780149011a00eb00bc008d005e002f0000) else (0x7e03b019e2029008c101880a7101780a7b40db7a03dda00dda03df401bb404b28037d012ed015d600dab015f602f015e5014809690128017501480973011d60239c047f807c02ff00b803e100f803e100e80576c0b77603b9f00fce8076d80efb00ec680366803400b3402200d8803400b2c0175802fc0171c04e0079c02e0078e00f003ce00f003dc01e0078a015002c3801e1400bc08ddfbb8db7fc0fc03f01f3f81f007e03c7e03e00f8078fe07801f80e1f80f003e01c3e01e00780387f03580fc056fc06b01f00adf00d603c015bc01ac07002b7f03500fc054fc06a01f00a9f00d403c0153c01a807002a6b03500ac054,0x79b077b075b073a071a070506f006dc06c806b506a1068e067b06670654063f061f05fe05de05be05ab05980585056505460526050604f104dc04c704b2049e048b0476045504340415040103ee03dd03bc039c037b035b033c031b030602f102d902c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 16 then (0x9d04a82376817409e04e0248115b608bbb045ed827eec13fb609dbb04ece822e7c13b66093cd04e82373411a0859d04682164411a085ab045c7822f1c14e087c704b821e9c12e087c7047821e5c11e087c504a82165411a085c2051024811408604261821e8c10f260878b043e182168c10b260858b042c38217d81cc067dc0e6033ea073029fd0368137881b409bf40e206de206d032ed0358137e81b40d7c40da06bd604b015fb03580af781ac057ec0de06bce047013f7033809f7819c04fe6073eb035f3819ef816c0a71c08714087f407a035fa04101ec101e80d7d80ec057d80cc057ec07e03bfc07602b,0x76c074a070106ec06d706c206ad06980683066e065906440622060005de05bc05a705920570054e052c050a04e804c604a4045b04460431041c040703f203dd03c803b3039e037d035c033b031a02f902d802b70296027502540233021201f101d001af018e016d01580143012e010d00f900e500c400a300820061004100200000) else (if page < 17 then (0x7b83d41e7fa0ed066f883b419bfa0f1076f883b41cbe20ed075fd83ac157f60eb065f783ac197f60ef075f3831c14fee0e7053f7839c14fde0e7063fb83bc1cfea0e9072f903a81cc0e4061028bcc147ce0a3fb06d834f6c1a60cbdf06d832f4c187960c3c7061e2830ff417a09dbd05a8277f417a0bbbd05d82d6fc17a0bbf105882a6c4152091b105782a7b01780b00550290119da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1ed055d58236f4157560a5eb05782aeec15e0abe50548296a414a085b50548296cc147560a3a7051d2828f7c17e09fdf04f823f7c13e097bf04f825e7c12e08fdd04e8256f413a095,0x7a30781075f073d071b06f906d706b506930671064f062d060b05e905c705a50583053a0525051004ee04cc04aa04950480046b04560434041203f003ce03ac038a0368034602fd02e802d302be02a90294027f026a02550240022b0216020101ec01ca01a8018601640142012d0118010300ee00cc00aa00880066004400220000) else (0x7f83f41e20e805802bc0e14806401a00b005002681240220058003f41f40e106682f00f92906401a00b005002481180110007e83e81e80dc03e6b03200f205900cde418009004001400820380100044011f20f105a82a414c088d8068032418c0c40548122200e106883240600200088030011e80d806182500a940060020008203e01c00825c11408401b805f2012e056024006002f9c0ae04b823c11408602780bf1814c096047022010fe20e105002441180880087f83e41ee09e04b824810c016f806282140f0049022de01f008003c81d00920380148066900c8034015c0a00490220023841ba0d505d027812408abe03f010007d03d01d00b97c07e02000fa07a0360154079c20df06001fc0be040e406a032018a0c204201540939e0cd057828012208c0446102a414409904902281130007083781b00cd0500182000ff070836019e0cd05001834c18e0b604f025c124016ec06e033c19a0c40460133d01780b805a826410a034f405c02d412808d01a4001e20ee07403400e1fa0f907a83a81cc0c20517903c41de0e406102bc145fa0fb07582781380920455c01e007103601a00a004f02380c001fdc0be057829811c02ed0050024411c0880087a02e016a0b204a00d2000ff07883ac1bc0be04f027012408a03f6c035c1700a004c822010e018fe07c02000fe07903b01b80d005e02c00f80713405a01dc0e803c01c00dc06a0270127f83c417c0b005782a814c02eff07e83ec14609e04e7f83f41f609e04e0248115fa0e106e82e813c0920456a02d013809504902100aa035bf03f810007f03b01b80d603e015fe82f01600a30088036000e106d83601a00a0030520190079034015c0a004f02480226607203501980c804201150018004101f00d40600290104001e20e80708334160070ee06d02f81600af05302781380920175e01f008003f81e40e806801b80d6f00f804001fc0f207403400e006fb80d0066832818804cfb079834fec1ee0f3,0x1683162d15bc1565150114b7147b13fd13b4135e12ed12b1125a121e11d51172112910d3107010270fb60f520efc0ea50e410df80d950d3f0ce90c920c2e0bd80b820b2c0ae30a990a4309ed0997091908d00887083e07b3075006b9063b05d8058f053904e30480040f03c6036f02fe02a7024301ec016f00fe008d004400220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x6b833c16e0a6047022010f7e07f02000fe07a037017806f7c07e02000fe07d03a016c0ab7c07e02000fe07d03a01700b73405a02540e803c01c00d4048019bc05c02d414809403e81e40ebc20d505c028013a09904400636016e0a9050026411008700c53019807d02d814009e04d02267032018e0c2053821809e0499a03c016807403801540780380120067401520a004e8264122010e106e029413a09904a7803300fa06ddc06c035418609402a5e01f008003e81e40d005502480e2980cc03601700aa04d0248046000ff07883b01a00cf05801c29a0b403a00f00700350120053601ae0b805b826412808800c53019807d028010c0237807c02000fa079034016006a019da06b034c1840b3049014b3019006c0340140086029008f703b415e0a604700bbe41e20e106682a40e17007802000fa0710340140061fe0f907883a01a00cf0387f83c41c20dc06b8280132060b803c010007103601a0092030008fa02f016a0a904c825006940060020008203c01c0064023ac0d13e20ee07603401920a903853019806c028010c023f80f807803841b80d806803001400800307f83841b80d806802800c1f20d805b82801320880438062e20b403a00f00700350120052000f1074034017a070a0030010004101f00f0060019e106682f014009d04a5f01f20f506a82000fa06c02e00f3f41c20a004e825011801cd806b8280132094044021c031c20d505e028013a085ff07883b01d00e105802bc0e12903600f006002a01200329a06c01e00c00540240067603a81b80da066831018408c0450130095e20ec074033c1600af0380147a183c80e50007f83e41c20dc06b82800c1780b805182500697c0b0051827812002ef107403601aa0cd0648220091b00d706a83081700a2050026412408a0440063601ae0b8050027c13208800c520190079034015c09e04900c8047541920ab04c822010b4c06601b00b804d0248110023fe0e106f82e813809204578030012008003881a009204101c00a40400110047883841600a00488238118088,0x1773171d16b9165515f11580151d14ba145713f31390131212bc1273124411fb118a112610c2105e0ffb0fb10f400eea0e870e3e0df50d910d3b0cd80c670c110bad0b950b3f0af50a6b0a1509b2094e090408a0085707e60790072d06e40681062a05d3054904e604c1045d042103d8037502de027b020a01c1015d010700630000) else (0x7f83f41e80f105e027813809204501f3841be0b402b0138069f00d402c812403369c18009d0210102680b403a00f0070035011c001f20e807083541700b503c5501c80d4066032010807402e01580880155f03901a80cc064021008aa207203501980c80420114540e406a0330190084022ac82a80d403a01700ac04400abe83900e806c03401940880248883900e806c0340194088024a483900e806c0340194088024a083900e806c0340194088024bc83900e806c03401940880249483900e806c0340194088024be81b007803001500900191103600f006002a01200326a06c01e00c00540240065040d803c01800a804800cbc81b007803001500900197103600f006002a01200328209e02f00f804001f00b003a8209c02e00f004001d00a003222086023009802c00e004001e92086023009802c00e004001e6a086023009802c00e004001e82086023009802c00e004001e52086023009802c00e004001e22084022009002800c004001692084022009002800c00400166a084022009002800c004001682084022009002800c0040016f2084022009002800c004001652084022009002800c004001632084022009002800c0040016e916a4144022b5057f04e0072bf022810c08400500180095501140840050012aa022810c00a00374238183981c806603266031b82e80758d8c1a0b601b6610640308090042d14661061010b44197c184042db60da02d6da35883500a9acc1a8054ed60fe03f6da359eb2345e34306e0e2e9e0c2e8da62bff6b07c01e2000f907403841aa0b803c01d75019c0ae02a004401fc20dc06b833c19a0a004c8183841b80d706a833c19a0a00306e034018604c,0x134f12d21289124d120e11b7115310c91072101b0fc40f600efc0e980e340dd00d6c0d080cb10c5a0c030bac0b550afe0a9a0a3609d2096e090a08a6084207de077a071606b2064e05ea05860554052204c9048a044b03ff03cd039b035c032a02f802d302a1027c0257023f0227020f01f701df01c701a2013e00f50092002f0000)) else (if page < 21 then (0x7403541a00cd06482641100488003fc1f40ee06f01f808203f017fc030010007903a01a00b004101e00e0060020fe07c02000fe07903b01d00dc06802f016007dfa0dc06c03541a40c403c81d406ba00bd0500244110010ee06402c015408e024010407e037d706a82e016e09904a0220031ec0f005c02c814c09603800da000fd07d03d01d80bb03e6c02e01320930440063541920a404c8230110085a703380dc05e027813408c00eff07883b01d00d005801c3e017c0b0055029811c0780177402e01600a90518223f815c04101f80dff81f00e606f03601ae0c605b02580ec056a083e010007903b01a00b0038fa07703b01d60ca0557f83f41e20d005802bc0e18c0b7054826411c088043de01f008003c81a00c205701c00dfc014e08703800a404fb00d5061028814009f04c824812208f0450063fc1fa0fb07883bc1c80c20517702f415e0a603f810407ffe0fd07d83981c80c20517f83e41ee0ea07203081450007883a01920a004882200e00108003c41d00d005802801220880380042fc0fe04001fc0ec05e02780dc05fae0b8050026412808800c6b02d813c09704802180219009702400dc030017e406a03301900c5061015409b880a404a0230110085ff07903c41de0e4061028a000ff07883b01ce0b005481c3f81dc0c005b02c015e0a604f023807c02ef004c825c0e003700bec035c1700b70500264110018f50728250118088042f8033815c09704781c3fc1600af055029811c02efd07a83a81cc0d5061028bfc1f40bc05d82dc154033c005a02000e804101f00f00700350180090029f00b404001e40e806802c00f00700350120053b41a00a00488220021fc0c004001fc0f206e02f010407803801b80c36016e0a004c8250110018fd07d83981c80c205102781380920457f03bc1cc0ce057023c10c0840376c03401920c304401235c1a00cf06483101320880245e01f008003f81e40d005802b80e360140099049822003129060020008203e01e00e0061ec0f305b82d414c09904b00da4010c0840084001fa0ef07603981c80dc06102f014407c8003f41f40ec06a82f00f9fe0fd078835417809e04e024811407c,0x18b3185017df174816b1164115f81588152514c2146b142213cc1368131212af1266122a11a0113c10f3109d10470fd60f8d0ef60e930e3d0de70d910d200ca20c310bdb0b850b3c0ad90a900a3a09d6094c090308a00857080e07b80762070c067505de059504fe04a8042b03bb0372030f029e025501f1018e015f00d4007d0000) else (0x6c03141700a004c82140317007802000e206e03401438181c80d406603274238181a80cc064ff07c83c41d00d806b82e00f11004801400400110070023a01840b805802a414c0a4051026412408af906e03541880b504c8153cc17c0b805b829812c036cc60c29c0380120030010b8050026412608800c6002700e004800c0042000f906c03541700b705a826412e07801a6002d80f204001c80a6000ff07c83dc1e40f107403901840b005101c3fc1f40ef06f82f01760b20555aa04e024010804d0080036d5830814409e021008bf016808003e81d00d805c01e00e006a02400a4001f20e806c035417007d03a80d7bc1ac0ce063830810c057027fe83e817c0bb05902abc81e20ed0730308145f20d705f02e016e0a604c80db08114086042010efc0fe04001fc0dc05e02b810406fae0c6053026411c088043d501c80d406402100e806e02e01580a404e0220056c03401840b8058028814009904902441140180087883bc0fe06ffa05f02f01760b705500cff41e20e80708340160070f107703a01a00af05302380e002eff07883a01c20b0057829811c0700177f83c417c0af053023805dfe0f107403841a00cf0387683541920990440216680d504c825412007d03c80e0052010f1074035c19e0c904c8220091e20cf05f02c015e0aa04700bbc41d00d806783241100870247402e016a0b00548298111fa0f107403201600af03f01c0091fa0f107403841920910384d01aa0b404c82540fa07901c00d40533405a01f40f203801a80a4029aa0a404c8230110085022ec035416a0a904c8258110018d806a82dc16a099044021c0317807c02000f2074034015c0717c07a835416a08003e81e40d805c01e7f83c41d80e106802c015e070fe06602b809804101fff02d015c04101f80d2f817807e03e010007f03e81e40e806c03400fc078038b805a82c812807d03c81d6980cc036017009e04d0220033fc1dc0b005782a814c04101f80df0816608a0430212000fd07d03a81cc0dc06a830814407cf606f035c18c0b905082640add40e9072030817c0b805b82d414c0a204b00dbfc1f40da05e02dc15409e04e0248114033,0x188f183917e217a31764170116aa162015ca1574155c152014d7148e140313ba132212bf1266121a1183111210af1066101d0fba0f7e0f0d0eb70e130d6f0d400cea0c940c240ba70b510afb0ab20a3409d1096e090b08b5084507ef0771070d06b7065405f1058d050f04ac0463041a0368031202ae023e020201840121008a0000))) else (if page < 24 then (if page < 23 then (0x6c02d415209904b022010a0188003fc1fa0f4070835413c09c04902280f9550220090045013c0920300100044015b00c205e02e016e0b5054829c1440990490228068018a0030010004101a80c0052020a0030010007f02080dc052020a603300d806102a8134092011fd06a828013a0990467603701a00cd064823010a04cf0054829c0fe07002080fe2009002681240600200088023f019807d03c81b00aa050026812408200cd506482c4128088042fb02f81700b7054826410e036d7068033c1920c406102881320920450123d41d40e606a830816a0a2cbc5a705100e804401ef206e035c1aa0cf066831c1840a20490228099c0c1e0070ff07883b01c20af04881c2680b403a015407803801a8016000e106e036019e0a00307403601ae0d506803241840a204c8248114048e0607d03901b40cd0007e83b01c20d505a81f2000f907083701ae0d00678283e41e80e106e035418809402a7f83f41dc0e106782dc13c09c04902280fda00c205782881400920488228110010d0058028012208804280433019006c03401700b005002681240220058802400a004901800bc02200c003df01f808003e81e40d805c01ad2019006802c015c0a0049004001ebf82d00695502900c804501a00b0050027813409200a00470303901b40cc04daa808a02480a40140098802400a004901800800220058003f41f20f406e03601840bc05c02a414407c03c6a8310152099048822010b4c06601f40d805b028013c09a00c9b02d80fe05701f00e006e02600cff83d81e20e106782f80fd5502900c804501a00b0050027813409201100500222206801c00c005202601200239816c0b4057029c10c034ee06882c015e0aa053021809e02e008c4410804401a809003200c0040017841a00cf06682f416a09e04e024811808a0264001e20ec070833c15e070be03f010007d03a01b00b603c8003841bc0d506802800c1980b4e0ba051027808203f01b808a000f1076039c1a00b003855404500a402200a004d5404500a403200a004d54045002800c004f907903a81d20c2054828bc81e20ea07483081520a29a02d00f607301e00e006e03501268827811e0860278046f00f804001e40ec06802c00d7b81bc0cf066831811c04e,0x199b193818ad182d177c171816b41650160715a4154e14ea1460141713b4132a12d4128811f111cc1176111210bb10240fe50f8e0f2a0ec70e3d0dc00d6a0ce00c6f0c0b0b9a0b750adb0a9c0a5009ec094708f10880080f07b9071206ae065805db056a04d3047c041803c1034e02f702ab025f022001ca0174010300ba00560000) else (0xfe07c828410e07ef207883bc1c80cf043d2019005802b814009e0490220022000f107603a019e0b00387403941700b00548298111d00d806803241700b005482901100870247403601aa0b805a82c0152099044021c0313405a01d007803701a80900294006001e40e204101a80c00410007e83e81f20e106a81f3601aa0b804c825811001800ad0018008002080dc06a0300104d016803f01e00e006e035012005c029410420134092035012006400bd00e106c033c192088043812220090026812406002f008801f6816e0b304f027012408a019de01f008003c81a00ae04901c00deaa044012008a02780c00400110060028011f00c804001e40e806802c014009204401c0023841be0cf05d027012408aed4703fd07c83841b00cf06682800c14806401a00b004d024804400be00d805c028012c08803800626c0b603c815c07c03801b8098033980b4e0db05100e804401ed505c02801320960440063c01b00d505a826411008703800d80313807903801840b203800878035418a0700228017a01700af05482901100878003fc1fa0f907303701840bc05101f3101840a90510264128092046022810bbb8afe0c20510108045ac0c1e0c202144012004f02680c004001100455408803c012008f03800c004000c0044001ec0f407803601520780387f83c01c20a104c81c2f00f8078035810007903a01c00d0038a0030008203701a80c005e020a403200d0055028012408c00888821809e0460130058022008003ff83ec1ea0e6072030814409e04e0248115aa0cd0548264110085d506682a4128088042f803b81bc0d006302380e004efd07903b41cc0c205153819c06e02f015c09e049008803a000fd07d03b01b804101ec001fe0fa07b037815e07ea003000fa07902080e0060020e805c02bc1520a60520223e41ea0f003a81c006b4806401e40ae05002781240520089401e409203801800a404c02400452019007903401540a00490088017fc1dc0bb05802bc11c02eee05f02f415e08e0175d82e016e0b50520250069fe0fd07083781b00d00668182500a905381a007003001480900112e05701b807c03001780a401c007,0x18a01864181b17aa175316fd167315e91585152114ca146714031385132112be125a11f7118610f91062100c0ff40f910f2d0eca0e590e000daa0d2d0cd70c8e0c380bba0b3d0af10abf0a5b09db0977092e08b0084c07e8077706ed06a4065b05f805af053e04e70490042c03d6038d031c02ab023a01e4019b014500e200710000)) else (if page < 25 then (0xff07e83841bc0d806a82800c1fa0f407083601aa0c404a0152900c803401600aa04d0248044011d00e106b833c19209904401238185c010007203881b00d00640278124061c20cf06102c01440a004902441140880084a4190079034015c0a004f0248023e019008003c81a00ae05002781240700370047f83e41d00e106c02dc152078f006002000fa071034012408203e01c00c0023fe0fd07d83841be09c049022a800c003e81c408203e01c00c3f41f20f407403841b00b803c7e83c41c20cd06202300994006001fc0f204101e00e006002fc804801e40d0057028013c0920300178044018008a403200f206802b813c0920110047f83c41c20d806782800c1b00b804c82501100410108047a81cc0d506102f01700b50520288128034e0607203881b40cdfa0e106b833c19a0a004c8183fc1fa0e10678334140060f006002000e206c034012408203e01e00e00600119b830010004101f00f0070030f406e0360126054f906a82f016a0a404c80d3e41aa0b5059026406940060020008203c01b80c0041e00c804001c40d8058028012408c029008f802400e2068028013c09a02f0100047c41d80dc068033415208c038813008a029a403200d006102c0124088029008ea83241700b5050026412c088fd06a82d415209901a5f01f807d03c818409a035cc04801b00b805002681100600200088023541920a904c8230110085f907883841520a004882200e0010a0030010007902080d4060020f8060024010007903a01a00b00500248104052020008f483501900c506102100aa049f907402c01520a60520264111f00c004001e40d005802a810406a0300107c030010007f03c81a00b004101b8082f00f804001e40e805802480dc053fe0e106c035c18c0b704b015bfc1fa0e106f82f41380920455f82dc08203fafe0f806102880f1dc0b7057823811a02ef907082dc14009904a02200314005f82dc15e08002080f0070030f907882dc1600a90530290111fa0e1068033418808c0266401a00b00500248110048014006002000b1006802c014008c0440140060020008803001110048018409a0410180044011f20f607403601700810388107e41aa0bc05c02d410a034ddc5a706102880b404201d008803d9a0c906102a4144094049022810b1004801c409a0200088023601700a004c825010e018,0x1abc1a5919f6198519221895180b179a170316a0160915a6154214df148914181374130312ad124a11c01181111e10c810240fc00f840f2e0ee50e810df70d7a0cf00c7f0c1c0bd30b7c0af20a9c0a2c09c8091708b4085107c7074a06d90676061305e405a5055c04f90488042503cf034502ad024901e60190011d00ad00560000) else (if page < 26 then (0x1ea0e606a833c19a0cb06102d41457807c02000fe07903a01a00ae049bc03e01ac0d404001f40f207403401240717c07e03841ba0cd04502181080790360107e01e00ef0748390190068d805c028013209300c7f03e015c07802080fe200e1050826409a0490180044011b00d00618220091e40ea06a033010806a02200500180095f8aaa09299816807401e00e002a2e05a01d007803800a87816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030012a80d405a01d00b805602200f0070015c80d4066032010804400a00300122a042011002800c004ac810804400a0030012a6042011002800c00499810804400a003001242042011002800c00487810804400a0030012c015541240900087f03e81ec0cc064021008803c01c00545012805400e006002a0048b02580ac03600f006002f5206901c80b4054029810a640b203900e806c03301157f0600278081fc0ee06f830016c0b00530238080037017554094825c11408602300dc04c00e0050022bf83300997c0a603f019808003e81b00b605002680f0019f80f806e82000fa07903601a00aa04902080e2980cc036014008800ba603300d8050026811004201df407083601aa0ba05b02cc13c09c04a02280a80328003f41f20d506682f00f9f20d705c02dc1400990440063e41d00b00548290132088014809f5c1aa0b804c825011008700c6a833416a0a90440216520cc06402400d005c028013c09a04902200c0022008a603300fa0550268124023fe0f907383601700a904081c40832e05701b807c030017809804b9009003401600aa04d02480c00400110044600aa04901c008003201600a002220090028013c06002f0088030011dc0b705802bc1540a603f810407f9809003e815409a04901800800220088003c41c20dc06c03341400608003c41d80e8070833c1600afff07703b41600af053010407e037f907403601aa0b805b82d413208803c00d0031be0da05d027012e0920456a82f01700b504281d40690007f83c41a00cf06682c00e1fe0f107403841a00b005781c2f80fc03e81e40aa04d020dc010007103701a009a030008ff83f41c20d806b8354140060,0x191d18ad183c17b1172616d01687163e15cd1591151514f014a6145c14121389131a129d122e11e4119a1150110610bc107210330fb70f600f090eb20e5b0e290d9f0d120ced0c550bbe0b740b100a6c0a1509b2094208df089607e4078d071d06b9062f05be054d04dd046003fc039803280291023b01e50181011e00c700630000) else (0x7082e016e09f04c8250110018c004f0248114086020002800d9e0c905b8298132092045021c01fc20d705c02dc14009904a00633810c0840275540450218108004ddc5a706102880b404202080fc05e022f805b826412e07802b6a02dc13209702b0153e018009004001e40e806802c014009204100c8047b01c20db067833411804c9003401600a004f02681240880300178044010007f004802000e2068028013c06002f0088030011ee0b703c81df981ac0ce064031c184049c804801e40d005502801240600200088016481160840030012000fd07603841aa0b50548264033c20d80618220098048f804302100f1fc08604201fb2013c09c042812005e011007c001fe0e106e03601740a004e0248114060e106d02e8142099049022b601700a004c824c111e00e10508264102079020f603701a00cd0458133c019c0510268047c81e20e406102c015e0aa053028811c02ecc0430210099d80d5068022c099f00c004001f40f206803081600820350180083e018009004001e40e806802c01400920410100064023f80f004001f40e807103401700a003c0186602481140840260012bf02481140840050013c41d00d006682c00fe070037e401a00b005502681240600200088038011f00cd06102a414409904a024811408503c012408b4806401a00b00570248110010007fc07c03701ac0d40680320144092043021010006802c0104023800860420103f010c08403e6e03501a00c8051024810c0840265b0218108036d404302100a94904801400400110070023f01840a2049022810807c02100133c16e0a904c822010e047007c4019e08f04380c004001100600222009002800c0040011005e002b812008002080f807002f013008002200e00457f0780308144070f107603a019e0af0380146f80fc04001fc0fa07403601980c804201e008803c01c0057c024810c08403c7403601860880247c02a413208903c780218108070fe07c03dc1cc0de06c035c18c0b604b01fc0f2056fc06401f40f206802a81340920410088022dc1600a904581fc08203fe106f835c17409c049022b2012006802c01340920300100044010005,0x189f183c17d91769170616d71698161815cf158614e2148c13e81351132212cc124212061195114c111d10ee108b10000faa0f610f0b0ec20e860dfc0dcd0d910cfa0c490bbf0b760b2a0ac70a3d09990928085d082e07ff078f0760073106da066a06070596053f049b045c04060347030b02cf0293026401c0013600e0008a0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x1fe0e106f83380ac04ed606a01e40b2049b8050026412c08803c8164093fe0fd07303901c20cd06102f014407cff07e83841b80d006782640c15fc1f80c205101f2000f107703b01c20910386603200fa06802a81340920460088022000f207883b01d00e4068030815e0a2a483c010007103401240400110070023fc1f20f0070833c19a0990380183e41e00b704c825011007002c8154093b00b7054826410e0410108046980cc03881700aa04d02480478419a0b504e82672012006802c01540a00490180080022005a403200d005702a812408c008002fb03841b00d706782580ac047c804302100910007e83d01e20dc05e01f3f41d20e106a034019a0c806102301080550260126000fd07883901b80d006102f01600a203e01c2000f1076037c1a00cf06582c00e1800ae04001fc09e04101e00c005e026010003a200e105082640a00300088030011f00e606b03081700a9053026412c092045022406dac086042015b081700a604c822810c08403f015806daa0c005c02dc13209404401e40b2049020554088033819809004501300920300100044015100788384132088042814006002000880300110007f83d41e20e607083541840be05d02d414409e04e024811407e8003fc1e20eb07082f817409e04e024811407ef107603841aa08b04302100994104801340920300100044011f00c003e81e40e8068024810406002000cc001fe0e106e034017409c04c8248114060e106c03541780b805b82d414809e04a022810c08402a00d3e01520a704201e006db40b705802bc1540a604e024811c08a0174001fe0fd078838419a0bc05802800f80700304001fa0f1070836019a0a003057f06a02e814409c0428150039800a90538210080036cc45a705d02d814409e01d00d804401eafe0b6051027006d5c08604200bbb01a00cd062022c099980c803e81a00b005502681240220088003f41e20e106f0334140060afe0fd07082d812808502080d8042011a403200d00580248110042011007fe03c41de07e03e013a000ec070836c1a00cd04c82300c004ce105e02e016e0b5054829c13208804280d0031d80d0066830c11804c8003f41d80eb06e02f013c09c04902280f9fe0e106182dc13208a04302100ad2e07883bc15c07f02080c005e02a0137e83c41c20ca062021810804c8003bc1c20dc068033c1960990304001c20de06e0340132060c8054829c10804801b548264112023,0x1bc11b781b3c1ad91a5c19f919ba196318e6186817ea177a16fd169a163615fa157014ff149c146d1416137212da126911d2116110bd108e10110f870eed0e550d7c0ce40c810c1d0b930b080a4a0a01097708df087b081507cc074c070d06de0695061805b4053404c3047a03fc0365031c0291022101a3014000cf0078002f0000) else (0x3c41c20c20600288132092045021410004d024810407803701000440118009003e81e40a004101c008002200c003e002401000500248104078037010004400bc20c0050826410004d02481040780370088023fc1e20e1067833418c08e02753019807203601980c8050027813408804201d008803c01c006002be019008003c81d80d00550280124070011002f403841aa0cd0648264110048a082100aa04401a8030010005a603300d805b02a81340920118003fc1c20d506802e813c09c04c8248114060a403200ae055028013c09204400467027812008f043013c0230c084021f6038419a0c30460132d3830814409204302100fe07d03d810804401ee10640300142099034015c0a004d0220100060011ff07c83a01c20d805c02b814e08603c009a000ff07e83dc1e80e106e03601780a003e0182220c803401540a00490230023f81f40f6042011007803800a003001300132097049022810e0840200028009fe0f907083701b00cf0668182900d606403000d005002481100800088003fc1c20d8066827c132060a403200d00570280134092008002da027810807402200e004401e00a0030012800c002080f807803700c80475c1aa0b805a826411008700c4001fa0f907803841b00d506603201400900300142000ff07c03c41d80e105782180f0070028012406002600b0044019fe0fd078838419e0b00385581ac0c003f81d80b004f024810002dc20b805a82a413208804280dc02e007ff078838419a0b005781c2000fd07883901c20cd06102f01600a203e01c3f019808604201e40aa0500248104019fa0f107703a01c20b003860024010004d024810407c0380100044011c20d806b83541700b5052027812809204501f40f207502a7c03841b00d5061830016a0940430210100079034015009a04902080dc061aa0c005a82a4132090043021010007902681240820380100044011c80d4066032018a0c2024ea033019009004302100d005802480c00400110046002d810007f03c810406e026010005a000ff07883901bc0d706102bc14409e04e024811407e02080fc06f0007f83c41dc0ec075838417c0b0050827813809204501f80e14806a033019009204502100f20680280130092011f107703b01c20d9067831816008e038013a200e1060028413204d0248100060011f0070830014209904001c40d005002080e006002000880226c0b603f81e4082037013005be018008003f81e40d005502080dc041fa0f007083601920b504a02140e0054ec068030814409204302100a804cfc04301f000df808703e00130015c090040010406e02f013006402200e0046402180d0055027812404c016008802000fc20d904c81580a9e00bc05c02d414809903e81e40ea070ff07883841b80d806b83400c1f00c004001fc0f207403401040780370187083541700b5050026412c088,0x209a1fb51f2b1ea11e0a1da71cce1c371bd41b701b0c1a741a0319ad198b194218a81804177a16e2167e16021585152214a4144013cf134612e2127f11da110110ab102d0fb00f5a0ec20e450def0d650ca70bb50add0a8709e30966088d07c1071c06920614055604f2047503f803880359032a0293020901cd015000ed00630000)) else (if page < 30 then (0xf00610288132095049022810a07002d00e804401e00e5a0218108034a083c41c20c2051026412408a04281340920300100044011e20e105002441100850084001e20e106a83341400990305581ac07602f01600ae04900b001f3019009003601a00b80500268124088020008802000f5fc19009e04e02140917c0b8059029812c08604200db5c1aa0b80500264128088043c001e20e806802c00fa06df1074033c19a0b005781c3c41dc0e106f033c18c08e0277783b01be0dc068033c19a0c40267883bc15c06ff106a833017809e04e021c0fc07c0267f021c0fc004fe07c03981bc0d8064031816c09603b015809190090034016009a0490180080022005d4066032013c09c048021c0d005802a0124060020008ff83c017c0b005782a80e002e008803c00f7c07083741aa08003e81d00d803ca40320116084034015c0aa050024811c023ac0c3027812408fac0b604b822f3011408702a812408b6041840a204f0270084022aa8148088032012008a03401540a0049018008002200a00457f06a030814409e04e0152d415541a80c2051027012405401d008803d6c0a204e024811408401b0012f00f804001e40d005701b8066aa044012008a028012408e030010004401555012208f045013c01e00af106783081440a004902441140880087883841400910470220021ac0b604f025c12408601b801f581840b60510278138097049022810c036c205b028813c09c049022810c0360036602d3836c14404101f80bc045e00c2051027012408a038016807402200f00735016c0ae02a010407ff00e106c03541860c005e02e016a0a404f025011408604202000f206802a013409204101a00c2980f806a03300fa078028012401940060020008203c01c00dc05faa0b805b82d413209004401e40b20490085201aa0c8052026411808804281a00b0050024801fd01c20d806a82f416c0b505982781380940450150065f00b604001fc0f2076034016008203801b809802dc20cd05482801220880085041980c804801700b004f02681240880300088022000f107083601ae0cf0500182000ff07083701b00b6050026412e092043018002d5406a01d00b805b02c015c0aa0448803c41c20c2051026412408a04281340920300100044011fe0f107083701a00cf04c8182980cc03e81540a004d0248032bf83681840c005102700b4042020008803954072033019009604201d00b80560220055e01f008003c81d00d005801bd201aa0c8052026411808804281a00a00490230023f41e20e8058021810807002080fc06f1608400300135c19e0a604c8238110087,0x1dc01d0f1ce01c211bcb1b671af61a4519f91996193318dc1886182317b31784170716d8164115c4151314891418138d1351132212d9128011bf116610d9107610120f850f2c0eaf0e590df60d6c0cef0c890bf20ba90a760a0509a10917087207c1071d06c7062205be051904a803e9038603220295020b01a70102008500560000) else (0x3941aa099046022010b74014409e04e008ad302700395f81240900085f81fc08003f81f40ec06e033019008403e011007803800afe06f83681ac0ce04f01ffa41ac0ce064030814c096047022010e049b803f01e00cc04001c40d0050008cd81fc0f907b839816c03e01c00dc04c016880330124090043814009203001000440110007f83841b00d505d028013c09c04902280c19006802c014009a0490120050010005d706a82e013208804380d402a005bc03e010007f03c81a00b005701aeb02d80fe07903bd7e088024010e05002480c00415fc1ac0c20510278138056ed06a829013208804281166412e08604201fc0f20779904b821810805601b7a83601aa0c505c028013208800c7b83d01e60dc06c0354188054ddc5a7061028811605a0216602d4828807402200f7c03601700b4050026411008003c81a00b005502080d4049f00e605b02a414e0a204c825c12008604001fc0f207403401040215f81875fc127880a404e8264110085f007082c014008804281c00a20108003f41f00dc06a02f01680a905281f00f33405a01f40aa03701a8090029f00e106a02e014009904a02200b2049a403e01ac0c8045021810a07803401540a0049008fc033811408604281e00920478003f81f20e806f83681b00ce05c027812e07802f53410805502200d404800c0040017b81600aa053023810c08401757e0a4032011408604201a00b0055028013c0920110050023c01b00b8050026411008703801580313405a01f40aa04101a8090033c80d4066032013c09a04b02100e804401e00e002b601a80b805a028013809904b0220109a80b404e025412408a0420157601a80b805a028013809904b0220108035fc06c03201700b4051028013208804201f00d00550280090023a80b4051027813809504902100a9c20cd05e028013a099042c001c20de06c033c1400910306401a00b0055028012406a0240088017200d0058028012408802400a004400b3405a01e40e804101e00d4048014ec06e034019a0c404e8132920f004001c40d00500180036aa0240114084028011006a030010006402200a002fc02d010007903a01a00b004101a8090029f00c8061028812409004502100f005502800d4060024010004640108055028012406a03001200800220059004201540a004901800900400140088017601700a004c82200aa03500ad8028011608800873035016c0ae05382180a9700a004c825811005500a8016900c805a01a00b005502800d0022005,0x1c7e1c351bf61bd11b9f1ae01a8a1a00198f1904187917e1176416f41683164715e11588153214dc1493142313c01367131b125d1185116d1155110c109c10110fad0f300e8b0e280d830d120caf0bee0b710b0d0a6a09ed098a0900083507c5076f070b068e061105a0054a04e6043f03b502ea026001d60173013700e1007e0000))) else (if page < 33 then (if page < 32 then (0x8003e01d80e4070835019a0bc05a021810807c03a7c032010007903401540a004d02480e006a008c804801a00b0055026812406001100700232010c06802b815409e04901b8098022008003f083541700a004c8258110085f107082d014008804300d0021c20da06682f01740a004f025012408aa403200d00580278124022008003ea02d01380950420052fa0f804001e40ec07403400e2f00f806b021810808003c81d00d0038d806a02e01680a20500264110087042006002ba80b8050026411008703c8164093c20c305e821810804cafe0d405d028813808502a7f021810a07e00353019808604201f40aa049008d4826411200b8003f41d80ea07303901b80d806a83081780a204a01533012408a0260018009fa0d505002741320860087e83601aa0c304a0152000fd07c03b01c80dc06a02f016807c03a6102e01640a604b022810c08403f81e40ef9c0b601b00bc02200f9a821009204401200500220058882d00e803c01c00d4048014c804f027010e04800266006a027010e05401d0088009f00b404001f40f206802c00e006a02400a5540880240114050017808002200a0044f02701200870080012bf832013c09c0438123200d006102c0154092035012004400bf00b404001e40d005802a810406a024002ea027813808702a00133012408a042013006a01900ae702781380870270012500a804201100700300150050018009fc0d4064021c0fc06802c01400920350120047d81e60d806b835419e096043815b541a00cd0650294099ba0d405a025412408402a80d6e014009904b02200aa03500aea02d00fa07903aea02d014409e04e025410e084fc06602000fa079030814009a04401a8046d816807f03c81dc0696809504201f40f204401a8090032014006002000b3809004380d40320150087903bc1d20cb06483081520a29a02d007603801b80d4048014bc03e010007f03e81e40d003701af4036019e0c90620220091a00a505102481140860420133701b00d5062024c0a948070837c1b80db06a83341900bd04302100d005d0280124011fc0fa07b033019008402200e004401e00a0026350be03f01b40c205d02000fe07d03a01b00cc06402100f32010806802b81400920440120050018008002cd01f80c805b02d00f20480120052f013407c02d013208003e81e40d00350120067841aa0cf066831014a04c8003f41d80dc05e01e40ea035,0x1b741acf1a3819ae191718b4185117d41763171a16b6163815a1153114e8148f145313ef13c0130e12c5126f1226119b111110c8106410000fb70f510ec70e470dfe0db20d350cab0c620bff0bb60b390aa20a3209e90986092308e7088407fa07b1070d06b7065405f0057f052904c6047d03b1031b025a01c3015200ba00640000) else (0x4401c20a903081240820290088032220c005a02000d004101c00dc06a0300148090028008ff05802bc14c08e01700af841aa0b5054828013208801a80a6200c0048023c10e05002000c002200c0044001f00e106a832415209904301f80f807802480a7841aa0b5054828013208800c66021c02200dd506002e0132088043815808003500a8016000ff07e83841aa0d005e827813809904902280c10007e83e81b80a503e4001f20e106a83241700b505481e3c419e0c8058029811c048015809c01f4107403841aa0cf06683081700a90530288132096049022811008402600d405200c00400166c0c804c825c10e07f0240104070026a083b01d00e106a833c19a0c205c02a414c0a204c825812408a044021009802400c0030010005a0835419a0c5042009002800c0040016f013407c03541900b805a026411008704001f40d004801c00a400b1106c035417009904b02201080440120060018008002f0835419a0c905a82a41320870260120053f00f107083701b00d0060028010c08404001e40d006001b80d40618e090043014009e030013005802200c004001e2c052011004da02480680290088026d816809204300d0052027afc092045021806e029013802bfc1800b0053023808002e015ff83001600aa053023808002eb883001600af053023810006c02080f007003701800b804800cafe0c2060028813804001d44015e08f04381400600110060023c01800b404001c40d004d02080f006e03501480900280110047e83541800a904c81000694006a83201800a904c82000f204802080e00600290105b02d0082039014da02481140340148044013fe0f907403841b00b804f025c12408604201e006f7106002d010006802080f006e03501800a404801400450018008002080f007003701980c004f3405a01f40f20350148053841aa0c105482640533405a01f40f203801a80a4032005bc03e01ac0b605a02000d004901a00a6500e905480e0060029013009001171042013409202400a002000b4806401a00a0049022009c010007b803c01000710340134092030ee06882c01540a604f021810804f008803fac12408a0430212a41320890085482641120860244001ee0f1074039c1600a50384001ee0e106e036016c0a004f025c124086030005bc41c20d806483181520880245a021c052025fc07c03301900b4054826410e08003c8124052019008e60320168099048021c0d005802480d0052019008fc032010007903a01a00b00500248110052019e806a82e01600a9052028013209204380629a0fc04001f40e806c02a8134079f00d806a830c16809403c815006b10048014009e02f00880300115c090037014007c02f013004401c00c0044001c20dc06c035c1740a004e0248114060,0x1f8b1f1a1e681e121da21d171c721c0f1be01b561ab11a6719f61979185217d416a0162215491497140d1335129e126f122611d0116a110710a40fd80f7f0f0e0e430ded0d3b0cff0ca90c050b530ad50a7e0a3509c4094608d508710800079c071206d606a7066b0607056204ff04d0041f037b02e4025a01e901790115008b0000)) else (if page < 34 then (0x70835415209903880a69012806a83201800a904c82500f2068028012408003801800a4048008003c001fe0f907a83a41c20d806a83141840b005782a414c0a2050026412e092043018005c0168003841aa0a905082640f807800852019007903401400920440148067601700b504c825011408604201f40f2075a403381900b604f027012408a04302140d0050024811006c029ff07c83a01c20d805c027812e09204301e002dfa0f907083541840a9051027813209104301f00f0010f806002d013208003c81d00d004101c00d406002400cf883841b00c906202a4110048e1060028413209004302000d004902080e006e03501800a40214806b03541900b805a8278132097048022010c0790340140092016008002000f4806a83201700b504c824011007903401400920290138040010007bc04a01f00d505c026412809004402000fa07903400e006a0300148060020008003fc83a01c20d806b83541a20c706202e012e09403c0153f41aa0a904c8240068010bc04d02500f806a82d0152099048021c10007d03c81a007803801800a4030010002dc82a413209001b0043e41e20e106a8324152099044021c0f004800c5041f00b705a02a414c09904b02000f206802c00f00700350148090032014d806a8280132096044006002bfa0e106a82d41520a004c8220053fa0da05e827812408ae807083601aa0c905002441100870240042900d5064030015209904a01e40d00500248100052027004001e900d506403001700b704c8250110079034014009204000c002000f800b604001d808203e01e00e006e030013005bf810c08502080fc06e029013fe02d810c07c014809ee4152099043021006d0007083701b00a00478218108060008fc03841aa0cc054828413208003e01e009204101800a4023fe0fd07883841be0d504e024811407c9403e01c20d5054828013208a04301e00d003001480600110007083701b00b6050026412e09204302140fc0680300124070030014809002c0118003f41f20e106a83081520a204f027013209204501f00f1fa0d5054826410c08401a5202200d506402a413209004302140d00500260124060020008ca00d003801a80c00520260047e03601aa0b8054828013208603e0062800a9053022c10c08003f810407e03c01c00c2000f907403841b00d505d02e016a0b3054828812e092014ec03541840b8054828814009904502180310007883b81d00e106682c3fc1f20f707883b81d80e4070837c19c0cc06102a81520a204501c405311060020008203501800a4041fa0f9070835415209904381f00f0018fc06c035413208804381f00820390148062900fc06a8320170099044021c0f8068028012406a0150047e03601aa099044021c0f803601a00632013209004201a00a004d02480c0052019008803000b20068028013c07003701800bc0520110040017c01800a904c82000e204902080a4032011fd07c83841aa0a9050026410e079014c001fa0ec070834019a0bd050826410e0600265201fe0f1070835419a0c806002640f206803001400920400045c01f00f006001f40e206802800c2000ff07803841b80d806603201400900300142920c0040010407c03c01c00c3601520a7050026410e02900c7803841800a904001c40c204902080e0052011f806002d0100079034015c09204101e00e006e03501800a40480140045e41800b404001a008203c01c00dc06a0300148090028008,0x272f26e625f324cc245b23ea2360229421fd214c209b20381f6d1e6d1d941c871bd61b801a731a2a199318a0183d17cd178416fa162e155514be145b141213c9134b128d1210115110440f850f2f0e630dff0d820cea0c2b0ba10b4a0a650a01098408fa083b07be070d067605ec056f04d7040b039a0302029e023b01a400bf0000) else (if page < 35 then (0x7e035418009904a824010c08404001f40f2068028013408202901100440140088003e41e20e106a82a413207c03c00d3e01aa0a904c81f00f00348003e41d00e106a82a413207c03c00d22010007883841aa0a9050026412008603c01c00c00490180080022008fc06c03541520a004c82180f807800c7882c015408e043021008203f01b80bbc41d20d806a82a414009904402180f002900c5501fc0fa07b02d00e805c02b011007803800ae106a82a41400990438104053c20d506602a4140099044021010207d036014009a04401e00e006a02900c802000be20e106a82a413209004382040f004902080a4032010f107083541900a904c821c10207803801200830007f83e41e20e106a82a413208703c01c2000ff07c83c41d00e106c03541840b805802a414409903c01c3f81e20e106a82a413207e03c00d3f01980c8048021c0f806802c01240600200088022000ff07e83c41de0e106c035414008703e0183e41e20e106a8330152099048021c102078024810406a02900c8047f819809004381f809203501800900400190088023bc19c09002f014009e04d02300bc02200c0047c83c41c20d806a82d415209903c7c035819009004001e40d005002781240700370080023e41e20e106a82a413209004381e009203401800a40400140088022220840268124048014006002000b10066024812008a042013c06002000880200097809404601f008003c812407003701800a404802000c8050011e20e106a82d015209904382000f004902080dc06802900c8047c41c20c0054824010e08003c01c009204101a80a4032015008c001f20f107083601aa0c9054828013208803c0180091e20e106a82d015209904382000f004802080e006a02900c8050023f20f407883841b00a904c81e3c41c20c206002d01520a2049024011408404001e00e004902080e006e0350148090032014008fc030814409204502100f000a0024001e20e106a82a4140099048821c0520180087e03001680a004001f40f204d02080e006a02901200600280100067c030016808003c81d00d004101c00dc06a02901200500113507c030010007903a01a008203c01c00dc0520240045041f80b604001f40ec074036010407803801b80c004c024011007002c00c0054d418008003f810407803801b80c3fc1e20ec0708324152070f107083601ae0c9054822010e0488003c41d80e106482c01520708003f41cc0e406e030814409e04e024811407903a80d6000fd07d03700f207501aff03f41e20e807083581800b004001e40e004802080f00700370185f41f00c004001e40e806802080f007003701480900114006002000ee04101e00e006e030013eb030814409e04e024811408402b0013841800a9040018409204101e00dc052011002ff03f01f00d606002d8168080034012408203801b80d0053f00c005b02000fe079034010407003701a80c002c015fd07883841b00d506802800c16808701a0012000f107083701b00a002881240236808403e81e4088035014809002800c0040017e0198078024811400b4007f03e018008003c010407803801b80c3fc1f00e807082c014c08e03c01c005d800b604001fc0ae04101e00e006e030013005be41e20e106a82a414009904381e00e00188003e41ee0f207883b01d00e406b030816c0b005101c3f81ee0f2077835816dfc0f707903981ac0b6,0x267f2580250224ac242e234822cb224e21b7212020bd1fb11f001e691dde1d121ca21bfe1b661a8e19ea195318e31832175a16e91651158514ba13ef133d1265120210cf105f0fc70eef0e310d7f0c7f0c0e0bb80b480ae40a3209db0903085107d3075606bf0601055004ed04be044d03b6036d02e2026501ce0144009200490000) else (0x4441f80f907883a01c20d506602d0152099043021010207803b01d009204101480640230007883841aa0a905002640f004902080a4030011fd07c83c41c20d505482640f1fe0f107603a81d00e105e02e81600a404602280e10007883841aa0a9050026410004902080a4023f80f1070830015209904a021410007902681240820340148064023f80f8066030012008003c816009204101a80a4040011d50660300152099048021810808003c81240820290100046000fd076037c1b809e04902280f207501ae0024010006102681040780380180044011fc0f8066030016c0b404001f40f20680260104078030fc07c03301900c0049024010007d03c81d00d0057026812408404101c00c004401e00e0044014008ee07683441600af053021809e02e008c801b00a003c018009002200c0058022400d805001e00c005402400880380180088803c41d00e106a82d81600a60500278124090047021810a070028013c08203f01b00c002200c0047e03e01800b404a02000fa07903601a00a804101f80dc06a02900f007003000a0040012820fc06602d012008003e81d00d004d02481040700350148044015f00d806a83001700b4050026411008604202000f2074024810407802900c0023e41e20e8070833c10c084038010407ffc0ae043021008203f,0xf270e0d0d680d050c610bc90af10a40098208f7086d07bc067c05ff058204f803b7029e01c500c600490000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2261 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (8737+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8737 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8737 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8737 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8737 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8737 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8737 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8737 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8737 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8737 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8737 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8737 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8737 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8737 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8737 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8737 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8737 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8737 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8737 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8737 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8737 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8737 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8737 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8737 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8737 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8737 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8737 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8737 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8737 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8737 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8737 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8737 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8737 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8737 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8737 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8737 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 21, refAt (2240+i.val) < 8737 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2261) : refAt (i) < 8737 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8737, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2261) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8737, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2261
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x407021a811d40a5e0d2b0299814c4046e10570693807dc06660dcd01cb80bec13060d0301d18128a03ef0d2706ab83d6c0626027906e5813cc057a01f701ca8042c0569029b82138001c22da0d2b00fc80d9419ea035d07ee80b7c1b0202dd01ac81e2c041600f503bd840bc0e76019903da845fc1a0e033307ad80adc1dfa0e2d00358019c0536047504b181ddc1012041d06f181f3c151210f5048a81e8c04f20845014383e3c0ff9029b877e83d6c1a5607b503c58109c0872043b07bd81e8c102a029b02f183d2c1c5e08eb06d280e1406120db483d1c22b4151e0fed054c40a6e1b020d2b03c58399411920e61014d80a94215a011e83bbc3bf41c5a00670035834ac1a0e0427067a81e2c1cca047504b1810740f9e10f5048a8464c108a084906818372a083b0427019983d6c083a0d7906828372c08a7011f00e48296a083b0d2707678380c083a04db020b40ade0f1600f503bd81d6c046e0279013f80a14055608f304ea8023c023e0b19014e801ac00ce076303c08026422dd01f983c58082c22da077b08178109c20e60efd011b846141c0610c2806fc001c0086052b02998101c0a62052f08b681dec205e042708ba835640d9e065902fd818dc0cb606d102fe8262c183a0d0d038d81e2c05fe0ba3085482f5419d61073050c80cd40dde00910390826b40d1606a3039d806640f6a0077002881d6c1cfe01030884801bc00d60067008f81c34024e02bb0096805fc054a09d7085d8037c19760203010381e14016a0c070671833341ef607a3015b810e408a604748021c210422da077b087f840bc084e0043080d83d5c01ea01f902be814fc000a006d02c383bdc0eee07c303e081efc0f8a0b71036c81cec14a602c9016281b8c0dca0437043c8445c21a60c81063f8116c14660403033f823d42182002108cc838d404fa01230049811f4111e027505248159c15ab058502924294e008601f902be83bdc084e116d080d81dec00da077705b881b641eae05870002814fc01ea0841087f840bc15160285009182edc14a606db0049831741d320a0f837281b7411ea0a0e8545c03d40ef6103c8529c1cec176e0021001381b6c08060b55025e82c5c08720497022b827761aaa066883bbc15f41dee0005029f8406c108210ff02138376c1a8a101501fe843ac090604bd025d811bc162e056903bb810ec07d20c370208c064c1aed01f988b68010c1eae00f5080d821040ef610ff08178109c141a1073020881f0c0f7e072303e280bfc17460b71085482864066a064702f281af40db2067f01ab80e8406ce069703ad81e2403f205ad01688153400de1197008c80004011a0b110142804ac19b60ceb052981b7406160ef103a2824941996084b07c3407e60f12042704ee81b8c086e005300fc82906058a06e484eec1e240e760697021380b24046e07b500fc83b54054a09dd008f83a9c0ec60103033481b94143704930545407e60d2e046f023982d540db600530372807e402060257028f8047c098602bb041382904109f0b2103344014e0d2e0947074b8014c0db9051f85618147c03f20a1a8208c45b40086101b083983d5c01ea0841087f8109c1bb60efd080a80ff421d60483048881d6c0f1204bd025d80edc1a8a0777043c834ac05920237020880cd4083e047100cdc066c1f45041f842780fa4083e0d77056a8372a0823042701828104415b201e1023743d5e20360841087f8109c14ce057d07ab81f0c0f8a081905b881b8409020c2b003f80e841fee0fdb84208109c228204fd02648134c23590f57880d8109c1ab2114506ed4299e2036042708b88343c14ce07c303df842a407420d8f837082dc6076a10ea8533c406c084e0d5906ed80e8422820f5708754010e1082116d03bd843fc084e000708d08299c01ea02c901688082c058a0ef70810814fc00da056d00eb842e4086e1113023982d54235e07c303e282dc407360367071a843041fc206ff03538003c1fe201450021801dc13950b71817f8206405b607c503df81f040f860427000383bdc0a7e056d085c810dc16aa04730889821e40aee0ff7002a82024236a0479023e8363c16e20aa1050b8055c14060161042383a4c1ed606f286c7c1f140f7e07c103e1820d40fca0d8f07ed446d6103207c503df81f040f86043700038210421fe0af3071a801fc21820fe1037f81bcc001e014504e682eda235f0d4506ab835dc16d60c8100b08469e11260dca885cc38440de2071d05b58317402c20ff1037e4408604160841087f8109c215e0437043c811cc169e102103e181f040f7e07c5016d80bfc21520335050c80d9c1c6a10c1035383f840d1e005103ad842e2218308790420828cc090e0519054344086084e1117020080ff4086e0b5502398444c1dee020b00038210421fe10b506a2843041aae0d7703ad81cec1902045b06e58224c18c2016500b08368c011e0025047f8124c1716007f01b380da420420cf504b981f841ed510af80038109c1a560e1102ff818e40c02065f036a81c74215e02db017f837d418ba039b01cf80cd419d606fd086281a940d1a0145000781d6c22ef0cbf00474299e234200070420845b40ef610ff08178109c234e057d029f801b40ada0ef708bb8048c02c2018d08d7810dc0b1211a50889811cc16aa117b06ac817ec0c6e065b0368817f4183a06ef02bd83cec0df6088f067580454135a071b00078320414ce070d024a8072c1c6a0093059c446be21fe077b08b68001c234e057d029f801b422ee0161077b815b4234208410213846bc1ab205fb031b8196c0da205fd060e834340e3206ef067580b04033209ad038d831741e7606fb0007846cc0d46039b07fb846c40626009303868072c164d11b38021801dc139911b1840c83fdc06d60055003f82732235f10ff03bd845b4000e11a702be814fc00da1177077b846841082042701d08120422820989027e827d4099204d302c2846a40f8607c103df81f1405b6081907fb82bcc00fe11ad81c7821a410be0ad101a9846ae091604c288d4c12042351) (ReplayFast.packedGroup 3 0xfcc082c0ef6023707018175c0c8207b500cc81cec0f8200f500038461c056e011f07b180abc089a029d034d80a7c1cce118a80fbc037c041600f500038010c0a5605330203814c40a5e116d03bd840bc084e0d2b06ab81e2c03f202dd01b2807dc00de019f00ea8465c23360d410617821ec1dfa029b86a180c0c21e901f782138010c0a62053300038037c22da052f0695814ac1aae01f901b2833d406d2035903c58082c01ea0407042081dec21fe102f014d83514086a087b023a8260409820d43056181f3c1512085b042e80ad41dfa0303087a80ccc1c0601f6815ac109c19ea07cf042e8216c1512101f02958355c1586))
def a0 : List (Nat × Nat) := [(33,0x2000f107083541520a004c8104052011), (41,0x4001fe0f107083701b00c805b028013209704902180c0048), (111,0x7883841aa0a905002640f004902080a4030011), (205,0x1f80cc04001f40f2061026811006a011), (251,0x7883841aa0a9050026410804902080a4030011), (252,0x1f80f807883a01c20df06a83301800b605a02c014c0a004f024010c08504001fc0fa079038013409204101e00d4052011), (333,0xec06c03541a00b805a826410c08403e81e40ea04c), (347,0x7e03e018009004001fc0fa07903b01b00d005002080d40520220088030014008), (520,0x19c086042014409a011), (527,0x1de0df063825c10c084), (553,0xf806002000f2076034015c09204101f00f0070030), (655,0xf1077837c18008003f81e409e04101e00e006e030), (1063,0x3b81a20c805802a814c086027812005c011), (1262,0x6402b813c09c042812002200f), (1287,0x5e01fc0f806b03201000790340120070019), (1293,0xff07882c015e0aa053010407e037), (1312,0x1fc0c804081e4090041), (1331,0x3c41c20d5054828013208603c0120052018), (1349,0xa003541900c005482641000790240104052020), (1386,0x4001fe0fa07702f815209903f01dc052019), (1464,0xf107083601aa0c9054822010a048), (1735,0x1f00f107083601aa0a904402140f0048), (2029,0x10007c83c41d00e106a83081700a9053828813209704301e00e0026), (2135,0x1f80f107083541520a004c82180fc07c034018009203801800a4030011), (2144,0x10007f83f41e20ef06f83701aa0c205482880f8070), (2235,0x155012e08a04301a008c03801b80c00520260120038014008), (2259,0x5201ac0c804302100f2068028013c092008), (2260,0x11107e03e41e20e106a83301680a904c821810808103c01d80e804902080a4032011), (2261,0x8003c41d80eb07402c015e070), (2264,0x2220e807083541700b00548280132088043021408c02900c8038010007), (2265,0x111043011806e02900c8038010007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d042083c1c0ef6102f021381e2c0b1207b501df83fd4073e0e0101578160c19160a8f045e8208c108a084907bf80de40c4e052b062e83dac0c3a030901858064422a6061081bcc0ac404e60285008f8040c020e0611030680e2c06f204f3845b8326205630255012b8187c062606108157c01540f1605c5030a8182403ae020b0004803cc0ef60427046c836e4050a0287014680aac00ca0069008f83b541632029d03c183384055e0627062e8251c126e061d030f8100c112502af870180abc05620611018983bd40c3d0389806c845b40086039702c38082c0aee057d080e821041e0e077b08178109c140e0e9d020083ae411be0d45053a8445c10620d2b016480efc1fea039f01818380407120805075582a22077f116d002180e5c059200d902c38082c01e6101d03bd840bc0eb61079011b843b2072f101d0420843fc009a07c303e2820641df2062301d0814c409020c2b07fb80a4e00fe0fda806cc010c203a08410783845b421fe0427006c80e5c0f8607c5077c842a406ce0293029980b2405a202c503128189c086e0e350860831fa05270043080e80e5c1df20609030a81f140f860427050683de417760721017f828640c22116d042083c1c2152036701d080d5c1746061b087f8036420e60ff503c4803b4205e04f30312810dc0a5e0879071a814f40482023d0117808ec1f021127020a8105c108e086d01df8220c10b20a4d02868217c12320627014981e5415f1053d8420818941c6a052f021b8082c0ef60e0303138128c21820285023980754184904f3810581e2401da077b011b81ed41c060627025180a14054a0c2505ee83b540c3e01d504a34128e023e0ea7030681076124603a3824983242072f10ff08b68010c01b20427050381004072e02c901688445c1a55039780218407422da0a0702008287414ea10ff0619803640416107307fa81e240eb6102f021380e5c1a56043702978445c1f0201d5013480c141e21039780218407422da0a07046f81cfc08020969050e83a741a8a10ff06198036420e60ff503c4803b40eb6102f0213808dc04d20305050f844e4178a11168134c21040ef6032d050c80d9c1a4e0a65006fc380c1aad00d9880e821041e0e0427002681f0c0f8a0ef9085480e840c45004d8503830cc1ab100438420845b40ef6102f02138010c0a5e05310203814cc0a5600df080d803740f16004d02be803cc0a7e0005003682504025a02850091804ac054a028f01cb81c8c05fe0ba305b88191c0bca06bd036c81b940e7607b505db8009c0db603a3033f80e7c1c020055020e8020c01260201010282aac08720269054781584071600d9034b410e60f6a0297014e8079c1f19041d833f81efc0f820427020e8322c108a084905eb811d411aa0309018583d8c11ea0272820ec29ec1c0608f5018981a5a0747075b083c808dc1f0a1031014e80804040a002907c640e5e000a053f080d821041bb60d570241824441a8a0bb706bb82ac41b9601cd012a809dc0b060237077e80e7c06060c3d087a822b4070b0aab01c583b3a051f0d8f06ac403760dc60b7106954013622da00df0533803d4203610730021814ac0a660531029781dec205e042703c58013405fe0b71050c80cd40dca067f034b808dc1c060103012b8020c023e012d051d8035a009b078b007a8406c0ef60e6506ed8355c1dfa0483048881d6c046e0d45039d81ed406ba0305050c80cd41a4e0f5b07018040c0106020101028047c025a012b01528275c01ba00d704fb82cfc1632029d039a81e14016a004d00f380a3c19c5035d83da81cec046e075b03c5803d40ef61031056c804ac054609d900ef8079c172e011f014e81d8c0e6a075700338041c01fa116e806fc010c0a6605310297845b40ef6102f00038037c01e6053f0036807dc03ae035d069580b6c05fe0ba308ce8467c0de1035d806f840bc0ef6116d0021814bc0a6205330003803cc0a7e01f700eb8082c00da052b02038109c172e0db901428048c046e027305b5807e405b602ff05d181bcc0d020c27012a80e7c1c02029b834c80c4c0dd501f9811b8466c1dfa087b01cf80a6a03ef006d038c835641a1a078b017f82e8c12820dbb03774037e000e00430295814cc0a62052f08178109c01be00f50105807dc05b602ff05d1841cc143201f902a6801bc033e01d504798467404e6033387d081a3a03f3042700fb80b6c05fe0335050c841cc01be020b007a8010c0a66052f08b681dec205e01f9070881a34218a10af0352801440f1202dd80818313c1c3101f980fb80b6c084e02ff050c841cc174600df01058010c0a560533029881dec205e078b08ca81e2c03ee02db021380bfc1432107305d181c8c01be020b007a8001c0086052b0299814c40a5e116d03bd840bc0e76019903da82da405f6006b0033807e41fc20603034781a9c00ee075b08c48282c011d01f983c58109c03ee02db017f80cd41432107303e08037c041600f50021814ac0a6605310297845b40ef6102f00fc819dc209e111b015ac040c04ae03170864407e6205e077b00038037c01ea01f7017d81e2c084e116d03e281f0c0f7e10a901b380d5c05b602ff019a8286420e60ba3040c81f04008605330203814c40a5e0841087f81d6c046e01f9029e81f8c12020f7f055082014063202dd02a3811d4089a02b4816ec1ed408760ed5015bc0aa4120d02b5800e81e2c0416077b07018175c0d26064100cc81f140f7e07c3007a8001c0d3602ed016e80ad4053f0799045b407e60f16020b03bd808dc1c0605d7032081d6c0f6a0199039d81f140f7e07c103e1803d4000e042708c380adc023e0f63015780c2c053a01f9015080a7c08ea008f0012810e40e560eb2817dc1f140f7e07c103e183bec172d02b583da806640e76078b00358019c056a0279012980bec023e00fd015780a74055209e9073a40bee054a09e3068940b760a8207bf03e0821040ef604c10413820dc06ea092502a28422421e502b5814380aac13c2015d014e8050e02860ccc80fcc1e2c03f1) (ReplayFast.packedGroup 3 0x2af855383514143a096904188299409820533069582b9c1aae057f01f5821940f1607b502be828541aee036f01b580e6c073e0d2707fa8040c0a3e02370497811d401b302a5076a4002622da004301cb8407410820f070213803640afa038903e083be4001202c90162818940c4e0fd7085e831fa00130043080e80e241df202ff03e281f0401b2116d01cb8161c041600f302bb815f410820f0703bd840bc084e00090312810dc0a5e0879086f8434c08e6075b0876846640b06112703fb81144082e057504418103200130043080e80e241df202ff05d18186c0f8a072303e081f0c01b2116d01cb8161c03ae020b0004815b401e6))
def a1 : List (Nat × Nat) := [(4,0xf107083541520a004c8124082029), (33,0xf107083541520a004c8104052011), (38,0x1e20e1054828011008604201e00e0010), (108,0x14107083741aa08003e81d00d803c), (110,0x1f80f107083601aa0a904402180f8048), (111,0xfe07c030010c08404001e40e806802080f006e030), (161,0x3f81f40f6064027812408e042011007803800a), (251,0xfc07c03541800a904c824010c08003c01240820380180064022008), (252,0x7883601aa0d006002a4132090043021010007d03c81d409804902080a4040011), (308,0x1f00f107603601a00c00548280132094044021810808003c81d00e006802080f0052018), (327,0x1f00f107083601aa0a904402180f0048), (329,0x10007c83c41d00e106a83081700a9053828813209704301e00e0029), (333,0x19809904b8158098036), (335,0x3c41de0e406102bc144073), (343,0x10107883a01c20d806a83401980c906383001600a9050026412208f046822010c08403c81c009004101c00c0052010), (344,0x26412e09003f81e40ee010), (346,0x1ae0c005b026412e08003f81e408203c01c00dc060026), (347,0xbe83300d805c0268124088011), (366,0x6002d810007f03c810407803801b80c004c016), (381,0x3c41c20c004c82140fa07902681240820380180080022008), (409,0x1fc0b605a01e40ee034), (430,0xfc06002d010007f03e81e409a04101a80a4028011), (450,0x1d00d605c02d41660b0054825c116088), (459,0x1e20e106a82a414009904301e0052010), (465,0xff07883b41600af053010407e037), (526,0x3fc1e20e807082c015e0a6038010407e037), (540,0xbe03f010007f03e81d00cc0640268108078022008803c014004), (593,0x14007f83c41d00e106002c014c09004001c008203c01c00dc060010), (633,0xf207883901840b705802bc1540a605101fc08203f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb021a834741d22071b00ce8023c01a20351054e80532033b00ed03e3817ec0f9207cd03e58307419d609af03ae81dec0106015504de80c141ece0331038680c44061a11090351403460dde087b021a81dec0012034301a081f340f960c1d009183d840806016d00958049c01da07c702fd81f2419d609af03ae81e2c1082033d08178109c011e035100a680c3412fe0d1f0198841840e1a030504de802f4018203b9012380344110a03d501e982c241aa2037d01c9835ec1bbe0f5480a6c1c6c0d4600730081819c401c704970518401a6000e0841000480d040686077b087f840bc084e0531024082534228209f502648134c00b20123062382ddc0cee1151002fc0c3417d5005983e483db416d60195020181b9c00870bfd025e400260ef610ff0213845b40012063502fc8195c0bee06cd068b8342c11920ceb040c826b400860621041f81f8c05ea0c7507a2829a4154206f9036f805141d7a00e302be8017c041601d7087b8063c038a0059016480b1405a60715038b83f5c19020c7f0385815ec08b6090500228061c037202ed044f80e9c0afe0ad4802cc43fc001206cd031a817e40cae08c908b68342c10320043031081f8c15420a6903bd81b7c0bee0d170675826b4107e0c75037c8051405ea0ebd00718017c1e8a020b087b805a402da028700b28161c03ae00f3059a840bc04e60585002c81c5421a6068903ad81e241862008f008f8016c00fe007702b3803040d4205610032c0e6c0729005983bd845b4001210ff068581b340c6a05f9032b8232410320043031081f8c14d206df02fb8345c19d609ad041f831d40df20145017a83af401c6005f02c38075c1e8a0aa101058403421ee016d0143803cc166a0f7f081781e2c172e0955008f801640d12056704e580e7c1c0e0e01003f801d410460a2901b5833dc06e9005f83bd845b4001210ff068581b340c6a05f9032b8232410320043031081f8c14d206df02fb8345c19d609ad041f831d40df20145017a83af401c6057d05978109c0e2603a107fb801541452080502af8019400be058b016081c5c21e208dd01ad843ec176500658389818840d9a0657087781c5200bf077b08b68002421fe0d0b0366818d40bf206570464820640086062103f1829a40dbe05f7068b833ac135a083f063a81be4028a02f5075e8038c0e2603a107fb8015401e60b35055083d1405fe0ba3037681954205e042703c58017c02da018104e580464023e096f003b8019400d206a100a681a2418120ae50424814a41d5e00fd038b40536205e116d087f800240bf205f7031a81b340cae0d170675826b400860d0b046481884107e0f45040c81f8c14d20aa1036f831d40df20145017a83af4166a077b007181e2c00be02ff05d181bb40caa107900a64017e01e6077b00ae8057c0106005f04e380462029b075b03c5803cc0ef6016d00b48060413960b77008f825bc00ee0065002d801a4017a00c10118815840efe0ce906624038e21fe05f7031a81b340cae0d170675817e4166a09ad068580bfc119204270839842a414320335034480244074206a1051781d6c0e26007704e282e3a0087116d087f800241a1608190366818d40bf20657046481dec084e0043036f80ed4186a0ab507a3820d401c6014d02be80674059202c5016981c540e2e0a0301b0c31ac18fd019d88b680024008600e30213843fc0ef6014d02c3801b40aee00f5068581b7c076a02ff0366818d40bf20657046482e8c0dda073b02fb8345c19d60b110817806740e2a0437070a810540d12058303ad82ddc21da01230049823b40799019d88b680024008600e30213843fc0ef6014d02c3801b40afa00f50366818d40bf2065704648342c103206df01da83d1c165e02ff05b382424174606ed039d817dc1a2e0ceb0588826b4205e058905cb839f4050a012302b983524004e0bb5049c80f3416c6000d021880d6c0126070b0337836c4029f0ec10350405361a1606cd031a817e40cae08c9036f80ed4165e02ff05d181bb40e7605f7068b833ac162209ad085482864066a03670350828bc079a0f9501e7801dc033a1055037c4038e21fe0d0b017f81b340c6a05f9032b823240dbe0b6701da817dc1a2e0ceb04d682064084e071301d0812141fee032d057980f341f2a03cf02bb821ac0df210e100a680f2a008710ff0004845b41a1602ff0366818d40bf20657046482e8c0dda073b02fb8345c19d60b1104d681dec205e01990021803d4041600e3029f801b40ada01d705b5839f4012a0161038a8056421a60731085881a2201c700430105803d421fe000908b68342c05fe06cd031a817e40cae08c905d181bb40332073b02fb8345c19d60b1104d6820640ef604270839842a414320335034480d5c06c206a1051781d6c0f12007700478025401c601650150841fc1c32071700a78151c0fc60aa100ae8235c028a070b037c8320407ee0715049b80b2412ca0237076a4053e0332073b05f0800940cde001103968289c104a090907434010e21fe000908b68342c05fe06cd031a817e40cae08c905d181bb4033205f7068b833ac1622081903bd840bc084e071301d080cb418b6057d029f815b416d6012301578162c00860e45038a4010e084e116d087f800241a1602ff0366818d40bf20657046481c4c0742032d08178206418b6053f05d181bb40ef605f7068b833ac16220b6b009180abc0b160161004a815b401e6057d00cc826b40f1609650160804840e2e05670845810ec186e0aa1041a8053c06de075b00214053e21fe06cd031a817e40cae08c90685820641542082b04128109c05fe071301d080cb40bee0d17067582c44135a008300498053c18de04fd0579846c410d20353000683b5a06df056d01d08023c00fe0077039881a8402b20acf00e5c072c0e1502af807981dec12820b7703ba8010e189606888004c109c0086101d000480abc1df20b71030c40abe22da004301cb803d40012101d042081dec21fe102f02138281c1bb60e9d020083ae411be1015024180abc1489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x102f0213801a40bf60c1d0675826bc0eba00d1034582a74153e06a303ec81f5401ce0e79088e8311c1cf60aab03778049c032a04030049810d40df6008f07488053201a307c703c5801a40bf607c903e681f2c183a0ceb04d781ce40eba0007042080024067a034101a181dec205e0427007682ddc024e012307b0841fc16d6002705bd8100c0dde) (ReplayFast.packedGroup 0 0xd183c5821040012033d01a080d0c0ef6))))
def a2 : List (Nat × Nat) := [(4,0x3841aa0a90500264082029), (33,0x2000f207883a01c80d006782c010e070), (44,0x11008003c81e20e807203841980b0048021c0e00490180080022008), (47,0xd806a82e016e099044021c030015), (50,0x7b02f816e0b20548298132036), (52,0xf907883841aa0b8054826411008704001e009204101e00a4030011), (104,0x1e20e106a83081700a9051026412408a044021c10808003e81e00920410148060022008), (113,0x7f03c419e0c005b02c015e0a604f023807c02e), (166,0x1fc0f8078833c1800b6058029813c08e03c0104052027), (167,0x2f00f807802d810007903801a00ae019), (229,0x1e00d60380164092019), (343,0x2800f907803541800a404c82000e00410148080032011), (432,0x3fc1fa0fb07083601aa0a004e0248114060)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48104a68450405260ccf065e843e413ea04fd02648134c140e09af059a804c415ba1013030782b84010202c105bb826f4060a0f67019881f64061a0c2b0034c406422010043842080024067e033d01a181dec21fe102f02138010c0a660101008e801a41ab2065b0368818dc051e05fd038c845ec06f208190003810dc10f20e9300cc8048c02c2088f008a841d40e360e41044f8280414660f3b047b820d4144a0aa102438057401260e34808ec040400860533000480cfc067a034101a181dec21fe102f021381e2c059a02c1008e835640cb606d1031b80a3c0bfa071b040c80bfc17460007037783a4c03320c970091805840712068b01cf82dfc069a0093023c811f4090600e7053882e1c0e1a0d51046a839ac11ae04b302568236c15420415020c8209416c20ba701cbc215c14b100e782fe817ec0c6e06d1032d8307419d609ad038d81dec0d4600e7002880484063200ff0227838940ce1034d8345835641032071b02fe818dc0da2065b042080dac072e038d01c580d34170e0dc1045640e5e0bfa05fb031b81b440cb60c1d0675826b40e36077b03518039c00a20121018c803fc089e06710712821dc12450389808e818dc0cb606d102fe804041ab2077b021380a3c000e000901a180bfc174606ef07498048c0f6a073b002180b040e36078b0420840bc0eb6088f04ed81d8c0712039b01ab81a8c175a010501c9c228c0ce1038983c581dec023a010106ac80bfc174606ef03da818dc0cb606d102fe8109c051e0007000480d0c1d26073b03ad8276c0ec6012308178223c01da009502fd8307419d609ad040c8010c0582071b042080e2415e600930047801dc00ea06a303388307c11450389821380404023a0d59017f80cc40012034303bd818dc0cb606d102fe80a3c000e0ba3037783a4c0246102f0447806640e7605fb060e833ac135a0043016081c6c0a66033f019e843fc00fe038905388307c071e031501a281c341652067100a481bec002a09cc81c4c17f40bf6063703688196c183a0ceb04d681c6c0d46005105d680c640ce2044f072180df610ee0e24808ec010c0582078b0080814cc0012033d03bd843fc084e03a10240825342282029305358262409fa09f506a28355c09ca0efd081d8349c0eb61037019880c14082600bd00618067421d60dda8080c010c0a660841000480cfc067a10ff03e581f240f8e07bd03e680404023a0719043c80de403be112b08b340de60e320879021b821040dde036f81fc82234097e0b13023e8285c140a02f5847b820d4144a02ed843780f8203bf06cf04c582f540e42071f04cb82654134605fb060e833ac135e07390588845ec0eb60719043c810dc0cb20533042080024067e033d01a181dec21fe102f009880674024609c30447800c4022a0f7b038d8227c14020a33047b8211c144a0905058a822ac183e06a2808ec040400860533000480d0c0ef610ff08178109c0902094d08508020422f206f1084f804540f12012100918067421b211668080c1f340f8e07c903e58010c0a660841000480d040686077b087f840bc084e02c10040817ec183a071b067582c4402021167080a8120c12220be3089781f740fb607d7037781bec10660a9f088582edc06d6068b009180e6c175a06a28080c1f1c0f7a10ff00048010c0a6602c10040817ec0f9207cd03e58307419d609af039c81d741622071b016682104067e034101a181dec205e0427004880584031a02d3037781ed40332013104e1830dc03be0101018281a2c073e0a9f065581f640e1a0aab00498120c11ad010183e381ef40bf607c903e681f2c183a0ceb04d781d74026209c303c581dec0f6a09db00918262c17aa0721032c81b3c111e011d01cd81e04006206a307bd80404180d02d38213810d407f2087b071d83a441c0a04bf06c2819c41dc606fb038681174002a0b9c808ec048c0f8e07bd02fd81f240f9a07cb060e833ac135e078b03da804c413b609c303b180c14066207d903ea80c340d460bad00828298a012307c903e681f2c183a0ceb02fd81f1c0682034300ce83d8416f606ef0201832240df5008188b282ffa0087000903bd8109c0102004300348356405fe0ba3085f80a3a00d311a50149834aa008700810420843fc00d20043037081c64010b03fd024182afa00d307cd03de81f1c0f9207cb0040821040012034303bd843fc205e006902fd830740e32117b085f833ac086e052f043c82ddc07f209af044682c4c024604bf039c811f4033a107f08488281200d3008101d0814c40902006903c4845e201030427004881ef40526028f004881ef40f7e029302fd81f040f8a07c3060e833ac135a02ff05d181bbc0f6a073b03c5821040012034303bd840bc084e00070749839e4024606a3008c80474073a0a71004080214183e033103868276c062a014903b182734001e0011000681bec155e06708149c0bfc103207c503de81f0c108210ff021380e840a620481061580a4c0661009183c5821040012034303bd843fc205e0427004883564074205310240825342282098904fa835141dfa07b503ad803b416ee0123009580a94017a0ed5049580c1403c2033100ce8376c202a03fd025e8107c1b09019d8003833c20123000901a080d0c0ef6102f021381f2c0f9207c703e680244008605fb060e81b8419d6101502418244417c60b1103ed81bbc0df60a9f05db803462146068a8021c21040012033f019e80d040686077b087f840bc084e03a1029881204129a1141086c827d420e204c9026981b641f92067f000182ddc0246002105db8100c008606da8048c1f340f8e07c903e581e2c10820009019e80d040686077b087f840bc000e00d101cd80e7c0122035701d080d9c064206a3080981a2c023206cf032c817ec183a0e79009380aec02460ceb037783d8416f609af021a80fe410f6019f037d81ce41d2204c1048d83474004e071b00a6812640ce20cf304708023c002603c701018081c02aa070d04de8099400620f768068c001c0f9a07c703e481f2c01a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d903ed830ac202a0833036c83f2417f200030166c2edc0db5011d883881ef40f8e0123009380d04068600070105806741b9e0027069d806540806075d0373812f41dd6008f024b8275c0203009b03354010e10820009019f80cf40682034303bd843fc205e042700218182c0c2e0609030a817140b8e060705758188c1d960adb07bc80e840a62) (ReplayFast.packedGroup 1 0x39d819880c1420621039033f81a04176e038985f181a0a069b10ff04a6812040a620841000480cfc067a034101a181dec084e))))
def a3 : List (Nat × Nat) := [(33,0x1e20e106a82a413208803c0104052018), (52,0x4001fc0f707903c41d00d605b02c014a070), (64,0x8003e41e20e106a82a414209904381f80f0070), (66,0x3f41e20e106482c0152070), (72,0x8804001fe0f807883841600a104c821c0f007002480c0052011), (104,0x2220f806002d010007802080c0052020), (115,0x28010007c03c41c80e106002d813c09c04b82180fc07802080f0052020), (128,0x1980ae02600ac04e00f), (142,0xa084001e20e807083301600a104c824810e07d03c81c009203c01c00c0052011), (206,0x110070828413204d02480c0052011), (239,0x3e01e20e106a83081520a204c824811408404081f00f004d0248104052011), (329,0x3e41e20e106a82a413208804281e0052018), (358,0x2200ce064024009a0480180080022008), (361,0x5382000ff07c03c41c20d506682c01320780380180092011), (374,0x7783b01d60dc068033411804c), (378,0x4001fa0fa07783b01cc0dc06a834019a0c205e82880f804c), (422,0x2200f907883841aa0a904c825c1100870240104052011), (439,0x4001fa0f107603841b80d506683081600a9051027813809204501f00e004c), (444,0x8003e01e20e106a83081520a204f027012408a03e01e00e004c), (446,0x10007f83c41da0de06b830815e0a204f027012408a03f010407e037), (452,0x1d00e106c03241680880438138090034), (457,0xff07c03c417c0b005502980f002e), (459,0x3e81dc0ec075836c1a60aa), (462,0x9a04401d00e106c03541980b805a026412c092048022811008703e81e40900300148080030011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b04c0807e41c260279053d82a6c0ca60f5b00ea815120aff002303bd8002406860043007a840bc172e012300ce80d34000e046d02b980c0c059204270535802dc0416016d009382104068210ff08cd81b040c9605eb065e817a419d609ad05bd809640af6035b023c8120c0a32008f03b58009c0022000d03358125c06e60823040f82d841285051982f5817a4197a0ceb04d68082c000e0519039581cc40392002700ad81cfc1541057b81fa81dec01ea0b9700918049c0592084101b582adc00fe06f3004781dac004e000d0394819ac068a0e27034c415ce1dfa0ba50340411b6084e0a6b00218082c0012034303bd803d4205e0b97009580a14024e02c903c581d6c046e008f013c829ec153601d5023680c0c153e05190654810d407f20dcb07ad815161c0a0d56828cc17ac197a05e908268116a08db023703ad82a8c017e0305006780cc408b60ba307ac4116e0d32031b853881baa04b30d7705d181b9a016f000901a080d0c205e080f0419820c410320dbd08cd81f3c07f20d908011c00240686077b0021803d4205e0b9700bf804ac0246078b019f80cf40682042703e481f1c0e4a07bd012c802dc010e000307e48405421d60483048882f8c0fb603b70838834ec1f6a0a9f03da8064c12de0a8d08288275c12ae0d1b00118079c046e09f7005f81e141c9500b7812c81f1c0f92034d000480d0c0ef60043007a840bc172e012301a08109c0636039b01cf80d5c06ce0321005b819fc1676111502e982f8c19d60423839c8069617b60682805bc404c0f8e07c9000480d0c0ef600f5081782e5c0256012301428049c0592078b042080d0421fe0427011b82a8c13ee00bf02118020c04020205005b8069412220be30838832f40bd206e7067582f6a034b040d03e381f2406860b97009180cfc067a034102f281af40db20fc907df81a5c111a07390675802d408da0dcf001382f6c034a045b0259c1eac13dd00b7811b81f1c0f92034305cb80a94024602c903c582104067e033d01a08109c0e7607b5060682edc1b9e002704eb83b5408060763022d844b417c60fb5034d800c4016e04b30295839ac08ee04bd0498814360a320ade8259c1a6c0dee025f036181ccc054a02c903c5844940dfe029d089981d441999045b8399808dc172e02a5009180b240f1606bd07e481a5c0db60031068e82adc11c206e501e38389c224a075106894108e011e0279054d8033c0d2e0409889681a7a0637025903e381f24069a000901a181dec008600f5081782e5c02460285016480cfc067a0341021381024081a031b021180d7c0126048302f281b641f92067f07df81ce406060ceb065582f6c0dba06db054d8136c0abd0423842082fcc0cfe091103404103607fa03f9036c4102604b2034d000480d0c0ef60043007a840bc172e0123009381e2c1082033f019e80d040e7607b505db8373c004e0403018d8102406b60093024183f240db6075d068e8275c20ce008e8204c109c17e60389033f40c6e0012034303bd8010c01ea102f05cb804ac050a02c9019f80cf4046e031b00498120c15360fc9036e8391c20b9031b83e681f1c0f9207cb000480d0c0ef60043007a840bc172e012b0142804b4024e02c903c58210421fe042701ce82fcc01060aa3018280cc40fb207db05798405410661063053281b9204b307c703e480d340012034303bd8010c01ea102f05cb804ac02460285009380b240f160841019f80d0421fe042700038082c033a031b01cd80e7c06ce0321080980474011e04650234814ac04b20677034082cec0ba6007306758198c16f60ee90341409660f9a07bd03e381f240f960237005f809e4153600cf034c81a7c1d8606a7059980964032a0423021081a6c08120b5c818dc1dec001203430021803d4205e0b970091806740416000703e681ef40f8e07c903e580d34050a02c903c580d04084e040d01af8120c0966050d021a80fe406360a9f01988404c167605d3088a80c1419d60f61039c826f416f6019f01dc8054c0d060e910442809cc0d1e03d5012a8096416120faf034340c6e07f2043503bd8048c033a020b000380a1401ea033f019e80d040686031b018780c3420560545029e8157c09b60279053d82a6c03aa045a82afc1f1c0f9208bd058e80e1a0a8b07cd03e5805b40246019507b08224c1ebd053d837b82f740d35050d834080c0c153a0cab0270c1a6417ba06ea8259c1dec001203430021803d4205e0b970091806740416000701a6804ac050a02c903c580cfc067a0341021381d6c046e0279053d82a6c03aa0431021a80fe408b60499854f82a940661045b83e681f1c0f9207cb018780c341ebe05f507b1833ac16f60711074881bda086307bd03e381f240246107107b6834ec0dd601530209c3d9c1379040d83bd8002406860043007a840bc172e012300ce8082c000e07cd03de81f1c0f9207cb01a6804ac050a0127016481e2c10820341021380e7417e61013034082cec0ba611150047821ec19d60b7b039c80d440d061061018780fae061a102a81cec1d6c046e008f013c82a6c06a20aab0551802fc060a00cf0198832ac061a069e808ec1f24111a011c81a6c00240686077b0021803d4205e0b97087f8109c0742094d053580d34073a03eb01fbc1b6416e20d4481f5c2104090203cb02138343c0246078b000480cfc067a077b039d81ed4077e008708298275c0e6a0b11067581f3c079f0b71077840f2e101e0811061540efe0e76048102138343c0a6203a10420800240682034303bd843fc176e0dcf0201812f409760833041c821d410ee0c2b0408801fc10ce085f02648140409c20353024b81b6c186a0d7681cec43fc129a04810298800240686077b007a840bc172e016d0091804a4024e02c9042080d04000e020b00ce81684233610b3040c8065408060c2b0373812f400fe049904a48125c011e0a950650819aa069b042701d0829ac21fe094d0240814c40012034303bd8010c01ea102f05cb804ac0246078b042080d040f8e011d01a682a7c0739) (ReplayFast.packedGroup 3 0xa8b02c903c582104067e10ff0551802fc060a007d004980804040a0a61055f83214167e0b19014e8079c0f4a07bb07bd82bec0e4201db039182dc4199606bd04f64076e1cca0f5303e7401f60eae00f503bd8023c04f20a7b054d801fc0f3a072b004d8033c035e01d900ed801f208db002301a6800240686077b0021803d4205e0b9700958048c050a0127016481e2c000e020b00ce811b40736039f0193815cc0eb60237005f8023c04f200cf034c82e8c1a4d046d8021803d40416034d0164800240686077b081782e5c050a0961009180674000e002303c580d04084e0a6b0236815cc153e057f0654810d407f2))
def a4 : List (Nat × Nat) := [(17,0x7883841aa0a904c822010e07d02080a4030011), (62,0xbc04a01f00d806a830015208003c81d00d0060024010407803301580a404802000c005401e008), (91,0x3c41c20d5054829413209204302000f204c0248104052011), (142,0x28210007883a01c20b0050826410e07d03c81c009203c01c00c0052011), (210,0x554088033816809004500d00600200088030014008), (237,0x377169c1840a2049021810805a), (300,0x6a8338152094044021809c04c), (397,0x1aa0cc05c02dc1320940440158098018), (422,0x7c83c41c20d5054826411007d02080a4030011), (462,0xbc04d02500f807403601aa0b805802a413208804382000fa07903400f007003501800a4030008), (479,0x4401f20f10708354152099044021809a04802080a4022008), (485,0x3e41d00b0054828c132088), (487,0x15fc1e20e106c035415209e04e022010a048), (501,0xbc03e01ac0b404c825c10e0800340124068029), (507,0x1e20e106c03541980a90440218098048), (516,0x3c41c20d806482d81520880438158090036), (518,0xf10708344098048), (521,0x2820d706a82e013208804382100880350120030010005), (529,0x554088033816809004500d00600200088028010005), (536,0x2820d506602e0132090044021c0b2056026012406a0300120080022008), (557,0x1aa0cc05c026412808802b013006c018), (566,0x7883841aa0a904c82200fa04902080a4030011), (588,0x2680d806a82e015209904b02200fa07901c00d4052018), (601,0xa881f40e406d0330190084022), (624,0x5e01f00d606602d81000790340130092038), (646,0x3fc1de0df05e02ec1640aa), (652,0x5202200d506603201700a404c8250124090044021810a07902601240600290138080030011), (670,0x5e01f00d606702d81000790340138092038), (674,0x2f817809a04a01f00f107083601aa0d006103001700b4054828413209204402180fa07903a01b00c004d024010407003501580a4048022010006001e008), (687,0x1e80e1068033c19a0b805a829013c09c04a021c098034), (697,0x6a82d01520990440218098034), (701,0x1e20e8070833c1980c005c02a414809004401f40f207003401300820290100044010007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfe08224c210414c2036b071a8206c1032106b06ab8227c0bc60a4c80ecc082c1a560e11086280bfc0e620a7100ac807240e1d002380218082c000e0001042080024067e033d01a080d0c0ef610ff0817807640046039b01cf80d5c07420367022481a040d1a06538297822320893084103298048c02c20c31029980b44058a0449044681fe4175a06f3043c8248c0cd5065383bb82afc0de2088d0299830c4050a06528011c07640f8e07c900218082c000e0001007a80024067e033d01a181dec21fe102f001181e7404fa012300b081f5c0a6602d1016281fe410f20c3b034081a3c07f21091050041fe60de2071d03ca821ec225d07d783e681f2c1082011903ba81f5c086e052f043c830ec0a1e0681026b838e20faf0427034680c0c153a0cab024641e76004601d903e681f1c0f9207cb00218082c0002000901a080d0c0ef610ff081781e8c0f3a02d1016281a4a0f47077b000480d0c0682000703bb81f340f960841087f810dc0a5e0879061d82afc162604bf03408445408fa0a05039c841fc2121079d83e681f1c0f9207cb0213837d40d1a109b037883d840606094d00cf832ac0d26070f00e48309a004701d903e681f1c0f9207cb00218082c000e0001007a80024067e033d01a181dec21fe102f03ad81e240862009500918030c02c2008f06188223c06a20533016880b14035e06c3023c811f40f2a0437043c8285c1406112703c182d3c0806002283c1c211c0f8e07c9019f80cf40f050795821381bc40e3a043501fc83a441c0a0787837e8317c0e1d043183e681f1c0f9207cb0003821040012033f019e80d040686077b087f810c40a6602d1016281a4c10f205e1023c811f4142e0a03042381ddc0f071091073581bca0eef07c9020180fe41ed905e183e4822340bc204ba83a8c0fd407f206e68361c210406d6088d041783b820d270df502ff81bc40e3a0ceb021a80fe41d22060385bd81bf20863078903ad81f340f8e07c903e58082c000e00f5000480cfc067a034101a181dec21fe102f06188049c050a008f01a88180c09020479023e8194c086e052f043c8285c14061127053d82a6c03aa043101fc842420ca707cd03e381f240f960df502ff8383c0de20ceb07b081ce4086a03f905bd8067c0dfa0d1d074881c741d02070f0325c07241ec90603814281f340f7a07c703e481f2c1082036b0419820bc1062081b0301837d40bfe0e0f0378833ac0e72043501fc80f741f5a0b7b026080ee40dfa09bd068e80f941ece0a5502464180e0f9a07c903e5814bc157e0e3902f0c100c1ed9048d835281bc40e1e094d05ee407660086020b00038000401ea0841000480cfc067a034303bd843fc205e019d004a8048c0186016100ec80e6c073e036708098023c091a06770346801cc0cc608ff034780b1416e9048d880980664041600f503bd81e241862088f029980b1408920bad0064802fc04d602410043823f407fa0abf0236c1c74190e06728224c1f340f8e07c903e581a940d4e0437071a81234069b089f0193c121c150d01d983bd80024033a016100cc81cec0086020b00038000401ea0841021380764064e0303061d82fcc19560e0f03878120c1c99032780b0802540f7a10ff080981a34222a008f0297804c406a209c300d780c1411ae0cab0343407660ef6000900ce8058401860123004a806640e76004301058001c000200f5019f80cf4068610ff081781d6c0f120c3104478023c0a6602c501a8806bc03b2087905a78008c04d6024105e88021a03b3016103de84274229e0e0e80d7c210407fa0483025d820cc06d5008783e381f241c1e0b7d076f4008e0f7a07c703e481f2c084e00bd005f80c1401920331065580c340d4a0ec3034f81a9c10f2072708978235a00030043007a800240686077b08178109c0f160b97009580d340046046d004380e7c06ce032702bf8343c0eb602370551827dc017e0545000080236081a0449003ec351414fe0dda8000c08dc0eb6000901a181dec01ea102f05cb80a94050a02c903c58109c0e7607b504eb81cd400fa000100018023419b20a7b054d806bc03b205b9061c401f60eb6077b000480d0c01ea102f05cb81cec0f1607b504eb81e14046e02a5009180a14024e02c9042080d0421fe042706068373c004e0403003e82afc04020205059f82c64053a01e703d281eec0709054582f081af416e20acc81c2c1cd40ec609f30009c004c19c5008782368008c084e0a6b00438356c070a02ff0224c2e8c16e206d881c2c10341a8a02eb021a8022610f60d4a8043c109c14d6046d0011800240686077b0021803d4205e0b9703c580cfc067a073b03da80224010e105304eb81cd416220ceb01e78376c05d603fd050940bae10820ddb03e78120c14c1008983da81cec084e0a6b02368008c069a000901a181dec008600f5081782e5c054a0123016481e2c1082033f019e80d04181a0bb706e78009c080607330677815140afe0c3b054f8321405d60ed50325802240126020101028275c14c20757030140bae06060817019f80cf4084e04db04ba82114070a07bf05b88354411aa06db06aa819a408920417024b80bac10ae03ee81c2c2a3c10820ddb06bb843d409060c7901c24192e0e660b97015280a140592078b021383b5414f60a9b00ec8164c0e460b71032381af40db608e5036e833641d220313039581b941c4e069682c9c376c1aee0dcb0241831e20aff067f05b883bf20a8b046d021381dec0e76000901a18010c01ea102f05cb8048c1b9e0403067780d04004e073305db830340f6a0a6b001180d34054a0285009380b240f160841019f80cf40eb6023704eb83b540eae054502c981644053a078703d2815fc012602010102829840c070f7d04c78264c0b16072305b881af40db60439074881b920b170e6506bb81f3c1d2207fb03fc83e2c0c09057f83ab81d8c0e6600f503bd8023c14f60a9b004d827ac03b1054583ab8010c046e075b0213833bc0f6a0a6b000480d0c0ef600f5081782e5c054a012b01428049c0a89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd8d034a4112621fe0009019e80cfc205e077b00ce8048c06860c31029980b14012a00f501058001c0eb6008f003f810dc0892047d023c80d7c10f201af01688223c0f1201610061806641082042703ce812fc08ee064d02e7843040c09064d843c82d3c086e01af042084664017e00c903eb81f0c0cc20dc907208224c0c9907d78420821e4097e0dd5086081f3c106a0fe10550840920f3b087905a7810dc0ef6019d004a803d40416000703ad8023c02c200c300cc80cfc067a03f50231812b40fae079d03ef81efc0fc20605079a8292414f907d783e18204c0c9a06610582822840a460109079a41e760f12075b0105803d40f9e0a1705018449c106a00bf05508032402ba10f303988307c0a46) (ReplayFast.packedGroup 0 0x2e7c178c0f8a0853036b829dc1c8200bf0362803241126))))
def a5 : List (Nat × Nat) := [(0,0x3c41c20d5054826411007d02080a4030011), (9,0x7203501980c805a02100e805e02200e004401e00a), (17,0x7883841aa0a904c822010e04902080a4030011), (62,0xe806a83401320880430210098048), (67,0x2000f4070835413c09c04381f80f8004), (68,0x1e20dc068033411604c), (70,0x7883a01c20d806a82a41320940440218098048), (215,0x10007883841920b80548298110070), (236,0xa403f01aa0c805c026411008603e01e40a0049014809c030008), (373,0x1e20c205c02a412408a0440218108048), (403,0x8003fc1fa0fa07883bc1cc0dc06a830814407c), (422,0x4001fe0fd07883bc1cc0dc06a830814409e04e024811407c), (450,0x3901a80cc06402d010807402b011007002200f), (536,0x11007883841aa0b8054826411008703e01e409804902080d4052011), (548,0x3f41e20e106a83081700a904c824811008603e01e409a04902080d4052011), (566,0x1f80f107403841a00b003f01f00e002e), (582,0x5e01f80f1070835816c0a904001f00f20700340130092038), (674,0x1e20e106c03541840a90440218090043), (703,0x1e20e106c03541680a90440218090034), (709,0xc6a17c07e03c41c20dc0680308144099049021810808003e81d00d8066032018009c03c), (713,0x1e20e10548264110086042015809c048), (743,0xa404d01fa0f107083701b00d506403101860b4058026410c07e03c81c00d005002480fc07803801a809c048008), (752,0x4402000f107603a01c20b0048021c0e00490180080022008), (769,0x2aa04401f80ce04802280f8049018008002200a), (805,0x17807c02000fe079034015c092035), (809,0x3f41e20e80708334160070), (841,0x4401f80f107083541840a204c824812008a03f01f00c004c02480c0040011), (865,0x8003c41d00e106a82e01520a604f027011008703f01f00e004c), (936,0xf1070834409c04c), (955,0x4401e20e1068824010e0490180080022008), (961,0x10007e83b01c20d506802f414209904381f80c004c), (963,0x5201f80d606703200f80790340124022008), (970,0xa403f01e20e106a832013207e03e01e40d00600260124022008), (977,0x4401fa0f1070835415209904381f009804902080d0052011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10e5009dc04ec02b50023800480d0c0ef60043007a840bc172e0285009380b240002034100018281c05fe081903038182c067a033f030a8185c0c120ecb06678171c0b8a09ad087f82bac166a020b042081d6c21d210e300478184400fe0c148001c00240682000102e280cfc21fe0aeb02e38181c0c16033d030a8185c0c120ecb066782cd40086020b007a821040686077b08178109c1f82075d000181894086e052f043c8437c010a036f00988008c073603a101b380c84157e0e3505fc8100c08c6061d020980b14069a06268209c1844041600f503bd830c418e2012700b68187c011e015d00398051c0c1a0421047f8123c04c60a5c81b7c189410f2052f021b8181c0b8e061703058210406de061a8011c189421be0789043c814bc086e0fc103de8185c0c160615030482b6c15d6060702e38210415ba0131001180b140c4e0a33044f8280417da08f704238135c09960a250482828d41156052701cc81844020a026300908104c09e1002380428437c0f7a08410213830c4050a016d04de80c141ece0331030f80c3411ae0611020182f7409020abe8001c0024067a033f000080d041f82075d02e2843fc15d605c703038182c0c2a0617030483b2c199e0b3500218082c01ea034303bd840bc0f1602c905cb8049c050a012b004780d4400460ab300014008e073e03a1086e4000e084e0331065580c340c3e061100e48097c17ba027b02988120411e20ad703074000600860009019f80cf421fe042700008008c000600dd00428179c0d7e06490317802dc0c8f0427000480cf4067e10ff006e802141bb603cf02f28179c0a5e087905a7815fc0eb60437007a80d040686077b0817833ac1622064d00918030c1862088f01628191a010b084100424191e0f12052f043c82d3c086e084102f381afc0c920647035e826940dca0f7d0720828cc113e0a0104c781b6c11ee112704118211c1cce04d7026582894017e0905051a822ac0efe0a73060f826a4134d064d839d821e40a5e0841019f80d0406860dcf060682edc08060477067782afc162604bf023e8120c0bce064903264000e00460001000480cfc067a10ff021381f2c0f9207c703e68000c08db00b7037881b8c05eb04830488402de081a0841021b814bc10f20abf0589812fc08fa0483050b8281405ea06d88001c008c00020043042080024067e033d01a080d0c0ef610ff08178109c016e039b01cf80d9c08da0437055f80ff41f92067f034b8000c0cc20123061882eb4058a0aa90334411b60ef60e0f037181a940d1a000301fe82f8c0dfa0bb70091830c4175a02c50236402de0e76002300008010c0012033f019e843fc084e00b702978042400060fc901d6c40540fba01ae8084c14bc10f20b4f0809810dc0f9a07c703e481f2c01ea0841000480cfc067a034303bd843fc205e04270330802540246010900478024c1c6a0abf01fe82a2c058a06e501a6c28cc069901098297821e4169e035100d7819fc018601230297821e4169e1013021b81f340f8e07c903e5803d41082077b03c4830c4111e02c50372828cc113e0a01047b8449c108e0a25005f82414115600c901d680424183e06648330c21e40a5e073b03e681f1c0f9207cb042080cfc0682034306e783034176e0403023b82afc162604bf023e8120c0c9b0a05036d80766108e0bd6805bc1f340f7a07c703e481f2c00460001000480d040686077b0213817fc1c1e06e306fa81d740006101508758120c17c60ceb03ed80edc0dfa105b05ed4008e00020043007a821040012034101a181dec21fe000701058008c03b205e30297821e4169e057303ad802dc07360367055f822340ea2063102f5832f40bd206990675826b416f600770592402de0002002300ec8178c10f2004301058001c10820009019f80cf40682034303bd843fc084e0a6b005b80b44058a03b903df8206405fe0ba3065e817a40de60ceb0720844bc140209ad0373820d4032a0b7b00a282a840a33016100ae40ee610f2052f019f80cf41aae0d4506de8280407f2106c805bc109c14d6002300ec800040bc6052f043c82d3c0ae6075b00218082c000e00f50420800240682034303bd843fc205e0c31005b8049c0246016d0047801fc06d601af024080ee405fe0ba3028c40ee6205e077b000480d0c1862016d009180a1410f2052f021b8082c000e00f5042080cf40682042708cd836f407f2098103e780ee4033e0195023b835dc2332044d07f540ee6086e0dcf039f8225c07ba084701dc8354402ae01d506ca4178e1a56048785d281bc203b3002300218082c000e0001007a821040012033f019e80d0c0ef610ff081780674012a012300ec80e6c073e03670243818ac0cee068d08278023c0ed20119009080b1401fe068f047f8198a090f00f5042081dec0eb60c3104478023c0a6602c50862810dc10f20e35021d828cc090e05cf03e181f040f7e07c5044f82a1a0b9f0e850693410ee1aae10c70353407660ef6000900ce805840246009500cc8008c0086020b00038000401ea0841019f80cf406820343087f840bc084e0a6b02e780764086e052f043c842d4187607c303df81f14103205d3059d833ac135a043b016281a3c1c820a01089781a0c106a01450743410ee10f2000703bd838cc0232077503b482e6c0a1e0a010047822d409960a93003f82c24172901d982e781dec0012019d00118010c041600070000803d41082034101a1843fc205e0427069581a34103202ff05d182a7c0bc60533016880b140e3a01d9055a844ba03b30d2b00b0802540332020b000380764011e076d032681bf407ea0e910248810ec097e0f5d061b419361c22016104498003c028a070f0302c0c5c139905e3869580bfc0d1a0123013e8025401ea077b008c81dd40ed20c8b06258023c153610c5053881c3a0b9f0427053581dec0012019d00b08030c0246009500cc8008c0086020b00038000401ea084101a1843fc205e075b03c4830c4111e008f029980b1400fe01af00ec810dc10f20b4f0224821340b9d) (ReplayFast.packedGroup 2 0x52681c5c183c0c4a0b97016481e2c140e02ff05d18186c1032084105558104c07160ea505478312414f50413831280a94190a016d03da80b240f160a07017f8181c0b8e04270308828f400a20e31071383b54052e062700f08381407ea0403030e80514138e015d000c82a840c1a0839049140d3604160841003f81cc400ee036b03088120c1d4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2c903c5818240c2a061703058181c1ef20bbb03908171c0c220a3d0028838c41c4e0ed5014e80a5c04f2062700f08094404ba0263029583814089e0afb025680a460522) (ReplayFast.packedGroup 0 0x1e18312832140f6a))))
def a6 : List (Nat × Nat) := [(0,0x1e20e106a82a413208802080a4030011), (1,0x1e20e106a82a41320880438104052018), (17,0x7883841aa0b8054826411007d02080d4052018), (66,0x1fa0f10708324152070), (91,0x3f41e20e106a83081520a204f027012408a03e01c0098048), (132,0xfd07883841aa0b8054826411008703e01e409a04802080a4022008), (157,0x14806401a00b0051026812408c008), (236,0x7e83841be0cf05e827012408a), (240,0x17c0bc03f01f00f107483841b00d506002e016c0b5052027812e09404802180f206803201340820380130080020007), (328,0x10007f83d81dc0de03f01f40f606b), (378,0x7883601aa0cd06482a4110048), (422,0x2900f106a82e016a0a9052026412008803c81340920290138040010007), (439,0x3c41c20d5054827813809003e01c0098010), (453,0x7e03c41d00e106a83201800b80548278132097048022010c07903801a009204101c00d00600260100040010007), (470,0x4001e20e106c03241700a9044021c0e0048), (476,0xfd07883841aa0a104c824810c08403f01f00c004c), (541,0x7f02d810c07e02080fc052027), (566,0x7883841b00d506102a414409e04e024811408803e01c0098048), (579,0x7e035415209904402140f804c), (652,0x8883200d00500248118088008), (743,0x1fa0f107402d816008604201c008203f), (753,0x7e035415209904402180f804c), (770,0x2220d704c825c10c0460130038010007), (803,0x3c41c20d5054826412408804301f00f204d0240104052011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b5039d8276c0ec6057102c4802040582053302b18000c065608410213801fc01320087024082b5c09fa036b02c2820642351008781c981c6a010300030000800140012032b0079821040682034303bd843fc205e042705bb807dc02460531024082534228203cb027e806740c6206c102f5832f40bd204c906a2833ac10320b7b061581d4410d20ad1025d4000e0002056d0002815f41082000901a080d0c0ef610ff03e581f240f8e07cd00018075c04160081004380d340ae203f9043d80e5c0a6602c50446811f407860783071c40f0e0d26016103ca40e5e03ae020b01a680fe40f9a07cb00798210421fe102f01cb825040eea03c3029782afc08fa0e3881e1c0024068600f3081780e5c11d2056704a081dbc0ed2077500eb8082c069a057102c381f340f8e07c903e5800140656032902be80d040ef6068d040b80e1c09b604cd026c823641ada027f013e80654011e0693001381bf406a20107029a82ff4073308b1033940e5e03ae020b01a680fe40ae2058703e681f1c0f9207cb000480cac065200f3019f80cf40682034303bd80a140246027103d18160c1bea05ff0346833ac102e055f030140d360ada0005000480d040686077b08af8403c03bf052f043c83572010f008100018082c0f9a07bd03e381f240f96000102b6800140012032b0079815f4067e033d03bd843fc205e075b03c48158c03be009500918030c02c2008f04a080d440a6602c5004381e540d860437043c811e408fa0a1705018449c0f0600bd01fc83eda010f075b01058075c0f9a07c703e481f2c0ada0005000480ca40aee0841019f80cf40682034303bd843fc084e057100cc8340422b2115f087b8021c113e0a01021b821e40ad204d702658208c108e0a33020c8217c146a039706a84077e010200030004800040656077b00ce810c2010300030105800040b0e07cd03de81f1c0f92056d000280024065603290079815dc067a034101a181dec205e042702c480b24172e0db90091805b40b06023700ce81ddc0102035b01af811f403be0975045e820dc108a0d51046a81054082e056901e18215c07c101df81058161c03ae056d0002800240646032902bb80d040686077b02138445420220739021a8009c082a053502b4823840ad6015a8040c00040006058700eb80b2401e6020b000480d0c0ef6102f05cb80a1404e6058506dc808dc0b06016d03c581f1c0ada0005019580c8c06520577042080cfc067a10ff02138047408ca04690295810540ad2015b02b58010c102e0aab0547825d40696056107504010e0d1e02550011c10840d0d000383e681ef40f8e07c903e5800040012033f019e843fc00460043038c845ec0a5e078900018077c06f10043800480d0421fe053102408253422f2078908ad8000a004707bd000480004065600f3042080d0c0ef610ff081781e2c00460043004980d340a6602c1004081c6c0d160091040b82aac02460bc106d980484071700ff033840d36008600930041800040046078b03e681ef40f960005000480cac065200f3042080cfc067a034101a181dec21fe102f008c8048c033a077701288205c15560bc101a780b4c0dde0db30338821ec1c1a0015026081bec09120b6102af40b4e084e11548021c1f340f7a072503e381f240f96000102b6815f41082000901a081dec21fe0043029980b040102071b02fd8307401220ceb00c682c3405a6073903778098e033210988021c00040046078b03e681ef40f8e07c903e58001401e6000901a080d0c0ef610ff081780464024e012300ce8010c011e076b03ae8009c1a76073304a6844f2008710ff03bd80024033a0251040b80d0c06820001000281ddc0f9a072503e381f240f96032b019482104067e033d01a88010c155608f105c3811f40bf60c1d03778354419d60b7b058681bec0e720d1d02af82f5c07a604cd012ec2ff407dd0251834580786129a06808021c0d440ef6000900ce81f340e4a07c703e481f2c00020005042080cf406820343087f840bc008608f102fd830740dde06a30675801cc16f60b0d033881bec0e720e3b068e8053200871149033b4008e0f1607cd03de81c940f8e07c903e5800140afa0841000481dec21fe075b0001814cc05820081038d817ec183a0091067580634161a02d3039c8443c163d000382b181d6c0f9a07bd039281f1c0f9207cb000280024065200f302bb80d040686077b087f840bc084e0b7708a38048c0256019d005e8160c228205fb060e81bbc19d604350586810540e72105e8000c0024067e034103bd843fc205e0043007a8000415d6020b00018078421be00230162843a421b602508011c008c0002000901a08078421be075b087f8021410f2052f021b8000c140e02ff05d18186c10320607030580cf4067e0615030b818241d960ccf02e381714135a0aeb059a8010c041600f5042081dec0c4e0e41044f828041466061d047b820d4108e019100a28135c09960a25055082414146a08ab00ae8149c02ca03990047801dc0c210251800080024068201e1086f81d6c0a5e043700018281c05fe081902e280cfc21fe0aeb02e38181c0c16033d030a8185c0c120ecb066782cd40086020b007a821040686077b0817830c421d20127014281844011e0a71003f8187c06d60c15054d811e408fa11288011c00040012034100f08437c00060043019f843fc15d6020b007a81dec205e02c90011843a421b501e180018010c0012033f087f8000415d6020b007a80d040ef6102f031280b2403c2039b01cf8184421d2060e80f0c00240686077b0021803d4205e0341000081894172e016d009380b2400060a07017f82e8c0c36081903038182c067a033f030a8185c0c120ecb06678171c0b8a09ad087f82bac166a020b04208109c06620023030780d34011e075f00f08168407fa0483055a829a4225e093d0555820d40c4e0867064582de41e9901e183078109c140e02ff019881894172e02a500b680a141746061b040c80e2c090201e1053880c541d4a061f0873805240275) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f0049829840f1607b5039d8276c0eae034308178048c111e019902b8805dc127600c302c4802040582053302b18000c067e10ff02138450415ae04fd026981324017a05850014846a41ef607c5040c82b8406d60999043482f5415a2072105fc8130c0dfe08b70596835cc0ce9034d8000800240686077b0817806740246088f02b381e2c0eb6) (ReplayFast.packedGroup 1 0x1e1c18dc1a2205fd037d83cec175103978420800240002032b03bd81d6c01e6019d004a80014069a))))
def a7 : List (Nat × Nat) := [(0,0xf107083541520990440104052018), (1,0x3c41c20d505482641100870248104052011), (17,0x7b03781b00c605a02580ac034), (33,0x1fc0f606f036018c0b404b01e40ee034), (64,0x1f80f1070835415209904402000f004902080d4052011), (67,0xf807882f81600aa05301f80f002e), (239,0x7e83c41c20d505a82a4132019), (240,0x7c83c41c20b405481c0098034), (296,0x7883841680a903c01c0098034), (302,0x1e40f107203781a00cf065023810e04e), (305,0xc804c8240108068026812406002900c8044018005), (361,0x7c83c41c20d505a82a4132078), (422,0x3c41c20d5054826411007d03c013409204101a80a404e011), (453,0x1f00ae03c010407e037), (459,0x3e41e20e106a82a413208803e81e009a04902080d4052011), (460,0x3f01dc0be05302380f802e), (481,0x4441f00ce04301e009202600b0044010007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab025d824c4097a086701e3c21d418b1008d81c3800240686077b0000803cc205e01df05cb804ac050a02c902c3816240f160003000280ca40aee0341021381d6c0ac6023707c28401c154609f7005f8024c0402020502a2801740052027703dc80234075b02a5009181cec0f6a002704eb82c64053a078503d280e12070f000901a181dec000200f308178077c172e012300968161c00060005019580c8c0652033f019e80d040f9607c903e381f34075a03c7020680e1c08ca052b01f480d7c08f204830255817940cfe0fbf07e481b6419d60739001382f6c0a6a06db01f7833fc0abd03e984208109c095a1015073881f741556068081c3c000c081a07c703e480004000a0009019580c8c0652057d042080cfc067a034101a181dec21fe042701c380d6c090605e507df83f240db20ceb039c810d410f6002705ed811dc097e0535036d80fa411c103c780008000c03be03ad000480d0c0ef600f3081782e5c0246012d01648161c0f160005019580c8c06520841019f80cf4068210ff021381cec0f6a0bb700138373c080603c701c3811940a5604ad080a82f8c0fba0aab0341412b60f7a067f03728205c15560bc103ee80d440696034f06c18297c04ae0bcd076e40f1e0a6a028500938161c06b600930241823841f9206db01e381d740dba08f504eb8023c1d820273004d81a5c0b0a0255033482d94075206e481c3c1f340f960841025d824c41066036b03ee80d3c202a0ad1033f81334070d03ad83de81f1c0f92000901a181dec01e6102f05cb804ac0246028501648161c0f160005019f80cf40682042703ad8158c046e0f85005e8024c00560fc905f1839c4229a0fb480efc1e2c00060009000080cac084e03ad00ef80a3c0afe05310218c120413e901df800180004000a00090195803cc0686077b087f840bc03be01190091810c404a202d30370841640ddd043181a080d0c084e073b05db8373c0806008101fbc14c4077d00818370802040df503bf83e681f2c1082042702408450409fa04bb025e8132407730863056840eb6000600010002800240656084101a181dec21fe102f0213803fc051e0531024082534228203cb027e8343c09a604c9057080bd405820b77009180efc07ed02f5837282dc41aad00ff80008158c000600090195803cc067e033d087f8109c0f9207c703de8077c228600ff001583f2405ea0d3a80efc109c0a6603ad08b3403fe0002056300018001401e60009019f80cf40682034303bd840bc084e0b7708a18048c00560bb707e483ed40103048305f14000e00020003007f80ee4010205e300ef815ca010303b9007f802040416000100eb8000c0ada000502bb80024067e033d03bd843fc084e019900ce8058402ae05690218814cc058a04ad021b821e41aba10b507c8817540d1e08190301c2a8409af08350500412b610820d2b070881c7410320aa107f8820e40dfa044981fa825720863056d00cc8001403ae020b03bd80024033a016100ab815a40ae205870194815dc0682034308178109c1a7e119b02c1831f4233d03b9807f802040416000102c38075c0006056d0002800240652057702be821040ef610ff02138158c200e0431029980b14089205e3043c80de409ae03b9025682e8c02c206f3065e817a41c820ceb0373813c61fe209ac826bc21e4086e08410314818ec0c6203f905c284304097d04ad82f1821e406f2084101a080d0c07720ba30379832f40bd20e410244c33ac1b8904498000815dc0012032900408161c084e0563080381d6c01fe020b00eb8000c0ada00050195803cc0ef6019900ce8025402c2008f00ab805640ad207310708810dc1f2204488218c1e2401fe00810105800040b0e01d7000180024065200f302bb80d0c0ef6102f0213830c414f6012302c1806740bc604370297821e41f0208f706268105c06f204218423821641aa100ff80408082c0002058700eb8000c0ada0009019580ca401e6057702be80cfc067a034101a181dec205e0427016482e5c1b7202850091805b4046e027300ce815cc102e0a8f04ba81fac106e084501bc843d401fe0ba30859809540de604030295839aa06f307bf06de403fe046e0573054781fac102e0427087a838c4174606ea8040c03fc0102034d88bd814c422f90081807f8000410820009019f80cf40686077b087f840bc0102053301a68196c0da2063702fe81c6406f20437043c806740246088f008a8159c0e36089f0500828cc11ee084706df82892069b00810299803fc001200010195821040686077b087f840bc084e048104a684504234a03cb027e81bc409a604c9036a8067415c20123038e807de022a088e8040c03fc001200010194815dc067e033d01a181dec21fe102f021382ddc010201230297846941faa019d032d818dc0bfa0378807fc000c00120001019481dec21fe034d007f8067404a202d30218403fe069a0001000181e2c0b1201f70160845840a660009019580c8c065200f302bb82104067e033d01a181dec21fe102f02138048c02420567021080d6c09020479023e8196c0da2063702fe834440d160489045f822b41046084502b08021c19660905007f822ac15050489826682d84146a0ad10711410860ada00050420843fc084e0a61020980e5c0bf606d1060e818dc0bfa0d11034581bec1e760ceb0555825b4135a007f01e18003c0841039784208109c228209f5027e8134c0992067d0570407de000a00090195803cc0682034303bd843fc205e01f7008c814c40902094d04fa8048c033a068081a6c00040b120003000480cac065210ff0040814cc0582034d01cb8120408630637068882e8c0ddd039784208109c14c2088d036081bbc22c606f281a6c00040b120081016081d6c0f16000302b6800140012032b0191803cc1082034103bd843fc084e073b00cc806740f6a118f004a80d34011e0093053080e5c0da20c1d031b817f41a22071b067582064135a036b020981bec1e7603c30007825b4084311b3002281a8c1846070c8209c0fd4156d) (ReplayFast.packedGroup 3 0x11b042701c3802340afe01cd02068077c09060b71003e4077e0db20ca906ed40736084e03870001802340afe0817000480d0c0ef600010079840bc03be0b97009180a14025a02c9000280cac06520841019f80cf4068210ff039d82edc004e0dcf0399814d408060cef025e811a40a5602f500e681f0c0f8207bf05b880f3c1aaa06db0675819a4135a049703958151415560373023c8208c103e0c5880e6c161c0aee042702c9815e4039a0255013b8160c151e10f506268105c0ff6057504a9415160e6605e703178376c079e0d550675819a4135a03450394838640d2d04bd81f480d6c09060ddb036d835540cd204ad858d8125c129d03e9840b8210414c2))
def a8 : List (Nat × Nat) := [(1,0x1e20e106a82a41320880248104052011), (64,0x1f00f1070836015208804381e009c048), (70,0x3c41c20d5054826411007d0240104052011), (127,0x7883841aa0a904c822010e07802080d4052011), (251,0x14006002040fe04101a80c0052020), (422,0x7883841aa0a904c81f00f0034), (444,0x3c41d80e106a822c10c04c), (459,0x2000ff07c83c41d00e106a82e01520a204c81e00e0034), (470,0xa083f012008003e81d00e4066032013408403c01980c00480220100070022008), (476,0x3dc1e40f107783b41840a2), (479,0x8003e41e20e106a83401700a904c821c0f0070), (483,0x7883b41cc0d506102f01700b50520288128034), (500,0x10007883a01aa0d006102e016a0a904a02200e0034), (507,0x3e41e20e106a83401700a904c821c0f0070), (521,0x1fe0f1074038419e070), (528,0xfd07d83841a60bd050826412408a), (536,0x10007c83c41c20d505c02d4152078), (548,0x8003fc1e20ec070833c160070), (580,0x57e08803381980920480228098049018008002200a), (598,0x100078838419e0af05302380e002e), (619,0x1fe0fd078835413c09c049023411407c), (632,0x2aa052019008a04301a00b004f0248044014008), (769,0x1fe0fd078835414809e04e026412408a04402140f8045)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12305ed81be4004e0bb5009580aec0f1200ed03ad80cfc067a07db018682e8407e206a100aa80f4c020600730132807d403da0d5103378006c0e9204a1067280ae4006209cf014a802f203f310ff0000817e40d9a0635032b823240ef605f7000480d040c420d17067582c4406860725058681ce402460bdb037c82ed41d02070b0376810d4057607bd05d880cf4205e0427022c80554061a0a55019880f8c060a088505e1826f202ab071703508040c00e60acb03378045609420a308002c43fc001203410000818840ef6034303668195c1a2e102f05d881c5c05820b77009183d84034605f9031a833ac0bee0725058681ce420fe019d038980e840f1200ed04648109c022a0005040b80c0c153a0a9f02ab82f04195606a10337800640e150115887f800040ef605f702fc8002406820621031a81b340cae0d17067582c4406860725058681ce402460bdb037c806740dda0f61009381ef401da075b046480c8c0056106504de80d4402aa008e8002c43fc0002077b02fb817e4001203410310818d40d9a0657068b833ac16220343039282c340e72102f05d881c5c05820b77009182f6c0df206ed05da81c4c074207bd03c4803b40eb608c90002820b4107a03550830819bc1d020311018681c2c0d420019803984422000b10ff000081bb4086a077b02fb817e4001203410310818d40d9a0657068b833ac16220343039282c340e72102f05d881c5c05820b77009182f6c0df2002705da804ac0576071301d0803b40eb600050232800640fba034701a7802961742008d81f8819bc10de021102534006621fe000103bd817dc0bf2000901a0818840c6a06cd032b8345c19d60b1101a181c94161a0739081782ddc02460bdb037c81bb4176a02bb03de81e2401da075b05d881c5c11920655019f80dac1d0210650419820c41f06070b018881f6c061a0d6b05e182e840d420d5104de844240e9200310039819bc09420acb00fa807b41d5d0005838b80b040e2603a103c4817e40d9a0635032b82324084e0ad706c2813ec09fa00bd022c8113409920305038580cc40fb20311018680dac0d421101041082b2c2212086300528000e06e6066e8000c00240682034303bd843fc205e042704208000405c20359016c80b6c06d20365018f8406c203a0003077e842d41a560019007a8082c05920b9708cd838b4050a094d021a80fe410f6037900fc8260414ca0005013c4006605a60d0c8001c0004203a02d9080d80024063e0365016f80da405b603590170821040686077b087f840bc00060d2b0297821e4157e088d05fc8100c1a8a0d7700ce8048c02c20b770447804540b9e0e8506ab8307c1dde039103f5813bc09ca0d1105c88372a000700ed00008407405b2101b000480c94063e036501b480b6c06b2084101a080d0c0ef610ff08178109c0006020b016482e5c046e119b01428048c129a043501fc821ec04f2019d04b08258c14ca03790002c2a241fa20d568001c1e240eb60001080e80b6420360369016d821040012033d01a080d0c0ef610ff08178109c1a1a094d06a281cec033a07b500918276c16ee088f03b180b0423060d5706bb831bc1cce0d2705d6845ca00030841000480cfc067a034101a181dec21fe102f0213800040656000303058185c0c12061502e28171c0c0e0ecb056d83de4199e0b0f000281864079e101508758120c140e09af03ee80edc0762075d0555806bc0c36060f0298814cc15ba0f9d0311826f418610005800480d04000605c500008171c0c0e0615019e80cfc0c160617030483b2c199e0b0f019580ca401e6057701a181dec205e042702b680014140e09ad040c800640c1e10df00468189403ae0587010582e5c1b72016d02c1838c4117a061f0550834c200330003000480d040002032900028281c1746061b040c815b40b8a05c7030381854067a033f03058185c0c120ecb066782c3c065600f302be821040686077b087f840bc0eb6078902b1800640c4a04370297821e421f201d702c38082c046a0479023e8285c11ee0a0308938132c108e10ed01628189c1c820a350482839ac0c3a0523020182ce40ace025b80b680482046b087902978171c0b8a0841055f80dac17f20403003f818740457008f00e6c05941671001983c480014000200f3000480d0c0ef6102f000c8075c0b0e020b0084c0b2401ff0237053d400660006000901a08281c10320607030a80cf4067e060b030b818241d960ccf02e381714135a00010195821040686077b087f840bc084e0623029881204228204fd06158134c09920869003f82b8415a2062705fc8130c0582061d045b8183400320dd08002c00040ada000901a08000c0b8a05c7030381854067a033f03058185c0c120ecb066782c3c15b6057d087f8109c0f7a0fc103ae800140c4a036f021b814bc10f210df06ae82b74026210f903c483e7403ae020b04df83c6418221199006ec100c08ed0005800480cf4067e000301a083f040eba0609030a8185c0c16060707bc82eec0e4205c500008171c1d960ccf058780cac064603290079815dc1082034303bd840bc084e078b00028183c102e008d00eb8161c041602c905cb829ec024e028502c1808ac046a0a8f04ba838c4011e027302b0821140c3e035102c28097c19660aab0504811e408fa025b005bc24641355008d81698188a000b0009019e80cfc0006034107e081d740f7a00010079843fc0ac60f9d0002804ac17ca0aa3030d825340c45000580018000401e6000901a080d0c0ef6102f05cb845a416ed000380048000406520577019f80cf421fe0427000180234000a00dd004283f540bce062f0324802dc0c8e11a5014740016011a00030000800140012032b042080cfc067a10ff02138073401fe034d008481b8c0d1a101502418077e0fba0aaa80e6c1f340f8e07c903e5811b201ff00ff03e681ef40f8e07c903e580234000600010002800240656034101a181dec084e01090371837d40bfe0e0f08758120c17c60ceb01db81bf403260f128046c000c0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75b00498023c090a036300ce81bb4086a0f6100d1841fc0386016d009580e840f7a07890213807e408ee04f9027b807b4066208e1018280f24137a00c106ef82f0c02a60885020d80f5407a60b0b06a880e0c08160a6f006680994037501ed83bd817dc0bf203410310818d40d9a0657068b833ac16220343039282c340e720bb1038b80b0416ee) (ReplayFast.packedGroup 0 0x153816082ddc02460bdb037c82ed406b60e8103858049c01da))))
def a9 : List (Nat × Nat) := [(0,0x3c41c20d50548264082029), (1,0x7803b81600aa05302380e002e), (2,0x7403841aa0a904c821c0fa078024810406a029), (12,0xc005b02000fe05702080f007003701800bc052016), (70,0xfe07803bc1cc0de068033c18c0ae04701fc0e004e), (82,0x7f03c01cc0de068033c18c0ae04701fc0e004e), (91,0x1c0c1e40e607201c80cc064), (110,0x8003c41c20de06e03600c0051), (127,0xf806002000fa079034016008203c01c00d4060020), (132,0x7c03000fa079034016008203c01c00d4060020), (138,0x7f033c1800b605802bc14c09e04701bc07c02e), (169,0xafc55407c83c01d20e106a83081800b40548288142099049024011408804381fc0fa070024810406a03001480800300110060028010005), (170,0x17e07f03c019e0c005b02c014c09e04702000e005e02b8104052027), (230,0x2aa04a419008a03401600a004f0268124014008), (239,0x74031c1700b505802a4110087), (277,0x2aa032011406802c014009e04d02480e00600290130090014008), (282,0xaa80fd07883a01c20c805c02a414809004401c00d005802681240700300148090020008), (301,0xa4830008203e01e00e0060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4130532822340d620839083880a3e032a0c0e8132c08dc0f1a00f101058001c0efa075b004a809f40186008f005e802fc060a026480fcc068c000a023703c68002401e2020b0817800040bba06ab03168191411921079000381df40eb610ff035a82104084e01f9029f8075c04ee1031050f8030c0a660b6b013dc22340d5d027783de8176c0bba062d0182800ac1caa033880fcc0024000a102f0000817740d56062d03228232420f210ff035a82104084e097108438402c18020bc90348820c4060a07d5081882404018601c080d1c0024000a00f10105840bc000205dd0355818b40c8a08c9083c8001c0efa075b087f81ad41082042700d180e6c06ae0691013b807e40a9a053f02008151c003e00cd035d814ac08260c87023881ac40cce044f003981acc18e6008e813bc08dc0f1a00f101058001c0efa075b004a809f40186008f005e802fc060a005b0132c033c066a0275018780846039206b280fcc08dc0f1a00f101058001c0efa075b035a8070403ae005b08188287c018e0533015f8023c111a06bb003981abc20e2066700cc81ed420ee107b04ec4070601e2020b000381df40eb606b5021380704019a06bb02958104c190e088d03588199c20e20195080240336046e078d00788082c000e077d03ad81ad4057e02570444809fc0502028d0047802f4017e00cd003980c140cce0335018781f540d660abd00e48125c1c7e06b080e0c1ad4084e03f501fe8100c07f206b10838841dc200a066700e082aec0d7501c1811b81e34057e0c71044481acc0502030f086a802f203470005011b8002401e2020b0817800040bba06ab03168191411921079000381df40eb610ff035a82104084e008b08188031c0502008f01a880dac10660155035d814ac08260a650491822340d6204030333841c401860401064d40556041606ab0322817740c5a02bf067e82364121e06b28045c0c1400b60c008004c00140416102f0000817740d56062d03228232420f20007087f81ad4108205db021380e840b0e1093029881204129a05a1060082f24121e06b9080581abc060a03070359820cc0332103106618072417f20169067582c9c0d6100058817800040bba06ab03168191411921079000381df40eb610ff035a82104084e06b701d08441c0a62048104a684504234a116501df814fc01de0989027e81abc20e204d3026481ae40d7603f50201816140f6a078d03588001412ee00bd07768017400b60057071f8070400b10005842081aac0c8a00c304ec841dc200a0763033380d1c1a8d0001887f840bc084e077b000480d0c06820001031a817e40cae05f703668345c176206210464833ac0e2e000503448205c073e0303061d81c540582008b036f805541a1609ad05d1829a4076a06ed041a81cfc18960c8b0389803d41cfa0b9701ff83524050a03cd05088024c175d01558000843fc011606df000482ec40e2e00050344830ec0e2a02c103c580c0c073e05f702fc80d040c42063503668195c1a2e0ceb058882324067a034303bd840bc084e0725058681d740e7201a3007a82e5c024e02bb00968048c176a0bdb047681be417c603c501ad8024c06c60485052a823841d02008f035083d8c0622070b0081801cc1c060155006d819bc151e045901bd828c403ef0f9b01f84068e0dbe068901cf8205c0bf206cd031a8195c1192042703898312c20d204850414811ac17e9008b887f8000400120bb1038b800140d120c3b038a80b040f16030301cf8205c0bee05f901a0818840c6a06cd032b8345c19d60b11046480cf40686077b08178109c03460d0b05d181bb40332019d064b839e402460161035080464170e00f3007a8022c11aa0a7103898323c0e160af10242807d6078208d680d1c2ec40e2e02c1034480c0c0bee05f901a0818840c6a06cd032b8345c19d60b1101a181dec0e4a0b0d03ae81ce403ea0713007a8082c172e012701428048c011e0b7b05da8068c14a206f9026d83a04175d01f5834480c0c1762071701a0818840686077b0213813540346012305ba80abc178d01a38344818d40d9a0657068b833ac0682062102fb817e4067e033d01a18067416f60f61037681be40346055e8002c43fc000205f702fc8002406820621031a81b340cae0d17067582c4417620717046480d0c0ef6102f021381d6c01da01c300938048c000a06df00fa8342c135a0819053480ed40e7e0027047681cac205203cc80fac000421fe0005036f840bc0012034305d881c5c03860123007681d6c0bee05f901a0818840c6a06cd032b8345c19d60b11046481dec084e072503de82c340e720bb505ed823b40df203c505f18295411de035b0049812140d420bc3047081c4c11ce09bd06a684462000b102f000480d0c21fe000105d881c5c0386012302fc81b340c6a0657046480d040c42077b0002806741a1601ed85d281bb20387077b00fb82dda000b00ed03ad843fc000205f702fc8002406820621031a81b340cae0d17067582c4417620717046480d0c0ef6102f039282c340e72000506a68082c1862012701428048c011e0bb500ce83d8417b6107f052881bb4034606f9074081c2c039202550139809ec046e071502968054e10fa109106584001621fe000103668195c0bf20635000480cfc067a0713000281c540177052d085b4001621fe00010389800240682062102fc818d40d9a0657068b833ac0bee0725058681ce40f7a00ed03ad82c4417620717046480d0c0ef6102f021380b0416ee012d009182ed4033a0bdb037681be4086a000501ad83a040e16015302b181644153e0557057882a74178606a104de8040c04ca00bb006d4054e21fe000103bd800240682062101a1840bc17620717016082ddc0246019d0376810d4025605f9031a81b340cae0d170675817dc0e4a0b0d039c81ef40f1200ed03ad82c4402a605770194800ac137a00bd05e18160c16950153887f800040bf206cd031a8195c1192077b02fb8002406820621068b833ac16220343039282c340e72102f05d88054c0e2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39b01ab81a44019a057d029f8075c00520095013e8030c0223008f0452809d2005301d7011b803c40416000703be81c940eb605db032181aa40d6a042703bb82dac0d5e0435043d83bdc126e04750260814cc0d7608cf0561823641f8a0257053c80af40052002b0088807061cae097c8066c001c0efa06b502138099403820401006681aec0a56) (ReplayFast.packedGroup 1 0x14c03c40416102f0000817740d56062d03228232420f2000703be81d6c21fe06b504208068c03f2))))
def a10 : List (Nat × Nat) := [(0,0x1c20d50548264082029), (2,0x3841aa0a9050026410e07802480d4052011), (4,0x3e41c20d5054828013208702480d4052011), (20,0x7c03a01c20d5054828013208703e81e40e804901e00d4052011), (69,0x6c03541700a004c821c042015), (93,0x1fa0f907083541840a9051027813809904902280f8078), (136,0x17809a04a01f00b403c81d00d005801e00e006e03501800a4048008), (169,0x10007e83e41c20d5068033414209904381f00c004c), (170,0x17807c03601aa0c005c028013208803f81f40f20740248100070029), (224,0x5f81fc08003f81f40dc05e02100dc04401e00e002800c004), (225,0x50018007f02080d4052020), (246,0x78035415209904402140e004c), (250,0x2900d5064031410a06802b8140092008), (251,0xf207783a41bc0d0067832418c0c2054828811c04e), (264,0x1ac0c003c8164092040), (315,0x6c03541800b8050026411008702000d4032015), (317,0x10007883a01c20c005801c0098040), (327,0x11006802c014008c044013c0920300100044018008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5030980d0408020029035c814bc222e057d089d400a6205e000102ed817740c5a00050309843fc0d6a06ab03228232406820eb901718330c19d60b35020082d1c0cce0779061981adc04160a1d0420800a40736036703488290c14ca0533008981aea005300010817800140bba06ab0316819141192061301a083a740d5e07b5087f81ad4186606b7011b81e340e4a05db075c80b8c19860ceb0586804c4166a0ebb03588064401e2020b03ea810040f7a0841021382b141bf6056d08b584032000b072503ad840bc21fe0001035a821040bb605dd03168109c0efa0007000280d0c0682033d0661833ac161a00090105803c4005201c901cd80e7c06ce03210348807fc0d72052f043c80214157e0e3504468178417f20403023181abc02c206b100988397c212e015d03598199c028e08ff024782a141a1206ba80ffc03c404160739000381df40eb605db032181aa40d6a078d011b807fc012a027d0061805dc011e0aa3005f801cc00f207270067802d401660667013c814cc057e088d035d81abc1246019903da8209c10ee09db00b98279c1d1501ff8105818b4067a0cc3067580d040686000703be8176c0bba06b5070e8373c16f606af0358821ec111a0413068a814cc0d760113033340726205e10ff000081d6c0efa0007000280d0c0682062d019e8330c19d6000900788082c0bba072502ed82c34067e06ab0322823240d6a084100e481ae4086e052f043c80214169e01ff023c811f4142e0a03089381dd4058600c300b0802f404ee019f020180664212206ae8161c21e40a5e05dd03928176c0c5a033d0661833ac161a073901a080d0c1c3a0dcf03bb81abc033e109080ffc1ad410f2052f039c81ef4157e088d02f08100c0d5e0161013b8453a039300290817843fc0002075b03be8001c000a034301a0818b4067a0cc306758002401e2020b02ee81c940bb60b0d035a807fc090601c902be8158c03ae002b076d840c41f8a06af006180afc086a03f905bd809960d760e91035840726205e10ff000081d6c0efa0007000280d0c0682062d019e8330c19d60009011b800a401e2020b02ee81c940bb60b0d035581914119204270132809f4018602b9055180c141ece0331035980c3403920691015ec097c04e902b9818182a7419560691035980abe04be029580e4809d204ef0f6703938394204cb01ff01ad840bc21fe000103ad81df4000e000501a180d040c5a033d0661833ac001202370014803c4041605dd03928176c161a0739035581914119206b504208109c1c3a0dcf03bb8009c16f606af00cf81ac4086a087b068e83a441d0206bb035980afc03920255054d809fc0502008f01328119409560b0103ed8126204cb06b5074881aec16360d85025f8199c1dc6045900508229a03ff102f087f800040eb6077d00038001406860341031680cf419860ceb0004803c4041605dd03928176c161a06ab0322823240d6a084100ff802540186008f01a8809941556102c8132c1df4205e10ff000081d6c000e000501a180d040c5a033d0661833ac0012020b0078807fc012a008f01a88030c04fa078d0014817740e4a05db058681aac0c8a08c9035a82104084e0bf301ce82a8c0a660f670393806bc111a06b30357806641cbd01ff8014840bc21fe000103ad81df4000e000501a180d040c5a033d0661833ac0012020b02ee81c940bb60b0d039c81ef40d560645046481ad410820e1d06e781ddc16f606af0358821ec111a0d1d02098345409820533035d8199c0226069106d48295406d601bf81f283eb2022700f103ad83e5c00e60069813f8023a0053102f087f800040eb6077d00038001406860341031680cf419860ceb00048082c0bba072502ed82c340e7207bd035581914119206b501d0825340b4206af00cc80674026209c3072f841ba001305dd03928176c161a073903de81aac0c5a0645046481ad410820427035b80e840a62048104a68450422ca03bf027e81abc0992040303bb804c41e2609c3018283d9c066207d90186801a406d50005800381df40eb6102f087f800040d6a08410355819140bba062d021380014041600f10004800a40d7204370297821e4010a111300df80e6c06ae03670348838d417f206b100898025404fa016100478224c00e606b303338123c09160923051281aec0a1e025700fc807f6109608470800407e6058601d501394044e0d6a06b9043c814bc17f206b10446841c4157e0401071a81a44086e11130355819140eee107708028199c091e048b04918126c144a06bb02878095c1046084701bb8044c075e080d0239807fc03aa01fd0453406fe084e102f087f800040d6a0029035c814bc086e11130042821e40012000500788082c0bba06ab03168191411921079000381ef40eb605db00df80d6c08f2047d00fc815f403ae027706d682d5408e606af07b4826bc19d60cc301838202c08a20f7280fcc1ae4086e05dd0355818b40c8a08c90213825c41802097305e48243c0d220305018381acc04be0a1700e48280c224e07750066c0334017901bf8213840bc21fe0001035a81ae40a5e043708898021410f2020b000381df40f7a0725042081aac0bb60645032181aa40bba062d055f838d4111a0bf9020081abc20e206b100fc815f40aee01d7084c8457408e609af066b81aec119e0ceb04c68330c13f20451082281acc0e86090b00a080954050e01c500df809d40aea07b70663407e60d7205dd0355818b40c8a08c904208109c12e2100b04b982f24121e0691041780c1c062206b305008072404be0893035d8068e038a0e3e8014c0024000a00f10105840bc000205dd0355818b40c8a08c9083c8001c0efa075b087f81ad41082042703c6808dc0052036701ad8068c0afa053f00eb809dc143e1031029980afc01860ef7035d81abc20e20c5d00cc81ed420ee002504ec81ac4002a104a80d1c08dc01e2020b02ee81aac0c5a06450464825c41802090f034880c140d66103100e48097c019b0281013a400a6000a023703c6800240051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef800381df40002102f0002834b405fe05dd0355818b40c8a08c905d181abc1032072303ad843fc0d6a084102ed8109c0d6e03a1029881204228202930169830ac131204fd02698132401de007f07ed821a41fee0ad1019e8067417f204c306618030c0d6208b70675802f40cce0b0d002b800540053014504e640016205e10ff000081ad4084e) (ReplayFast.packedGroup 0 0xc8c0afc0ec6009b082481aea028f00f1000381df4012a00c707498016c1545))))
def a11 : List (Nat × Nat) := [(2,0x708354152099043812406a029), (4,0xaa80e106a8300152099048021c0f0070024810006a0300120080022008), (20,0x111043013c09202600b0038010007), (52,0xbc81a00700300148098048008), (102,0x7c02d00f207603a01a00b003c01c00d4048014), (119,0x1c20d505482640f004901e00d4052011), (137,0x7c02000fe07d03c81a006e03501800bc052008), (163,0x2520f107083081680a204c824811408503e81e409a04901a80a4032011), (200,0x3001600a604702040fa07902000ac04e00f), (209,0x2920d606001fc0ec0580278124080016), (223,0x7783541a00cf066831c14a04c), (252,0x17807c01fc0f20760340184092038), (254,0x4001fa0e106e03601ae0bd0500248114060), (306,0x1e20e106e034018009903f018009c040), (330,0x17807c01e40ec074034015c092038), (343,0x17807c01e40e806802b8124070037), (348,0x17807c03601aa0c005c02d413208804381e40e80680248100070018), (350,0x17807c01e40e806802c015c070037)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f019e80d0c205e000102ed817740c5a00ef067582c440efa10ff035a800140cf200eb081f81ae40606039f040b821040d560645039282c340e72010d035782534086a03f9043d803a40afa00f70087806540d62055f07488136c099a04d9035d82ff4057e04bf02608236408ca0b09013e80f541a3a03ee8087c40bc000210ff035a800140cf200eb0074803dc03ae056d02bb815f4021a06af021a825340bba062d0077833ac0bb60725058681ce401c2020b058881df4207e06b901818109c1b9e027d00b08055c211e0569035d81054057e04db046c403a6205e10ff000081ad4021a06af01fc810d4129a05dd0316803bc19d605db039282c340e72075d007080d0406860005033c803ac04160b1103be840fc0d72039f03558191411920841021382a7c153a07db03ec81f540d2200e90087809fc04fa008f06e782dec00e6019f03588199c1d2204970098c33041601010f8181832ac0d660a9d034882f74049a02b88086c40bc000205dd0316803bc19d605db039282c340e7207bd007080d0421fe06b50002819e401d6020b03be806640262010d02b684262021b030301cf817740d56062d0322823241082042705f9832ac09060e5f035940386205e0001087f81ad4000a067900758082c0bb605dd0316803bc19d60b11081f81ae40606039f040b81aac0c8a08c90213841cc01c2057d02b68075c0b0e00f7069682e8c0d5e01990086809f402c20b39087b81ac415420c5d041a81aec191601548086c0004205e0005033c80c0c0bba06ab031681914119200e1069682e8c0d5e0199039d803bc19d605db04d6843fc0d6a00eb0839803dc0b0e01d702b6814fc0afa039f07008082c1622077d081f81ae4102e084102138009417c2053503968003c0cce0159035880a1c18ba0497035d80afc02aa027304ba8095c10460b89034880e3406e500f181058176c0bba062d0077833ac1622077d00a5800940e56072d047c8023a01d702d3035b40386205e00010002819e40bba06ab0316819141192107302b6814fc0afa039f070080c0c01de0ceb087f81ad4108205db021381c940f7a0eed03ec81f54061a0b0d0359823c415560691035b8024c01d6001d0357810d407f20ef7049b811d40a6604ab035d83b041982010f01418012e00e60b2a800ec1ce40efa02628002c40bc000205dd0355818b40c8a08c9087f81ad4084e000503568120c16e20d2d000e8184c068210ce800ec0004205e10ff035a800140d5a0085035c80074046e00f102138120c0bba06ab03168191411920b71069682ab40d6200ef06758176c135e0911035781cf40f6a078d080a81f6c07fa0b530359843ac076603b703ad8190c0d52077d05888064c0586034301a08373c1e260c3700708030c02ee09c304ed82a7c03ce00bf00b980c140ec6078500b880cc407360691012f802d405b200830100808141cea09f300258043401ad02d983b1802540efa09e700478425c158d02c38817843fc00020005000e818b401de0ceb02ed81774084e06b5035581914119206ad05b8826bc09060911035781cf4202a0d2d03ed802140d7210eb01db841e404ee03050149c00ac0669027783ad8444203ff032f019c800ac1f3d001d821381ad40bba06ab031681914119206ad05b8834b407fa06b701d080fda000b102f0000817740d56062d03228232421fe06b50002834b4003a00cf8309801c606820ef8800ec0004205e0005069680bfc0bba06ab03168191411920ba30357803bc19d605db04d682cd40eb610ff035a81df40332001d035c8021400e200f100a583874019d014b81058176c0c5a00ef067581774166a009500b0843f201df06ab03228190c0d52098d0661827e40fee104503a081d0c1d1900cf8817843fc000206b5035c821e40a5e0437069680bfc0bba06ab03168191411920ba3035781cec0efa084102ed8109c019e035701b382afc1c6a0bf9020081ac4004a100500078005c0cce09ad02458123c19d60a2506618143c10460377040382034066a057d02394033e0002102f069680bfc0bba06ab03168191411920ba3035781cec0efa05db0213842a41fee057d029f82d5408e60025035882024001e0d7c8038c46940d6d001d8000840bc000a0d2d017f817740d56062d032282324174606af00cc8001c0efa0819039181d6c21fe06b504208176c0f1a00ef0105803c4003a033d00ce8330c012a016106758023c161a007f003b843340d220483002dc0e6c06d5001d83c6803bc046e00f1010580004205e0005069680bfc0bba06ab03168191411920ba30357806640e76000703be81c8c0eb605db032181aa4084e1079002d828640d22001d004a8030c02ee008f0551802fc1d1e00770059826b419b60ceb066581d142089001d8817800040bba06ab03168191411920005069680bfc084e1079002d828640d22032d01b380d5c066a078d0077808dc01e2020b05d181abc0f6a0199039d8001c0efa0819039181d6c21fe06b504208176c0c8606a90749801c40a96040103f18007405ee0f7f05508293c19860ceb0586801dc011e0cbf0063805e4124209df00a582a8c017e0173065a8332c016a07a704f6401c601e2020b03da81e340332073b000381df41a5a072303ad81ad4108205db032181aa4004a074f006782a8c00e2000f05f0800440d62066701fa8051e092e0abc8038c1d3419a60cdb0038816b4199500cf82ed817740c5a00c704ec8023c0ec6009b003b8199c135a0ceb066182014100e0376802dc1e3401de023700788082c0002102f0002834b405fe05dd0355818b40c8a08c905d181abc0f6a0199039d8001c0efa072303ad8176c0c8606a9087f81ad40ada01d702c38051c011e005b013e8030c02c209db013a802fc219a00cf02b0807260f0a07b900c8c33541989005b83be81e3401de020b007881d6c000e102f087f800040d6a062d02ee819140d560005069680bfc11920ba303578051c011e007f02c38075c0a7e07b500cc81cec10820e9300128016c0a6a103107e28064413b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31880a5c19e40606039f040b817740d56062d0322823241b260dc7041a83a8a021f027d0316803bc19d605dd02ed826b41a5a06b5033c803ac0606039f03558191411920e3d001481ac407ea041301f481aec0a6608868014c003c0051010d881780004000a067901cf8205c0c8a062d087f81ad4084e053102408312c189208450855403a601c2) (ReplayFast.packedGroup 1 0x10f80b080c0c174606af00cc803bc19d605db04d681ad401d6103f035c80e7c102e084101b58052c0d220e3d0087805561c62))))
def a12 : List (Nat × Nat) := [(2,0x1c20d5054826406a029), (14,0x32013209004201a009a0490148064022005), (20,0x111043013c09202600b0044010007), (37,0x26c0b603f815c07c03801b80bc052019), (45,0x7402dc1600a90530290132088), (56,0x3c41c2099048822010a010), (103,0x7883841800990440214080010), (112,0x7083541520a004c8124052011), (116,0x7083541520990438124052011), (117,0xf107083541800b505482640f0040), (119,0x15fc180040), (120,0x1aa0c806002a413209404801e40b005002481000700290120044018007), (134,0x3e41c20d5054826412e029), (135,0x11107c03a01c20d806a83201800b50548278132097049022811008604281c00d005402481000700340130060022008), (152,0x1fc0ee067833418c0c005b02c014c08e027010006e02e), (163,0xf1074034019e0af05302380e002e), (170,0x1c20d806a82e016c0b5052027812e094049022810c07d03c81d40a8016), (200,0x16407202100e806c033011002800c004), (228,0x16407702100d806602b011002800c004), (255,0x6c02e01680a004c825811008403e81e40880350120030010005), (315,0x2d010807d03c811006a02900a0030010005), (329,0xd8050026412c09404400d402a005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd03e381f240f9608410003800041fce0c0101978421c1fd20fef018780c1c185607f30401820cc22260b5502398130c0b66045f0491814740a02024f005e8030c02d2002507108055c025e0986816fc0164041607cd03de81f2c0ef6000100d0815440b7e02cf016f80cec0686033d019f82fbc1f4a0123019883d84061e0ec706fe830a205bf00590167816fc0b3e01a103c48082c01ea101303de81f1c0f9207cb000381dec00020fe7016f808f41ffa0fbb05ec83c4404e20d3b02cc83ea404fe0281014280fe410f6030d0047802fc023e00c9076180b86087e0f16816fc000420260059007a8082c0b7e02cf07f380804084a059f00d08001c0ef60701016c81554066e07d5018880c340fb6069d088c831c41f6206f5016dc124408aa0ee6816cc404c01ea020b07f380804084a070103c481ef40ef60a1f07e2809040e0e052f043c80934066e030d084181a720403078903de81f2c18020fe907a783fbc10020a1f07e28200c01e707070048c14bc10f20f80802cc404c0f9a07bd03e381f240f96084103bd80004040205810079814fc00da056d004880164073603a101b381a8c0e0a0f0f001780664227e06ef015fc14cc1119009183de81a14222a02510016806641e1500598100801b401e60581080981f340f7a072503e381f240f960841000381dec00020789015f80cec067a033f0169801640bf60c1d0382833ac161a0739009a839bc1386094100e18024200b3053f02c08404c10820007029881204228204fd04a68160c10fe00bd00618178410ee00588169c00ac005e0fb8815fc1e240402056d0036814fc01e6057d080981f340f7a072503e381f240f96000703bd80004057e05fb060e81c141e1e0ceb00178065403320b0d037d81bbc0e720135073783f3403860f2f0161c1c6c18a60718815fc14fc0b02101303de8001c0002042b029884504129a05830838809e41e5603390401825dc222602b980618008204f3042b03ec80c3c061a00f68100c404c0f9a07bd039281f1c0f9207cb04208001c0ef60001010080e6c06ae03a101b3817ec183a068b038281a8c19d60789058681ce4026a003704e183f3413820bf107a08092c0e32052f043c808dc010a0abf05fc8100c0df60e69038680c3c084a024d0131c373c0669024d87f7820041006050e811bc1f1c0e4a05fb03e481f340f960c1d067582c340e7207bd0003827041386020900d08167c0aa2002507c4805740a76070d02cd82b220403101303e681ef40e4a07c703e481f2c1082000703bd8000401c2033b01a180d04067a033f07d280cc40fb2030f03ea80c34040200f702fd830740d1607050351833ac161a0739009a800dc1cde09c300e182fa40123071b0299802420403077b0000808240342059f010081a14222a06870102c071c1bc1020182cf80684202607cd03de81f1c0f9207cb03bd8000404020f0f0382408060f12059f00d080824202607cd03de81f1c0f9207cb04208001c0ef60001029881204228204fd0615816ec10fe083104108206c09ba015507dc83b0c119a01e703d98300c0b520c9f0097830dc018601ad05f84079e0f7a07c703e4831941a75015583bd83c341666069d00918070c175a07090087c289c0cd900e183de81f2c000200e10345810ac126a0c0101978421c1fd20fef018780c1c0fe608030002803da01c3101303e681ef40e4a07c703e481f2c108200070000803b40f1200e101048024c021e04250214810b4085605fb060e81c140e1a0ceb058681ce4026a003707e682704017a0245038c814bc10f20abf05fc8100c17f606fa8070c404c0f9a07bd039281f1c0f9207cb04208000401c2010f0214810b4085605fb060e81c1419d60b0d009a800dc1e3a0fbd07e68065408060199005e81bec0dde0245043d81c640a5e0abf021e812fc1b0a0c2d07724043e202607cd03de81c940f8e07c903e5800041802032f04b88421c1fd20fef040080c3c100600f702fd830740e0a06a3067582c34026a0fcd005e83d04049607190086c14bc1bb100f783e681f2c10820531024084504185604fd04198206c10fe11048075c440c098500e1880981f340e4a07c703e481f2c000201a102cf803ac0b5e042b02fd830740e0a0ceb0070403ae0b3e01a1080981f340f7a072503e381f240f960001060080cbc210e0fe907f780c3c060e07f30401800140bf60c1d038281c3419d601c70070c3c741619000582da814c4192a05b503e681f1c0f960841029881204185604fd0237811cc16aa083304108206c096205b108528117a000304270817843fc000206b50316817740c8a06ab042082324000a0679040b80e7c01d200e1030980d0408020b450700822bc0faa0d2c8074c21040d5a1015024182dc406d607dd069640386205e000102ed817740c5a00ef067582c440efa10ff035a800140cf200eb018180e7c102e06ab032282324084e020b0070803a41a5a09ad05d181abc0332019d013e80584021a056d01918075c0b0e00f7087b82ce402b20aa1035880524106a06b30645837740b0a02748086c1df401c200010817800140cf2030302ee81aac0c5a06450464803a41a5a0ba303578067402c20199081f81ae40686034102ed803bc19d60b11064b826b421fe06b500758082c073e010f086582b8c0219010f8817800040bba06ab03168191411920005033c8109c16fe033d018180e7c102e10ff035a8210407fa0483053480ed40ab203e901b5820d407a2046905bc8230c0831010d8817800040bba06ab03168191411920005033c8109c01d20d2d05bf804340efa00e1018182e8c0d5e019d00b080664207e06b901a180d040bb600ef067582c44192e09ad019e843fc0d6a00eb010580e7c102e10cd0087811e4032610cb0348838f402aa027d0316803bc19d605dd02ed826b41a5a039f035581914119206b50420838f402960171001481aec089206b080c9c20dc078d0171815f8221a029705330295809e404ae06ba8087c17740d56062d0322823240cf2042706968043c16fd) (ReplayFast.packedGroup 2 0x841060083fa404020fef0400814cc058a02c90401806bc1f620707043c814441e860505028182c2406d5024f810581ef40f8e07c903e582104000e000102158154c0a62048102d082534049e0343019e80cfc1f4a033103ec80c3c18560dfd041983b64097605e1064f8100c02c20e208127c253420e205a10240814c40aa605b702158082c2026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2c9016883ec40e0e0e41037a8224c0282016500b6805a4038a01bb0047803041f3201b903c98032408ba01f300908367400d606e907b48338205c70fe703e681ef40f96) (ReplayFast.packedGroup 0 0x90c1c94000e077b016c814cc058a))))
def a13 : List (Nat × Nat) := [(0,0xe106a82a4132029), (2,0x1f20f107083701b40d806b02e01520a6050027813208804381e00e2029), (44,0xf107083001680a904c822010e0780248104052011), (72,0x7e83c41c20dc05e01e40ea035), (112,0x3c41c20b805a02a4140099044021c0f004902080a4030011), (116,0x3c41c20d806a83001700a90520220090040), (117,0x4001fc0f707903c41d80e806b02d8160070), (121,0x1e20e106e035017807c03c81d40a8035), (123,0x1f20f107083601ac0b805b02a414c099044021c0f0070), (134,0x3f41e80f1070837017807c), (135,0x7f83501600aa05302380a802e), (144,0xf807883841ac0d406403001700b4058028013208804381e40ec07003401600ae054028012408404101e00e006e035014809004401800b005002200a), (165,0xbc04041f00f107083000f20740340100070037), (170,0x1a80c005b02c01540a60480238108050024810406a0290120080022005), (184,0x17807c01fc0fa07903a01a0070037), (201,0x3c41da0e606a83081700b50520288128034), (243,0x7e83c41c20c4046021c098004), (256,0x7c03c41c20d806a02e01680a004c822010e08003c81a00b004101c00d4048018), (258,0x32012006802b81540a00490180080022005), (283,0x7c03c41520a604c822010e07803881240880300148090028011), (294,0x2000fd07a03b01a80b404a82100f8014), (295,0x3e41e20e105c02d0152099044021c0f207002480f007003501800a4030011), (305,0x110070836013209604a02200a003000c0044018008), (316,0x3e41e20e105c02a4132097044021c0f0070), (348,0x9a82400a00300100044018008), (351,0x3c41d00e106682c0102070), (353,0xf8070833c19a0a003f01f00f0060), (361,0x35013c09c04380d4032015), (364,0xf807883841a80c005c02d0140099044021c10007902a01240820350148060028008), (365,0x3fc1e20e1067831811c04e), (367,0x7883841800b805a02a413208804381c409204101a80a4030011), (368,0x3b01c20d0066831013a04c), (369,0xf807883841b00d405c02d01520a6050026411008703c81c00d0054028012408203801a8090030011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a3032781e240f96030f018680c1c0e02069d01698097c0fe20b150724804b4050a00db004bc02e404e9004783c4801640062058700eb815b400da053f02be81604041600f5080981f341082000703bd8000403520047034e80d2c00c60533016280b240e120707043c828cc012e0e410212838240dea0d6304858238402c2032b829a82bd2012f087903de81f1c0f920f27019c81fb41006046f023981ddc23320fca8031c1e240b0e00f5086b82502008f0007007a8082c03ae01a9036381f341336099504d18193c0f12006d080981ef40f96077b003183d840eee098d019583824008e0097003040cae0f12006d007a8001c0ef60f27019c81fc40fda0803058a811bc1c920533016fc0494024e028508a54018e0f12006d00318048c0186006105f3839220353078900368404c0ef600550186801840d3a0097804b80314024a008f0060803241c910031802c8082c01ea07bd03e58001c0ef60001001881a14222a024f019d80d0c0682033d019f83e940662030f03ea80c44061a07db0343819dc04be02df019180c840352019500cc81a0c0d020e77034780ca6058a0e1680d4c0d0c0e72084106e7806a40246008505cb81a320647020b007a806840b3e02cf073940b7e03a2020b0003816fc0b42094d064f81a02049f0001034280744222a020b007a81ef40f960841012780b7c0646003b07f483c0c147e042903ea80c44061a07db0343819dc04be01a900ca806640d060681043d8387c0922049703478198c058a0073074f406a60d0e01d105c6839cc050e01c5016280b2404ea068f0346806a41c8201bb0192c05040d050323800081a14049e02df088a804d40e7201d10105803d4202607cd03de81f1c0f920841000381dec138209b9004780d440642032f019b810a41e520f1b063d81ffc10060195034081a0c10f608c10466830b417ed032183bd8082c01ea1013000381ef400020685088a804d40e7209b9004780d44137601d1042080c3c061a06770815801cc0a6602c501648198c035e068f034683c6c08060a56816fc4454026a01d101058404c0342059f016782e341e36028702aa83c0c147e03ea8127c00040d0a1115009a807440416101303de81f2c085605bf02d0825341fd20f1b00aac06640d010031802c8082c01ea101303de81f1c0f9207cb04208001c0ef6000103c480b7c049e0031019d80d0c0682033d019f83e94066207d9018781f54061a0dfd00aa808f418520533016480b44035e0c9f018e800dc1a760e0f01fc821ec111a031f8848810f408fa0fd2818ec08f40f12020b007a8001c0ef600cd005e8031c025602fd00478223c01aa0ec280aac000400b20dfd01a181e24041600f50809821040ef60701034e8097c02aa019f00ca8100c033206f50374821ec05c20a7b0181c14cc058a04bf017fc12440e1102e18374821ec1f4e070702978424404fb043d07c040556067e0001019e83ee40e72069d01a080d0c0f12020b007a81ef40f8e07c904208001c0ef60dcf073d8055404fa0533016280b241046027500d783ec40e0e024104ff400c60ef60059007a81e2405be024f01058404c0f7a07c90420800041fce003101708067c032a0199018180cdc1f52089b03f680bfa060702e100cc8100c032a019f002c800c4047a000107f381dec01ea0789016f8093c0416101303e681ef40f8e07c903e582104000e07d903ea80c34060e07db017f800f41fd200370214834ec10f60303021f81fa412ce030581ee830b406d50303880981ef40f8e07c903e583b0c1f6a02d9070f80b1409220ede817fc08f40f1207bd03e381f241e2200bd029980b14059202fd069d83b7c1c1e0e4106d78212c1f6902fd809a83f3205ef07bd03e4830041f5611128170c01640062023d000083f9c0ef600f503c480b7c049e020b08098001c05c20fa9005e800e4018e02f581a88023a05c300590018808f400020fe703bd803d40f1202df01278082c202607bd03e582104000e07d9018780c34060e0039001e83fa4006e0033021480bd405c2053301648383c10f2092902218212c10620fd302878218406d502e1811e81f1c17b20ffd0766804dc07f2087b017040bd60f12020b007a8404c0f9a07bd03e381f240f96000703bd83b0c05b202c5016483ec41c1e0e4107da804441126111e8171c17d41a71011180b280a1c02d20110816cc1e24041600f503bd83094226a027f0142802fc024310330047400e6047a078903e681ef40f8e07c903e5821041e2200bd029980b14059202d100b4806bc1f620157063d82e340f1e0ecd009b8348407f20c13041a836ba0063077b002c803d40f1202df012781ef4000e0001001880cdc006a02d907f780484058a02c901688200c032a0403038481c1c1bee06f4801ac1b1c0f9a099b04ca8268c0be2064f03de81f1c0f9207cb001c80bf4006a09af07d283f1c19d601f383fb81d0c1366099f04da8267402d70bb904c8404860062032f021480cdc00b2000107f381dec01ea0789016f8093c0416101303e681ef40f8e07cb04208001c05b20fef029980b14059207f103ff8200c10020fb1038383d0c10f2083b0288821cc0a060b0908d1400c600b2000107f381dec01ea0789016f8093c04161013042080c3c0faa0311018681f6c0e02069d00188067c032a0199037a81ba410f60121070f81244092e0709033680b1400310121810083174058a07088018c0004061a069d018781c04060e031103ea81f640be2064f0363801641fce077b007a81e2405be024f01058404c0e4a0841000380b8c0852031d0090800c40e8a016b00ab81c9c1f65016b83a28097c041600f508098001c0ef6016501438023c04ea0bdd003983e9c058a066d038383ec4144e08250494400c60d3a025f036381f341336099504d18193c041600f503e58001c0ef60fb90393800c402ae0f7b00b2805ac050e008f013a82f7400e600b90162819b401b60fb1024982e2c16290121818781c04061a069d012f80c440be2064f036383f9c0f12020b007a8404c0241) (ReplayFast.packedGroup 3 0x21802c800c40b0e01d702b6801b40a7e05810105803d4202607cd039282104000e0047001f800ac00ae0cd7018680ce4084a0e0900dc81a7400420533016280b240e1207070720821e40dea0a3304858358c02c2032b052a400860f12058700eb815b400da053f0105803d4000e077b00008250411e609550091805b40e0e002105b5843dc0e7e056900f3406e6000206c703c48161c03ae056d0036814fc0b02020b007a82104000e077b012f80d1c058a02c9038481c1c1c8206f5048580504038a011100dd806e4045e057503c98331a068f08f305ee40c360f9207bd02f881f1c005609af06758263400ae06c703e68266c132a))
def a14 : List (Nat × Nat) := [(16,0xf107083501800b805a02a4140099044021c0a80500248108082035014808802200a), (24,0x1e20e106002e01680a904c822010e04902080a4030011), (26,0x6a02d0132095043815006a015), (28,0xf807883841a80b805a02a414c0a0044021c0f207003401600aa05002481040700350120050022008), (49,0x1800b705a02a414c09904b02000f206802c010406a0290120064028011), (75,0x2f00f803c81d80d005801c00d4066015), (136,0x5241f00b403c81d00d005801e00e006e03501800a4048008), (144,0x28012806002000d004101e00e006e03301800a4048008), (170,0x1980b40288124068011), (181,0x358174c184042), (212,0xd406002d013209704381a00b005402080e006a02900c8050022008), (249,0x15fc1a80c2051027c13805402100ec04401c), (295,0x7883841700b4054828013208804381e409204101a00a4030011), (318,0x10007e83b01c20cd05e01e40ea035), (364,0x1f00c005a02000f207402c012408203701a80a4048008), (367,0x2820f804001e409203801b80c00520240100064028008), (368,0x1e20e106a03401680a104c821c0f20750300150098035), (369,0x15f81ac09204502100ac004), (378,0x2500a9053821c0d003801800a4048008), (379,0x8003c41c20d806a02e01680a004c821c0aa05102480d4030011), (382,0x9a82100aa0490120050022005), (383,0x1e20ef06a033c0fc054), (385,0x7883b01c20d4068033c16008103c81c00a8041), (386,0x1d80dc06a034019a0c806102e01600a905302901180880420154098049), (398,0x7c030016c0b4051027012408a04201e40b0055024810406a0290120080028011), (399,0x4001fa0f807883b01d20e106a034019a0b4054828413208703e01d00c004c), (400,0x1f00f107082e01680a904c825c11008703c81c009204101a00a4028011), (401,0x7c03c415207903b01c40aa04902080a4022005), (402,0x19c0b402b812408e034), (404,0xf806001fc0f206802a810406e020), (419,0x3e018009004001e40d0057028012408203801b8080022008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5034a8349c0bb208190615801fc011e00c70093802f4007a0f0901988316c067a033f075a8070c01b70af7035340356005a042b08a080e8409020531027e821fc14d6084101e5803b40eb60021000381dec01aa003d001b83c2406620c5b019e8036c0236094d00d981f1410320c2b003f821a406a6008f05688248c012a012700ddc0674037301c30379406ce067a042b03bd840dc1a8a0d5700ce806a6024601c2808dc10ac228203a10240814c409fa087f042080f2c000e059f016381574063210f102738355c1fc206d705688206400ee0c2b070580d4c192606fe806dc0f2c0f1200ed03ad8001c0ef60b77073c8049c011e007f003b830ac10660831040c835141d060e6303e7403560496087f021580e8414d60841024080f2c0a620789007681d6c000e077b000082fc4018e00c30047801fc00ee0c2b040d8206409ba02fd074181f3c109a085106c481cec033a107f019680cbc113608e703f68200c202d002d821584504074204810298813f410fe0a6b042080f2c0f1200ed03ad80084000e077b0000834940d9208190615801fc10d20ad10013800b4011e020901018081c129a0bf9025d8130c0dd20403020081cec00620c6f01a281c24130e066d077180166020e10028018c21fc0d9208690568814c4098605f1032781b1c0be60d25034e80d4c124608b7024d81c24099e0103013381c1c05820e7f008f801ac00ce02bb07bb400b61a4a042b053581e2401da075b03bd8031c024e00bd005f80c04065a0331062d80cf4071e01c3044781a740e1200cb08784009e048e04d10383400861082000703bd800040f7a1013002c803d40416002101cd80e8406ce002702c0814fc00da056d00eb800c40d0a1115033b8403c005a0739009a82234137609b704dc814cc22950031829f81604041600f5080982104000e0001006a800bc006100d583c48075c00da020b007a8404c000e077b034e803cc184e0941087681c2402460fa70295817840077087903834009e0042036701d080e6c00b2020b007a8404c1082000703bd80004004e0685088a819dc0e7200d5001d8046c01b60533016280b24111a068f034681a04082608ff055f806640d06066302008425a01b70685009a80744041600f504208001c01b6077103c581a340a5e0085055f822340806068105ec806cc1685011b888a800040d0a020b03bd806840b3e055101918358404be0343034380c3c084a0334806dc1a14026a01d10105803d41082000703bd8046c03520fa700d981a340a5e0879004282afc111a0bf90201810040d02068307398329c1d3600da80d4c0744041600f503bd830941c061123014281a3c1d4e052b03318223411fe068100cbc32140d19011b80e88082c01ea000703bd806840b3e032307808059402da00db88908023a01ab0685088a804d40cee020b007a8404c0f7a077b04dd826f41372008f00398198c01aa02cf016280b240d1e08ff0346403560d0a01d1033b8082c01ea07bd03bd840ac1d12027304b080c3c084a023f006a81a340236052f043c80d0c0173024d019a4009e0042036701d080e6c00b2020b007a81f3415da101303de81f1c0f9207cb04208001c0ef607890013808f403a20031001b8018c059e0533016280b24111a0edf0707834ec11fe0413004282afc18f60401008883fec1f9e06648031c0744047a07890105803d4000e077b061480b6404e20067032083b0c0bae0281014281fc40fda09af005f8047c19d6077f06d382632006301d1011e81e240f7a07c703e4821041e2200bd0167814cc05920169017e822341c1e0d3b0042831ea004f0789001080d9c0742035701cd80164041600f5080982104000e077b000081a7401e60027001a800c405b20fa7005c81c1c0a5e087900318036c066a033d019f839e41f7206e9088e80fe405c100db834e810a41c120bdd01428047c1d5a0103064981c240dea092300cb831c200c7069d03c480c3c0faa031103808446404be0bdd038480a0c050a00db07538041415720eac8018c1e2403aa042d06fe80c3c066a034301a080cf4067e0e79061883ee40dd20285073d80fe410f601a1017082994111207088013c000410820059001080e6c06ce00f3034e80e84041600f508098001c0ef6002707e2841f400c6070701a180d040062052f043c816d40bc100f3834e8001c059e0533016280b24111a07090383841c40dd20413055f823fc1c6a019902008261c1d5a066d024a801cc2005006383c48082c01ea101303de8287c1f8a02410383814bc10f2024d002b82f741c12092703804015e0f12077b08404009e0f12020b007a8404c0f7a077b00ea810b41bfa030f0013800c4059e0533013582234017a06e90061806720063034101a181e24041600f508098001c0ef61137073c841f40eee02e08013c1e24066a0fef040182004128e070901628380c1f4e00f28010c0164041600f5080981ef4000e077b0000800c40b02053f0036815b403ae0587001081a14222a002d039c804d4064209c304e0826e402b600270047815ac008f05350015c0d4411c10021802c800c40b0e01d700368082c01ea101303de81f1c0f9207cb03bd800040f120021019e80cfc05a6002b011e80c74019a00bd02b28161402560b6502b38223a00570001019e80cfc05a6058700eb815b400da053f02be81604041607bd042081dec1f720ed900158007407f2087b029980b2405c204bb018f81c1a00430789002c800c40b0e01d702b6801b40a7e057d02c08082c01ea101303e681ef40f8e07c904208001c0ef600010010808f4005e0c9f0614836e4017a053301628030c05fa0edf03bb834ec1c1e0daf0446820d41bad002183c4801640062058700eb815f40b02020b007a8404c0f8e07c9042081dec0002002100ca8100c033206f50374821ec06060941087680a1412aa07070297810f41b3a045708cc400ae0f12058700eb8082c01ea10130003806a40056069d01a58018a0057006d007a8001c0ef602df04a040086000205f1032781b1c0041) (ReplayFast.packedGroup 2 0x819026e8355c0386012300ce83514129a03f9021e8167c1a5101c58125814c40742042b007681d6c00420841000381dec000200c70095805a4011e007f060a8206c103204dd06ab8372c038601c701a1801bc18b60dad044d8351410060c7b008dc0ff408dd00d5821584504005a024b01d0829ac1082048101e581e2401da075b00108001c0ef6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf6e806ac10ac2282002d012580e8409020531027e821fc14d6084101e581e2401da075b001081dec000200d50637813ac038a00bd001e83c2406620c5b01c7830541036) (ReplayFast.packedGroup 0 0x1c5871a8226c10c607ed03f7840dc11ce))))
def a15 : List (Nat × Nat) := [(16,0x7883841800b405482641100870248104052011), (19,0x1f20f506a01d40a8035), (21,0x318152096047022010e027), (22,0x7c83c41c20c005a02a413208803c015009204101a80a4030011), (24,0x7c83dc1ea0f107403841a80c005b02c014e0a204c824810c07003301900a804d02481040780380180098022008), (29,0xf107683500f8054), (35,0x18c0a904c8258110087014809c03200f), (43,0x17906002d010006802080e006e0350148090028008), (44,0x5702400fe06e028010405e0260088038018008), (49,0x19881f00c005b02d0144092045021010007902a81240820350148090022004), (92,0x4001fa0f407603601a80b4050026412c08804201f0030014), (106,0x7c83c41c20c005a02a413208803c01a009204101a80a4030011), (109,0x1f20f107403601ae0b805b01f80f0036), (121,0x1e20e8070835016c0b004382040f20540248104052011), (141,0x8003c41c20dc06c0324140060), (203,0xbe03f016807902a8134082034), (212,0x44418007f02080d4052020), (217,0x7c83a01c20cc06002e014209904b824810c08403c012408203701a80a4040011), (220,0x14007f033018004c02080d4052020), (221,0x5002200fe07083301800a104c812408203501800a4040011), (226,0x26c0fd07c83dc1e20e807083601a80b805b02d016009704a824810c08403c01c00aa03e01c00dc06a026)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7b018ec1c6c053b0491037d402d60906047d01ad817f400420d590391817ec0c6e06d1032d8307419d60b0d040c800040e0a0659036781e2401da075b04208001c0ef601a102da81544016a04b5025c812bc011e0075039581cc400f6067105d58089402da016900b080a9c017e0319057a800940fce05a901a18019c0ee60bbd06ca8166413ca029d038c824a4087a088b03fe8210c1fa5029d83c4803b40ef602cb02e0831a4053a0219058c81dfc0f7602ad83d08338a03670d59040c800040e0a0841000380dac0366007f005a8023a04cf004901cd800b413160bd50390800841ab20819000081c140da2065b032c81b3c0f1200ed03ad82104000e077b0073814bc0a66052b038c81c6c048a00bd0063804ac02fa02a3004782ddc023e02c104bd801fc0686006b0033833cc01fa036b0603812ac1ef60a4b07904039e073605fd06ac81c8c0bf6063703688196c183a0ceb0586820640002070503c4803b40eb60841000381dec01ce01b3023c811f4090600b1003a81cac0e620671013381c6410f20b1b037d8065417560169005e8092c02c20719043c82c6c0df6019502fe818dc0da2065b000380ab41afe0319071c810f4109600d6818cc1b440dde0e2b039d828dc0fc600248156c1c6410f20b1b037d806540bfa063703688196c05f207d1014c81bbc055303f9006540a6610f20007039d80674004a090106f980db405ca083b050b8211c052f089d047b4099e048a00bd00b4805f4175602c100ca821ec03c70b1b037d402c60bfa0d590391817ec0c6e06d1032d8307419d60b0d03c4803b40eb6000703bd8023c016200c700b2802f4048a0267038c406ce1ab2081904208001c06d6007f00478059402f201b28073c0e6c0bfa0d590391817ec0c6e06d1032d8307419d60b0d040c800040e0a0789007681d6c1082000703bd806840b3e0551005a8023c00fe072b039880dac175604b9023c811f402d20161005e82bd4004a0245012580d0c00d6073b038c81bbc0196073f021e824a401cb0d7f006bc285c11ed00cb83e981f44182500b5804a8059401c900498016817f400420d590391817ec0c6e06d1032d8307419d60b0d000081c140cb206cf03c4803b40eb6000703bd81a8c00ee0175001e800cc008200e701018081c0196052f0299814ac05060719038d804b40246012b01528040c12f600bf0059802d402f60747003380124001609d1006b8271c055a0151046881dcc1b85017b86668338c0f5608d08065c0084005a0001038281a8c02ea003d00738081c040600930104801040bfa0d590391817ec0c6e06d1032d8307419d60b0d003b81e2401da075b04208001c0ef6088d037781cec0332012f00bd821e4010a0abf05fc810040df60f3b000780094139a012300618058400a200bf00af8032c085a088f01a180cd202f70841044681bbc0e7605fd0391817ec0c6e06d1032d8307419d60b0d003b800040e0a0659036781e2401da075b000381dec0e3202c100f181ed402f6017d00bb80aa4123e0299014b802fc1d26076303c282c1c0f4a011704f98003417c2040102a0822ec062f0ee300544039e0bfa0d590391817ec0c6e06d1032d8307419d60b0d0351801dc0002070503c4803b40eb6000703bd8023c012a012700b2805e4050600e500d980d9c08fa0483016f8039c0dde0311869980c3201cf077b007681e240d460283019d80d0c067a033f01988070c01cd030d851f83cfc06070d31038640b7e1ab205fd00cc80674147e0f3c8160c32940ddd01b38420822340dde0ca5038c80214036502838299814ac2219017582fe835640e4605fb031b81b440cb60c1d067582c3400ee00010382819640d9e0789007681d6c1082000703bd809ac0412009301018081c0582088d037781cec0332012f014181c6410f20085055f82fe4080206fb079d8003c004a09cd00918030c02c201770024802f401820f9900af808cc019601ab044782a3402ea006b03d683cb2058307890297814cc0a560719038d844c41e810283838283aa402fa0f408135c17f41ab2072302fd818dc0da2065b060e833ac161a0077000081c1401da075b04208001c0ef6008f004a802c4018e016507a081c640a5e00e500428099e037606fb079d8097e032a0baa80ddc21e40a5e03f5058d83904097e0671067983b8c036f000d0054406ce10f2052f06ac817f4157e0bf9020183cec175500e5831b81b440cb60c1d0675800040e0a0d5902fe817ec000e01a102cf816d40aa20f3d05d5810941e760ebf006ac0d0c1d31002d801082104000e077b021580e840a62048108a0813f4005a024b006a80824129a00e50637813ac0366003d078480cc4071e0c1500d7820cc10320bf9025d835141b960d770201804bc033a01b580b0839a2036704eb04a6812040742042b03c4803b40eb60021042081dec017a012b0061806cc10320c2b01c780cbc068601ba80d9c03b40f12075b005e806dc02fa00c304a6810ac07420a6b0240814c41082077b0000835141aae0dcb07ef81cec025e019d00e3834ac20fe0c190197806d410f2089b01848079417f207f307ba811ca01cb00d50104825340106042b08a0800b4049603a10535812040a6204fd03c4803b40eb600210072802f4007a0f0901988316c04be01b306934097e085603a1062d8253410fe0841024080f2c0a62000703bd81f1410320c2b043480d4c15a20923025d8130c080608b70267828ac0e7e0dc30091805dc038602408072c03540412094d0041800b40856114101d0812040a6204fd043f821040796002100be803940d2a0d27034c82064194a0c2b0352821a406a601c58267822dc1c6900e580be804ac01ca00d50104825340106002d021584504074204810298813f410fe084101e5803b40042000100e281f1410320c2b043480d4c15a20923026184404116e04cf01208040c03860f6f01a18091e062e032e8120c1c7403ab0ca503794071602fa00c30072810ac14d60531027e803b40ef60d4507ef806741a56032d01978173c0389) (ReplayFast.packedGroup 2 0x1f10377806641cb2031880f8c001c07f2087b071d812fc1636071b024d81bec032a0bab00b68063c0386018701a1807c406470d79038640c7e1be206ee816fc1dec0eb600ed00d98120c0bfa0d590391817ec0c6e06d1032d8307419d60b0d000081c1410820007004a8049c02ca02df037780fe410f607e7025f82ef4026e030d01a180d040386))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x267001e835fc0082003302fe800841ab2072302fd818dc0da2065b060e833ac161a0819007681d6c1082000703bd806cc08fa0483005a80b7c011e0075039581cc40ce2) (ReplayFast.packedGroup 0 0x1f183c4803b40eb6077b003f80d14011e0cf30505402d60092039b0000800b40e0a))))
def a16 : List (Nat × Nat) := [(22,0x3e41e20e106002d015209904401e009204101a80a4030011), (36,0x3c41c20c005b02d015209904401e009204101a80a4030011), (88,0x1f00f107083201680b004301e00e006802a81240820350148098028011), (90,0x8003c41c20c005a02a413208803c01a009204101a80a4030011), (101,0x3f41c20d0066825410a04c), (106,0x10007883841b00d706782640c0021), (107,0x10007e83d01cc0e406e030814409e04e024811407c), (114,0x4001fa0f407303901c20dc06102e016e0a204e026412809204502200f8018), (115,0x4001f00f107082dc1680a904c822010c07803401240820350148060028011), (186,0x7c03c41c20c005a02a413208603c012408203701a80a4028011), (189,0x17c07e02000fe07d03901980c805a02a810807803a011007803800a), (217,0x2000f807883a01c20b8054826411008603c01a009203801800a4048011), (218,0x111064015c0aa0500278124088008), (219,0x12e05701b807c0300178098022007), (221,0x25c0fd07c03c41c20cf05801e00e00410180098022007), (226,0x7e83e41ea0f207883a01c20c205802bc144070), (234,0xa603f819807e03e8154092011), (241,0x10007c03c41d80e105781e00e004e), (248,0xfe07c030016e0a905382000f006802080d4052008), (288,0xa603f81f80cc03f0154092011), (291,0x6c035c1700a004c8220030017), (303,0x14806401a00aa04f0248118022008), (307,0x7883841800b4054826411007803401240820350148060028011), (309,0x7c03c41c20b4054826410c078034012408203701a80a4028011), (321,0xa004041f00f107083000f004101e00e006e030), (331,0x2000fd07d03d01c20ba04f024811407c), (332,0x8804001fa0f407883981c80e106102c015e0a40510270132092046022811007c038014009a04901800a402200e), (334,0x1fe0f807883bc0f004e), (340,0x3f41e20e1066825410a04c), (342,0x3d81c80de066032016808403a011007803800a), (352,0xa603e019807d03c0154092011), (385,0x5201f00d606401e00d00580248110010007), (390,0x14807c03841a80c805c028013209404401e00d00490220060010007), (392,0x5201f00e106a03341900c205c02a41440a004c825012408a04402140f00680248060010007), (395,0x12e07883bc15c03e01800bc04c00e), (396,0x11007c03901a80cc064029012808804281e00a0049018004401c008), (398,0x1f00f107781f80f004e), (399,0x3e01980c803e81e00d00550248118022008), (401,0x1f00e105c02dc14009904a01e00ac018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd250749801b4033a0199039d8049c1032020b007a8210406d6017f01a2819b4040603f5055b8318c0e1102038000819b402ca009502f98349404160841000381bd4200a054703f182404112608e3070480cba02ff006d013f8049c0c6606c90328817cc1a4a069d00bf80634023e0bdd0081838240e020709062d80cbc089e0923017c80c2c06f9018d816280b240e1208ff0383405fe1e0a0ead04338047c1c6a0177816481c1a015300310010800041a4a08190391817c40c9e06c703c481d6c005a020b007a82104000e077b0167802a4011e007f01b580e6c0d3a007700398336c02ee06e900bf814bc0a5610c5038483e9c1c05017f843d8193c0d8e06c90328818cc0be60d250391817c400ee0b0d067582eec0e4200730336801e4059e07890105803d40ef610a706498124c0dea070908638380c023e022f011d8088c18ae0c7680bbc00040cda055102c0806840e4606330364819440be6078903ad8001c0ef6073b073f801ac0252053b0012841f402eb03010665404a60f66073b03c481d6c1082077b08238320c042608b101b98165c024b0763007dc275c023d00a98167806840f12075b0105803d4000e077b000080874012a012700b2809fc05420bef008f80d0c013e06e903f3802a40a5e052b038381c241f4e07b10548402a60dd203f902a8816d40b3e01a104208001c214e0213010c81dcc0f6200250383836b4182605af02cc83662013f0597004a808740aa20841039d81ecc1906002504908084c013e053b03b180dc40cd90031800081b1c0d92099b04ca8268c00420d25040c81c8c0c6605f10327819440be6078903ad800b4041600f504208001c0ef6042b01d0816fc0aa6048102d0830ac129a007f005481ba4011e0067062d81cec0332009500638049c02ca02f90180800941e3200c10136809bc023e015903bf81cb41ea20ec50586400b600420841000381dec0002002d034283bf40d160819021580e840a62048108a0813f4185600ad010481604006100ad8069818fc10d2067d043f82b440baa0efd03918174c0c560b3b067582c340d16048102988210404a2094d025d82fe40986073b009780ff40802068300078009402c20177073483a3c0d0e068d0275822e409160b228018c034c0c7e08410345812041dfa0819061580e840a62042b027e821a40cfa1141043f82b4400fe000103428001c0ef60031005681dcc0ed60765039d8023c04a20681081d8429c18de0345010981a3c0cc602c706c580356043e02188069c0684033202508056c17541dfa072302e9818ac16760ceb058681a2c0902053104208001c0ef600ad025d82fe407fa00b58200802c600a206828056c01fc0baa0efd03918174c0c560b3b067582c340d160481029882104000e077b02cf8154400a2068301fa8324c098a0663072e8084c001a0a93080140146001e0145072c8009200630841024083bf410320c2b003f817540e4605d3031582cec19d60b0d029880e840856000103428001c012a01650018825340342059f02da815441756014900a283afc0d0e00d50341400c602f20095031f821a40cfa087f0568817541dfa072302e9818ac16760ceb0586814c408560007034083294033a068d01978133c071e0b23033b8324c1bde0051034180ff41c15002d801082104000e077b000081d6c01da002d02c0814fc00da056d0018817ec0cb606d1060e818dc0bfa0d590382827ec19d60723040c800bc161a0175035180e6c0162008300498080c040e036b01a2819c4015a000d0299814ac19e60d188058c17f41ab2072302fd818dc0da2065b060e833ac161a002f0036803b4000e077b064f802c40dde072f003a80fe410f60061033880494152e00af80e181c6a0063002d0036814fc0b020789007681d6c0042000703bd810ac0902114104a68160c015e008301018081c0062002f005e804ac018601c305b581bcc0bd60cbd02f4818c4082604888018c2534074204810298810ac09fa084101e5845040f1200ed000381dec00020d2502f981b240c6606e9040c83a4c1856012300188070c18de07088057c1604129a048102b6814fc0eb608410003800040152002f00e9802f41c5200c7040c832b4011d00a9842081204079600070000834940be606c9031981ba410320e93061580126012a0b828016c1e2401da0021042081dec0002002d02fd8196c0da20c1d031b817f41ab20705067581c8c10320b0d002480e6c016a008301048024c0406020701b580d140ce2000d0057814bc080e0533029581c640e360cf3008f804a402fe00a9069b80b02015f05fd06ac81c8c0bf6063703688196c183a0ceb0586820641082039b01b580d140ce2000d000081c140f1200ed03ad8001c0ef6088d037781cec0332012f0056800f4006600410153802bc0186016100c6805dc017e02c1038c80214157e0e3500dd810041dc606fb079d80624078610030734805bc062a00d303a9803ec19ce0cc88153c2104111a06ef00cc817f40e4605fb031b81b440cb60c1d067582c34001a0819000382f8408020547025d821dc063100ad8420822340dde012f00cc81cec0bfa0d590391817ec0c6e06d1032d8307419d60b0d0338800340cb206cf03c48099c0e320879055f838d417f20401077181bec1e76002508018455c015e00c300b08063402ee03c303a9833cc020e045d0056802f40312076703d3808cc02de0085073482dcc03f709f100fd4099e048a095b0160402d60092039b0016817f400420d590391817ec0c6e06d1032d8307419d60b0d04c582f540e420819000081c140cb206cf007681d6c1082000703bd8099c007a00330020802d40a5e0533029581c640e3601f101b58120c095602df0047801d40e620671018f81f9c177a0137015380c3402b6033b00e380c461ae203308153c1e2401da075b03bd805b402d202a700e18047c017e097b01a18019c0efe0a4b0603824b41ef502df82fe81c8c0bf6063703688196c183a0ceb0586800040e0a000700938059402f201c3016080d0c0621) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x210000834940f12002d0105803d4000e077b039d80664033a021f00bf814bc0a66052b038381c241f4e035d011dc09c406020f3e810fc049c01ea084103bd8000407360357034e8081c031a011f0081810740e1102078093802541d5a066d008f80b140592070903838104c157e06f502008401202ff0001031981944012a06c9000381dec0be6) (ReplayFast.packedGroup 1 0x17f80bf81ba407f2087b044682afc14ca0533038381c241282011f008c83e9c2062010301a182a6c0602069d07048286202ff027f004a802a40062))))
def a17 : List (Nat × Nat) := [(22,0x7883841800b405482641100780248104052011), (24,0x1f20f107083001680a904c82200a804902080d4052011), (36,0x111054829c0d003801800a4048008), (40,0x6402400d0055028013c0920300088030010007), (79,0x129078835015208003881a00a805002680fc0780300148090022008), (84,0x3c41d00e106002d015209904401c40a804902080d4052011), (86,0x7b83d41e20e105a02a414e08603c01c00aa04901a00c0022008), (87,0x14007f03e018007802080d4052020), (88,0x19c0c805a02400d005502801240680300088030010007), (90,0x7883841a20ce06402d00d005502801240680300088030010007), (105,0xf107082d01520780288124068011), (106,0x9782000e206e03601a00a0030), (125,0x30010006c02080f807803801800a804800c), (146,0x300156080036010407c03c01c00c004800c), (148,0xf106002bc1520a604702000e2068026810407003701a80b8052011), (186,0x8a026410a05400e006002a004), (187,0x1f80d404081e40a8041), (191,0xbc050026812907c03c41d00e106a03001680b0054826411008503c81c00d0054024810407803801a80c0052011), (198,0x1e20e806a02c015e08103c81c00a8041), (253,0xde03f01c80d406603201800be05a02b010804401e), (257,0x4a41e20e106702e015c0a9050026411008603c81500a0049014806002200c), (259,0x9483c41d00e106a030016c0b005701e40e005402801040780380180044018008), (285,0xbc03e01c20d405c028013208804282000f20740340124070015), (307,0xf806602d00fa07802a812407803801a8090028011), (392,0x1f00d805c02dc13209404401e00ac018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3670018820640e4605f1032781b1c0f120841007c808ec023e011904a080d0c00d60067013683d1c05f2092901de82bfc1e7e0707070483e9c1f8a0a9b066580a1c03ae0cda8136c1ba410f603f9036381b241336099504d181c8c0c6605f10327819440be6020b005483dec19d60b0d003a819b41c760709007e82f2c16be09a1049f82674133e026d03e980ef415fe0f3f00eb83824050e0f648136c1ba40fce0c1301ee8095c0e0e0441015183e9c12f1023b837481f9c0e46063302f8817cc041602850095805b404ae07d301de8075c161a0ceb005481d14067e0929079f808ea03af020b003b81cc40d3a015b02168075c12b20dfc812bc1ba40fce0c13051b81c1c031703010818403e6004200010692802840dd207e703bd81d6c005a00f501058001c002e008f00398120c06ce003103c48068403160bef008f80d0c00d60067007c80be4027a0929079f80a1c0477070700f7c3e9c04e100f982cb812bc06b60001069281c8c0c6605f10364819440be60841005483dec19d6023b058681c2400ee0075034e803e40cd9018b82a8806840e4600010319817c40be6020b00038048c02da013d0054833ac161a0077039581cc40d3a0af500ac80d0c04dd013d840c80004067e0f47017c816641e7e01568050c01cc0906047d01b3800c4004200010692820640d92002d0105803d4000e0199005081d14067e07e507a380be41c56013d049483cfc0ae2070700ab828fc1f4e02c90143833ea0143077b03ad800b401ea020b00038005c011e007301ad8008400020d250391818cc0be206c90328817cc108200a1016281c2401520ceb0586801dc00ea069d033680ea4031500a983648194404ae0fe28050c0004005a00210692801cc06ce048303bd81d6c01ea020b00038005c011e02a100cc8028408fa035b0391818cc0be206c90328817cc0f120841008f8046400d6026d067582c3400ee0075039581cc40d3a066d060b802a40e12018b8249803e603d203748054c1a7400d60f7b003380d0c0332073b036381b241336099504d18193c0ca2020b000381dec01fa0bcb05af82684127e099d04cf803e4004a00c300b0802a4085a0158807cc19b40c66040103f18240405ce02e5037a8222c03de016f0254812ac0316018f007c40a86033207230319817c40d92065102f98082c000e077b0091805b4033a0e930035809b419d60b0d003b81cc40d3a01590137c37f406260dfa8136c1b240ca20dab012bc1fd41d8d00a1839d80d6c0f12075b007a821040ef605510167812bc0f66009b008f8165c0142066d01ba822c40ec6053b08c640286013200a108c6408ee0b2e04af01ad80d9c0d8e06c904cd82654134606330327819441a4a084102e18431c020e00fd034e819b417960c9904458207c06120203857782c220137055104208048c13ae002503b18026c0a76009f81b9819b2002f0073023e811e406ce00310000818cc0d92065102f9800841a4a002d04208027c002e06e901fc8080c045f0533016280b2405a207090383837e4087a021f842580866108e0db68101c1ba40fce087b01fc8049c0c6606c90328817cc0f1200f503bd825040232034300378042c0e0e052f06ce838e401960d9504258211c031b0c8d019b4042e04fe00c7010583e9c04761030807cc1a740d920651025f82c6c116e06f505778029e11260d6e800bc00b400620073004f8049c012a0483023e80d6c06ce0001031981b240ca205f30010834940f1200f504208001c0ef6073b00cc806741d26006d000b8047c014e059501fc821ec0a920025029c803e40e12052b071d812fc09220202807cc1dec012a019d00838042c0cda0377017c8208c125900178000818cc0ca2009503648001c0ef605f3069283a4c00da073b083f8067403320165010582104058a02c9038481c1c10f20e41037a8080c1126049305ac838240e020025080280cbc128e030b000b82e2c113900a78000818cc0ca2009503648001c0ef605f30010834941d26006b040c801cc08fa0483071583d1c1ef600670036806740332073b0016800c4013e012701ad80d9c0f12020b007a82104023e010b0384803e4183e018d0249807a406ea054100538009203d3049302958207c103a0b090482813b40a41018d8000818cc0ca2009503648001c0ef605f3069283a4c00d60f7b003681cec20fe019d00cc81b1c1336099504d18193c1082066d010183ac407ea0e41074881c1c020b01e90223403e604fe0127036381b241336099504d1818cc0c9e0651034e83ab41d4e0bdd007c8041409260e09038082f2c121a088a8085c18cc0ca2009503648001c0ef605f30749801ac1ef6006700ce8066402ca00c703638266c132a09a30391817c40c9e020b0083803f40216010307a882f2c0d3a09b3067582c340152042d059e838220153066d0036818cc0d92065102f981e240eb600f5062d80cbc06020309006082a8c111607fd0383822dc103a0847028482b02013f027f00b28049c0906036703c481d6c041600f5000381dec000201a102c0816d4059e04b705f78047c06860597004f81ba40152069d00c681c24043206f5044983824145a0700810cc16d418ba0b2902d7816f41605018d834e8165c095e02cf02a88068404fe0095010e80d6c06ce06c903288082c01ea0841000381dec020e066d045880dd40a76081f001282c240ee60aef010c80c4c0566017f86fe809ca01530bdd0081838240e020709003cc113c118d007380188008400020d25040c81e240eb6002d0105803d41082000703bd802a402fe008f003f80dac0736069d0039819b4031a021f03848380c1f4e07070297822340dd2073b003c4087e0cda041306438248c09261191037a401e60c9e06c70364819440c6605f3069281c8c0be200770586833ac177607210039819b4031a007903c481d6c01ea077b03848431c1c060257008f83e9c045e0ced015d81c1c166e0e3504eb8126c1131017f8054800c400420001069281e24005a020b007a821040ef600c70093809fc02fd) (ReplayFast.packedGroup 3 0x2b02cf0162809841a4e0d570720835dc02820da3000a834d400ce011700554050609260a9701d4811840a4100ab86bb805041cca0199039d8082c000e0da3003a83184002a0df302a78061c031200ab00f581cdc01f307610670401ce0ef6020b00038074400620c7b00b08067402da08790297806640e760841003980b3c058a0abf071a82fe41aae04010249835dc0143100506d1401ce006207890105803d41082077b07fe8047c0b7e0c1902e7400c60b3e0084800bc00b4000205f3032881b240c660073023c811f4014206e901fc808bc004200010692802840dd207e701fc81dec0eb6002d007a8082c000e00170047801cc0906))
def a18 : List (Nat × Nat) := [(10,0xa704b82000fd07883b01c20d906402c015208604202040f207703401600ae055026812408203601800a404e02200e0044010004), (11,0xf107083001680a904c82200a804902080d4052011), (24,0x3f41e20e106482a4092029), (57,0x7e83c41d00e106002a4132094044021810807902a813409204101a80a4030011), (60,0x8003fc1c20d806b8334140060), (77,0x2820f107703501520a603881b00a805001e00c00520270120044018008), (79,0x7703501600aa05302380a802e), (80,0x2200ae04802181080500278044018008), (83,0x14806a032016e09904b81e40d0054028013c092008), (84,0x57f06a027010a054), (124,0xb404201780ac04401e00e002800c004), (130,0x7e03741b40d406602700fa04d), (133,0x12907c03841a80b805a028013208804282000fa07902480e006a029), (158,0x14807c03c41c20c805c02a413a09904402140e20680280124052008), (160,0x8003fc1ec0f107603841b20b705802bc0fc070), (191,0x2f00f806b035010007903b01a0092038), (197,0x13405a026412a08503e81e406a029), (198,0x6f83681740b805002701320940490228110018), (235,0xa403841a80c805c026412808803c8150092044014809c010007), (244,0x3fc1e20e9070830817c0b705782ac1520a204e024811407e), (247,0x2f00f806a02d010007d03c81a00b0038), (257,0x7883a81d20c205f02e016e0a9053028812c036), (268,0x8003fc1fa0e106e034017a09c04c8248114060), (271,0x4001fe0fd07083701a00bd04c8248114060), (299,0x4d01c20d406803101680a404c822010a07902a013006a029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87902978060402da028700b2806640baa0021077e81c8c0ba6062b059d833ac161a00f504208007c011e076d03b48257c023e01e5002d809c4047e050f04118041c157e0bf9005a4041e000e0c7b00b0808940332073b0420815441906059707fd82d040426053b0058c0dc40cc5005b800081a140416000702158154c16aa00b0800fc3bf4103200178315801fc00b6104e800ac00b410820007000b80054003e010702cf8120c0062023d029980b24111a06f0811ec1684103207c503df81f040f8601d1011e81e240eb6020b007a8287c0476003d06024041e003e081903e281c8c0f7e07c103e180054005a001700e8808f40f12075b0105803d40042084103bd8041c059e0533016280b2405a2026d014580d9c08f2047d013a80fe410f607e7025f83654054e02df021e838e401960d8501f08212c108e03ed043780f641aa207fd02b782024066d02df8003838440e3a0ff1071d80594057706730159c01d4011d02a7843d80fe4097e0d97021e838e41b0a03e104258211c07ce0905037f409d60eb6020b0003832f40bd206f30378833ac1c820a49058681b9c1fe20165014380444011e0275034c801d41aca066b024980a86075205248145c001c111a0cbd02f481bcc0de20ceb0209823fc161a06e7033583fc4050300750137c0594011d026d84208001c09020c2b04a6801fc197a05e903798023c19d6041300b282c341fe206e68083c007c0f8a07bf03e081f0c002a002d000b80744047a078903ad8082c01ea002104208001c0ef60001013680fe410f607e7013780d9c06b60481023c811f421da0a1f013880b6414f6003d0019809fc05020285014380a2c0556034300378019c177a008f04fb802fc023e0337009b82f6402b601a100ca81e440e6201070297810f41b3a0929025f8365407c2080903fe821bc1d660a1701d28211c06fe0b09028a80a3610fe03948083c1dfc147e07e7043d80fe40e4607bf03e08384405120d7f060f80a340a5604ab07f0825ec020e0ce102e880dd40bda0a4b040e835ac1fe5028d870881dfc0f8a072303e1812fc051a0fe10248828d40bda079901c080642051b097b0083833840ba20b1b02f640a260bae069f06708077603ba0e948137c007c04da07e7043d80fe4103207c5039181efc0f8207c300168005c03a2023d03c481d6c041600f5001082104000e077b00d38287c04e202d9053d800f40066027f014080a14050e02ab003382ef4011e09f7005f8047c026e007f03bf82f6402b6036b00d081e440e62039b055f829940d4e05d70708825ec19c1026d800f820640f8a072303df81f040f86001500168005c03a2023d03c481d6c041600f504208001c0ef60001065e817a419d60b0d011d80d6c0902047d050f809c405b20e2b001e809fc050a0287034c828dc011e011f07f88209400ea0c1f0373819ac04c3049701ba408ee03a2023d03ad8082c01ea077b00d3809c405b2027f034c8023c0736022f803f82bca034f023d03c481d6c01ea077b021580e841856007f00478031c024e0f19008c8063e06860f08800fc0054005a001700e8808f40f12075b0105803d40042084103bd8351407f2087b000f8167c0852056d02d08120c0062088d0695814cc1f8a0a7b001e80d0c04d1001f800a800841a8a087b01fc800b4002e023d042080004003e02cf029980b24129a088d0695811f4087a0fff04c0820d4119a0c12800fc005400420d45043d80fe4005a001700e8808f40f12075b0105803d41082000703bd80004031e0367024083eec21da0a1f013880b6414f6003d013f80a04050a0d2701a1801bc18b6008f04fb802fc023e0d7906bf82ba4066e0c1f06e580c54034e013300ca8007c1aee01b102958119c1aae0d2900838244a036304bf058d8124423010133811e8074404e202ab01438351410f603f905ec82eac11260133009b806c41da6073103cf835dc1aea0ceb00de814bc1b3a0dd306c4406f61cca0d2b046982cfc0f7607ab05a8833740e4205cd02ef82eea034f0dcb06938074401ea020b0240809c40556028d014380d6c06ce03f9000380684096e058f05ec82eac072a01a70769816f4037a05b106c28367403d70cf903d8834aa031f001500108351410f603f900168005c03a2023d03c481d6c041600f504208001c0ef6000100c782534111a0abf08768287c05b20a7b001e8349c0686026901cd835e408ce0a610574834ba031f001500108351410f603f900168005c03a2023d03ad8082c01ea0841000381dec0342058102a8816fc185e0bd9013880b6406860599013f8349c1b42008f01cd801fc14c20ae907c980daa002b002d000b80744047a078903ad8082c01ea002104208001c0ef60199000a81f0c0f8207bf03e28063c0b5607e702d4815240b4e059d07fe8327c1ff60c7b029980b140592034300358059402d2088d004783c6408fa072b001e83f841c220929071c830841b39018f800a8005c025e019900168074404160021000381dec030e059f0214815b40b4203fd02418151c0062018f029980b14059208bb038e8384409220493037e835a40ce5018f80e8808f40f12075b0105803d4000e077b050f809c414f6003d013f80a2406860a1900478329421890187840c81f140e4607bf03e081f0c0332073b00e8808f40f12075b0105803d4000e077b0000831ec1b3e01650143805a402c2008f005f83c641b86007f001e800bc01560271008880b3c0a6602c500c380d9c08f2047d051c83d1c146e0839041a820940fc60025039981cac161a0fe10708833ac14920fd306cd810cc1afe0a8080c3c01fc10820af301cd843140d4e0879055f8104c12460401034d840140cc900ab8420801ce09020c2a800ac06640e76001700168082c00420007000a834ac1c6e059d0683400560332002d000b80744047a078903ad8082c01ea002104208001c0ef6052f043c800c418f60f1d00b280a1c02ce016900b08063c011e09f7078c80674007a00330017801cc06ce04810784828fc04e202750088800541b95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf47005a8023c0eda076904af8047c03ca050f047b8208c14920107034782a4c163600fd0129839d40d0500b58346814bc000206850003831ec02c2019902ea81c8c0ba6062b059d833ac161a0819031f819f41082007503958198c1ff6055103f180a6200b70015034081cec0002068500168082c000e01d1063d8058420fe077b00ce8367c0d1a) (ReplayFast.packedGroup 1 0x16e000e077b03408367c0e7601990097831ec0d1a01650143805b402c201810297821e41d26006b00338016c09020479023e809c404e60a39011f808b40472))))
def a19 : List (Nat × Nat) := [(10,0x7883841800b4054826411004902080d4052011), (11,0x3a01680b0054829013208804300d0052027), (15,0x1d00b405802a413208804300d0052027), (45,0x3c41c20d406603201840c005a02a41480a204c824811408804282000f206802c015409204202080e00680290110044014007), (57,0x7c83c41600a90530290132088), (85,0x3e41e20a90530290132088), (88,0x7702f81680b0055023806802e), (153,0x7c03c41c20c8058028012408604202000f207003401800ae055028013009203801a80cc04e02200a8044010004), (195,0x1e20e106603201680a904c822010c08503c815409a04902080d4052011), (199,0xe106c02e013208802a80d4042015), (211,0x1f20e807083001680b0054829013208804001e40d005502080d4052008), (216,0x8003c41d80e1068033c16008604201c008203f), (222,0x2bf85f01f808604202000f207403301900b8035019808800c004), (238,0x15406a01f40e805b02c015c0aa044), (245,0x5f01f80e106e833411408604201e40e2041), (279,0x7403081700b005482901440990490228052027), (285,0x3a01c20cc06103001680b00548290144099049022811008003c815409804902080d4052008), (286,0x3a01c20c906002d01600a904c822010a08003c815409804902080d4052008), (304,0x78833c17c0b005782a814c02e), (311,0xa481a00700300148098048008), (320,0x14903400e006002f0148090010007), (324,0x15406b035016c07d03a01600aa04402100e806c02200f007000c004), (326,0x7a83cc17c0b805b82c814c036), (336,0x8003fc1f40f607702dc15e07e), (339,0x2000f1072038419a0c2058028813209204602280fc07c038018009c04c), (345,0x12803400e006002f0148090010007), (349,0x4a01f80ae03e01a00700300148090010007), (367,0x3f01e20e1066832016008603f01f00e006802c013c09203801800a4048011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6d010e8088404460225081a8023c017a00c105bb81a740e620243011881dfc00d6006701848057402720f7b009f82f2c17be0cc480b3c1dec000e00150076800040e0601a100cc80e8408561085084a8055c128a0afd04a581dcc02cd019981a18386a02cf00010383810f40a5a0d2501d0810ac0ca2070306008421c1fd2032f05e98231c08de0fef03ea81bd407f6080106b380834041e08fb033681c240a3608b080abc00041a4a065103c481d6c0ef6022305bb80d0c1bce0fe9081a81a7202070789007681d6c002a000703bd8000402ae02090049818d40bf2065702fb81b340e06071303768059c1a2e012f021580e840332052d0675813f409f60b93014381c8c161a010303858071c0292015f00b6805a416ee00bd014cc00f418b50103821581e2409d604e3035081c5c1cf20103078482882050f09af0105c00dc05fa0b5680abc1e2401da075b000a8001c0ef6000100ab81bb40dde06e9065e817ac0bd20631084a80684210a042b01d0833ac047e072305868082c04fe052d01438023c00fe0075003b81cac0e62066b034c831141756083d03b98089402da016106f68373c004a0afd060b8316c065e054f017c80c241162088b0145c0bcc11290287837680684000e077b010e80254024e016504a282ddc17560ff103b980d0c0292072d0373800940dd60285822683c7a04ff06ed00d08001c0de20f7104b28087402de0c448105c17ac0c620cbd0675817a40ef6000703ad81bb40342042b011f81c8c161a078900768071c0dd6027f029680a141756073100a281cb4011e06e7010e80254024e044d04a282ddc0ee60343010540a1601da075b03bd8059402da008f05bb801dc06860caf034c409fe0dda06f107b880914044200bd012ac06b41a79023f8318817ac1a8a0d3b083883b34006e0f8904e181bac04530dcf04544055e0f1200ed03ad80054000e077b00cc80084025e0099031a817e40d960655032b817dc0d9a0b5b03898345c0e42042b01d0833ac0e3e099704ca8268c01ea0723040c82c3402ce052d00e78055c02ca016d00b480584011e0b7704a08047c033a007f003a801dc0e56006b00338316c065e0f09033781a841ff602f9006082e54183e030907bd81dfc0a86047b023f8285c1796021383fe80746103a0ad280e7c10ac0332073b00038071c039e01d30385807441756073100a281cb4011e06f9004a81134033a020b878f8009203a3000700b280584011e019d003b832bc0d4101898003832941be2017900b7c1cc4011d0167838a82594022f024508048329201eb0635032b81b341a2e0ceb02fb817e4025e0199039d81d6c000e0d0b039282c34006e0f1d07c48270c03a6070b00ce80c3c179d00998097806640e760789007681d6c000e077b03d98408c18a2021d01118089c13a6008f05bb805cc196e0e6d03b181d5c0132078100358019c00b707a7066f400860332073b03c4803b40eb60015000381dec0002070302f9819440d92070503638193c0be2099b0319842540f661023021580e84132a0c51010d808740446022904e98268c033a008f05bb81d8c013207810196801fc00d600670336820f400420d25039180be4060200a907bd840d419d60b5f05e581a74161a09a1060f836c40e560731049f80dd4004a099d01788153c133e06f50016c05bc0311002183368086c20860935082381a72002b00070000821040042002d0105800540d0a0efd059d8174c0c56067d031f8175403a20723067582c3400b602cf029980b14059202d1034781a341c820879001881a0c1fe2000f00b3803d40d0203f90446810f408fa021f06ea403d60a66000703bd83fec1a6a0b5906f98153c022e0b8103314016e00420015077e800040d0a002d0105803d41082000703bd8016c0b4203fd0241800c4003e068d04b0809fc0556008f064281db40d020cb9008cc21ec01cb07e705b74016e002a05d5001083bf40e4605d3031582cec19d60b0d0016800040d0a01d1031f819f4041600f504208001c0ef6005b01fc821ec0fce00b5007281db40ed2076b0109809d40a5e043d00658304c07c203bb009b80a1404aa0dd5055f812fc1096084701b3808fc0ef6016d00b0825040232107f01a1809ce1b2a018d06c2409560002068500e88082c000e01a102da8154402ae0d85002880a1c13fa06830139809541d22068e8142c14bc0002068500e88082c1082000707d3817040b720bd9025f83614032a03e70341409d60d0a01d1034683e9c12c20cb9053d80a1c07ba0343003783fc4026e068300ad8261404e3014903434084e016a087b0342807440416000700cc804bc18f605a902a482f6402c2005107d382f840d06068d03318041e0a5e0b1a8072c00b400b600b50010800541dfa07e7043d80fe40baa072302e9818ac16760ceb0586820640002068500e8818fc0cfa020b007a82104000e077b008380d9c06b60479023e8084c04a602750346814bc087a00cb0609838e4097e03e1009b81dd4109600e5011fc3fc4187e0d870341403960d1a05d5031f819f40c5600f503bd80594050e016d0047809c41282104f011f8039204eb0efd03f3821ec0baa072302e9818ac16760ceb058680744041600f5000381dec0f160961013f80a14050e008f008f83fc4209e007503988307c0d06066300ad835ac092e0137045883d1c04db02e904454094e000e0c7b02a4808e602ca0ffb0116c1cac011d021383bd803d4020e047d023c80d9c016a0efd03f3821ec07f200010342807440baa063f033e818ac0416000700d081604096e05a90109810f40b8200cb0609804dc02ae0bd900b2808fc011e050f047b8413c10960d7f050b4084e0b52087b034280744041600f5034683e9c0f620bd9065c83102020f00b5077e81f9c07f200010342807440416084100038007c011e0165013f831ec12c2068d055f8304c0342059900ab402d60b7e094c802dc00540baa0021077e81c8c0ba6062b059d833ac161a08190016800040d0a01d1031f819f40c7a067b0105803d400b5) (ReplayFast.packedGroup 3 0x90e048a09328118c197c1e49022380d081e2401da075b000381dec0e76054903d98408c208210270106c274c231e0c51010d808740442022503ab81e04004a008f005e803041756072b0119816340f22019080aec040c0f1200ed03ad80054000e077b000081c0c0be60651036481c140be2063300108425403421085021580e840332032d01978059c0e4607e7057f80be4060200a9067582c34027207070296821f4087a0bd3046380f7c0dea0809042a81ff4108e0b31047d8009c0a0e00bd038480884027f020d057e404e60d8e06c904cd826541346070300d0818cc0c9e065102f981e2401da075b000381dec1296))
def a20 : List (Nat × Nat) := [(10,0x3c41c20c005a02a41320880248104052011), (16,0x7083001680a904c8220100078034015009a04902080d4052011), (22,0x14e06701b80b6050027813408c00e), (45,0x15405a02580e805c02b011007803800a), (76,0xf00660300100071034015409a04902080d4052011), (90,0x3e41e20e106682a40f2029), (114,0x3b01b80d0066832410a04c), (122,0xf007083601900b804c8220108070034015409a04901a80c0052011), (129,0x3841980c806002d015209904402000f004902080d4052011), (131,0x3f41e20ec070833c15e070), (139,0x3f019808003e81b00aa04d02480f006a011), (140,0x3c41b80d0066832410a04c), (156,0x1e00d406403101800b404e026412e08003e81a00a804c024810406a02900a004400e004), (159,0xb803c010007f03881a00a004f), (171,0x5c41c20d806002e01680a904c822010808003401500820350148060022008), (174,0x7083201800b4054826411008003c01a00a804902080d4052011), (179,0xf907083341800b4054826411008404001a00a804902080d4052011), (183,0x128034011c0700300148090010007), (196,0xcc06401f40d005502681240700300148090022007), (204,0x1e00e1060028413208003881a00a004101c00c0022008), (231,0x8003e41e00e106402e013208803801a00b205502681240700300148090022007), (232,0x1fa0fa05f02ec1640af), (261,0x2d010807402a812407803801a8090022005), (262,0x17107803341900c005a02a412008003881b00d0055028013409204101e00e006c03501800a40480140088030010004), (265,0x1fa0fa06d02f81640af04f027012408a), (273,0x1e00cd06403001680a904202000e206802a813409204101a80a4028011), (276,0x2200e106c035c170099044021c0a003000c0044018008), (278,0x12803400e0060029012003c010007), (280,0x3f01b00c805c02d014009904402100f806802a8140048011), (284,0x52419009003401600aa04d02480e00600290120044010007), (287,0x3841b00cc06402e013208804201a00aa050026012406a0300120060022008), (289,0x17105a01f40aa03c01c00d4048014), (297,0x19a0c805481a00b005502681240700300148090022007), (298,0xfc07802000fa07403881a00b205502800f0060015), (310,0x3b81b40cf05f02c015e0a604e024811e02e), (312,0x1ac0b4024811c068007), (313,0x4001d80e106e034019a0ba05c028013809904a024811808a0440180098018), (314,0x1f80f807603841a80d006683201800b404c823010007903601a009804902080f00700340180044010007), (319,0x3f01e00cc06402000d005802601240700300148090022007), (322,0x8003841b00d70678280122060), (323,0x55405a022810807402a812407803801a809002200a), (325,0x100070836c1b00a0048823c0c0011), (332,0x1b00b804c82200aa04101a808402a011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xceb0383817cc113e034101a181c14085605f103ad8031c087a0e53047b81bd4004e0fcb05bd4031e00020705021581d6c0dd2000d00ce8009c1f9500b3831981b240ca20ec70675817c40be60789007681d6c0ef60d250791826bc1ec2009500918030c02c2008f04478017405a6072701988235c00ff030f0380401760e0a00bd00608009c019204ff027281a72007f0001038280e84085607070319817c40d92065102f9806840f1200ed03ad8001c0ef600930374800fc0e760723040c801fc001a00270267802f41c56030107a382ef4065a0c5b005481f8c00ba0ceb05b582c340107009500b08013e011e0011839880562001b081903de81c8c0e0a03a10383818cc0be206c90328817cc000e04fb027f80d6c06c6047f02728138c09be0e2b052481a740e020b9f07a38144c01520823067582c3400ee014900278023c138a001100068043a00ff0819000081ba40f6603a10215818cc0d9205f301108031c13b20217004781d8c013a007f0336820f4093e0b9501ba811fc075603a70715822741e8e0d52801fc00040be60651036481c140c660707004980e84085601a106928020c1fd2003f029f80ce421160307022180b4a0127042b021e8393c118e0bbf02258434201070001069281b1c0d92099b04ca8268c0e0a03a1021581c1c0c9e065100d081d6c000e06e90019802f4004e04fb027f811fc09ca04df052481a74173e08f707cc8093408860c0107e3814fc00390033837481ecc20e2022100638030c13b20217004781d8c013a007f0336820f4004b104305134002e0f1200ed03ad80054000e077b00008040c004a008301048024c0c6a05f9032a8195c0bee06cd038181c4c1a2e042b01d0833ac00ea0287039181ef4103207e70586801bc06860341019f82ec416ee071700968048c0256016d0152802f4017e096b001e800cc177a0331009b8028c026a015104e38002c001a066f05ca82db4068a00b2809ac1c5c0e26042b01d0801d40c6a065703668345c19d605f7032a817e415ea0fc3075f8002c0cde015f05ca837a416da00b381a481a8401660f6f0757813f40a5a097b038a401be0bf20635032b81b341a2e0ceb02fb81d6c01da0789014381c8c161a07bd02158001c0ef60f09005e804ac16ee0941003782f3c00ce0127837c8003c028a09c90051c28bc062a06a0803ac1c4c048a0b93063381c52004b010303c4803b40eb60015000381dec02ba0025031a817e40cae05f7036681c4c1a2e03a106758028c033e0195037c8019c0686033d019f82ddc024e012b00b68023c00fe006b0391820640fce0b0d003a801dc0e62066f035082e5408f6047f007e802f4007a0bbd06f48047e026e015a807ec1b340cae05f9031a80914172607150296810f401ad006b84d781ce4026a0e6e8033c37ac0e2e0635032b81b341a2e0ceb0215817dc0caa05f903c4803b40eb6077b078482f4c0e2a0245005e80a1c025602a305bb8047c12f6006b00338316c01fa0efe8051c0054004a0635032b81b341a2e0ceb02fb817e402ba000703bd8028c0686034105bb8048c02da0ec88051c1dec000e075b007680574002a002502fc818d40cae06cd068b833ac0bee0713021580e84006e07230586801040caa06cb008181e241e1200bd012282e4c049207150296821f4087a04fb05d9823dc08f6047f04408217c0f2e0871005182eac028a0149037c81c2c043b03f305a64028e0fce07890076805b400f60941039d82bfc07bd00418063805a405890037831a8195c0d9a0d170675817dc0bf20d0b04d781ce4026a0037078e8270c1f1201d306e783cc2004b015d0081803b40eb60015000381dec0342108500cc8088c0bf6065b0368830740c6e05fd067580b240e4607bd058680094073606a3003b8023c043a0165084682eac1e7a0719062a83cea004b022302fe818dc0da2065b060e833ac0bf602c9039182c34020607e703de81b3c13160bd5039081c7c132e099504d1819640ef60007000a803b40342019900ae81e240eb602cf0212810b40e1a0f3d00a48089402ca016d00b480584188a0afd08468023c16ee011f03b981ea40f5e00a3038c801fc0e56007700358019c00f60671001281a8c007a004107d4820f4182e054f0184824a4017e088b07bd81dfc179502cf8111817f40c6e06d1032d8307419d605fb016481c8c161a010303f381ef40ef60007000a803b403420199084a805740f12075b078480cb415fe0243010681c6410fa043d00658230407f606fb079d801441e2a0baa8164c088c0c6e06d1032d8307419d605fd02fd81dec000e00150076806840332109500ae81e240eb60d5904d781ce4026a0037078e80bf41cde09b9021680304023e008f04b8803240d45022383bd8001c002a00ed00d080664210a109500ae8040c0f12075b021580e84141a0f09019680cbc0486018503e181efc0e4607c503f382bfc05f2020d010a814b410fa043d05e98231c07be0809042a81ff4108e050f047d8131c0a0e050b048e82c2c0b460f38810ac06140f7a077b000a81d6c01da078900d08001c033203a1021583c2404860e11011180854043a02250162c023c0557073105d54088e0ef6001503ad803b40f1201a10003806640742042b07848090c030a07bd0708819740da607e70842842540ee607a903d7801ec1756073100a2805240e5a008f037e81c3c012a01270226832bc004a011f046381a9411960529052f401ee0f1200ed03ad81dec02ca016d00b480584011e011f005e8030400f6072b003b808cc0efe002504488150c1989020d80d081e2401da075b000381dec0e76054903d98408c2082020c80c2c1dec002a075b007681e240342000700cc80e8408560f09012184254065a1085000083fbc0fe607ef03ff8200c100202230118814b410fa024d0237823ec1cc6024b026780fec017a08cd048180884018e012b0061805a405fa03df00338251415fa008f008f82eac10e2077303aa8028c0f220731048e800940e6e0185029b8006e19a2001a8121c090c1295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15016a80b2c1946003f01a180d04067a033f005981dec01da0789006380c040be606330364819441d8e0ceb02f881c8c161a081903de81c1c0eb606e9000681cec0f66019d00138133c117209db010d80254024600c3005f838ac042e008f044780324146e009d024e81cac0d3a066d060d82d2405dd00c78000818cc067a06c9032880cfc1d8e) (ReplayFast.packedGroup 1 0x6c0c04001a043d03f38394c177a06f501de805140a320b7a8006c0004000e01a1000580b5c058e07090382810ac0742))))
def a21 : List (Nat × Nat) := [(5,0x1c20c806002d015209904402000f004902080d4052011), (6,0x2aa03fc1fa0f907083601a80c806103001680a90510264124090045022010a07803881a00c0054028012408203501800a40400150088028010007), (8,0x14806401a00b0050024809c010007), (13,0x11c04e02100b804401e007802800c004), (18,0x11007f82c015e0aa053021c0a00300170044018008), (25,0x26a0ff07803501980a904381c40d005402800f00700300148090022008), (27,0x1e00e106c032017009904402100e006802a81400920350180090022008), (31,0x2000ff07803981c20c805a02a414009904401f00f007103401800a804902080d4052011), (32,0x9a83200d005502801240700300148090010007), (39,0x14809403200d005802801240700300148090010007), (46,0x9a04001fe0d806a02e016807802a00fc07803801a809c048014), (51,0x7c83c01c20cf06683001700b4050026411008003801800aa04902080d4052011), (53,0xaa814104502100aa04901a8044014008), (55,0x7c83c01c20cd06002e01680a004c8220100074038015409204101a80a404c011), (58,0x1e00e8070836017007803a81c00aa035), (61,0xa483001680a904001a80d006402a814008404101a80a40440140088030010007), (63,0x1a809904b821c0ac054), (65,0x8883200d005802801240700300148090010007), (73,0x4001fe0fd07c83981c20cd061028814009904902280f8060), (81,0xf004c825c0e0017), (89,0x8003fc1b00d406403001700b404f027013209004402100f006802a014009204101a80a4040008), (99,0x8003fc1cc0e106402d01520a104c822010a07c03c01a00c005402480f007003501800a4028011), (126,0x7c83c01cc0e4070833413c09c03a81c00aa035), (143,0x14806403140d005802a812408c008), (147,0x9a83c019c09904b82180e00490130044010007), (194,0x3e41c20cd06403001680a904c822010808003881a00aa04902080d4052011), (262,0x1e00cd06403001680a904001c40d005502681240820350148050022004), (266,0x3f01f20e106683201800b4054826411008003881a00aa04902080d4052011), (270,0x8003e41c20dc06b833c19a0a0), (289,0x1e00b404001f40e206802a814007803801a80c0048014), (341,0x14806401a00aa050024809c010007), (354,0x14809403200d005502801240700300148090010007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb988096c1d2c098e04cf043e81f2c0f9a030f045c8233407ae042f01ef81694081d00c781a080d0c034202210061805a41b9e0af505d581dcc116500c187da835da00c3034300d081d6c06820f0d019f80cf4000e00610063803040f8e05eb06af838a4025e07b30779804ae0356010e8060c06841e1a0d3b0060804bc0f660c9f0125830dc021f01ad005e4031e0f9200c705354030600da01a1044f834ec11ee012f03d9802ce088a0c368036c18e40da6065f036a8348200c30007006180104033a0e830318834ea00ab03a1021580b1c05ae02cb016a806840f1200ed03ad8001c0ef60f0906a7801540f8607bf03de81f14016600c10020802f4049604fb027f811ec08fe006102728138c118a0093037e81a94218a0ff9038740186085608c706a781c7410fa043d05e98143c11ee06ff04258211c142e01450681820241756071101978058c038e006d0022c011400c100c183e281ef40f7e07c301d0810ac058e02d7016580b541c220fe106518024a0167081903e281ef40e4607bf03e1810ac07420d4f0784806840eb600070000802cc017a00c10125808cc04920759027d813fc08f6047f071583d1c021e0a4702728138c0f2e012b006281114025a0fd9034c81bac00ee01490047804d602ca0baa8096c0684000e073b03d98379412a2022700bc80604123e0217004782eac0e6a079b039883372025706f1086281c3c025e008f0091c059411ad010f840c81f1400020e2b07a381ef40f7e07c300d08001c0de6071d07f080314088a0de50081c05e4030202c48062c10ac07420d4f05aa811bc08e608f702028285c0a7e08090197402ce0f7a072303df80684000e022100b4805f400820bab07f083f640e76012f03d98379411ae0173010b8079403060b55048b81bda00ab042b01d083c24058e02d7016580b5403420789007681d6c0ef600010118802cc10fa043d0463811bc07f60055005e8092c09fe024d047b8145c18b60f0b0064401560eb601a101d0810ac05960231016a82f4c05ae08c7021e821f41e1202c700768001c000200c500b480bf41756005503f48212c0a1e08fb02678032419460917028b8302c06be0363041d8204c1bf20ed10362403261dbe0d56802ac353c1e12089b079380cb418b60055064e402ce085603a106a78001c0ef60001005981fbc0f8e089b01968316c0a7e00c780e9838a20167075b00d080e840856023106a783c240f1200ed000381dec000200b3005e8092c09fe00c700648226c10060801072d403261a9e000703bd80cb418b6053f00e983c2c193e0d3a8063c06840de60d57039d804bc0f660fb1076f83cdc0356095e8059c06840442016900be80bf417560d3b039d804bc0f66090700b98235c042e01e5004ec060c16aa0473001fc37fc0dfd000d800580b1c05ae02cb016a806840f1200ed000a8001c0ef6000102f9819440d92070502f8818cc0e0e0709021580e841946003f01a180d04067a033f0763833ac01660723058680034018d) (ReplayFast.packedGroup 3 0xa6c8017c0684025e07b300178327a01870007006180104033a0fd88030c1ef40342075b000381bcc1fc2012f03d98327c0082002f8095830da001f034101a180e84085602c7016b80b2c05aa01a103c4803b40eb6000703bd800041e1a00c9065180184005e05cb03008357c087a0e5302f78003c028a0137872c82bd2005f0001021580e84068601a103ad80d041e1a00c9003080cfc067a00070036810f41ca600c10063800bc0f9205c907a4829ac136201d300078348c1e65002f821e80cfc067a034101a180e84085601a103ad800041136089f047b823ec04960829041a8211c017a0d510482800bc0662012d080f804dc1fca07cf01e5813d40a4e0b99010781292026f0c4302ad8368c11ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44d0388400f609f608f7023d811fc142d000783e281c8c0f7e07c103e180cfc067a034101a180e84085602c7016b80b2c03420789007681d6c000e077b000080184194600c3001781bc41fb2089f00958092c099e04c7005e802fc1c560b9f001e82ef4106a073f0412814441b9e089d004a8288c011e0077034c404ae09fe08f7026f82274173e) (ReplayFast.packedGroup 0 0x95827e813a409ce0eb703534023e0e760c9f01ed80144038e0d85003bc1bfc00c3))))
def a22 : List (Nat × Nat) := [(3,0x3e41c20cc06402d01520a104c821410207803881a00aa04902080d4052011), (6,0x7083201800b4054826411007803881a00a804902080d4052011), (7,0x3e41e00e106402d01520a104c822010808103881a00aa04902080d4052011), (23,0x2680cc06402d0120071034015409a04901e00e006a0300120080022008), (30,0x8003f41f20f406e03601840b8054828813c09c04902280f8078), (31,0x1c20df06701f80ac04e), (34,0x11802c015c07002000c8050010007), (42,0x3e41e00e106402d01520a004c822010207803881a00aa04902080d4052011), (48,0x1fc0e106f833c0fc056), (54,0xfc04502100f8004), (59,0x1fc0e106f81f80ac04e), (71,0x10007f03841b80cd064031413209003f01a00c005502801340920300100044010007), (74,0x2000fe07c83a01ce0d805c027812e09204301f80f0007), (78,0x4001c20dc06c02800fc06f0300158096047), (89,0xfd0708374198090036014009a0440180080022008), (96,0x19c09e04e021009c004), (98,0x8003f41f20f407803981c80e106e03301900c2054828814009c04c822811007c0300140052011), (99,0x26a0f0070832014209903881a00aa04f02480c0022008), (100,0x7f02100fc004), (129,0xa683200d005502801240700300148090010007), (135,0x2680b403a01740b205501e00e006a024), (145,0x9483200d00570280124088008), (149,0x10007f83f41f40f907a03981c20d806102e014409e04902280f8078), (150,0xfd07d03e41ea0e606f03701b60d4066832015209904b82481180870420154092029), (154,0x9483200d0055028012408c008), (155,0x32012006802a8140092046010004401c008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2267 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2267 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2267 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2267 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2267 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2267 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 26, outRef (384+i.val) < 2267 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 410) : outRef (i) < 2267 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 410 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 410 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 410 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 410 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 410 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 410 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 410 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 410 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 410 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 410 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 410 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 410 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 410 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 410 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 410 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 410 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 410 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 410 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 410 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 410 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 410 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 410 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 410 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 410 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 410 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 410 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 410 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 410 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 410 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 410 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 410 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 410 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 410 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 410 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 410 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 27, newAt (2240+i.val) < 410 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2267) : newAt (i) < 410 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8737
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8737 < 410 := by omega
    have rr := routeEq (i-8737) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8737+(i-8737) by omega]
    change Replay.Sat f (wantedMask (i-8737))
    rw [ne]
    exact good _
