import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1889b9d0ba02e90ba82fd0bc47e407901e2077c1dc218085f07681d907601d71f7c7fd03b00e5038c0df1f8c7e21f800de03740dc1f74683086c21e089040b08e867b19ac37911d84e613844de0dd447213b450a06e81b813a04e513904dc06d01b106bc1ad0dd80a902a00a7029819e else 0x24b4957399c94d2f30bcb249cef825509532f949293bdcef62548e5c252cbc76f3dbb46e84b3320e482220a4dd56e807901e707f81fdcdd16f05bb26e7c49f1280b20128c4ab1421bb16e783110c5c3180c80b5907bc1ee07ac1ea2d20a991a0466e189c626189463d18f062118fc63e) else (if page < 3 then 0x489521347d0346433c3490d5c3960e5520c0e511f147b50f043bd0e844a912944950e244b01fd07ec1fa07e112607d911f43c810f04310f7042c10a04250ee04210e7041d0e56fa1bd06e88d6b28aca182704d2d2748f102750d1a2740efa345cff6349cf0e3c149d33464ef9256092e else (if page < 4 then 0x1efc7c44fe53e620008064e8539e4e747671d787311cbc72e47bc74b1d2871f47751dc1d593431c9d1e947a12dc4b6d1d97015bfc6f4dbc76ee1ba512f84cd132451c144451b495851a1465255143dbfb6fc9bea6f19bb76e9044c11944581211253493924d4931bf16fa5bc56ed9ba3 else 0x271935427609da4d293494d3d44b52a9353275d35051313484d3944a264d2f44ba12e752392f326952ee4fdd3f24b912ed4fbc96b25a920725d8975259d1f84f9d1f625a1200512544847fd3e047d53df704dc076ff9beb6ee9447211084621f13a37019be26f51bb96e993eb43587cc))) else (if page < 7 then (if page < 6 then 0x7039c097001bf66fb1be56f59bca6ef1ba93684db93694db436a0dc055dd573353935d3500d4d4d70d3f56c8d4c4d6cd47352935a55e8c2b30a8c5a488cc28487921d5558c29488121f5585c187051c0d7021bff6f55bc96eedba829cd36c29d0a7d29e0a75523caa55180aa7521dbf0 else 0x7095c237081c1b702dbcc6eacfbf3ee0fb6525cfcb5250f9b51e55935941c22707dc1a7059c0f7029c016fddbed6f99bd76f2dbbd6ea94593d80f5e3d60f5c3d64f723ddd5823dc4f233cc4f223cc0f213ca544f59e8f2c514d4513840e7e3a5940c39f56633a3d4055935c1e7065c15) else (if page < 8 then 0x5fe17f761985da176c5de1e0477d63a05231489842148584060fc52614958fe63f18fb148183d60f1028426d536420953a424152e58ed09454c953758b954058f909654cd6d654e163054f16365b4dc267091c217045c0c6fe5bee6f65bbe6eb14a03f6cfda3f5cfff400100452bd001 else (if page < 9 then 0x31fda0d68319fe6838b6e2db4b6c6160b71683d8572dc1a0b6159a0a2a0ca872a18aae2ac0aac646191a65cd9156471977645998061c08e123888e323c08e8262c98a65f89872615949652195e651194361288826581849612195d6571847652881820508135ff17fa205d94b20497f9 else 0x6b2dac64439107443580a44318096b3110b6021ac86b1cfe23f84fdf66ad00e66b5a4a6931a843d88f653e04f7b6610f82661da216624f7f688998269c19856880ed265a19676598e423940e43391cde66999a653378cfc3380ceb354cd4f641cd5268499062e68b9b2e75a1d3201a10)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x6495aea6ba5b056b99b1c4c993274cd132f4ca591264399116441afd6431ade6b758e74ab12bd4ac92ff6b352664995afb6be9aeb62011ae46bd1b546c523348c9241490123f48bd23b48e92396b29ac948c123e48f523c6b692386b11ac36b6d1434509141617d85e451185d6b65ad8 else 0x5275b396c29b386d3db0c516d469663946b665146e6635af3662daf06641aef51b598c6bc99926bc5aee510d43450d543a65b1ae04f653cc4f493cd4f4541665559586551414655d417654d9566b45b2e4eadb2d4de192d4e39393649d3926499aed64a99296c259246ba1ae764adb15) else (if page < 13 then 0x6c85b1d6dc9b1f6df956e5621a28689da2c6be1a2568a9af568a5af468980006bdda2b6bd99c254a9518548551e547551a551154167299c66d219cb5525b496c994a352d14b766c9b186c694ba66d94b666c5b1b52e19b36d01b176c654825215483527149e6c2d49f668d49b6679b0e else (if page < 14 then 0x5b256c45b1d6c65b716e26a456e06a496e16a4db786e5167d5a05a896a2da8759f9a885a09a8e6d15b756d0db8e595966959b166b59b9a7759b5a7669f1b3c6db5a7b69e9b3b6e31a5d588961a587d61c590564759156495919b776e095a256ed5c1694db1e6945a576c81a525715a58 else 0x54b1b5b6d55b4651193de4e6db226c4db0444710716a9cf6769fda6e3404bb22d14a88241195b6505913136188470ad7b55ee5b605eddb616d8db885ee1b626d91b896d95b8a6e59aa65e9179e5e7579c6d79b856ab97625d7d75c5d79aa06d61b595bb9a9a6a71b546e05b906a3d6cf))) else (if page < 17 then (if page < 16 then 0x2a78a8c2a2497125c096f25b896d25a4966256894f252894324d486a200c7f51fb876f1da47521d147441d0c7421d0473f1cf873b1ce87391ce07371cc87281c9871e1c546fe1be06d11b306b91a4863a18dc62e18706191860517145451413e97b06e65b986e55674596962d569db76 else 0x3834e0b3804e5337e8df437a8cae328cb782dd10662b94e4e2b888a4227904438f90430fd8e3a0fcd22a48a5228486d2194859214480d202478d1e047411ce4734ffd3ff0f6d39c4e703770d463514d3b34e8d383480c3430ccc3230c4c2f3090c233084c1f3078bd22f00bb62d98a9f) else (if page < 18 then 0x120cb1c11f8b19370448236f0c9811fcc932c58c993234c8a2c740fc03e8b1303e4b101fa09dd121c47d02ec47802e01dd06ec1b706d41a3068419f066c0fb03980ae02b00aa08041160191c4b7129c4740d503240bd02d40a9026408901f406906d4048ea438b8e2b38a4e163850e11 else (if page < 19 then 0x658d95063b5999665d94e62819b566b99a2666d8ee5fd17f263b18ea5fc185a613584b610d84160f97fd5fcd7f15f9d7bd61718555f38de14ea8ddf59392fa4be5598556158f59453a74e9925939acfc52688f953e50ddb3768f931bd8dbd2ef869a343c6ca2ecd59c3f38dc31218fcc else 0x69b1b326e35b8b6c49b0f6c45b836da9b7c68fdb026dfda176869ae46865ae36dcda186dc1ad467a1b746d99b016bf9b006d41aff6cc1a74648da1f6481921686d8e163d98f2681d8ef6815a6063c5a5e68118f068f5a0368e1a3b68dd805600da026009a00641190364019a86699901))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xcbc2924b396bc0d498b95b2147d40c4faa409d1ec407988854204854cf84c34ab8a6229b0c5c295188711bce3c58ad8863e8046967b99db141d9d540845e7099534b0a8446136898893cf03272444f4c62e07b4629da2d29c0a6956c0a7a3bc848f2b14a3019656130ca8e5e4b4da6d else 0x2e1421c5e8d30f2544e4954a13ca2e8d5fa50ed3312e24dab35b05df58a14f01ba1c4557dd4d3546444d0d296233e7c948104561139219e54aec2f3434957b5d84ba253c87125401629605cb902e305e162297585da18f80c08ba72e608ee0bb187f54711c729248786054d7d178032e) else (if page < 23 then 0x1f807001bc07a01ed11b4378f3a3f0cdce5174b0d565c22c26f0adb010812741c106f3e48f9137ace5639550bb42e547351d1c487119c447101c3f70f1c3b70ddc3570bdc2d4e582b006fc0bf3ca02f444444b74fc469f55c16604cb4b751f250d543512df22341c02e54f421c84f41 else (if page < 24 then 0x34788e74bb17cf33599ec32b485923e52eb39859fc2e58ce167914365d7582d2304825129c5f92c5d898466cf1c4d48ecf5d6971938ece0c43b4ac92b1cb382ce8b0810dc15d058415a054815b056415c055815505801570550153057815f01e407601b807701d407201d007101f0073 else 0x32f56275f90f8758108f661f87a03ed15e710ac452606d7d957fcfcf37bc4503d2c8c35f8d74214d518440e4b773f5102522e99de2e797d817ed61e5fd4e515f448c51308dbe586d6e950a17b126f541d5f59a314f4181d114d8a34604a5b17499fd1ed99ea2e5c57957a19eb16a19e1))) else (if page < 27 then (if page < 26 then 0x46dc2175820d7e2eacb9c57a48fe0ec1514618cb8b54ec36d0bd836f67403d927281b92cf08105e6cd033a0ce77367c8bb4dc954d0978a76448869d0cb4ed618a081e6ae527660a8fb95ac56b238ccb766be4f7d3dd8f7e14b8e9717e134c60388da39a59ef3b6d60914dc5fd3bb5618 else 0x33bce4454988b74f84f471c5036e5cf4cf050ac45b15187232ea0b9f5f70ecb3338e641bfc48b09319da03fcbaa637551135e8d8258495724c4cb2a26c45d05de05d116f890002481ab41e4e865b346c6605023239512f70dc80c55a1d7d7248828b0d68a5c38dd7db46740864a805f5) else (if page < 28 then 0x5d9c70008bc0d9462d6b5073cd950850ee9317c33f02092cf4ac0a2554541944ae8e45541814610b00894d5c5cc0c78a4846c94374a601f50358921463836b29c88ef5d4c1de03bc0ed021d7ed5cf82a20bf03a82e20f0638c435c2ea58975f699f161e169667c0a2803a80da5ac0ced else (if page < 29 then 0x6758b565ab56a052456c554fcd8739759c12d0c28d5f4c658135841449fc40f5aa0ed569d4ffa17ccd9c63d587b4ad022201ac2130bd42370dc12c354050991b38751463c2fe36d917c5fb02b623493da03b831d0bb51d75ae82f26184088585c06817b42ee46e430134f91b32338793 else 0x23e96ab16ec8fd34604da5f9872542618be52592c214e4fc03fd1a4435d87ca47206e14b114185decf5d321d5fe5cdc6ec547d5204efc2dd5435503175033e5aa890929592be1b786f05df974935d425f541cd0c3d6d5121bb867111a95022ca56a9542948860ac9e02cc5666282c353)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x48cd8052b4d9e2eb44b112c976b40dc2db1b4c1d1034823f583d87234bc164341c2b508742ae131138b406048d4acc0974804a224c386ef27f80b60b29373350d9cd1b2412564c43cf0f383cb0f283c90f203c70f103b50ef404a0a302c80e8044653f43ae3cf49c003f899e6098460 else 0x3474eec5ce14f75ce95ed44dc6644a114db57810b86195a6f61b06630974d0d4dc0a5819bc72265d00c32e3913944e04e263dd823577c0902aec25105447133a8c8b653e0e841928ba5147c45d07486354b4141f09140c464e86575f5474e126589012318623ae84163f441a7197d338) else (if page < 33 then 0x23e122b02046723bb8d640b800c80b3ca0a38a008403443384688a3e0ef06772ced01534b82be11c08c718c532560a582520fd5fd2555024407103c024c2ad0b402735c68b283c48f0805b02de20cca4101fcd6546790304c1130a21d918550e13ad54a4d621b3c6f13b9cd164840b86 else (if page < 34 then 0x34280c216641c33f043ab1188f880a8c1ff0fa157f0ae40d5091c20508e0efc1704fc80e7c0f329a05d503d04b912e8c8917a0b2115b056d1ef05ec00f07bb17a8b2f25704b312b8d123f70d152c945ef17c02ce35654f6118d74061a8f1f0f88d3c1bd17852c98d1c1a4089c10b84bb else 0x1a3d1b03ee883e4ccc06a24752c95f50df802c899a18901be537809c607c0e40ed8e0428cc5422e5127d5f797c45b4879502558273839412369014c385cd5604457cb23345604dd448004500b01ec80c120ac4cb131c3a303a4dfe0efce3035247c52ec54ef10b53c936fc44f57f03a1))) else (if page < 37 then (if page < 36 then 0xf04ccf10ec24f01986df226cdf25af8df9256d63938146f9339409f2eecd91469c0f009202202e097dd0b3017f1f6120f380c80c2df8253157cdfc19807b50afd4312cb4691085420c3ae4a34126d1d6619166252357c528f18832ec0b873498fd8209828e6204d5f3a486f71e44e5f else 0x74e9d3c74edd7a73e168653242c40eb414b4a6c34e0aa87cd3bccee505bc5bc41b901b3bbc31609e47ea32ad62a57e44db3820e091be81b038942465a5c39b57e1186544c04d03380d069f43e14698daa36b87da5e5568422f164058e9a5a337127936b14c60938f1b62080e20a20d54) else (if page < 38 then 0x7f161597f65fbd817e1d985e617685e20dc859215d866e12980d6032828609f87961f38271fe080b61348119ffa812207b85220097e2dee77ea9f4a7d1df657e61f92791de9e7ad5ed87af9ec57895e4f77d5db6776de457af5eb67b6de7776c1d3f7401d3671c1c9672e1d9b72e9c78 else (if page < 39 then 0x8b2620c8aaa34588e23498942243891e3598cde23d8b922b08c1635589861ab868a05a81261ce8726113805e101865a12384921ae8349fb787c21bb849a1b2817a13a8695ffb844210d81be1b382ea121833207783860598556066809615483061a986fe0b982f61ee876a0ad831a180 else 0x8dca28289de2c08a922bf89da2338a1220f89e225b8bfa24189e62c1890226789f62a68d3e22f8a0227f8c0e2818a0e25a8d9a2da8c0636489fa2c78a6e23489ce22c))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x72da21614f0670890a20a92d928a1e215f04e1970aa04228b0112920d802f03409906213a0912890d300419d2181291f221702316d0650661360380d71591090201c60220d606a13810e25c0290792080871b829b23d28301624702c0ac000 else (if page < 2 then 0x2e2971d719b2910fa0df1c20210ba2520f30821bc1491d21d40ab15e11a1a52680540530512b00900e40ee02502d0b01ad10c0bf05814004606c07016115c1520ec0de0680d10b60570ff2601c523a01910607a19500e0e30f100f196031072 else 0x7508d1db0f016716c01817101514211d1801ca09f0fd06408c0479e60600921441130b814e2710cf0450a00e80e90f20e50361370dd0e002a20512403b03f0c10ae14701b27f1460bd20418a19a08f1841551330d416907815126e0c41161e6)) else (if page < 5 then (if page < 4 then 0x14b02400800505904a08b20106b1af1c803e04c04b0b513215b05c0770b405e20f0501411121432a811b07f11f06f13003d0c60611941c905b0ef12a1b312c18c2130f711010512e0271c413f0ce1000410930eb0e20300fb03902600a00610b else 0x330761d81820a61770730cb1861731720db11417813513109d16402b0ed09b00918318701d13c08a23514d17a07e05d10207b1a000d0031dc0c727e05a14c09e19c07105510f0d010311e0170b20a70f414801000b16f1e802814a01f00c032) else (if page < 6 then 0x8027a0880a115a18903a2a62a50dc12b1aa0af0960e103701c0c31cf07405f1c00ea04918123f0141b41982a21f81191111170be1451a316e00108e01309a0d50fe12107d2be0da2c701210110d1151340e70c80c901e10a15606e06d2a0209 else 0x4d1e10f910403c13e08119e0021ac0a31a41071621630522701ff0b71cc15415304f1571601501900440fc1702ad07c0560c50b315828e1b001a0481851230c217f1b11ef0690f81082d71280630351272dc0b10ad)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4b3d1bfb44bde58818b827b082a9fc0082c6159fcc20296a68190467b0cc4fe0e848ee148151a4f6f4964894b9868116f65abd385d082191a390183b0a54fd1fb05f8238dec2b200 else 0x71c86a5998f120168576cf97f6c9c902265870d0e84597b84314521d86836b0c28a1baacb5bae40ee6d45df65c27e622469346a4cee9d10cf70f3793ead19157169499ddc8c195b9) else (if page < 3 then 0x2ed751fb9dc9db72a8d3141e2eccb4330260b9a530001370c471b985cef73b9d70e6f8a3594565fb995d5853b9dcdcb73b964aac4c6545d617caf7cc94757d04ee773b9dc9cf657f else (if page < 4 then 0x27551639c629eb6d8969ee7730a3a28088bc6c98e5854645a542a2a4ee53e6422b1ee29b3c94d39769a543722c0b846aa87126e4a31052b3373b99c6e68f488cb7b2e82b76392bb9 else 0x66ecf7326dc89f720f4e866634a443c260e0dcb4372d6bab604186c1ee77298c7ee6a7b9714396bb9721b2c1b9af206973354b9ebed28883a985e605142b88d6125a3b587c7e9acb))) else (if page < 7 then (if page < 6 then 0xc6ee773b9dcc8b73329d6e773b99b4d5719b8356838badcee50db95dee7732ed56acafa01a1b7725677dec2d95d0d1113a4d1955099f1e29e47167fc0ce30949a42b8aa732d9d05b else 0xdcee77272dcee77208dcee773646bee719937b6e4bfafdcdd373b9dcee4d7adadee7731ddcec445143e2337363191088edcdcee7739edcee772d5dca36f5b9944df208a94cf2ceb4) else (if page < 8 then 0xd3ee773b9dcee77361dcee773b9dc87f73b9c5ee773b9dcee77305dca0373b9dc8d76fb9dcee7731a5eee7733d3eee7726fdc9c373b9b6ee773a5dcacdb6f5dc84c98cedc9e3736a else (if page < 9 then 0xb36e40db9dc92f73b9dcee649b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee772210f0f773b96a6e773b9756e773b9dcee6800adcee5328edcee5f1b9 else 0x48c6373b9dcdfb73b9dcee773b9dcee54da8dca0f73b9dcee7726adcee773b9dcee7724ddcee7720ddcee773b9dcee773b9dc9d773b9dcee773b9dcee773b901ee773b9dcee773b9)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xdcd4773b9dcee773b9dcee773b9dcee77266dcee735b9dcee772e5dcde2efb9dcd8b7341dcee773b903ee773b93f6e773b9dc8b4f7b9dce5373b9178d84bb9dcee773b902ee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee77382dc8f86fb9c3ee773b9dcee773b9dcee773b9dcee773b9a7ee773b9dcee773b9) else (if page < 13 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else (if page < 14 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))) else (if page < 17 then (if page < 16 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9) else (if page < 18 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else (if page < 19 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9) else (if page < 23 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else (if page < 24 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))) else (if page < 27 then (if page < 26 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9) else (if page < 28 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else (if page < 29 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9) else (if page < 33 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else (if page < 34 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))) else (if page < 37 then (if page < 36 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9) else (if page < 38 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else (if page < 39 then 0xdcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9 else 0x1b9dcab773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8403e019008c642231802c00e004001900b00500111804c016004001900b00500111804c016007001900b00500111804c016007002000c80580111804c016007002000c80500113205900c80565c0ae017003cb80dc02e007ae03700b801eb807c02e0079701b806402f5c06e01900bcb806402e007ae01900b801f700c805c00ff00c805c00fc80d40320159502a80d402b2a05500a80165406a015002d501a805400ba807402a0059502a806402b2a03500c8056a80d40320159500c805400b54032015002ea01900a8016a8074032015a104880840231002800c004001100700300111004800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803001122051010804644062021008d1010804401322021008803644062011007c8808402200fc4042011007c201100780264402200f006c8823c02200f8f02780bc01f1e02f007801e780bc01e0078f027804401f1e02f008803e780bc02200fbc03e011007c7804401e0079e011007801ef008803c00ff008803c00f0806402200989008802400b24022009002d201100480172011004801648044012007,0xd8c0d5f0d490ce50c810c1d0bb90b550b260af70ac80a9a0a6c0a3d0a0f09e009b209850959092c08fd08ce089f08710844081507e607b80789075b072e070006d1066d060905a5054104dd04ae047f0451042203f303c40397036a033b030c02dd02ae02800251022201f401c70198016a013d011100e400b50087005a002e0000) else (0x3c80e4052019f204101c8066e40f203901af901c80d40337203901a80a7c80e406a029e406a02900cdc81e4072037b901c80dc033e407203700cf901c80dc053c80dc052019b902080e406fe408203901bc101c80dc033e407203701af203701a8067901b80d405337097cdc23337088cd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b7e03901b80ce6a1119a02d00e803c01a80c80480149a02d00e803c01c00d4048014ea03901a8057a80d4066015e603701a80ce5e1299784665e1119701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc04c00ede03f017803e521199484465006801c00c00520260120022500a801c00c00520260120022500a803400c00520260120022500a803400e00600290120022a414e029013d380dc04e007dc05e027003ee029013801ef014809c00fb80bc052027a1030810404342061010804708104042011a1010806402384042019008c101080640238404201d008c1010807402308074032011c202100f80460808403e011,0xdd20da40d760d470d190cea0cbc0c8f0c600c310c030bd50ba80b790b4b0b1d0aef0ac20a950a7f0a690a5309ef098b092708c308960880081c07b8078a075c072e0718070206ec0688062405c0055c04f804ca04b4049e043a03d60372030e02df02b002830256022901fc01cd019e01700141011300e500b70089005c002e0000)) else (if page < 3 then (0x3a4192069024ec83240b2049d106481440934803401600a004902301100114806401a00b005002481180894806401a00a004902301100114806401a00b00500248110011920690248027240b2049004e481a40b2049c90288124013920690288127240b2051024e481a4092045c902c812408b920510248117240d2049023e48164092047c9028812408f9204902381172418e049023e3815c08e007ae04f023801f1c092047003d7024811c00f9c0ae049023cf024811c00f5c09e049023e48314092045c502a811400b8a04d0228017140aa04d022d5026811400b8a04902280172812408a005c502a812408b54092045002e281340920459a0490228016a8134092045a084de8212fa08446800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407803801800827c0be03f010007e03a01b007afc0fe03f017ff01f80bc03f7e07f01f80dff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b01bfe03b01b80befc0fe04101fff02080fc05f7e04101f80dff810407e0378203f01b807e080fc06e02f8203f01d80dee40f203900cdc80e4052019,0xd060cd70ca80c790c150bb10b4d0ae90aba0a8b0a5c0a2d09fe09cf09a009710942091308e408b508860857082807fa07cb079d076f0741071306e406b506860657062905fa05cc059d056f0540051204e404ce04b804a2043e03da0376031202e302b502860258022a01fd01cf01a201730145011600e800ba008c005e002f0000) else (if page < 4 then (0x15406a01d00b005502901100295406a01d00b805802a8110029aa07502e8157540ba05902ad5029811402b740aa05300af502c81540a7cc0ae055029db02b81540a7a20710288047881840a2011d10288124023c40a2049008e10288124023c40c2051024f10288134023840a204d008d10268124023c40a204d024e10288134093c40a204f008f1030814409f4409e049008f1028813c093840a204f024f1028813c09b840a204f026d102781340934f0a6d3c2934f097d3c2534f08cd3c2234e06701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dbc0be04f007ef027811c01f9e04f025803f3c0de04f025ef027812c01f7c09e04b007ef02f813c0973c096047007d342934d0a0d3426f4d094d342334d088d3019806c028013409404400653019806c02e014009a04a00653019806c02e014009a04400666813409600dcd06581340979604f026812f5813c09a04bb604f026812e92141a484de92129a4846692111,0xba10b3d0ad90aaa0a7b0a4d0a1f09f109c3099509660938090908db08ad087f0851082307f507c70799076b073d070f06e106b3068506570629061305fd05e705d105bb05a5054104dd0479044b041d03ee03bf039103630335030702f102db02c502af02990283021f01bb0157012800f900ca009c006e00580042002c00160000) else (0x5781bc07e030017c0b404e00f6f81fc0be04ffe05f027807ff817c0ae01fdf02f815c09ffc0be057027ff02f816c09ffc0be05b02bef81fc0c205fdf030817c09f840be04f00fff030817c09ffc0c205f02be102f815c09f840be05b027e102f816c0af5c06e01f00c005d02d0150039ba07d02e8137740ba055026fd02e815409bba07d0308177740c205d026e102e813403bf40c205d026ee81840ba055fa06102e8157081740aa04dc205d02d8137081740b6055f2059024806708164092019f206102c8127640b205500cf902c8154033640aa04900cf902c8154093e40c205902ae102c8154093640ae04900cf902c815c093b206102c815fc81840b2057c205902b8127c81640ae055b205702a8127081640ae055ab8556ae14dab8526ae137ab84670817c0b2057ab03580ec05802b814808c016ab03580ec05e02c015c08c016be057029805fb817c0ae053aa8536aa135aa84beaa119aa8447c81d40b2055aa03500e805c02c01540a4044aa03500e805c02c01540a4014,0xbdf0b7b0b4c0b1e0af00ac10a930a650a370a0809d909ab097d094f092108f308c508610832080307d507a607770749071b06ec06be069006620634060605d805aa057b054d051f04f104c3049504670439040a03dc03ae038003520324030e02f802e202cc02b60288022401c001920164014e01380122010c00f600c800640000)))) else (if page < 7 then (if page < 6 then (0x5c429f710a6dc4293710a0dc426f7109adc425f71094dc423371088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187881c40d2031f103881bc0d3c40de06d034f781fc0de02fef03f81bc09ffc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03380bf881bc0d602fe206f035813e040f2071034f90348124053c40d2049014f903881a4053e40e2069024e90328124053e40d2065024f10348194093e40e2069032e90338124053e40d2067024f1034819c093e40e2069033d842af610aad8429f610a6d8429361097d842536108cd842236004001840bc05c02c01400416007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c20810308176040c205d010f081840ba05981030817c0430206102f8176be13f,0xbff0be90bd30bbd0ba70b910b7b0b650b4f0b390b230abf0a5b09f70993092f090008d108a308740845081707e807b9078b075c072e070006d206a406760647061905eb05bd058f05610533050504d704a9047b044d041f040903f303dd03c703b1039b0385036f035902f50291022d01c90165010100d200a30074004500160000) else (0x17d0bcdf42e37d0b0df42af7d0a6df42537d088df01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7e82040fa05d8103e817407b0207d03a8177f81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212fbc84a6f2119bc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206901cfc82040f2039f903c81d40d3e40ea06901cfb81dc0ae037f703f81dc06ffc0ee05701bfb81e40ee037f207702b80dfc81dc0ce037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bf903b81cc0af7407a01f00ea0720320150069f40ea05501afa81e40ea035f503c81d40abe40ea05501afa81f40f2075fa07903a80d7e81e40ea055fa07903a81cee2161b8855ee2155,0xb690b530b3d0b270b110afb0ae50acf0a6b0a0709a309740945091608e808ba088c085e08480832081c080607f007da07c407ae07980782076c07560740072a06c6066205fe059a053604d204a304740445041703e803b9038b035c032e030002d202a302750247021901b501870158012900fb00cc009e00700042002c00160000)) else (if page < 8 then (0x2d4132095042ce826412a085d0058028012208e0460222c01400910470230110010d0058024411c08c0440043401600a00488230110010d105082440234209104780468412208f046e7823c10e00faf047821c01f9e0af047821e7c11e087007e7827c11e087af04f823c10f9e091047803ebc12208f007e782bc12208fcf04f824411f5e09f048823e4411e087007e7824411e087af048823c10f8008002040fc07c03c01800810104081c40830104081c40c30207103081060208103c8186040f2071020c081e40e20618082040fa0718103e81c40830207d0388186040fa079030c081f40f20718082040fe0618082040fe0718103f81c40830207f03881860208103f81e6040fe079030c081fc0f20718103f81f40c30207f03e81c6040fe07d03cdfc2f37f0b8dfc2c37f0a7dfc29b7f0a0dfc26f7f097dfc2337f088df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81d80dc05e01f7f037817c07ffc0f605f01fff03d81bc07ffc0f606f02fc081fc0be03f,0xc6e0c3f0c100bba0b640b0e0ab80a890a5a0a2b09fc09cd099e096f0940091108e208b308840855082607f707c807990735070506d506a606760647061805e805b9058a055b052c04fc04cc049d046e043e040f03e003b103820353033d0327031102fb02e502cf02b902a3028d0277021301af014b00e700b9008b005d002f0000) else (if page < 9 then (0x5882a414e029e905882a414f720b1054829ee41520a7052dc82dc1520a7b7053821c04f5e0a7043809ea414e087013f382a414e087b7054829c04fce0b7054829edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053e0028413c09c04c0240041c00c0050827813809801070030014209e04e0240041c20a1048808784142099010d08264122021e10508264123c20a104e82478414209d04cd08274132091e1050827c123c20a104f82668413e099048f08364142099d805c028013209604a0222e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033720a104c8067641720a104cec826412a019a104c8254033b20a104c8256e414209904adc8284132097d904c825c12b7209904b8256dc13e097043db826412e017d705b826412fae09904b821edc132097043eb827c132097b704f826412f3e09904b821ee416a09904aea82d412a015d504a821402b6a09504280575416a095042ea827412a085d504c825402baa0b504c82566412a08500aea826412a085,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f09d90983092d08fe08cf08a008710842081307e407b507860757072806d2067c062605d0057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6c83541920c5d1066832418baa0cd06281172418a085022f2832418a045e5064831410baa0c90628117541920c5042f283541920c5cd064831408b9a0c906282179419a0c9062ea83341920c5fe06002fc1740b605700fbf81800bf05d02d813c03efe06002fc16c0ae04f00fbfc17e0af04fff82fc16e03fff05f82dc13ffe0bf05b82bffc17e0bb057ff82fc1760b7c005c82d81680a804c00e3e01800b905b02d0130038f905c82a4073720a904c80e7e41720a904cfc82e416a039f905c82d4133f20b905a82a7e41720b704cdc82dc152039f905c82dc153720b70548267e41720b705adc82dc16a099b905b82d41537c0b805b82c814c09601b7b82dc14e097bf05b829c12f6e0b3053825ef01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d3cc16a0b3019f982ec16a0b3f305b82d41677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805dde0af05380bebc14e08f017f782bc14e08fbf057829c05fde0bf057829efc15e0a7047dc02c01520a60520220051d00b005482981480880147402e01600a90520220051d20b905882a6e41520a7014f482e41520a7,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40b9e0b480af20ac30a940a650a360a0709d80982092c08fd08ce089f08700841081207e307b407850756072706f806c906730644061505e60590053a04e4048e045f0430040103ab035502ff02a9027a024b021c01ed01be018f013900e3008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x34419e0c9048f8834419e0c9e1068833c193c20d106783374419e0cd064ff83bc1be0cfde068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc1be0cf047f7833c18e08fef067832c11fbe0cf065823fbc1be0cf065e7832c18e08fef067832c18fbe0cf065831fb01b80d0066832818808cec06803341940c40460133b01b80d0066832811804cec06e034019a0c404601337419a0cb026ee83341960c5eb067832c097b60cf065812fac19e0cd065ed833c19a0cbe106c8344193d00d8068032418c0c40447403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024748324112049d90648224093d20d90648127a41a20c9024ec8344192049c90628224093d20c90628127641920c5024e8832418a049e9068832418bb20d106483172418e089024f4832418e049d9064831c093a20c90638127a41a20c9063e4831c18a049d9064831c18ba20c90638317641ae0c9063eb831c10e047cf063821c08f920c7043811f9c1920c7043eb832418e087cf064831c08f9e0c9063821f9c19e0c9063eb833c1920c7,0xde20db30d840d550d260cf70cc80c720c1c0bc60b700b1a0aeb0abc0a8d0a5e0a2f0a0009d109a2094c08f608a0084a081b07ec07bd078e075f0730070106ab065505ff05a90553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c20dd06a8177f41c20dd06af083741aa0cdfd06e836c1abfa0e106e836f841ba0db066fc03801b20d606a02600b1b20c904c8167e41b20c904cf08364132059f90708364133c20d90648167841b20c904cfc83841b20c9d906a8324133f20d906a8327841b20d504cf083641aa0c9d906b83240b3b20d70648267e41b20d7064f083641ae099e106c835c193b20d706a8327d81bc0d806b834818c056de06c035c1a40c604b015bd81b00d7069031812c056f606f03601ae0c604b015b5c1a60c704bef835c1a60c7f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153d41aa0c502afa835418a095f506e835412bba0d50628257641aa09502aee83641aa095f506a834c0abaa0d30628257741aa0d304aee83541a60c5f306d83541a7ae0d5069814fcc1ae0d5069f803801a20ce06602400a1e20e1068824744192091028f88344192051f10688324123c20d10648147841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066e88334192091f10688334193c20d10668327841a20cf048f883841a20cf,0xd6d0d3e0d0f0ce00cb10c820c530bfd0bce0b9f0b700b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08de0888083207dc07860757072806d2067c062605d0057a054b051c04ed04be048f04600431040203d303a403750346031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 13 then (0x7f83c41de0cff1077839c19ffe0f1077839fc41de0eb067ff83c41de0ebf807803a41cc0e406401a3a41920a9034fc83a41920a9f10748324153f20f107482a7e41e20e9064f483941920a9f90748394153f20e90728327c41d20e5054f883a41ca0c9e90738324153f20e907382a7e41d20e7064f883a41ce0a9f1074839c1930007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107082840c3c20d10508186020e106e8287841ba0d1050c041c20dd06cc041c20df050f0837c1b20618083841be0d9e106f83741a3c00df06d035819c09e02f6f833c13e05fff06f833c0bffe0df067827ffc1be0d7067ff837c1b60cfff070837c0bffe0e106f827f841be0cf02ff0837c19e09fff070837c19fc20df06b817f841be0d704fff83841be0d7e106f835c19fc20df06d833f801ba0da06a033013805cfc07003741b40cc04e0173f01ba0da06a033013805cfd06e83340bbfa0dd06a8177f41ba0d5066fe83841ba05dfd070837413bc20dd0668177841ba0cd04efe83841ba0cd,0xd9f0d700d410d120ce30cb40c5e0c2f0c000bd10ba20b730b440b150ae60ab70a880a590a2a09fb09cc099d094608ef0899084207eb0794073d070d06de06ae067f064f061f05f005c00591053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a022401ce01780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0x2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20b903cc041f20e903cc041f20e905cfc83d41d20798083e41ea0b9f907b83a40f30107c83dc173f20f707a83a6020ff07c83dfdc1ae0b703bff83dc1ae077ff07b835c16ffe0f707382dfdc1e60d705bfc83dc16e077f907b835c16ffe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f7079835ffc1f20f7079fe03d41e40e406a02d00e9ea0d505a81d7d41ca0d503afe83d416a075fd07a83540ebfa0f506a82d7e41ea0d503afc83d41aa0b5fd07c83d416bfa0f907a8357f41f20f5072fe83d41e60b5f907a83cc16bf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41d80e806802c00e1e20e906881c6020f107481c7c41da0e9038c041e20ef038f883bc1d20718083c41de0e98083c41de0edfe07783a81cc0ce05701bbbc19e0af037ff83bc19e06fff077833c15ffe0ef073833fbc1d60cf057ff83bc1d60afff07783ac19fe20ef06782bffc1e20ef037ff83c41de0af,0xd7e0d270cd10c7a0c230bf30bc30b930b640b340b050ad50aa60a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307bd078e075f0730070106d206a306740645061605e705b80589055a052b04d4047d042703d00379034a031a02eb02bb028c025c022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x1e103077c1bddd06e7641b1d702b7540a9d30297441a1cf067734199c7023704081bf05f6e4071b705b6d4169af0176a4051a70136840419900c65c12d9504a6441218f0076241110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e507183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110107883841030107c83c41030107c83c41c30107e83841030107e83c41c30107e83e41c30107e83e41e30107f83841030107f83c41c30107f83e41c30107f83e41e30107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f60f706fff83ec1ee0ef8083fc1f60bf8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f506e82f7f41f60ed06efe83ec1ea0ddfd07d82ec0f7fa0fb07582effc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d805c4001f20f607a03a01b0078,0xcc50caf0c990c830c6d0c570c410c2b0c150bff0be90bd30bbd0ba70b910b7b0b650b4f0b390b230b0d0af70ae10acb0ab50a9f0a89089108610831080107d107a107710741071106e106b106810651062105f1059a054304ec0495043e040f03e003b00359030202ac0255022601f701c80199016a013b010c00dd00ae00570000)))) else (if page < 17 then (if page < 16 then (0x78832414207102480872415e0a102480bc043920a90508124052021fd06482640fa04900cfc83241320790248067d419209903a8124033e20c904c81c4092019e106482640c204900ceb83241320570248067341920990268124033f20bf04c81e407e019c905a826409203500cf082cc1320610198067e415209903c80a4033920a904c8124052019c9054825c09202900bf8832412a07102480572415e09502480bc02b920a904a8124052015f107082440e2061008f8837412207102e8047c419a0910388134023010648244102049008fe832412207d0248047ec19209103d8124023f20c904881e4092011f706482440ee049008f883241220710248047bc1920910378124023c20c90488184092011df06482440be049008ee832412205d02480475c19209102b8124023aa0c90488154092011d306482440a6049008e7832412204f0248047341920910268124023960c9048812c092011e106282440c2045008e482e412204901c80472416609102480cc023e20af04881c405e011c9057824409202f008e482a412204901480472414e091024809c023e209904881c4032011c904c8244092019008d4826412202900c80472412e091024805c023e209504881c402a011c904a8244092015008f8832411e071024803f3419208f026812401f960c9047812c09200fc9054823c092029007c02080ff83fbfa0fcfc83e3ee076fa81d3e2070f781bbd20e8,0x1077102e0fe50f9c0f530f0a0ec10e780e2f0de60d9d0d540d0b0cc20c790c300be70b9e0b550b0c0ac30a7a0a3109e7099e0955090c08c3087a083107e8079f0756070d06c4067b063205e905a00557050e04c5047c043303ea03a10358030f02c6027d023401eb01a20159011000c700b0009a0084006e00580042002c00160000) else (0x6702d009c034cc05a0130069900b402400d30c168034b402180d30016804001a5b02d006c034c0057010005d680ae01a00bb001500400145a02a0068028c0051810300080023b405180d2d0068023c804c012003180098020006300126040b404980d300116040c0020002ed0116034b401a002ffc1e20c903f81c4093fa0f106481f40e2049f907883240f2071024fc83841920790308127c41c20c90388184093fe0dd06481fc0ba049f106e83240e205d024f8835c19207102b8127bc1ae0c9037815c093fa0cd06481f409a049f106683240e204d024fd832c19207b0258127c41960c9038812c093ae0cb064815c096049f106482fc0e204901fe9832417e05302480ffc41920b90388124073f20c905a81e4092035cb06482d409604901af8832416607102480cfc41c20af038818405ffe0d305781fc0a602ff106482bc0e2049017eb832415e05702480bfc418a0af038811405f920b9057812407202f80832415208102480a7f41920a903e8124053f20c905481e4092029f706482a40ee049014f8832415207102480a75c1920a902b8124053aa0c90548154092029d306482a40a6049014e6832415204d02480a72c1920a90258124053920b5054812406a029c905982a4092033014e482bc15204901780a7c41920a7038812404ff20c905081e4092021,0xf4f0f200ef10ec20ea00e7e0e4f0e200df10dc20d930d640d420d200cfe0cdc0cad0c7e0c5c0c3a0c180bf60bd40bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 18 then (0xf401bb404b28037d012ed018e200df4063b405758037d015d6025ab015eb01780afb01780ae9404b9404a005d404a005ca029012d2025002ea029012dd00e80567c03f1a00d9a01d006cd00680166804401b10068016700b801e3803c00f3803c00f7007801e3802400f3802400f7004801fc0120078a025002c500a80162802400b2802400b500480161c00f0a005e005e046efddc6dbd886b1fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081860c002060010c081800b602000dbf816807e01a7e02d00f8034f805a01e0069c00b403000d35816805601a6a02d00a8034,0x80407f107dd07ca07b707a30790077d0769075607430730071b06fa06da06c506a40684066306430623060205ed05d805b70596057505560536051504f504d604b50495047604580437041603f503d503b603a1038c037c0364034c0334030502d602a702780249021a01eb01bc018d016b0149011a00eb00bc008d005e002f0000) else (if page < 19 then (0x50827c12fba09d04ace825411bba0a104ede828413b4209d04aed02e813c09c049022b6c13f7609fdb04edd82773413a08dcd04682167411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821f1412a085c504682165411a08595044821708144092045021810986087a3043c38217d81cc067ec0e6053ea073019fb03a81cfe81b409bc40da04dfa071036f10368197881b40d7e6073f605b029df02d814ee816c097f407a035fa04101ec101e8077e80f40770407a03bf603b019fe03b019fe03d01df1018804788104063c4062029c4052011e2031017e202f008e202f014f681b6f407b62031da00dda03d,0x80307e107bf079d077b0759073706ee06d906c406af069a067806560634061205f005ce05ac058a056805460524050204e004be049c047a0431041c040703f203d103b0038f036e034d032c030b02ea02c902b40293027202510230020f01ee01cd01ac018b016b014b012a010900e800c800a7008700670052003d002800140000) else (0x7b83cc167ea0f3069fd83d41e7ee0f5079fe83b419bda0e5066f883b419bfa0f1076f883b41cbe20ed075f783ac157de0eb065fd83bc1d7ce0c7053fb839c14fee0e7063f7839c14fde0e7063fb83bc1cfd20e7053fb83a41cfd20e5062f903a81cc0e4061028bcc1cfce0e5fb06d832f6c1a60cbdf06d832fec1ba0dbdd06d832f741b60d3fd05e82d7c4162091f105882a6c4152091b10578246c415e0a9ec05e02c01540a4046768236f411bda0a5a5046de8297b41636208dbd058d88296ac11b7a0abab052d882afac1760abeb05782af9414a085b50528217941520a5a90528216d41520a5df04f823efc13e08f9f04b823f7c14209fbf050827e8413e08f,0x80b07e907c707a507830761073f071d06fb06d906b7069506730651062f060d05eb05c905a7058505630541051f04d604c104ac048a046804460424040203e003be039c037a03580336031402cb02b602a1028c02770262024d02380223020e01f901e401cf01ba0198017601540132011000ee00cc00aa00880066004400220000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x9402a00f206801a80c0052008c804801a00c2055026812406002000880237c1b80cf066831016204c8003fc1f20e706c0324170078a403200d00570280124088008e106e835417409e049022be41ec0f40788360170078be03f010007d03d01d00b9f20e1066830016a07c0205f01f808003e81e80d805501e70837c18007f02f8102c00e004001f40c205e02a8140093800af048823c09c040c205482881320920450226000ff070836019e0cd0500182f80fc04001f40e806c02e0036c00e004001840b805702a814009f4e06701b80c2057028013c08c00eec06e033c19a0c40460132c00e003081700ae055028013c0416007002000fa06102b81540a0020d8068032418c08803881a40536007002000fa06102a8140092020c9061028812409104502265c0ae03700c005e0260070037d01700b504a02340690007883b81d00d00386102a414409204882281137c07e02000fe07d03781b00b803f01e5301920c504281b00b80550280134019fa0f907a83a81cc0c20517c83d41d40e606102d41457007801c40d806802800fc06002f007f903c41de0e406102bc145f20f506002d40a8040d0050024411c0880084b82500ae05401b80d003001780a404c00e00473035819c0c706102180ae04f8802400a004d0180080022008a603a01b00c906302200d805c02a814009a0480064441e007103701b00d00500186483081440990490228113fc0f804001fc0f207603701a00bc05801f00e2500a801c00d40600290130022c00e004001840aa05002680800337807c02000f20760340154071fa0dd06d035417409e049022a680b403a00e006a03200a7f83f41f609e04e0248115f40be05e02ec1640aab0038010006102f01540a0020b0038010007f03081600a004f0105f02c015e0aa05301fc0e206fbf838010006102f01600a0020bc03e010007f03c81a00b003801beb03380ec06e02f01600ae050027811802c00e9981c80d406603201080454006001fc0fa04101f00c004110048013c09a02f0100046000f1074038419a0b00384a015006801c00a404c008bc03e010007f03c81d00d003701aee034019a0ca0620133ec1e60b3,0x18b0184c17c2176c170816a4164e15f815a1154b14e7149e142d13e4138e132a12c6125511e4118e111d10ac10490fd80f820f1e0ed50e8b0e350db70d390ce30c8d0c0f0bb90b700b270a8f0a2c09c8092308bf086907d2076e06fd0699063605df0589054004dc046b040803a40333029c024501e1018a013300dc006b00220000) else (0xe805802a414808f044021c0514d02800c004001100700300110007f83e81f20ee06f035c0fdfe0de068033c18c08e037813af00f804001f40f206802c00d4033f20f405e02d415209401a7f83e41c20dc06c034019e060f906e03601aa0cd06482d4128054f906482d41600a904400a3e41e20e106682a40e1fe0f906f03601ae0c604b015bfc1dc0e1068033c18c08e0277402bc1520a4044021c0517007802000fa07103401400614d060020008203e01e00e0061e20c905002441180880087f83e41e20e8068033c0e1fe0f107083701ae0a004c8182e00f004001c40d806802480c0023ac0d13e20ee07603401920a90387e03e01e00e106e03601a00c005002000c1fe0e106e03601a00a00305c419806c0280134094044006534190068028012408c0440044001e20e806802f40e17c07e02000fe07d03b81b00aa03f01e50018008002080f807803000cc4013209002c81400820190088032000f907883341920b00387a02f01700b50548250069fe0f707503901ae0c20517883701aa0cd06482300995504c016007002000c80500114c06601700a004d0250112e01520a604401e40e2069fd07d03d01d80e105e01f3a01700a905302200510007f83841b80d705002640c14c06601b00b804d02481100230007e83841b00cd06482800c1f20f107703a01c20cf0386302dc14c099047022010fd00c205c02bc1520a20490228110028e805c02c01520a404380a34019e0af0488230110010c906102a41440920450226000fd07d038419a0bc03e4001fa0fa07a03700f9bc0be050027c12c08e9402a00d003501800a4032008ed07382e01520880147402d41600a904c8220051b00b5050026412c08800c5a02600e805801e00e006a0240100064028008f907882d41520a60447e83841bc0d806802800c1b00d006483181880a902450018008002080f807002097045021006e017c6053025811c088043fc03c010007903b01d00e206c0340140070030f1070828012208c0440043e015008003c81d00d005801a80c0052008,0x176016fd1699163515d21561150b14a8143813e21399133612d3127d121911b5115f110910a61035101d0fc70f3d0ee70e830e1f0dd50d570cf30c820c2b0bd50b7f0b290ac50a6e0a1809c20979091508b1084d07f707a1072406ce0678062205cb0581053804d4048b043503df034802ff02a9025301fc01c0017700e0008a0000)) else (if page < 23 then (0xbf821008802400a003001000594821008802400a00300100058c821008802400a0030010005b0821008802400a0030010005b8821008802400a00300100058183e3063011be21dc8310089dc0e341780b801e00e3b81c782f0079c70d941640328bc43506c01633c189829004926c1d806cc4811c08c0440038018008ba45a7051027804401eba05a7051008aaa022810800a0025540450218014006cc063706001032f18d4180040cc463905d00eb3018dc17403ac7060d05b02d006c034c7060f05a00d31b1834168034d14661061010b44197c184042ddc6c506d016b6d83680b5b68d67ac8d17980c738d8c1f8d0c1b838ba7830ba32688bf0d081bc60d976419eef03681b00d706a031818409604901580a58009004001b40a004101c00800220088c02600b003801b8080032011003c6013005801c00d40400190088016fc0fe04001fc0f406e02f00de3009802b812407003700c80500114e06701b80ba05b028013c08d2e05701b806e03001780a801d7c07e02000fe07d03a016c0ab2805401a009203801a80a4023f00f007583a4190068bc05c02d414809403e81e40ebfe0ee070833c19a0c6047013be01d00c005a02c01520a404c0220070028aa03500fa07402c015409a04900a53019807d02d814009e04d02253019805c02d814009e04d02272c09e04d9d04a81500680188c02600b005701c0080032011003f402e015208d04400a2f00f804001f40f206802a81240714c06601b00b805502681240237807c032410007903a0144092038,0x1198113410d0106c10080fa40f720f410ef60ec50e940e620e310e0c0db40d680d360cf70cb80c860c540c220bf00ba40b720b400b0e0adc0aaa0a850a6d0a550a3d0a250a0d09f509dd09c509ad0996097f08f5087808070796073206c1065d05f90595053104e8048504220398032702c3025f023c0200018f014600d500710000) else (if page < 24 then (0xbf03f810007f03b017809e037017eb82e014009904a0220031c80d4066032018a0c202a813710148094046022010bdc0b0057829811c08d0177f83c81e20ef0720308145fc0ee06002d81600af053027811c03e0176a832414009904a022811008401b806002fae0c905c02dc1400990440063d41a80cc0628308108055026ecc06e035f407603a01ca0c40525b82c015e0a90520264110028ff05802bc1540a604700bbf41ea0ea07303541840a2ff06c035c1a40c604b015bfc1fa0f4076037017807ce805c02dc16a0b0054822010fae0c905002641280880438063e016c08003c81d80e805801f00e006e02600b4b815c03e01e80c005e0260077683401400910440042800c0040010407c0380180097f41f60e6072030814409e04e0248115ae0d006783241880990440122fc0fe04001fc0f206e02f010406ffc0d6030817c09fec0f305b82d414c09904b00da000fd07d03b01aa0bc03e7f83f41e20d505e027813809204501f3d01780b705a825011a034e106f82d00ac04e01a6e034019a0b102a812408b4b03901a80cc064021008a8a07203501980c80420114bc1cc07603701a00ce0460135e41cc07603701a00ce0460135e41c807403601a00ca0440125c40d803c01800a804800cab821808c02600b0038010007be821808c02600b0038010007a6821808c02600b003801000788821808c02600b0038010007a7821808c02600b0038010007a4821808c02600b0038010007aa821808c02600b00380100079a821808c02600b003801000797821808c02600b0038010007bc821808c02600b00380100079b821808c02600b003801000794821808c02600b00380100078c821808c02600b0038010007b0821808c02600b0038010007b8821808c02600b0038010007ab821008802400a0030010005a6821008802400a003001000588821008802400a0030010005a7821008802400a0030010005a4821008802400a00300100059a821008802400a0030010005a0821008802400a003001000597821008802400a0030010005bc821008802400a00300100059b821008802400a0030010005,0x183c17cb1775171216c91673161d1593150914a61443142013d71374131e12c81272121c11b9115610bf105b10120fae0f310ece0e5d0e210dbe0d670cea0c940c4b0bf50b9e0b470ae30a7f0a1b09c4096008fc0898083407d0076c070806a4064005dc0578051404b0044c03e80384032002bc025801f40190012c00c800640000) else (0x7883b81d00d0057829811c0700177f83c41d00e1068033c0e1da0d50648264110085c720c202d0108075e20ec074033c1920af0386b832416e0a90500264110018e805c02d41600a90530222680b403e81e407803801a80900296107e02000fa0740360170079fa0f1074038419209103870033010007d030817809e04d02200800194c06601f40c204f0268110019ae0c905b829811c088043ea832416a0910440217fc1e20ec07083401600af0385f81fc08003f81e40dc05702780fbf81680ae02080fc0694c06601b00b804f02681100197807c02000fa07903401840aa038d805b82d4132094044021c0319a0c905a82641100858003f41f40ea07303701aa0c205101f3601a00b505002641220880438060021d00d706803241320880438123981ac0ce063830010a040e806002e014c08802000a3f81f008003f81e40ec07403701a00bc05801f7b03601a40c606002580ac040f906c02d41400990440214031fa0fb07783981c80c205d828be41e20b805802a41480880146202d41320910440217b41a00cf0578244110010fd07c83c41d00d005801c3b01780b505802a8122085fd07982e016e0b505200d3541920a404c8230110085d706482e0132094044021c0314e06701b80bc04f026811801d4c06601700a004d02200c7fc1e20ec0740340160070fd07983b01b80d505e01f00f7ec0de06b832413208702b7f03e01c00c0040e0e2d3828813c02200f7f03e01cc0de06c035c18c0b604b01d80ad880b504a0244110085fa07703b01d60ca0557e836c1b00d706a8310128054cf064829812c091044021e980cc03601840aa0500268110019fa0da05e827813809204574036019e0c9048822010e048b0038010007903081540a004d0106783241840b005102801240910450220021fa0f407403941880a4d406602d00e805c02c01540a004d02200f007003500a7f83f41f60e60720308145f20e805802a414809904400a3a01b00d0064828012208804381200210007883b01d00c904881c3fc1f20f707503901840a28003c41d00d005802801220880380043e41e40ea07483241840a2,0x183717c71771172816e91693163015da1569150514af142513c1136b132212bf124e120511a1113010cd108410060f890f260ed00e7a0de30d800d1d0cba0c570c0e0bb80b620b0c0ab60a6009fd0999094208ec0889083307f707ab072106d8068f062c05d60565050f04ac043b03b1036802b7026101fe0181012a00d400560000)))) else (if page < 27 then (if page < 26 then (0x3e41d00e1068032418c08802455409402a011406801c00bc05200a0044001e20ec070833c15e070f807802000f207403881b80d806802c00e0061f20c906102f41700a90510248114028f906482e01600a905202200510007c83c41d80c904881c3601840b8053828814009904b0248114018aa80f406e03601aa0c9045015006a01900a802a000e106f03541a00a00307083241600a00488238118088b805802a414808f04380a2000fd07d03b01c00cc05d81f00c355011402900880280131805082600f206101c0064028008aa808a0148064014009f907903a81d20c2054828aaa02a414e08a017809c015fe0e105f028013e096047007b40160091046022005e00f003f782d814e0a2047821804daa0c9052023011008500aff83f41ec0ee06f02f80fd4006001e40c204101e00dc06002fbc03e010007903b01a00b0035be03f010007d03601840aa035b803c00fa07103401840a0030d806282e01400990428062e00f004001c40dc06802870303901a80cc0648802400a002000880380116007001f40c205e02c0140041bc0d806b834812c04f024811e500a8034012406e0350148046500a803c812406a0300148023cc17c0b805b829812c0368003841bc0d806800840320119b02d80fe07601c00dc05e02600b6630617e03b01c00d4068033418809c04601700999e0c605b82bc132088043df01f20f505a82000fa06c02e00f3fc1f20f107403601700b703c4001f20f307403601700b703c7a03b41700b504c8214069d00c005c02c014808802000a3e81bc0dc06d8348195f00c005b02a0073f00c005a02a00f0039f806002e41500399c03801200700180084001f20e806c035417007d03a80d7c419a0a00488220021de0d6067031c18408602b813f8a0c9042fc83601aa0c205b82881400990490228110018be04001f80f907b03a01b00d504001f40d805c01e00d7c81e20ed0730308145f20d705f02e016e0a604c80dbfc1f20f1074034015e070d806803081700b005102801320920488228030010f10708308144099049024411808a0085e01f008003c81d00ae05501c00dff41e20e80708340160070,0x187618131793173c16a5162815c5156e14e4144a13f31390133a12c9127d120c11c0116a111110ae104b0ff50f9f0f490ed80e740e100dac0d560cff0cc00c690c050ba20b3e0ada0a840a2009af0997090d08b7084607e3077f072906c6067d064105f805bc0573050204b904560433039c02ea02a1023e01e8014400c700560000) else (0xee05f02f415e08e0175d82e016e0b50520250069fe0fd07083781b00d006681836016a0a904c825811008500c5e01f008003f81e40e806802b8156f00f804001f40f207602b81540714c07803300fa061026811002355011404900880280130007e83e81f20e606e03081780a203e7703b417c0af04700bbd81bc0d706a832418a0c2051026412408a02b5301e00cc03e81840a004d0220033a01840b80548288140092048822811002800853019806c030815409a049008f403081520a6052028812409104500a2dc16a0b00548298110028d506482c4128088042fb02f81700b7054826410e036ee05f02c015e0a9048821c05d7807c02000fa07903b0160070035a0030010006102080f8078011a082b812006e02800f806002f010004401d1004801840920410180044018008f507503981aa0c205a828a680b403a015407803801a8017c41920c205c02a41480a20490228051c20dc06a82f013a0990464001c20dc06c033c140060f807802000f207603881b00d005802800e0061fc0f004001fc0ec071036018409e03e0184001e20ee0760324160070e0607903901c40d40698083c41bc0cf06302380e204e9702b80fe07101d80c005e026c6e5d22d3830814405a02100e804401ecf06102c01440a0049024411e08a0440043fc1fa0ee070833c16e09e04e024811407ed006102bc1440a004902441140880086802c01400910440214021ae0c906102e016e0a2050026412408a00c53412a04401a80300100058802400a004901800bc02200c003fc03c017208003c81d00e206c03401600a0041be03f010007d03c81b00b8035ff07e83e41ec0e806c03540f12e05701c409e03e01800bc054011d0057828012208c044021e2005002780c005e02000880300115fc168034e06072036819809b5501140490148028013100480140092030010004400b0007e83e41e80dc06c03081780b805482880f8078d506202a413209104402166c0b603f815c07c03801b8098033e00c004802000e2068028010407003001000440114803401600aa050026812408c008b003800fa07903081600a004d0107302d81680ae0538218069880b104a022010bc20d5066832418c09904401222208402200d4048019006002000bc20d0067833417a0b504f027012408c04501338419a0b00500244110010,0x1a8c1a4319ed198a192718b6184517e11795171716ce163715c6152f14cb144e13f813af134c12e9127812141189111810c2105e0fe10f8b0f340e9d0e130dbc0d700d0c0ca80c280b9e0b140a970a4109b7096008ef085807f40791072006ca0659063405f505a9054504a0044a03d9033502c4025301fd01c1015e00ed00560000)) else (if page < 28 then (0x4001fa0fa07c83841aa07c8883c018008003881a00c205002080f80235c071028013c07c03001780980400110060022900c803401840aa050024804400bd00e106c033c1920880438122000f907a03a01b00b703c44012004d02480c005e011003dc01e007103701a00a004d01855407c02a011408003c81d009203801780a403200a0045e01f008003c81a00ae04901c00df541a00c906302200f2069014fc032010007903a01a00b00500248110070008a804201a008803801800a402800c0040017841aa0cd06482c4099fa0ec06a834019a0c40460132800c003e81840820380180083f41f20e106a8340140060a403200d0055028013c092008003f603841aa0d0066832411804cf405e02dc16a0a404a00d3f41f20e106c033c19a0a00304400a0030017808002200c004001f8019808003f81f40c204f026811004000ca804201a008803501800a403200c0040017f81c00df06d033813c061027d78280132091046021c0212805401a006e030014809001111060020008203e01c0083601aa0cf066832418c0880247c83cc1b00d706a831812c056eb067833419208c0428132900c803401600a0049022001e900c8034016009a04900880166c0b603c815c07c03801b8098033d00e106b83401920880438122aa02280320110050026c00e004001840b60580280083541700a004c8258110018fd07d03d01aa0cd05e01f25c0ae03700f806002f00b801e3009802a812407002000c80163009802c00e004001900b00165208402a8110048019006002000b9a0c906102d4144099049022810b0007f83f41f20e606e03081780a203e44012006102680c004001100446013005501c0080032016004554066024011406c02e015409a049018008002200ab805782a414808804380a3fc1dc0b005782a815208702080fc06fe80c405c02d414809404402140694806401a00aa0500248118011f20c906102bc1520a204c8248114028ff07d83d41cc0e4061028813c09c049022b5419a0a904a022010bfa0f207683981840a2e805a82c01520a604c8222000f907503a01cc0d806102d414409903c7e83d41e40ed07303081454006001f40f204101c00c0041b00b804c825811005500a8016900c803c81a00aa050024804400bfe0f907403841b00b805b81e3fc1dc0bb05802bc11c02e,0x1a771a20199518fe188d182a17d3176f170b165715e6158314ec1462141913b6135212fc128b122811d2116f10fe10740fea0f870f310ecd0e760e130db00d5a0cf60c920c210bbe0b720b0e0ab80a6209fe099a093608c5085507d70773070f066806120595052504c1044403ba0371032802d2024701f1018d012a00b900560000) else (if page < 29 then (0x1fe0f907b83bc1c80c2057828aa014e0a204380a404f0007f83e41e80c905b82d40f10007c83a81b00c906102dc16a0a203c7e83740c205dff07c83d01d00d805c01e2000ff07d03d81c20d105f01f80c37007801e40e206c0308124082030bc03e010007902c015c0aa03701ac001fe0e106e03601a00cf0506382d815c0a7051009b3012006c02e014009a0440180080022008d506482a413208c0440217c0120080038814009e04d01780800239c0bf053823c1140860075c02200f004802000e206c02800fc06002f0100044019d80e106c833418808c03081326012006102480e006001900b00440190007c83d01b00c905a82a40f1ec0be05b82d414c09601b7e83d01d00e506a832416b7e0b702080ff341920b00500244110010b803c00fe071036018409e030f907883b81d00e10678237e41e20b705802a414c0a40447e83841a00cd06202300991003081240820300088038018008c803401600a0049022009002800c0040016aa046013008a02c00e006e03501000640140088c02600f205701c00dc0320140044401a00b00500230110050018008002200c004554045012403200a004f603841aa0cd0620244099fa0f907083341920a00307c83d81d00d805c02040e2041b803c0100071034013c05e011b803a41920a904001c409a011e806c032418808f04381223009803c815407003500c805801170074832415208003881b00a0030e8070836019a0c904402140919a0c906102a4144094049022810b1004801c409a0200088023601700a004c825010e018f406e036c1b00d706a83100a91804c01840ae03801b80800320059402a00e204901b80c00520240045402600d005801a80c005202000c8050011d80e906e033419208c0260126000f907a03c41aa0c905c01e25209802c00e004001900a0023c81e20ef072033c10f1106282100aa02400c80300100058003c41d80e806782c00e13008402c0110070024010006402800c0040017b41a00b004882381100108c02600b003901b80800320140047c83c41c20c906302200911804c01600ae03801b8080032008b803c0100071036014009e02fe806c03341920c60440123a01b00d505c02d41600a904c822010e0189a02d00e803c01b80d4048014,0x19b1194e190518a1182317f4179e172d16bc164b15e7159e151414be144113eb133912d6125911f5119f1149111a10c41060100a0fa70f510ee00e560dbc0d4b0cb30c670c110bbb0b580af40a900a3a09c9095808f50885082e07d8077507040693060905a6054204de0495042403cd033602e0026f021901a8014400ee00640000) else (0xf906b82e016e0a004c82200310007c83d81ce0d805c02a40f1600a004882381100850087c835c1840b5051028013209204882280314006001e40c204101e00dc05f9e0cd0580244118088008003f5419a0b5054822010b4c06601f40aa04d0248047fc1f20e706c02e01520810388107fc1fa0e106f82f412408a8003f41de0ec07303901c20c205e02880f805df106e034019a0c40488133e41b00d006102d41440a004c824812208a00c0042f80fc070837419a08003e81d00d803cee05b82c015e0aa05301fc08203f8003c41d80e8070833c1600afa683000fa07102080f8070030aa03500fa07902c015409a04900a6c035c1a00cf0648310152048f807802000fa07903881a00aa04901c00c0023d80e106a83341920910264001c20de06c035c1aa0d0063031412c06002b4001fe0fd077037817c09e04e024811407ebc03f41f00f504001e40d005801c5c01e007f03c81c40d003001780affc1e20e807083401600af0384001fa0ef07603981c80e106683081780a203e5c010007103701a009a030008ff83f41c20d806b8354140060ff07e83841bc0d806a82800c1fa0f407083601aa0c904c82140a94806401a00b00550268124022008fd07883841b00cd0500183fc1e20e106f03601920a003070833c1840b005102801240910450220021f00c804001e40d0057028013c09203801b8023fc1f20e8070836016e0a903c50018008002080dc05e02000cdf41c008003e81840aa0500248083f41d80e1068033419408c02678030010007d03881a009204101f00e0060011b803c010007103701340600118003fc1f40f6077038415e09c04902280fd0007e83e41c20d505881f2800c003e81c408203e01c00c2e20ae04801b80a003e01800bc02200e0047f83e41c20d80678334140060b803c00fe07903881b00d0030017ca41f008003c81d80d005801c7f83c41c20d806782800c17007802000e206802680c0023b00b804c82501100410108046980cc06281f40e205502801340190007f83841b00cf06482800c140097030015c080037010407c03801800bc04dfe0fd07c83601920b505481e3fc1fa0e10678334140060ff07083601aa0d005001800bb9e0c905b82bc132088043f8030015c08003881b80a004101f00bc04c020f005702000e206e02800f807a02f0137e83d40f2075a0030010004101e00dc060020a683200d00570280124088008,0x1b681b051aa11a4b19c1195d18fa18b1185a17ea179416fc16a616021584151414b0144c13db137812e1128b11f3116810f7108610230f8b0f270ec40e610df10d800d2a0cc70c3d0ba60b430adf0a6e0a0b097409100885082e07ca073f06dc066b060705b1054d04ea04790415037d031a02c40261020b017400f700c800640000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x3c012008804001c40d0050027812008403001780a004402000c0044014006fc07802000fa07403881a00b805001e00c3fc1be06102ffc03c010007d03c81d80e206802c01540a0030f106482d41520990145c025c0f005702000e206e028013c06002f013003a5c0ae03701b406002f013003bf607f03ee00218108040f006402000e206802c015409a0490088022b812e090047822810c02f008f802400f2071026812408202f008801fc019007903881a00b004d024810402200588033c11e087018008002200c0047883b01d00d0067832c18e0b00387083601700b704f8264128088fe06001c40de040017c4410c057023009803200e004001ee010107803841800800340140080030017f8024010007103401340400110045c40a0030010004401c00c00478030012008003881a009a04101c0080022008a703380fe06e02b814009e0460077883b01d00cf05781c00a3f00f006001a40920408802400e204d018008002200ef106e034019a0c404601332012006802c01340920300100044010005bc03e010007f03c81d00d0057024f8030010007d03c81c40d005002080e0060020fe07803981bc0d0067831815c08e037013a220f004001c40dc04d0180047c018008003f81c40d005002080e005e020a603300fa07102a814009a00c002c401c20a104c81340920300088022fe0f004001c40dc0680287c03c010007f03c81d00e206802b81540a002ff207503a41920c2054828a200e10600284132092045014009204001800bc023c80d406602a813408a042011002800d5f8aaa092c0816807401e00e002aea05a01d007803800aae816807401e00e002aa605a01d007803800aa5816807401e00e002a8e05a01d007803800a9f816807401e00e002a2a05a01d007803800aaa035016807402e015808803c01c0057f03e81ec0cc064021008803c01c00545012805401a007002a004cc064831418009004281f40a00400180080022008a083c019809004001c40d805002781340880300088022800c005a01d008403c01c00c00400157c0a603f019808003e81b00b605002680f0019fe0e106c035419a0c90500182aa04a015008a03400e006e0300148044015f80f806e82000fa07903601a00aa04902080e27c0ff06001f808003f01d00dc05c01e9402a00d004901c00c0052005a603300d8050026811004201dcf06482bc14c096044021e980e806c033c1920c404401b00b8055028013409000c,0x1bee1afc1a721a4319ac196318be185a18371808177e171b169e161415a3153314d014871416138b131b12b7122011af1159111010ac10560fcc0f5b0ec40e3a0dd60d4c0cdb0c6a0c130b7c0b260a810a0509e00996094c090208b8086e082407da0790071306970640059c04ea046d03d5037202e5024e01d0016c010800b20000) else (0xbf03f810007f03c81c40bc04101b80bef00f804001e40d005702a80e006ffe0fd07303901c20cd06102f014407cff07e83841b80d006782640c1fe0fd07603981c80e106e03081780a203e4001e20ee0760384122070ff07b03841b00d704b021c0ac047e006602000fa06102a8134092020008c001f20f106f83701a00cf06683240e004c8003c41c20da06c033c17409c04c8248114060f907883841920990488238110070c720c203f81f40f6042e106782c01400910470230111fe0fd07c83a01b00b805b82d78419a0a9050024411c088e006602000e206102a8134092020008d241e008003881a009202000880380117007803bc10007103601a006002fa483c010007103701a00a16007001fc0fa06102b8140092020d805b82a413208702080840234c06601c40b80550268124023c20cd05a82741339009003401600aa05002480c0040011002fc83c416a0a904380a3d81c20d806b833c16e09902b011fd81c20d806b833c12c056023e7030008002f008803ffc1bc0b7050027c12c08ef10678334140091044021e000f207883a81c80d006783241840a204381c35010807902e01600aa04401a8030010005f603f01dc0e406a03301900ac04201b008a200e105082640a003000880300119008603401600a0049023009802c00e004001e980cc03e817009a0490220047001520a7042010006dc20b805a82a413209604402140310007083781b80d004c8182e20fc04001f40f206c02e00d7c015c09004001c40a004f0178098040011e706482e016e0a904400a33c1920b7053026412408a043803e980fd070837419806c028013408800cf006402401000710340160092044017804400fe00c004802000f20710248104032011e106d833c19a0b10267083601ae0cf06302dc12c07702b780240100071034014009e0300178044018008c804801e40d0055028012406002000880178419a0b504e8264129e009003c81c40a004f02680bc040011e106482a4132091047022010b4c064831410a07102e015409a011f006002b810007f03881a0082030017808001dc20da05d028413209204574832415209004001c409a030010004401dc20c9054826412208e0460223f81f00e606b02f81700b7057826410e07601b44018c0b7057826411008702800c00400110065f81fc0f107603a01a00b004001fc0ec06102780fa2009002800c0040011006001f8019807d03c81840a004d0248110040011ee074837819e0cd065032418a04e,0x1c581bda1b691aec1a8919ff19a8193818bb18301798172816dc1679161615c0154314c5145413fd138c132912c5128911ff11b6114610e3109a10440fee0f560ecc0e420dd10d3a0cd60c8d0c1d0bc60b620ad80a820a12099408fd0880083707c7073006a6065d05e0057d050c0475041f03950332029b0203015e00fa00700000)) else (if page < 33 then (0x1aa0c905c02d41400990440063f81ee0e606f03681b00d406483181840ba05b02cc14409604901d8093e00ae04202000e206e028011007c030017809802800c0040017601700a004c82581100410108046f00f804001e40e605802a80e006ff00f006002000f2071034015c0aa05002080f806e030f006402000f207102a81340920110046002401000500248104078037010004400bc20c0050826410004d02481040780370088022220c004001040780370180083e41e80f307883601700b504a01e00699808402e014009a04401e8050018008002fc032010007903b01a00aa05002480e0022005f004001f40e206802c014009204602200c0011d00e106a83341920990440123f818008003f81e40dc05702781040700370107d81fc0f6072033019008402200f00700150007083701b00d004c8104042011ff07c83a01c20d805c02b814e08603c009be41ee0f506c03501980c6061030011008402401038419a0c606002380e206f027010005fe00ae04802000e206c028013c06e02f00880225c0ae03700dc06002f0070037841b00b504f826411008700c50018004101f00f006e019008ff83b81c20cf064831811c04ecf063029813e099044021f3c18c0a604f8258110087ab035818007f03b016009e049020005bfc1e20e106682c015e070bc03e00f207603a01a00aa03700cff83cc1c20c6060026412c0560204001fe0e106c03241800a00300138081c80d4066031418008702060024010808002681240820370100050022008002e0024010004d024810407c0380100044011c20c0050826410004d024810407c03800880230012008002681240820370178064022008ff07e83b01c20dc05e027813809204501f3c01800ae04001c40dc06c028010407c03801800bc04dcc0c005b02b814e08602000dec015e0aa053023808203f01bd2019006802a814009200f004001fc019008003c81c40d005502681240220089b02d80fe07902080dc04c016f806002000fe07903401540820370105e418a08402a809002800c0040017e01e008003e81e40e206802c01540a003701874038419a0c90630264110048ff073038419a0c005a821c0f8040c9063829813208e044021c0ac04ee106f03601a00cf066831818a0a0047018009d8009904b810006e017d806803241620a9053822010e048ff07983601ae0d506302580adc20d904c81580a9fe0f107083701b00d70680183e018008003f81e40e806802080f006e030b803c0100071036013c05e011bf83c01000710370134060011a483e0100079034015c09203801bfc03c010007f03c81c40d005802800e006e02fb8050026412c08803c8164093c20cd05c02a4148099048822010e028,0x1ed91e761d911cc61c561be51b341ab71a2d1996193218b5182b179416fd169a160315791508147e13da135d12c6126211ff119b113810e2108c100e0fb80f470ed70e590e030d5f0cd50c3e0bb40b2a0a790a1609b3094208b8085407d7076606cf066c05fc058c04f504ac043c03d9039d033a02b0024c01e8017700e0007d0000) else (if page < 34 then (0x2e008003f81f40e206802800c005f90090034016009a0490180080022005e1050024411c08802880438012008003c81840aa05002680c0040011003df01c20dd06a82000fa07403600f2aa05c419009004501a00aa05002480c004001100570033010007d03081780aa0500268124019a28c6e0c205d0108075e00e004802000e206803081780b00500180080022008e606102d815c0a9053828813c09c049022810c007aa808a0430210015d20a903881a6920f004802000e20680280080022008f006402000e206802c0134092011002f80240100071036014009e02f008803001155029a08a042011004801400600280117106802c014008c04401400600200088030011fc0e004001fc0dc06102e01600ae05001f00dfc419e0af048822010a010a603300b804f026811007b55012208f045013c01e00ae006602000d806102a814009a0490100017c01c008003f81c40d006102c014009e020f106783081440a004902441140880087003300fa0790308134092020002f8030015c08003881b80d005002080e006e030017803ae20c005702000dc04101c00dc06002f00750018008002080e006e02f015f8838414009104702200216105701b807c03001780a804d800b004882381100610288124080010f106002c012208e0440130080010f806a02000fa07903401700b00550268124070014f106682c012208e0440042900c804401a00b00500248110084028011006002000a0027c035010007903a01a00b805802a8110070014cd06482c012208e04400425c0ae03881ac07c030017809bc01900c004c82000fa07103401400920440208066000f107703b01a00b005702000fe071036014008202f013003ae20ae03700f806002f013003a800c0040010407803801b80befc0fe07e83ec1d608003f81d80dc03ef006002000fa071028013c08203801b80bfc01800ae04001c40d8050027810407003701800bc04dc20cd05482641220880087083341520a00488220021f00c804001e40d005702a813409203801b804401140060020008203c01d80e006e030ff07883841b80d006782640c14c06601f40aa0500268124019fe0fd07a03c41cc0e406102f014407cd006782bc1400910460223fc1c20d7064826410e07903b815806f55016a099048822811004d0248114015fe0d0067831811c07103781840be04e017dc01e008003e81c40d00610180046000ff07d03d81dc09f03f7f03c015c08003f81c40c205702800dc06002f0137f03c018008003401840ae05002000dc05ffc0ae04001fc0ec06102780dc05e026008ea830017009904a022010e05602000638019808003601840b8058028013408802000653c1e00ae04001c40dc05001b80c005e00e,0x1f0a1e991e1c1dc61d2f1cbe1c171b8d1b411a9019ec19ad197e1900188317f9177916e1164a15f4159d154414ba143013b313431292120711a3114d10e9106c0ffc0f580f020e430dac0d560cf20c4e0b820b1e0aba0a3c09b2090108ab085507b1074006dd067905fc05a6052904a9041f03ae035702b30229019f0122008b0000) else (0xb882b80dc04f01f00c005e026008f4036019e0c906202200916107c83d41aa08003e81b00b803cab03f01f00d604001fc0fa07903a01bc0d805802b811807803800b7703841ae0cf064823809d90084034015c0a0049022009002800c0040016f013407c02d013208003e81e40d00350120067841aa0cf066831014a04ce506a8264118088042df81fc0d606702d816808003f81c4082034a603300d805c027813409200c002da604e0072aa044012008a02800c005e02000c8046e2086027812404c016008801e000ff07083601aa0ba05002781380920450183200d0058028013409202400a002000b8c0af0548258122088043eb8354170099044021c06a015002dc01e008003901c40d806603201680a004201d00c005e02200f0070015680b0050024411008702701300695f822009004381400920300105c02c01520a004b82441100870140042e01600a90530234110028e106e03601a00cf066831c1880a003001331014809d04c822010bc20d706a02e01680a004e02641100870424001fa0f806e03501780b405482940f80799a02d00fa05501b80d4048014b8821008802400a0044010005d806a02e01680a70500270132088043d201ac0ce066032016806802a8140069a80b404e025412408a0420156920f003881b80d806802800c29a0c804801a00aa05002480c002200c004001fe01900b403881a4069f00f004001f40f207103401600a003801a80c2980dd06601b00aa05002680179c1520a70510248114084d706482e0140099044021c031a00b4058028011008501a0042e00f007782000fe0710340142920f004001c40d005001800375016809c04a8248108055002d54048022810805002200d406002000c8044014005f807802d010007903a01c40d005802800e006a03000a4802100aa05002480d4060024010004400b7105b01d807c03801b809802de00ce04001fc0e2068030814009e0460074bc19c06e02f014009e04600755406a022810807402e01600aa049012005002200ab8050026412c08802a805400bf20e807203501680a704c822010805502400d2f80fc05a02000fc07403600f00700156808604200d2e00f003f81e40e206c03400bec20d403a01700b00550220052d41320288003c41c20d50668280132060e006601fc0fa06102781340880200067983601ae0d506202d4128054be03f010007d03a0170063c00cc04001f40c205e02c013c09a0440067883a019e0cd05802bc0e1760a0030016804201e00e006002000a,0x1c9c1c2b1bd51b641a8b1a35199e190618b0186717dc176b174616c6166215ca154d14f7148713a1133112cb124e11f8116e1125109b10100fac0f480ecb0e4d0dea0d860cee0ca50c0e0baa0b540af10a8e0a2a09c6096308bc080b0781071d0693062f05880525048e041103e2037e031a02f80294021701b4015d00d3007d0000)))) else (if page < 37 then (if page < 36 then (0x1b807c03001740b405401d007803800aff07703841be0b005782981380870175c41800b0057829811c080036010407803801b80c005c02400644015e08f043814006001100600224010805002200c00480140088038018008002f8030010007d03c81c40d006102080e0060011c90600280132094044021c0ac04000c7e83541800a904c8100069fa0f907403841b00d505c01e2fc0fe06b033816c0b404001c4082034bc03e01ac0c005b02000f20680200067e018008103e81c7b01b80cd06202d011804e02600d3601aa0c905a022010e0710288120068011ff05e82c015e0a604700bae208402681240480140040017e01e008003e81e40e206802c014006a030014dc01e008003881a009a0490187883841b00c906302a4110048f805a02000fa0790340160070035012006400b10048014009e02f00880300115c090037014007c02f013004401c00c0046082a413208804000a3841aa0b8050026412c088042e6032016807d03401600aa0340088022900c8034016009e049008802000fb00d405c02d01440a004c822010e08400c0057501700a004c822010e07902c8127601aa0b805a0288140099044021c0f205902480d3601aa0b8050026411005900ae082a4132061014440120061024810402200c0047082fc1680b0053828011008501a0042d0148099046022010a05402280d38019808003e81840b00500268110040011fc07c02d010007d03c81a00b805801e00dc06a014ae04802000e206c034014009e03e0178044011b00d7069034419e0cb06302580ad7009702b810007103701a00a003e01800bc04d2e05701fc09e03701780980235f8220090043814005e0200050022aa044012008a02800bc0400110050023e01ea0e406a02e016e0b405302580e8036afc141048021c0a004901800838019c08003f81b80c2058028013c08c0200077203501a00cd06402d014a0950438154098049f106482c01400910470230111a80b403e81e40eba80cc03e81840bba80b405102781380950438213f01c008003e81e40c2058028013406a020f107403601aa0cd0648318111e00c10548264051a00b805782a4140091044021c0517e07f035816c08003f81e40e205e01f00befc0fe06b02d810007f03c81b80bc03e8882d80ec03e01c00dc04c016cc04801f40d806102801340880300100044011d00d806a833c19a0c90630223e01e008003c81c40d806802c015c0a003801b80c3f41f40dc05281e40ea035f005700c40233405a00ec07003701a80900297807c02000fe07d03c81a006e035,0x1d1d1ca01c231b571ae61a4f19b8193b18e5188218041786174a16da165015fa159614ff149b143813a1133d12b3126a1207118a1119108210120f6e0f0b0ecf0e6b0dee0d7e0cf40c500bb90b490ab10a4d09da095a08d0086a07d3073c06d9069d066105fe0574051104d5046503da035c02f8026101fe015a010400d500710000) else (0x7f03b01c20cd05b82d015209e04e01c40de04c02080fc0690007f83e41cc0e106683081680a2050026412408a03e01800696809904b821c0ac0348003fc1fa0f907303841b80d8061028814009204501f00c15606b01fc0ec06f02c015c08c03f00b4001fe0fd07d03e41e80e607083601840b8051027812408a03e01e2000ff07e83e41cc0e106683081440a004c824811407c0307803841800a104c82000e206802801040700300088022aa02d011408403a015409203c01c00d40480110056402400d0055028013c0920300088030010007fd070834019a0950428132220c802b81540a004f0248110011f00c004802000f206802b814009204101c00dc0400110044001fa0f4076035016809504201f00297807c01fc0fa07903a01a0070037bc04041f00f107083000f2074034010007003788821809e0490130058022008003f8838413209104402140215fc180040f107083701a00c004c81f80c004e0205e01f007903a01a00b005701c00def206801c00c00520260120022aa03841aa0c0054826412008703c01c009204001a80c00480200088023601aa0b8050026410e02100aff033c1800b605802bc14c09e04701bc07c02eff07883a01c20cf0387e83c41c20c905481c3901a80cc06402d010807402b011007002200fd505a02a41320880430130069e80e1068033c19a0b805a829013c09c04a021c098034fc06602000fa0790308134088035008e702d0068011007801e000f907403841aa0a904c81f00f0034ef06702400bc050027813408c02f0088030011f20f407883841b00a904c81e2800c005a02680e804201e00c004001a00aff07883b01c20c905481c3c41c20d806b83241520880438123f41e20e106c03541a00a00305a021c068004f8066032016808003c81a00ae04901c00dc068011002fc0320100079034015c09a04901c00dc022005fe07b83c81cc0d605b554045021009a049022802bc41c20d806483101520880245c01f20e106682a410007d03881a00a0030b803f01e00cc04001c40d00500186c035414009904b02200300158003fc1ec0ee070835c17c07e8003f41f20e106a83081520a204f027013209204501f00f1b00d506102e01520a2050026411408600c7f03f0180081038ff030010207d038c001e20ee074038419a0b0ff05d82bc1520a604700ba000fd07603841a00cd05e82841320870300132e00f807803000fa0710340140061fe0fd070835419a0a004c821c0f806088031815e0a604b022010e0500180044018008b883f810007f03c81b80bc04101bf403601aa0d0066832418c088d506002e0132088043815808003500a8017f01980c005a024010007102080e00680300100044011fc0fc06b03381800b605a02000e204101f00e0068030,0x1f7b1ebd1df11da81ce91c6b1b921ad31a22197b18e4188e181d175f16e1167015d81567151114ec146f13fe139a12b2124f11b8116f11261090102d0f7c0eff0eb60e380da10d3e0cb40c5e0bee0b8b0b5c0aab0a1409cb0972090f0884081307b0074c068d060305c7058b053404de044603d5035802c0024f01ec016200b10000)) else (if page < 38 then (0x9402a00d0029013004400b4a06501a80b404e025810a8c0c6033015809c047003510188064026012008a004d005482741320910086b832414c099047021fa81b40ce0658308095b40ce066032c18404aea06d03301960c20257302d815c0a7043009b981ac0ce063821808dc80d40660314108044a903480e405a02b014e640b203900e8068033ce057027811e08600757027812008f043003b5016809c04c0254029a809c04c0254108014f806002e416c0a804c4041fc0fc07c0380181f80d404001f40e806c02e015c0aa04401e00533012006c02e013c09a04401800440100079702b80fe07101800bc0540260077c83dc1ae0c002000dba01c20d806483001400880438120080010f004802000e206e03601400600110070030011c20c906002c014008804281000214c06603000fa0550248100023fa0e106483001520850260102d00fa06802a80dc06a0300148098028008f107603841a00cf06302bc14208e038013be010807f03c8154092035014804400bfa0e104e826410be00c004001c40d004d02481040780380180083c01900c004c81f40e206802a813409204100cdc01e00ce06602000fe0710340140092030ff07883b01c20d006782c00e1f80b403c81d40ab4907c01e40ec074034015406e0198003841b00d005001740aa04dff07e83841b00cf05002440c1b00d405c02d014009f04c822010e084ff07e83841b00d706802800c10007b83c81e20e806803081600a20385301fe0fd07403841b00cf064826411008503881800aa04d0240047c018008003e81e40e206e034010407003001047821c09c02e007e7831816a0a6050826412a08804382100880300120080022008002f803841920a904c822010a08003881a009a0300100044011b00d705b82a41320940440063fc1e20e106c035c1a00a00307083601ac0d0067028013a0950307f037c1b40d6067027af80fc04001f40f207102e00d640108050027811005e02400a0044018008002f3035819c0c706102d010c034d806a02e016809e04e026412c08a0440210031f00f006002000fe07903881a00b005002080e006e030bc82100aa0490148050022005e1060028413207d03c81400820380180044018008a401a00ae055028013c09a0490047402e016e0af05482901117c07e02000fe07d03901980c805d02d015408403c01d008803c00aaa80c804802280d005502781240600200088028010007,0x1ba01b491af21a9b1a4419fb19b21969192018d7188e184517fc17b21768171f16d6168d164415fb15b1151a1490141f13d6134c12b5124511e1117e10f4106a0fed0fb10f1a0e830df80d950d590ce80c840c210ba40b410ac309ea09530917083f0781071e06bb064b0602059e050704a4040d035c02f8025401e3018d00b40000) else (if page < 39 then (0x7883241840b805b82c01520a20490228051c00cc04001b00c205c02c014009a04901000174016009104602200c202100cf883b01d00d005802040fa0619704a015c06e03400dc06002f01480380110007e83c41d20dc06803081780b005101f00e15502300980308124070035010006402200f0055a01d00d003c01c00d40600290130050011e00d5064830015209904282000e20680200080011fe0fd07c83d01cc0e406e030814407cc9054828814009104401c40c2051f0070033c1880c0048023010007103401840b0055028012408003001000440117c07e02d00f206c02e0154082034ddc0c2051016808403a0110078039d00d806b830017008103c01c40c2040fd07c83d81d00d805c01e33810007f03881b00d0061028013c08c0300077c0300102071030fe834019a0c404601840ba055afc0cf06682c01400880086002c014008e04602200800108003fc1f40f604f823c0fd0007e83d01cc0e4066830814409e04902280f9f80f006001c40d006102a81400800350187203501980c805a02100fc06602200f0070015c20a904c80a7c81b40d4069814bc816c0b405980cbc81740b405980cba4152079034d082440c2021aa800a0030013a81740ae055fc83d40fa075fb05b02cc065e20ef037d7e04800435816c09704780df6413206102cd202200c804801a009e04b02481100600110060023c01c008003f81c40d806102e01600ae050017f8038010007103601840b805802b813c06002ff00570240100071036014009e02f0130080023fe0f907883a01b00c205c02d41600a203c01c35c1aa0c205c02881400990490228110018f905e02e81700b605a829012809201a00cbc01c008003f81c40d806102c013c060020ee06f034019e0ca057027812004e0178047a01840b805b82c01520920450220051a00cf06102c01440a00490244110010b803c00fa07903881400920418c02600c204901c006402c011a603300d806102d813c09a00cb803c00f20710360140092041bc03e010007903a0124052019e106b835419e0cd0500182000f9073835c1920b803c6c02dc1520a004c821c031c20d505c027413208800c4001e20ee07603841920a9f1070828012208e0460223fc1f20f704f025c10c016d404e026012a08402a8067b019e0cd065032410a04c,0x1a4719bd192618c3186017d5173d16a31619157514f814881389131812a5122811d2113b10ff109c10430fe00f890ef10e670dd10da20d660d2a0cee0cbf0c900c5e0c2f0c000bd10baf0b8a0b4e0b1f0a7a09e3094c08b5081e0794070a068005f6057904fc0498043403d0036c030802b2025b020501af0158010200ac00560000) else (0x3c01d00d806a03401980c906283001700ae053825c120085038814009204001800bc050026008803000f920c506002c41520a704b01240800118883f81e00e806c03401920c005c02b809204001b80c0050026008fc03c018008003701a00b0057028010006e028c002000d0050018c004c8100068028d806002e014e0960308100042011ae04801fc0e205001b80bc04c0110070030011f20f707403841a00c906002dc1620ae054829c08001190043015c0a004601800980320110070030010007fe07c83c01c20c906002e016e0ae054825812008602b8124080026008f802b810007103701b00a003001780a804c00e8003fc1f20e106a83401920c005c02a40d20490204402000e106f03701b00d0064813409203000880222210007c83841a00c906002e00e2069024810006a028008fc83a01c20d006483001700a903801000511107403981b00d0064830016c0ae05382200aa04402000d404c01100457e07403981a00c205c02b81520a704902281100280130042220e106a83401920c003881b00d204902000d4023b00c005c02581280880200062000f907083541920b505481e2aa046013008a02c00dc06a02000c80280111107803a01a00c906002bc11006902481000234c06603000d805c0248110080011e106e83000fa05d0204441fa0e806803241800af04401a4092040008ca01800af05382100d0040008e483141800400088037fc1f20e706482bc10ffe0ed057829811c02eff07e835015e0a002a0103841920af0500244118088043fe03300fa0790308134088035008f4030816e0b0054826412408a04400a3601a80b80510280132088043821003001588034419e0c9018004401c00c00450018007d03c8104032011f1077833c1840b6054829c14409e04e0248114007,0x1482133512b811df1148110c10d010600fc90f180e740d8f0cf80c530bae0aef0a65097f08be081907b6075206c5062d05bc057304db0477042e03e5039c034602e3027301f6016c00fb00a40000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2534 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (9075+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9075 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9075 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9075 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9075 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9075 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9075 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9075 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9075 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9075 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9075 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9075 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9075 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9075 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9075 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9075 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9075 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9075 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9075 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9075 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9075 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9075 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9075 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9075 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9075 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9075 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9075 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9075 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9075 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9075 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9075 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9075 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9075 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9075 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9075 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9075 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9075 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9075 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 9075 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 9075 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 38, refAt (2496+i.val) < 9075 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2534) : refAt (i) < 9075 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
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
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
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
          · by_cases hp23_24 : i < 1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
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
    · by_cases hp30_35 : i < 2240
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
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9075, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2534) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9075, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2534
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5770449824dc02660f5905588463405760f4f012a8228426c206e706d34009e113a01ed043880b34277a0017044a815ec0aee089b044984efc1e820da4800ac215c10ba125b079782164136e0871066e826f4113a047b023e826ec120a0891043482a8c111e139509e48009c114602cd006580e0412920b5f07db8256412ba1015008c8381403da0893049b8050c09fe0ead017680bcc05fa0d3d0058842d42362019900ca80054112a092906fb8226c277e024b01298422c22ce0897079282264274a12fd02d5846d209ff08a304488485c243203b301d680edc1136089f09b081be41d52105881c0c032c137a089d04db821c4004e08a3016684e5410ae085d092d83cbc10b20cdd023d811f41376090504568250c09e204eb09a08225c1126000f00f084f3c05da00bb00de84f2c1d5a00b104f180ecc075a038109768226c113e13bb036c815ec1132089500a2c054c186500cb84de82274136e087100138228c059a139504dd8241410ba125b07978216410ae04ff044b807fc019608ad027584d041126000f00f083ab405da02fd001d83e541b72024b02d94032e137a089d00138228c03fe04ff044b8145c0a4a09b7043880b34272a0857042e8496c1e5e0859066e811fc120a089104348252416be0fb7089a811a412aa0145008c8145403d600cb02d9c226c0bce085e828ac215c10ba125b07978216416be0871044e83a1c0a2a085f0887817bc09f20219043a8227c116208b301a580c3c1c01051585af836e4008e107a80ffc0ecc075a089b02f28227a019708a3043880464113a02cd00f58075c1136089502e9817941e860899044f8189400ca031b01d6803b4019e039908c84009e2792139504de8227408fa0891042e821a410b20aa3092d83cbc10ae00cb027f8145c112e002700f58078411360893080f8174c0bca04ed02758217c1132089f04a482d7c1f6e113506dc8011c064a00ed072180d1416f608df043a8407423d20d748013c032c09fe089709ca826f4113a047b023f8269413520891042e821a410b20aa300ff80d0c03360027027a813ac11260e9707ca8096c1142024b05ef8226c0ba605e702f281ccc1132085f044f81c6c06220c0d07d682234064a00ed0641808fe058610428013c07fc033600bb01a1801f4019604ff044b8145c27921395042b8217424b60f2f042c826dc10e20cdd04de8227408fe047d04d2826a4120a0891043482a8c12920b5f07db83cf412aa0219042f836e41c2a0047011f823ac06b6008d00138226c016604fd81688415a06b70e0d003940866221e05e702ec817bc0be20875044d82264113e135d0737407fe019604ff044b84f24272a0857042e8496c1e5e085904db821c419ba09bd044e811ec08fe047d04dd82694135209050448821a41546021904a482d7c1f6e046904aa80514048e0027001b8459c116208b3042f8443c0bce05d902f7817c410ea089b044c8227c26ba030f0192803841906035d01ad80d2c06ae028f0063807fc12020213073082f62004f0017044a813fc112e0857042e8496c1e5e085905af805141122086904a48145c0a4a1395044e8009c09f2085f002380234011e089b06dd817940c420899044f815cc0ada00ed016a8390c05de019d05bd83cf411fa0e8f02a780b94114203c30326413e610ae085d092d83cbc10b20b5f08878179c0bb205ef02f8821d411360899044f84d7411be0053019280c3c01c2036b85c180cf2048f0897044e8223c10ce0857001d800e41162000304598217c221e05e702ec817bc0be20875044d82264113e135d00448020c064a030f00708449c067a02ab015980d740696035706a782884230601fd048080304048e115a810cc13fc112e0517029284e5410e2089d042e8496c1e5e0859042b822b412860951027584d041126000f07c2824dc00760db9042f8179c0bb205ef02f88226c1132135d00498092c0882132d07ca83dac112a02fd015183ab4212202948065c4f24272a09b70438826f4113a047b023f811f4137609a504d4824141122085d0434821641546125b07978215c1fee01ed006580864115a1341000784f3a0433089d00f684e5410ba125b07978224410b2085704348252412b2021901b3836e422ce11d709df822541bee089a81b3c225c10b2085d042f84e94221e043b04ba84502043304fd04498215c10ba125b07978216416be01430448821a412920959028a8227403da139501b38226c277e116709d2816cc0b6e05ab010c82f7c11410219844d8224c113a03bf06b480944237602a3014883dec0432036982e68226206cf057b044a8475c14160003042f8115c1b6900cb84de822741fee04fd0449824dc03da1395042b8217424b60f2f042c826dc10e20cdd023d811f41376099b04d2826a4120a0891043482a8c05da00bb00658066c09f2094905af83edc226a095900a180664032a0f3d044b813bc06d608a106b98226c0af6089501688005c1c0e00b301e180d9c23d203bb01b4823ac27460e75043a816dc1c02004509d240dae113a0893049b807b4112208690306830341842036b06b98381c27a3089b02bd8225218430bc705ef81ccc17c6059f0343815360a9a0c20879ec215c10ba125b07978216416be0893049b822441e7a1137045082f7c0b7305b905f6413e60336089d027e8224c126e01ed09ca8224410d204f1027a813e4112e0195074b8096c049608a1044d81ccc0af6071b044a8303405a209e309e543fde2792139504db821c4137a089d023d811f4137609a504d4824141122085d0434821641546125b07978215c202a053d087582d7413ca04f1027a813ac001e0897044980784279e019b07ca83a5c04b6024b045083fdc113513cf842e8496c1e5e0859042b800ec1f0a0db9042f83324279b0093022b8226a2797089d044980784126e02ed00cd83ab405ce0e9701618228426c2089e89e4c4e5410ae085d092d83cbc10b209b7043883374137a089d023d811fc08fa09bb04828079c0a56052909e48256421d60b5d0278813ac2795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f015d83d3c1646028b05c782cc416d606fb03668235c16660b35079682dd407a20b73084d82dbc16e20897006684e8c26920b6c8013c215c10ba125b0797821641ae2089d00f68232c10e200270451800dc1136058502bd8224c112a0937082a400de10ae085d092d83cbc10b20d71044e807b4119608710448821a4277e003707d78066c112a) (ReplayFast.packedGroup 1 0xde026611d701688005c16ce02ed005d806f403360b2108ea82d94166e02e70558823ac11da08e5008b82da402da))))
def a0 : List (Nat × Nat) := [(10,0x6483141800b1054829c080011), (19,0xf007403981b00d106483001780b8057029c12c09004001240800370180098022005), (27,0x2000ff07803b01d00e106c03381980c906303101800bc05c02d815c0a9052024011c08c044021010207e03881b00a004f026812408003701800bc04c0110060028010005), (162,0x14e06701b80bc057027813401c007), (255,0x3641920c004081fc0e2040), (268,0x2f00d9064830013207102a810006e028), (287,0x2f00f804081e40ec074038815406e019), (291,0x2200f006c83501920c0048014008804001b80c005e0280088038018005), (429,0x8c02600b00370100064028008), (435,0x1b00d406002e012c0880420100050018), (436,0x6f03601a40c606002580ac040), (437,0x1f008404001e40ec07402c011007002400a0030010005), (636,0xd90648300132084038815408804001b80a0018008), (638,0xe1066831818008e03881bc08002f), (678,0x3e81dc0ec075833c15404b), (732,0x3d41980c506102100aa04d), (2534,0x1800a104c8100042011), (2536,0x1a20c9060018009c040)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1015580acc058e047b85dd84be2065f022f0027810c400c2008d0129c2e6400f10123842b8216410ba125b079782d7421d6089d02f48179c0bca05dd042f8227c112e0db900278018417560baf05cc82e5400ee003b017180cbc11fe08cd044984b1c14b60ee50450400de004e0015042b8217424b60f2f042c826dc10e20cdd04de8227408fa09a304d3826a4120a0891043482a8c03da01eb00eb807840a82089b044a8224c12ba0e6b02898141c0bd205e702f28177414b60e4b087582d741132085f044f8225c0c0a08a105fc80e04001e0db9002780184061211e905d082ebc17320ba5003c801dc0402036d0538801fc010a00ed0496823b412420f210059802dc059a08a3026e8048a004f001504de8227408fa0891042e821a410b20aa30013807b403ce053a8013c26f4113a002704488217410d20859055182414135209a704dd811f4136e047b042b8496c1e5e0871066e8005413460bf9001b8094c070208ad09a08003c128605cd02f8845f40a7e08950735827941f5e02c3027f8313a0be30871044e816d41be602cd01768228c022e02e282e6c26f4113a002704488217410d20859055182414135209a704dd811f4136e047b042b8496c1e5e0871066e8005413460bf9001b8094c070208ad09a08003c128608930963816141c5a0de504508150c0aa60d71044b84e6c02ae0517044a81404113205b501668228c022e0adb01768173411fe0d2c808bc045c113905cd84508215c10ba125b0797822b42682094301be82e5406da0061003780c5410be0fb5043a416d6001e02e5017680bcc0b670a4f069640e06126a0937016ec4b1c1141025384388215c10ba125b0797822b42682000f044e8226c03d603810129823c4120602dd06968228c017612d28129c250c10ae085d092d83cbc115a1341044d8227403d603810438821641ae20517044a816cc05c602e5012983d7a0b670857042e8496c1e5e085906b8821c4001e08690176837cc235a089309df802340aee085f02a1839ac02ae0525821082e5204a7089b01c0822740576025307a740b76113a0871042b8217424b60f2f045684d04113601eb01c0821641ae20517044a8003c10d208f10481824d4126e0d2d04508224c14b61301005d8182c0aee00b3044b8150c059a02d5016e808d426d20e6b02ad84efc096604b106694145e001e02d101618145611e20903005980f1601760d2c81c0c227403d608710434845f40a7e0895073582794189e038107d74094e113a089b00f5821c410ae085d092d83cbc115a134100078216404a609e304f284d840a86053f0450835c4126a03c48129c39d4113a089b00f5821c410ae085d092d83cbc115a134100078250c10b212ed036a84d841142093501298150c0a7e0d7101e2c0b0c112a05770449809441be602ed00cd83a6c076f016509ce4094e113a08a1049a8250c25da089b00f58215c10ba125b0797822b4268208710129845f4112a0c4f099580e06277e008d020f8217a04a7089d0450824d4113601eb04388003c10ba125b07978216410ae0d71012982254058702d107038438c05e60a4e8129c055c0a3a08a1044d814041132025304498296c12fa05b5012b832c204a7089b01158215c10ba125b0797821641ae2000f0128837cc05320bab0146801bc277d003780138250c10ae085d092d83cbc10b209b7043883374137a089d023d811f4006e08a301298226c079a135d01e2829e40df606d509764094e006e08a300138250c10ae085d092d83cbc10b209b7043883374137a089d023d811f404a6135d01e28416a04a70027023e826dc08f609bd044e8215c10ba125b07978216410e20cdd04a1800dc114603d1045084b1c1122086905518241413760015045684d0404a609e5073581cec076e089f0161814540af6117d031080e040ca50515844e80784126e08cd042b8217424b60f2f045684d04001e0859044a8313c05a20f99017380bb4007604ff86dc8217c08ae0bee81dbc26f4113a0027023e826dc08f60857042e8496c1e5e085904388337412860037045180f44114212c700f0823341122086905518241413760015045684d0404a609e5073581cec001e09a704d182fe4134a105b06d381b540e060ea907f28181c0e220897043a8016425be0381029d845f40c820637044a8313c17de07290168836e40fd611d481c0c11f4136e047b04de8227410ae085d092d83cbc10b20871066e8009c12860037045180f4411420891043482a8c120a09bb000a822b426820253028e80e040c4203b681e8c47a40776105a81dbc215c10ba125b0797822b4268209b70438826f4113a09bb048284b1c1af6060902fe837cc112e019b07ea40e061122085d0434821641546090504dd826f408fa09b7023d8215c24b60f2f043883374002a002704a1822b42682003704518094c0a3a089d00f3827940e7609a7044a8313c05a2061b032580e041e9e11e9045084b1c126e0a2f06f940e06113a01e704388416c100203bb07cc8228405170e4b04494094e10e2089d02a1814fc03da058502bd8224c112a093706f980b4405da02e7008bc0aec20b60f4e801bc009c12860015042b8217424b60f2f042c826dc10e20cdd04de8227408f6047d04dd8224410d20aa301d980eb4076e089b044f81bec20b609e30976812cc277606d902bd82264189e13b7029f4009e002a0857042e8496c1e5e085904db821c419ba09bd044e811ec08fa09bb04d2824141122086905518252416be0fb7089a8256412ba08cb02a1814fc03da0d710013800dc277a03b3000b84f42006f090504d2826ec137a047d04db811ec10ae085d092d83cbc10b20871066e82d7c1f6e0869089a8224412920959000a82a8c12ba0543029f8009c113a01ed04aa811a4134609a704d48228c006e089b09df84d74078a03bf073a822841d2206b9043a80336112e00cb846f84492006f08a3042b8217424b60f2f042c8224410d20aa3029f835c4113a054300f682d7c1196087102c281cec0af60893044a824dc006d) (ReplayFast.packedGroup 3 0x84f110f02f78100c085a0427043a8227c061e0507015380a34052a008300448098422d20b4705a282d0c169a0b5b059f82cec1f8e0b628283c0804068202ab01598173209ff02c7047384ed2068302e3018280d74052a0211810880d0200d3089d044d808bc10e2132f04518225c10ae0859042e8496c1e5e0b5d0007843ac115a088f043380cbc10be110f02f78100c10ea089f01878141c00d6006902f880804042602950182813fa0be302a7010580834040e028d014a800ec01120261047d823bc11fe00c9005b8246c09bb04dd088b4173603fa0201097c807c41775050785d282e5409ff01fd010080b8c05ca))
def a1 : List (Nat × Nat) := [(19,0x6c03241800b1054829c080011), (27,0xc906002c41520a70288120080011), (52,0x1e00e006c83501920c406002dc15c095048021810006c02e015c0a004c02401180800300140098022008), (101,0x12008402a81400920350180080022005), (102,0x6a030012008402801240800350180080022005), (139,0x1fe0f007403841b00c005c02b814e0860348124080026), (145,0x3c01d80e106c833c1920c406002a412a090046021810006c02b814008c040018009802200e), (264,0x2f00f804001e40e806802f81600ae053), (297,0x4c02180b0046013008003201600a0038010007), (325,0x7e83841a00c40600230098040), (353,0x1e00ae04802000e206c028013c06002f013004401c008), (366,0x7083241800a904281f0098040), (407,0xd904a82180c205702a811804c0190088038010007), (416,0x7c03c01c008003c81d00e206c03401840b805802b814c0a0030), (448,0x7083241800a904281c40da040), (475,0x2980cc06483000d806902e0124080011), (482,0x12f04801400920300178044018007), (488,0xff07403841b00c005c02b814e08604081f40e2026), (531,0xff07803801bc0da06c83501920c4061030016e0a204e026412a08e04282000e206c03501840b805802b81540a004c02401080800300140088022004), (573,0x3100e406a03301900980480228108044004), (622,0x3fc16e07e02d010007e03a01b007803800a), (639,0x3c015c08003881b00d605001800bc04c00e), (643,0x15407c03c01c00d406202000f207403881b00d406102e01600ae05502801300900420180088028004), (650,0x5702400dc06d028012406002f013004401c007), (651,0x1e00ae04802000e2050027812406002f0130044010007), (658,0x2e20b704c825c10c0460130038010007), (729,0x12e08802b812006e028012406002f013004401c007), (730,0x1e00ae04802000e206e03601400920300178098022007), (742,0x15406a03100e806a03301900b805802b81540980480210088028004), (760,0x5541fe0e005b82d015c09004001f80e806102e01600ae05002000d806a030017809803c0140088038014008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x891042c8215c10d2090504dd826f408fe09b7044e821c419ba0027001b8079c1ae20015044d8174c0bce05e502ee8226410be089f07a78225c0106094905af83edc08d208cb0023804dc064a00ed00328390c05de007d006c82dec048e00898067823f4147d008382f283d3c0bce085f02e98226410ae085d092d83cbc10b20d71044e8079c115a094301c084d04001e014f00308082c00d30b95017140056004e003700be8215c10ba125b0797821641ae209bd044e8079c002a09b704388337408fe09bb04d18269c120a0891043482a8c011208ab000782d7c17f2020f0041822640bae05d902e884d741e9e085f044b8145c00d10083842b8217424b60f2f042c822ac16be08710007822bc1ae2089d00f38053c0192089701978020c0bb2085e8064c17840ab6089e8041c053c10e2000f01078215c10ba125b07978216411560b5f0457814c402fa0d71044e8079c019205b1044f84d741e9e05f3028b8443c08060895043a84da4061e135100418449c1e6e00e1045182234045e012302f88240c040303410100408be26b6022381258224a041f08af042b8217424b60f2f042c835c40ba605e702ee8226410be089700a780cba01130027001b8147c0a62017d042b8217424b60f2f042c835c4137a089d00f380054136e0871023f826ec134e090509a082d74115a08cb04aa83edc03e2135d07a7802241f3e05d3031d822541132056d016a84f1203e3017d042b8217424b60f2f042c835c40bc205ef044b8217c011a0047010c8455a011308cb0044822640a3e053100be8215c10ba125b0797821641ae2089d00f384d741e9e0f9f084484f14112a02d502b6818c403e2089702f18217c011a10ee80f8c232c115a017d042b8217424b60f2f042c835c4113a01e7009b84da409f200c180468217a0113017d042b8217424b60f2f042c835c4113a01e702eb817640ba2135d07a78217c112e0f9f0034c023426d20894801bc009c10ae085d092d83cbc10b209b7043883374137a089d023f826ec120a00370034815141136008902ed8175c0bb205d1044f84d7410be089700468173426820b5d0060811a4111900898013801a40a8a089b001b8005410ae085d092d83cbc10b209b7043883374137a089d023f826ec134609a704828224410d20aa304478219c1132022f01908227c26ba034b045682fe42682000f02ad8225c0be6110f08a78100c10ea030f02e68022422d20b61059c82cf416b20b4b056c8229403e20577044a8054c05a202ff00e183dd2040f08f10703407c611320207044b821c410ae085d092d83cbc115a13410007815141136022f044e8223c10ce089302cf82334126e024b09c2813fc265a08bd0460807c40402030101538083c04460e9b014a8065c063202ab015980984177a0cc5097e8152e1152054b05a44081e112e0871042b8217424b60f2f045684d04001e0545044d808bc113a020700de8054c0aee0893049b8092c09fe01f101004054e112a02d100a9829720b9b089b0438822741f5e10f9044a815dc1125055b842b8217424b60f2f045684d04045e085902f18102c10be087506dc8023401f2051388d6810b600fa0b0881a5c0c84113e00270034815141136022f001b826dc10e2047f04de826ec120a085d092d83cbc11220859042b821a412920b5f07db822bc0182089702f18217c1b72008d0076846b400fa0e228060c232c0a8a089b042e8496c1e5e0859042b8030410be0db900468011c235a0219803e80d6a01830545044d8227426ba089f04478219c10ae110f010c821d406ba034b01a98237c061e0053007083804224e0a21048080aac01820e07017282254058e0577044983cc4183503218013801a40a8a089b0117800dc002a09b70438826ec134609a704488217410d2085905518496c1e5e085702f0817bc112e085f06dc80234235a007d010682d7c1f6e0213802380d6a041b08ad05fc84d04009e01558030801e200d3003700138005410ae085d092d83cbc10b209b7043883374137a089d023f811f4137609a304d3826a4120a0891043482a8c0a82095d0735827940a2610eb05ae8226417f2000f00aa801a4041605e100648225a04170857042c8217424b60f2f05ae843ac26ba11e9044d822840bce12c7042f823340c1900c9842e8496c1e5e0859042b817940bde089b02ad8217a00d30857042c8217424b60f2f05ae8144c1132015504388003c112208690551843ac17f208ad062782274111e08670034823c411fa09010481824c412660935049b80e0411420893052d8226c0c1e060b01178225c0ab6085f0887817bc08060875044f80c3c024608bd010983e1401060089019081734054e020b01068088c052a00b7006480c6404c2134e8190c0aac0592032105dc802ca042700bb0103802cc059205cc8091c00ec0532020705d580a54042602008034c215c10b2085d092d83cbc16ba0513044c8055410e2000f0448821a4154610eb05fc8048c00d208cd02168178c10be060d86dc84ee2085b089d04388215c10b2085d092d83cbc16ba000f027f822641136022f08758225c0496042d02ad8217c221e05ef043a8227c061e01f102d7c100c0401055b85ae836e4065d01f180f8807bc1136024b011782274111e08910433821a421f2008d00418022410be05ef08a780d0422d20d4105b0822a4167208a7059e82d1416b20b4305a582d3415b20b5b045282cfc16920551859d825c416c5042d844e822641136022f04388092c265e08a3099682334001e088f04488219c10d2030101538081c041e0223017180b94051a0295001d80b54011a008907bd80984117a085f02f78453c113e116905b082ce4167a0b5905a582b64114a031906a0822a41692097109908152c0a8e0196818cc0c64084f01f1010b4093e138a0551030a401a6113a0871042b8216410ba125b079782d74001e04ff0289822641136022f00aa843ac115a088f04488219c10d20893052d8155c0b5e097d02a38157c0ab60897012784cbc1146006906dc8109c10bd) (ReplayFast.packedGroup 2 0x8d30481823fc112612c704f98154c1142063f030280c241412020b01b6400de113e085f042b8217424b60f2f042c835c41122086904a482d7c1f6e046904aa811c408c608cb0023804dc064a00ed0032821c41c86090d0177801f401b20b7b001d8475c019e08fd044a802bc023208a30310815b40cfe0027844e83d3c05cd0015842e8496c1e5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x85f02e98226410ae085d092d83cbc0bca0545028f81774112e0037045684d0400c2014f04a18227c0a560535042c835c4002a0cdd04868003c01060baf05d5834b41be6) (ReplayFast.packedGroup 0 0x15f0e2b045480abc11260d1d09ce4020e0bce))))
def a2 : List (Nat × Nat) := [(10,0x3241800b1054829c080011), (19,0x2e00f807803000dc06c0280124080030), (27,0x7c03841a00c606002a414e09804802100ae0550280124080011), (52,0x1e008604001c40d8068028011806002600b0038010007), (65,0x7083641920c0054829c120050024810005e011), (68,0xb804d81e00b603b01c40d005001c00dc06002f013009402c00f), (87,0x1bbc2980c906103001520a204a024811408503c81c80d205c0248110080011), (96,0x1800980308100042011), (145,0xe006a024010c08003a01840b805802b81540a004601800980280110070030010007), (169,0x53819c0c003881840ae05002000bc01c007), (170,0x11804c01600ae02000c8050010007), (248,0x1f20d90648300120087030814009204001b80c0022005), (256,0x5501f00f0070035010007903a01c40d806803081700b005702a8140060014), (259,0xb803c0100071028013c05e02b), (262,0x15502300c4052026011808804281600ae0550100064014008), (265,0x11804c01600aa0370100064010005), (268,0x8882600b00370100064028008), (273,0x1980c003081740aa040), (279,0xfd068031018008c03081740aa040), (295,0x3801ba0d406582700b804d), (396,0x15606b01e40e605802b815408c016), (531,0x15606b01d80e605802b815408c016), (534,0x11104c01600ae0380100064022007), (649,0x155013009004501600ae05001c00bc0400190088028010007), (677,0xe046c5067832c0b404b), (680,0xc1c5a706d828804401e), (727,0x2a80d404c825410a07402e01600aa052)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46500a78224410d2085905518044c112e04f1066a8103c0bfa09a102dd817040d720be303618227c0d1602bb01928126422ee033b01a680d64019e0833010b4044e258e0381042b8217424b60f2f045684d04002a002500138119c08c2088d00358263c10be006f007780044112a057b011981194029e085906b88224410d20aa300258013c02620875071582704022601870561812a402fa048100c084e6402f10187811981aec0d8a089f015d80c942566017880bec21d413820131048b808cc111a0857042e8496c1e5e085906b882bd4156e089f099d80aec064a07af0415805e41c520d4700d28023c0e8612b1055840536138206b5025482804156d0113843a82704111a08910434827c41b2206b5057a812a4113e0f4f025280c9402f201870068403be10be0233042b8217424b60f2f045684d04029e098f04a1821641ae20891043482a8c17560bad05d382e6417520077006483354112e00af00258013c1142087505fc814a4028e051900bc803a405760a5505778227a01d3124b044e40326136608d304af800ec122e089d091b816440cde08a30354831dc26720f53044a402be11220859042e821a4009e0e2b0964401be1122085d043482164154600ed0077803a419ea089e801bc215c10ba125b0797822b42682014f04a18226c004e0025042c835c411220869055183374121a000f0037800dc0f5604610402811941552082304468207c00d60bab05cc82e8c1be60d2d08d68224c258e08fb09ca81ff40b0a0e2b04508150c0fba12eb08a8817ec112e022700418443c00ee085e8041c452410e9006f842b8217424b60f2f045684d04001e090d042c83374029e0943044d8009c004a0d710448821a402fe0671033781204113a0083096382284241e02ed05ca8018400de085f0044c3ccc19e10083844d819bc113a038103388227c0462048100bf8243410ae085d092d83cbc10b20cdd045684d04029e09430013800941ae20891043482a8c0106006100378217c274a0cf1020083cec112e018106874020e119a066f044e819c4113e017f00078243410ae085d092d83cbc10b20d71044d82e5417560e35017383a84007e0df303e980b4411460459081f400de10ae085d092d83cbc115a134100078243410b20cdd00a78263c1286089b0013800941ae200150448821a41546003704a784e540a5204eb02788224c112e008901138121c08ee088d003582eac175a0bb1001f837cc1de2045903df8228419d60a8f04c581f0c25c60215095780ca411450037842b8217424b60f2f045684d04001e090d042c83374029e098f04a18009c004a0d71000a8224410d20aa3001b8020c01120487023b822341cd6006b02a182eac0b260df28044c215c10ba125b0797822b42682000f04868053c1286085906b884d340f52085f07ae837ca0107089d042b8217424b60f2f045684d04029e09430448821a410b20aa3044984b1c0b0a08a102a1839ac08ee131f09a680afc10be006105ca82b9407a21216801bc215c10ba125b0797822b42682000f04868216419ba014f04a1800941ae200150448821a41546059102a1839ac13ca0477098f84d340f52081504098217c25d6006105d5837cc112609f307b184c02004f0025000a8224410ba0869042c82a8c03ce016100ad8074c0b2a01dd00b48059c113a124b044a8224c0cde0c7d0576827cc22060a09045181aa410e20749016d8277c0cf2090d0013800b609d6130102ae8150a004f0857042e8496c1e5e0859043883374113e08a3018d822840cde0891043482a8c111e086704a483edc12ba011902a18466409d2089704e980c241aee092f062580e940692037f05db809e404e2038f005a80d9411e208eb047680db4176a12828012c005410ba125b07978224410b208570434814d40a5605d302f3817940a8a05dd044c8217c113e089700128079c03a601dd00b4822741902089504498228418fa09f3088182824061208a3043881d240c7e031b066e83d1c14b6034d04b3825241f6e04690076801941969002582ee8225c0bca089f02f38217c0ba6089902a2817a40a560535042b8217424b60f2f042c835c4002a0891043482a8c006e07a70013821c4004a07c90640822840612002d09a0822b4008e013707db803b400ca0077010483b7403fa089303e083ba2005b07a906b8822ac115e014f00308003c16be0b9904c78257c090e0bf9008181e6c00ed00258013821c4121a003703d381774112e05e5044f8179c10be05d3044c817a410ae085d092d83cbc10b20d71044e83d3c004a002d0455822bc029e006105af82e9c172a01790907804c405b9002d87a782274121a07a7044f8217c10ae085d092d83cbc10b20d7104478219c26820b5d04568232c008e0137023483edc064a00ed0032801dc05de00d900c180d1416f600cf0068805e4208608fd046f82384022607af00a6824f405ce12e501638283a004b089d04868217c10ae085d092d83cbc10b20d7100128003c0056134105ae822b4008e0137023483edc06b6032500768019405de00d9004482dea004f003703d381ea40bca089f02f38217c0ba60899028f815140bd2052b029a8215c10ba125b0797821641ae200150448821a415460463023082aa421d60b5d0446811e40206095f00a780184064a0b1505fc8103400ee02ef010d82e64042a001101ef800b40f86089502b68032402fa06930013400de0bba089702f28227c0bce085f02e9822640a3e054502f4814d4002a085d092d83cbc11220857001b822b42682008304388118408ce088d0192803b4015e00110009822540192017d044e83d3c122e0d4700ff8228c0d1e0ae880bec147c0a8a05350342815c40ada0639030b84c24242a0a4b04f6820e425dd00c9848480e0418ee089c8057c217c111a00ed044c80c9410ae085d092d83cbc115a134100308053c1286085906b88223c11220867043482eac175a0ba705d882e64173a0cc3018c8085c1c8600cf0068801fc010a01ef00fb8013c03ea091b09b2802bc02f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5bb0204807d4113e02bb00f7407d60bfa0671039f8377c182213b1054f8261417a101ef81a2801f4122e057b042b8217424b60f2f042c835c4113e0ded03a180eb42762018783108228a02fb06b903618227c057612568089c215c10ba125b0797822b42682001500128009c10e2046702308223400d6098f042f801bc01de0011044a8004c0466) (ReplayFast.packedGroup 0 0xbec15ec131e0857042e8496c1e5e085906b88224410d208970278817f402fa))))
def a3 : List (Nat × Nat) := [(18,0xe106c83241800a90538124080011), (19,0x1c20c906002a414e0570288124080011), (22,0x3bc1d80e806c034019e0cd064822010a04c), (27,0x3241800a905382140c0057024810005e011), (55,0xc906002c01520a402000e406e019), (65,0x13406002d00fa05502000dc048014), (68,0x4401c20d806103001700a7051026412c092045014009204001800bc030011), (87,0xa603241800a904281f40aa049020006402a011), (100,0x14e08803841920c005802bc15208d042815c0a0046020004401c008), (116,0x3f41c20c906002a40e0040), (119,0x1c20d806483001600af054826010a0570280124080038013005802200e), (137,0x7e83841920c0054829c13008503e01c40ae04902000b802a011), (166,0xfd07983b01c20b505202500f8034), (190,0x17808c84401fa0e6070836019e0c906002a410a07c03881800b005702a013409204001c00dc060011), (195,0x1c20df06783000fc040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb0059823c401de089f011880aec03e9027184868215c10ba125b0797821641ae2089b07998475c048f05930325407d605da01810173805e40b22066f00e1c051c0a8500ef845081ccc269a08cb042b8217424b60f2f042c835c4112208690551819c409960aa70583833dc13220f8d07fd8369c0076089303048066c22d500d184388005c05a2090d00128215c10ba125b0797821641ae20891043480bfc038601bd005983ccc23ae08f103e481e8c05ce0cf1026583d3a0193001708d8809d4223d006b844d84d34221e087504388243410ae085d092d83cbc10b20b5f0465835c4112208690551815ec00d608a3019480344075a0231015d80384019200650077817f403ea06710265821341bbe13c70799407d6075a011901668401414560741031283eca01df0857042e8496c1e5e085905af8443c10ea08df044b80d9c061e013700298132c1706033e8068c4d341122085d0434821641546089f033881cfc0996136108f781be406ce06af03f7848aa01930119016680c94057600e101d68033c05ee00db08d9401ae1136057b042b8217424b60f2f042c82d7c11be0733074a83fe408a6045702fe800de224a08968006c226c004e0025042b8217424b60f2f042c835c4002a08910434822b41286134100a7800dc10e2046102338223400d6000d09a68443c1b2e0875044f803840462032500688245c070202bb007782284258e01f503a180eb4114600c9044a815ec0c420e9507fc835ec1e7605fd03048085e0336020f85818225a019312c7042b8217424b60f2f045684d04029e0943042c835c41122086905518004424be0ba705d483cec250e00c9073384e3a03eb089f015d8245c064a023100358053c10ae085d092d83cbc10b20d7106a3837b40cde09f103a082e7c1dc2011380088225201df089f015d8245c0462014f042b8217424b60f2f042c835c41136030b049380eec06760d4701ae80d6406fe0b9f02c88210c109e02eb094a8004422f2139b092c40346113e088d0070821c4113a00e902c8819bc11420ecd01858228c074e0bd9019e80474173e00110009822540d0a0d6d063b4003610ae085d092d83cbc115a1341001b821c408c2088d00358119c131e089b00138009410b20d71000a8224410d20aa3042f808cc00de00ef00088004c112a057b00068227401d2066f034282ab411420c7707668292c113e09b306b68228c0e920325008e836f417b200d901848082c00ed000d844d8215c10ba125b0797822b42682001500128009c006e0871023381184111a006b04c78217c00de00ef0008822540af6001301198053c10b20d710448821a41546091701c08044c114201f503388091c041e000d00b284e7c057e0aef0243821d4124e027101e181cdc0dde08a3010b818640c4a021501818086c043a03790172801dc019e00d101c28097601860370810bc215c10ba125b0797822b426820011044a8226c070208a100fa819c4122e057b042f808cc111a006b00a7821641ae20891043482a8c04f20221010b838ac009a0b25017780364043602aa810bc228410be0233042b8217424b60f2f045684d0400d6014f042c835c4113608930140813c4273a0ef1012e8194419de05c3004782c941c52021b03dd8085a044302fd00d080884055702e5093b8033a050308a104938225c00960259013fc0c5425ad0279848b8215c10ba125b0797822b426820011044a815ec0026050108bb8150c0ae6084109ca813ac106e02e505688224a04e30857042e8496c1e5e08ad09a08226c070208a100fa819c4122e057b042f821641ae20891043482a8c04e2050103df818640a860cb7027583c5a04e308a1043a8249c11360381048b815ec10be0233042b8217424b60f2f045684d04111a006b00a7809c41a92064b074a84e6c0c4a08a3090c808540606021d01bc80b94148e00ce8138c21d41136057b042f808cc10ae085d092d83cbc115a134100358053c1122085904348023c1656019d010d808540c4a065309cd825e4273a0e2b02fd80986009a12de8123c21c411360859042e80ca4065a08a30347818841b020af3039b81cac0c96072504bc8271c041304df04b94003610ae085d092d83cbc115a134104c78223410be006f044d821c400d600ef000882254070208a100fa8004c001a023300a78083c0412121901d480f0c0d1e0e950310845dc011e0b2b006c8086c019e00d1010a8085c12360f09049580a0404fd020f83388263c111a085f0037821c410ae085d092d83cbc10b20d710448821a41546068503a28393c1dc20d6d041a8033c01b201a1003b802bc04170cd5044b4082610ae085d092d83cbc115a1341044d80e04114201f503388245c0af6085f01198223400d6014f04c7821641ae20891043482a8c15b61065017780bdc05fa030301be8051c16560077006780344015e054300428023c12360897028083354081e0215010b8259c12560625044983c7c0ca20f19012e8249c0186036c80fac245c10be02330446801ac029e089b044f847a40576032506f68351c06ba034501a680d64108602eb0595836f4042a0389004783a7411450113844d80e04122e0857042e8496c1e5e08ad09a080054004a0027001b821c408ce04610446801ac131e085f0037803bc0022089502bd808cc258e01130427807d4113e11e900ffc3d3c231101f5841f8206c0fa2085f042b8217424b60f2f042c835c411360891043482a8c15de087500fa82cac00ee008f0025805f203eb0857042e8496c1e5e085906b88226c00fa019d071483bc4011e017d86ef8225a0227089b09638215c10ba125b0797822b42682001500128009c006e0871023381184111a006b04c78217c00de00ef0008822540af6023302328053c10b20d71008982c9400fa018300ce8086c02fa013100bc80aec113e073f00fa838a4011e0aaf00fbc4ac41fa901f5848b8226c0af60857042e8496c1e5e085906b881efc0f6e0fd503e082bcc276208a30312807be0652021480bec0d1400fa089b09638245c02f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85d092d83cbc10b20b5f0465835c4112208690551802ec236200b30451823c411d601f500b280aec1a0a089f0748821d200d708a104488216410ba086900068252408c6087104868215c24b60f2f05af8232c08e2095504ae8256408d2113507db8226c004e002506b8800541546006b044a80b44002e014900648228c0e6600d100db818a404e2) (ReplayFast.packedGroup 1 0xd1844d8224410d20aa301688005c029200d108eb800fc0b26004107f181ee4151e0893006481f0c026609370451806dc15a601c707d44034610e2001701688243410ae))))
def a4 : List (Nat × Nat) := [(6,0x1920c0054829c10a06002b8124080011), (27,0xd40600240108050024810006a0300120080022005), (53,0x6483001520a704c81f00e206002b8124080011), (100,0x6702b80fe06e02b814009e04601b80bc04c011), (104,0x7e83601920c606002b8152092047022810807103001600ae050027812408003701800bc04c0190088030010005), (137,0x19c0c0020004401e007), (190,0xfd07c83841a00c005001800a8040), (225,0x7403601a00c90630220092045), (247,0x15606b01fc0bc05802b811806e016), (250,0x11107083601920c605482200e206e03601a00b00500248118060008), (251,0xa604001c20d8068033014007102a8134092011), (255,0x3e01e00c004001e40e206c02c015c0a004902000e006e030), (260,0x7f836817e0ba057827012408a), (261,0xc906002901180880428150080015), (263,0x2980d406603000d805c0268124080011), (267,0x2220d406603000d805c0268124080011), (272,0x29a0f006b02d810007f03b01c40d805802b814008c03801b80c004c016), (291,0x8003841bc0d80648280122060), (302,0x2f80fc04001f40f406c01e00d4066015), (304,0x35016809c04c025406a019), (319,0x7e035010007d03601700ae05502200f006a014)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b07d98114c08ae042b07158224c253e0da108f48225c01b305fd0450401ae002a089b00068009c122e0899030d800941122085d0434821641546125b07978215c0b22066f03e481ce41d7a100f022b8211400d60871023181a0421d61215035680e0411260c7b0044c3684112d006b800a8226c001a0027044c800940b22100f04228186c1d7a0457042c821741122134d043482a8c0cde1389039c81f24100601e7048b8443c10ea125b07978215c104a0f3307358066c0a86006b04a482d7c12b208df089283b54112d006b80a380e0409d6139c8013c22640c36134d04488217410d2085905518496c1e5e0857044e848dc0b22066f039c827b413de0ecd09c48292c1582087104ef830ac19ba12ec8006c226c004a0857042e8496c1e5e085906b8800541122086905518009c001a094905af83edc12ba095502318232c10e2006b044e803a40b22066f04508150c028e00890451831f4246e0739044a82424136609f3052580524112600d907c68475c247a019b031484e7427360fb2806cc22540292001704868232c10ae085d092d83cbc10b20d710448821a41546085f01198019401be02710047832dc19d60629091e402261136006b044e81644004a0891042c8217410d2000d04a4825741546066f02a18051c01d208a10231821c410ae125b079782d7c11960471023483edc004e0d71000a80ca40232008901568217c04660065006f8344c01b201a1010e80d3400ea007700478011c112e11990449824e4032a139b0324819440e920745030c81894113e021500af847aa055b0fb704488216410ba086904a48118c10e20119044e81644004a095d0551819bc0a860147042b8496c1e5e0b5f0465811c408d20d71000a84d341eee0875046f80ab401be004505c08344a055b0857042e8496c1e5e085905af82274269a0f77043a8237c1f6e032902c8800941122086904a4825741546066f02a18051c01d208a10231821c4121a08cb02388256408d211350013835c401a20f33022b80d0c171e13ab002a8225c274a04cb02668114c24a60231006dc0e9c1ab100d1843a8249c10ae085d092d83cbc10b20b5f046f810ec087e04cb026680154113e0b8906384031e10ae085d092d83cbc10b20b5f046f8243411960d71017680ab416ed008984388225405ae01490064401ae11220859042e821a4001a09490231821c410ae125b079782d7c1196047104aa8257412b2046907db8226c004e002506b88005400d6093500688031c01b612170044816440b26057b0871822520113000d07db8224410b2085d04348252408c60871044d80094004e095904ae8255400d600150234811c401a200c7006d8228c0232032901668485c121a1135004480bb405e603a30799846c407160895053583d0c1a7e064a8044c0b34269a110f043a824d4121a002504488216410ba08690172843fc0576089f026581d14275e0088806dc226c269a110f043a824341122085d043482164154602ab015980c0401b602b5033781ce4099a00e102a180d9c087a089f02db8386a06030857042e8496c1e5e085905af84d34221e0875046f824d4121a08cb06b88224410d20aa302c88164c0af602e501738225423d2016508eb8132c171e02db802a810f2056b0891042e821a410b20aa3044d84d34221e02b3042b8496c1e5e0b5f043a8237c121a08cb06b88036c0cde07c902a18051c056a0b8f07998475c1d3a0894815ac4d34221e0875049a824341122085d043482164154607df002984e94087e0897026583ccc113e11e901a184e9c1bd902b3843a8243410ae085d092d83cbc10b20b5f044d80bb4050202ad879980154087d00db89a6824d41122085d043482164154602e50173847a4078604cb09d980d9a018f089b09a68443c10ea093504868215c10ba125b07978216416be08cb06b881fcc0ff20065006f8011401b60281006380aae05a202d5082682252018f004503f98249c11be0935017280b9c23d203bb00b2805fc09960b89073a81fd4018d0281842b8217424b60f2f042c82d7c10ea08df0486835c4113602ed017a847841e661149044983c3c112d00db845184864059a0329008c8448c05c900d184388243410ae085d092d83cbc10b20b5f06b88223c10ce085f01198019401be00d1006d8228c243202cd019480464019e02f7006c80e6421fe007501c780ad4055a01f5803f806fe010a0f1a806dc217c01be00650119824d410e2090d04658215c10ba125b0797821641ae2089b0448821a4154600db044a80b44002e01490138806fc0b22059308eb8438c00fa01f508f4801dc057e0aef0022821d204e308cb06d6807fe00fa003e80dfc225402920871000b80b4410be00650119824d411960857042e8496c1e5e085906b88226c1122086905518023c15a6139b00ff818a4036e01bf00de8071c00ee11d7045b83f8c273901ff8047821c405a20233049a8215c10ba125b0797821641ae2089b065b83af407860737082a83d3c0f5213c4806dc217c00ca0233049a824341136057b03108036c011e0cb7074e80f0c0e6e01ff044f4036e1136062102bd8217c121a0857042e8496c1e5e085906b8822441b5a02ef003e846b40f9207b902b6815cc05aa068703da80b9c02fe0f4f02a182bcc0a9e09c509774034610be00650119821c4121a0857042e8496c1e5e085905af8224410d20949044d80344112a057b006d401ae11220859042e821a4001a09490231821c4121a047104aa8257408d20fb7042b8496c1e5e0b5f044d8009c004a00150450801ac10be0233003280344112a057b006f8036e01b608a303998188404e20cb7003e836b201b7085f0032808cc10e2090d042b8217424b60f2f042c835c411360329008c8033c05ee00d9006d801d400ee008f00238225c059a00b506ef848cc113e0f4f07674037e01be006f013cc263410e9027182bd81ccc0c42056d02b9832dc0ca60d7b03438455c0bee00ef83da84bba01a3023304388243410ae085d092d83cbc10b20b5f0465835c401a1) (ReplayFast.packedGroup 2 0x869042c82a8c131e04870265813340342021d07d981824273608a0810ec3d3c113e0917042b8217424b60f2f042c835c41136073b03998228427360ed9056a8225c08ae136e80d0c132c1e9e089f044d80e04122e134d0887821d40342073b039982b6c1f6208a080d0c132c1e9e089b01c08245c10ae085d092d83cbc10b20d710448821a41546))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x87100a3808cc0c960ed502298115c006d023387a78227c10ea0857042e8496c1e5e085905af8237c0e76073307ad8228405ea035d08b98031a0343089b09a68224410ba) (ReplayFast.packedGroup 0 0x37846f82bac0a86))))
def a5 : List (Nat × Nat) := [(6,0xc906002a414e06002b8124080011), (19,0x3fc1c20c906002c01520a704c81c00ac040), (27,0x1fe0f007403841bc0d806b83401920c606002d015c09904b022010806002b014009204001a80c0022005), (53,0x3fc1e20c906002a414e0990300124080011), (68,0x15501a80cc060024011406c02e0134092040018008002200a), (99,0xb883841b00c004c8258110084028012408804001a80bc030011), (104,0x3601800b4054828013209604402100fa0440200060018008), (108,0x1c20dd06a83000f8040), (109,0x17807c01fc0fa07903b0160070035), (111,0x6483001600a902000e406e019), (119,0xea06d03301960c90610244092011), (208,0xff07803a01bc0d806803241800b0054826410a0710300124080011), (223,0x3f81f40f6066032010804402100f006402200a), (250,0x1fc0fa07b0330190084022010806402200a), (255,0x8c81400600200088038018008), (270,0x2020ff07c03c01b00d0064830015209904281c40c005d0248100070011), (281,0x4041fe0f807803841b00c005a026412c088042014009204402000c005e011), (312,0x4c01600a003801800800320160088038010005), (316,0xc00548294080034), (320,0x17107f83601920c005a026410807d030014009204001b80bc028011), (341,0x1fe0e1064831818008e03881bc08002f), (342,0xe106483001520a704c82100fe07002b8124080011), (365,0xd805c026412c08801a806002a005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d300ee837cc0076087100088004c112a0501030c815b40a86068b079a400de113e03a7042b8217424b60f2f045684d04004e085f0122800341132089b0012821641ae208910434803e40172088d002f80c741ab20345003b838c4009a08970715813c41126003700ee803a4109e0917015d844e20173089f0185803e4048a0857042e8496c1e5e085906b880054112208690551811dc08da04610438824340172131f01608236424aa1312805cc227c02fe066f044e8079c22710037844f80c2c124e085f007c80e9c10ae085d092d83cbc115a1341044d8224410d2085905518017c063a0d5901a280dfc00ea007707188023c009a089707158224c127210f7056a817040ca2066f02e28150a004f000d044d80094002a0891042e821a410b20aa3092d83cbc10ae134d0887821d4004e08a3001b802e4113a00e90337822842712088d00638227c074e00d9045684d04013e021d02a1839ac15520869042c821741122089b09a682a8c002a000d0013802e4113a066f09c48223410ae125b079780094114600370063803a41142089f01d380364115a1341004f8443c10ea021d02a1839ac063a089902808225403a6001101408225c18f60ad7024781d9c092e075f016c81e0c1a2a0751020081d4c0eea074f03b78055c0ed6075b064980c2c0f0e0789007081d940f22078b05f581d8c1ee2078103c681e140ee2078f03b081d740eee077903bf81d340ed20479061b8259c0eda089305868083c2736077b02e08171c0b8a05a303aa81df40ca20773022b810d40eb2075703a54083e11420893049c8227c074e0d2901bf80ddc076e020e8140c21a410b2085d044884d3415460015044e819bc2712088d042b8496c1e5e08ad09a08027c004a110f043a803a4018e089f010e8150c1cd608a10185803841ae2023906ac80d0c06fe023306948441c12120903056b800ec09260f968119c4e6c04b2089304b383d2a043b08a10278813ac112e0893012c83bc4127203770694403661146088d044f80c7411320891042c8217410d20949089a8256412ba047102318309410e206190535822542362039705ff4031e113a066f09a68132c275900b98451800dc269a08990012800541122085d043482164154600b90401819bc0fe6138904468031c113e04cb06cb848ec0e8a01e90987839ac131e102f02a182564186a05b701b34031e10b2085d044884d3410d20aa3000a802e40cde1389044681fcc0f92080300f38245c114600370887821d411320025042b8496c1e5e0d71015d80eb4109a031d0063803640702020f017580d0c059602cf044a814040c32056d02a181e64272a003a806cc223411460899042e8496c1e5e0891042c8215c10d2094905af844d412b2095d02318232c184a087109de818641f9100c7818e8224410b2085d043480bc406ba020f066782524272e016304ac8031c10e100b980f38245c1146134d0887821d411320025000a8224410ba0869042c82a8c01b2098f01c0807a4113e0f4f01d6802e415b60895017680d740a02061901078223408ee0461020f821c40b920f3303728400c199d020f81078227a01730891042e821a410b20aa3000a84d34131e01e9044f80eb41e9e0857092d83cbc115a134101c08079c122e110f043a80094059600b90173821c406ba046104468083e140a1181018980c3c11420ec3044b402e6002202cb01d68079c122e0857042e8496c1e5e085906b8833741d4202f3010781eac08c20f9f0446823bc023200b88107c079c122e0857042e8496c1e5e085906b88224410d20aa3028b8114c0f4611b1063a8223203d3067106054036603ce09170451800dc269a110f043a8009410ae085d092d83cbc10b20d710448821a41546094905af83edc226a095904ae8255408e2046304658237c10e20119016680364002e11b106fd8475408ae07a307f1810fc11260055009982e1201b308950035c18641e85003789a68215c10ba125b0797821641ae200150448821a4154601e902c88164c0a66058502bd8227427120893044a82234119a0937001b8252408e2046304388005c27790037844e8245c10ae085d092d83cbc10b20d7104568263c2682048700088132c0076089f07a780bb4075a0ada8013c003411360025042b8217424b60f2f042c835c4002a0891043482a8c004e091700f3801ac006e05930294814cc0b0a057b028e8224c112a08cd049b8083c21d60b5d006c800440e760737001d83d3c05da0ada8107c079c122e0899030d8009410ae085d092d83cbc10b20d7104ac8255408c60aeb043883d3c05560a2f08eb403661126093704668216410ba0891044d84d342712088d00f38245c1132061b042b8496c1e5e0d710434822b41286098f09a08121c0022009f0265800ec24be0f4f01768066c202e120f082081724114209e306c8803640c9e0ec503048083a01b3114f03208112408560a1f05fc802261362071a801bc01ac002a089b00068009c03ce0917044c8186c004a0857042e8496c1e5e085906b8800dc02fe0671006c843ac0702021d032583ecc08a60457011982284258e0d7b02fe8182401110233844f8245c269a110f043a8224410ba0869042c82a8c124e11e9018584e6c253e12c707be40876002a089b00068009c10ae085d092d83cbc10b200d9087580e04006e0671044f805fc00d601e7048b84d34221e0875001281cec0e660adb045080bb406fa1295010e84e6c01c20ad5044683ccc03430461043840366006e067100bf801ac002a089b00068009c03ce0917044c8186c269a110f043a800941122085d0434821641546125b07978215c115e094304ac8118c26820fb70438803640e76073307ad808cc114208b701404036610ae085d092d83cbc115e1341046f8232c128601e7048b821641ae2089b032583ecc08a6045707de8449405da0897090780362006f006b000a8226c001a002700f38245c1132061b09a68443c10ea002504488217410d2085905518496c1e5e085700d08252416be095904ae8118c006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa300f38074c03ba089d044a8224c0cde05010107c13ac0a8500c781a180d1c06ba0857042e8496c1e5e085906b88224410d210ff044e84dfc0f5200a9047d834b20173089f01d38215c10ba125b0797822b42682098f042f8091410b20d710448821a41546005f018e80ce4068a034301a9801dc015e040d044b838ac09e20cd506328224c2212) (ReplayFast.packedGroup 1 0x63c223408ee046d0230821c4018e0b05019b8225c061a04f102058366a043b0891042e821a410b2))))
def a6 : List (Nat × Nat) := [(19,0xc906002a414e0990300124080011), (27,0x1f00d006483001520a704281fc0fa060024810006a011), (53,0x7f03c01cc0e106b834019e0c605702380dc04e), (68,0x4001fa0fa076037011a07c), (92,0x7c03841b00d706803241800b5054826010a07f03e81a009204001c00dc060011), (99,0xf8064830016a0b0054829c14808804282000fe07d03c81a00b0050024810007003601a00c0022007), (108,0xfe07c03841b00c005b02a414e0840400158080011), (208,0x1800b7054829c08002e), (244,0x7c83241600a90520264110028), (263,0x7403601a00cd0648318110085), (270,0x3601ae0d006483001520850288124080011), (281,0x1e20e1068031018008503e81740aa040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5f046580aec113a09bd02448257412b20d4d023b8223401e2015f00b8805b402d201650037814c40b22059702c3815f40a5211ad044982254068600bb00cd83e0c002e08a104f881cc40d560683033b848f4164202650136823c411320aeb02e483594273a06e305608225c0506033d03638304200df02c1043680aec113a09bd00bf830bc13e608930160821b40576089d04de805fc02ca01e50617801bc13e20f8304504030e063a0891042e821a410b202c1043682a8c0576089d04de80ebc02fe016d00b28079410ae125b0797835c4135609ad04ce8238c131e098d04c88252416be087504658038401860895063b815f40a0a0e13043882b5c121a1339070b819f40cf200b9008e8217c2712021d00498191c022a01bd00298225c0bc6119905f18150c11260f830155846b405320393014680e3c1cee0c2c8155c224410b2085d043481134088e0bd1027081c641cee05a702fc8437412e60899050e8107413fe05ca80dec232c11c603af00b68059403ca0b8f05bc82dfc170611af014680e3c067a0e7703e78461a023b0b5f0465807941ae2008d0022834141c82112905bd81e8c19c500c38160821b4131a087500708215c10ba125b079782164131e0b5f04658224410d20949047180c74075e016d00b2807941ae20269008d8030c011a004505bd82de4165207f101474046e08e204630843821c201870859042e822440582086d00bf821a4154602bb044e826f410be138901348215c24b60f2f04c782d7c1196098d043a82524063a03af00b6805941ae20c4d026580aac00a200c305ff4014610ae085d092d83cbc10b20b5f0160805fc11220869043682a8c0576089d04de8217c152e0875046f80384063a03af015780adc02be016d00b2807941196094906b88223c10ce0871023182b9c135e09ab04ce8264418ee0895013480acc023a011b024e8127c26720a3d01e98006c125e01b701cf80d54037a01c705c680e441ab2033d001d8014400a6105f045083a14230e08f7044b836cc1cee139c8159c0aec113a017f043880b041122085d04348216410da0aa304a482b9c135e0c77044a809a4133a0aa902318215c24b60f2f05af826f410be0a97043a8237c01c21389018e80ebc02da016500f28232c1ae202ab006183e1c0716038d0298816440b0e02d90449812741a86049b04c48138c25b209530387810fc00aa0b7905c180a54067a02ad812a8461a0557026900bf805b403ca00930214809bc0b220597028e80a3c150e0281814c8006c1985026f813481a941f0e0647050a4087610be1339018e80ebc11220859042e821a4129200c307c380e2c112a02670137814140cfa089900f8c176401a7041d06124030e10ae085d092d83cbc10b20b5f046f8038410be039901d282dfc067a005500298030c112e0bf1006940456113a089b045084b640d4a09f304498433c248600d9804684f0a017302bb044e80b0402fe016500f28215c10ba125b07978216416be089104348252415460c3d057780cd40f9a03310450821d403e20927046f8150c24de089702738490c1125002584518009411220859042e821a41292046304388243410ae125b079782d7c1196046907db800540f8a084b006c80ab410be0065006f8397200df0891042c8217410d2094904ae805fc1546002502a18227408c60871042b8496c1e5e0b5f046582564226a001500af805a402ca0d710617831f40e7209ef04f983234112a0a4b044984ba40052000d03e28099424790029880982262004f089f0006822641136002504488217410d208590551800a41292046904ac82574004e017f015d83d3c0a8600e9045080e9c01b2061b091b81ce41daa09ef04f9840f2004f089f001483edc063a001500138217c01be0891042c8217410d2094904ae811a4048a000d044c8226c004a0aa300378227401d2066f04508150c074e0147006c80ce4246e100f042380d4c121209f309ce401be11220859042e821a4129204630438811a41f6e089f00128079c075a100504288036200530027042f8227c048a000d044c8226c004a001504488217410d20859055180874005208a10963803a4122e02bb01d680e0400de00b9023082234063a033906a380d7413e20741076480b3c261100b9848b8233410ae085d092d83cbc115a134104a1821641ae2089b04388003c059a02eb0176837cc007e095f0047833ac151e0619003fc187425c5006f81d680aec122e08cd042b8217424b60f2f045684d04131e001504488216410d200ff0037803e40206088d043a8353408da046b0230830e4138211dd04388364405da02f3000780b341a5a0c3b001bc23a401650029844d80094001a0899010e8215c10ba125b0797822b42682098f00138217c113e0245000a8224410d20859055180e9c006e08750014803fc00de010304468353408da0461044e83d3c10e2118501c08483c059a000f017980df40b6a00b30058831940fa208ed044b82b2c1ef10029843a8227c074e0857042e8496c1e5e08ad09a08263c1286085f01228009410b20d71000a8224410d20aa3003f8059402be017f015d80b041e9e0487023b8223400be031d004f800a40172033d05ec82e7c023200110009821c4112a00c78342845da01730857042e8496c1e5e08ad09a08224410d20859055180c3406120897027883bcc08160c6502dd8150c112605ff0280824e4010b12d5044a400a610ae085d092d83cbc115a1341004f8263c1286089f042f8224410d2090d0438811940052033d018680c24112e04f1020584424191a0ad705f4828f20053005f01a282e7c00520b2a803fc21d4113e03a700128087410ae085d092d83cbc115a1341042f8091410b20d710448821a4017208f3047a823dc122e090d0074821c408c2046704468017c063a033901a280d3406a6037f0595801dc019e007f0042802bc081a0f19008a838ac1e3e0f110449402e610ea089f01d380094043a0857042e8496c1e5e08ad09a08263c10be0245000a8224410d208590551802e4018d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9bd02448256402ca006f00468024c10be0a97043a80474185e09f104f98228427160892808ec215c10ba125b07978216416be02c100bf8224410d2086d055180aec113a09bd042f82a5c10ea08df0465805c402d2016502988165c0afa043f044a801542525006f81608224410ba0869042c821b41546017f04a482b9c10e2090d042b8496c1e5e) (ReplayFast.packedGroup 1 0x23b0e0f0617401be05820891042e821a410b2086d0551805fc12920ae7043880aec113a))))
def a7 : List (Nat × Nat) := [(18,0x1fc0e106483001520a704202000f20700308124080011), (19,0x3e01a00c906002a414e07f0300124080011), (20,0xff07983601aa0c606002580ac040), (27,0x9702b815606e01800bc04c00e), (40,0x3f81f00c906002100fe079034818409204001b80b8030011), (55,0x3fc1920c005202100f20690308124080011), (63,0x70837c1ae0ce057023c10c00e), (66,0xce066030012006c02e01340880400180044010007), (92,0xf9068032418c0c005802a410808003c81a40c204902000dc060011), (97,0x1fc0ec064830014a07f03c81a40c204902000f806e011), (99,0x7883841ae0cf06482bc11c04e), (105,0x7f03e01cc0de06c035c18c0b604c821c0ec056), (108,0x3000c204001a00a0042011), (138,0xfe07e03e01d00e0068030016008003c81c009204402000a0022005), (141,0xfe06002a414e08704001fc0ec061027810006e011), (142,0x1fe0f1074034016009104702200e0010), (248,0x7f03e01cc0de06b832418c0b604c821c0ec056), (270,0x1fc0f807883bc1d80e806803241800b6058028011008403f81e40c2058022010007c03701a8060018008), (311,0xfe07883b01d00d0058028410007f03b01c00c2058028013c07c020), (320,0xb0824011e0500278080022008), (341,0x3f81fa0f407983b01cc0e407003601aa0c606283001780b605702a8142099048821c10007f03e01b80c2058028010007c037), (342,0xfd07d02940f2075030817409a035)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7016080afc0642089f044e82254137e0c3d00088228405ea08a30617827cc112608cd057e831a205eb0895044e80eac04d203010147827cc054a021f83548060e267201b6807bc215c10ba125b0797822b4268207a904888055c0a3a051f02908146403ca085906b8821a411220a5100bc8060c030a02f5044a81404113203310620821d4043e08d9065e82c74197600f7013380294111a089f045182314195606d5044e83f7c079a06fa8198c215c10ba125b0797822b42682085906b8821a411220a51042f82c2401e60061043a801e40f360c22817ac079402ae0857042e8496c1e5e085906b8805e40302018500c1822b4268207a904888146410d20891052880044007e08fb00528028c119202f5042f801e401e6079b0611821d205eb0857042e8496c1e5e08ad09a08079402ae085906b8805e4030a07a90488806040022003f047d8029401320871005181ec41b96088d03d38146410d2089105288310410ea0cbb044f80bd404d2026504518226409b20c8a817ac24440f520857042e8496c1e5e085906b88079402ae017900c2821d41976089f028e8147c0a4207c5010f80bd4060706d9044c4087e0f8a01e5043a823640f52091100ab8147c0a420857042e8496c1e5e085905af8257c1286134106b881efc060608950190805e405ea0185010f81f2c065f00a50196c23240429032183e2807940a420519016080afc113e089d056f826fc187a08a3045080eac060207b704f981aa40627055d02ab40c0e0f7e07c500f281ea412220157028f8148410ae085d092d83cbc10b20d71044881ee4146a0c9504f080bd4058202bf044f82274149609bf061e81aa40e8e08a104f980c0623760892817ac21d411b20179015080614198200a3065d82284193e00f709b040ad613ee0de28157c1e8c10ae085d092d83cbc10b20d7105af8232c1122086905168059402fe0c4d046d80b04113e05ef015a810f4055e079b05c740ad611220859043482174145a017f062680afc113a09bf01608227c0b2e0c3d0450817bc10ae125b079782d7c11b6015f00b6805a402ca0d71046582524083a079f020d8254c1132088d07f58226c05ae0097015a821d4265208a301d58099c06520215015482e4c1fb20a69004984944112d02d7844d82264113a09bf061e8228410e20c7f064484ce40d0a08a3044a809a406521047050880aa400560fd88157c224410b20869042e828b402fe0c4d015f82274137e02c1044f8165c187a08a102f78215c24b60f2f05af8236c02da016900b281e8c1ae208cb04a483074087a043b0157822540f3603f1022a8114c10e20b79097a8226c191202b785e583302056b0891042c821a410ba0a2d00bf831340582089f02f78215c24b60f2f05af8236c02ca0d71046580ad4043a02ae815ac26fc0f920597061e822840bde07a904888215c10ba125b07978216416be08db06b88232c1122086904a4828b412b6041b04a9822341fd600dd044d8029c033e0b7d00298225c23320893012883ee2055f0891042c821a410ba0a2d00bf831340582089f02f78244402d207a3042b8496c1e5e0d7105af8232c12920c1d021d8225408aa0d208137c4cdc0b2e13a88136c496c119608cf086084cda043b0b8f068280b6a023b0891042c82174190206a50617822840e92074504518227c0582086d09c482a5c111a0875018e803841ab100d584658237c01a900d7842f8215c10ba125b07978216416be08cb0448821a41292086d023484c7c09120d6102608238c10ea00d5802282dec165100b984518224410ba0869042c80b0410da0aa3015d82274137a017f042f84e24111a011904388365c00a10025845180ebc10ae085d092d83cbc10b20b5f0448821a4129202c1043682a8c0576089d04de80abc056e017f00b8805b402d2016504478219c136608d304d682c1c09120ae7023b83edc12ba04710438803c4063a0119008e84cdc121a00250843822540afa0ad7005c84ce423aa021d08d680a64072600d7005d836dc051a038f006a802d4123a094104758239c249208d705c74087611460891042e821a410b2086d0551826f4011a0093042f80874152e0874808ec0b0410da02bb044e826f41122085d0434821641546017f04d6812241f6e08a304a482b9c10e20119018e82c1c01e2047104aa8257408ee08d304d8826cc075e0857092d83cbc16be016d00b4805940b2e096304b08301c15ae0893037b84ce4023a04d1013684d0c0c8e045d01378433c25b2097104c2822540ae60679097780ad4210608f7015540ad6105a085f099c8228c10ae085d092d83cbc10b20b5f0448821a41292017f00b8805b41cee024b044b81b041cae0719070b820ec1402038f025480e54056700490039409b602fe02c104368224410ba0869042c82a8c160e02bb044e826cc180e06f704de826b40912047707db803c4023a04d1042f8165c15ae133904b18224c12c208a304a482b9c10e20119018e811c412aa0959089a8234c136203af042b8496c1e5e0b5f00b6805a402ca0a39048680094210e008d07c180454112a02ab073b8092c112e06c1072b809b41c2d02ab884180a3411e210c48136c30b40e32038f062282f44074204e5054e818cc051d011d80bf80b0410da0891042e821a410b20aa3058380aec113a09b3060381bdc0b2e0ad704de826b409120fb704518252415ce0871008c8255408ee08d300b8805b402ca0a97043a80474147207a3010e4047611220859042e821a4129202c1043680aec113a09bd0551805fc135a048904ae8165c02ca016d00b88258c112608d3054b821d4037a05e302a182c1c13660c07037b82b5c1f6e08a30573821c40232031d089a811dc134209b101d78215c24b60f2f05af805a42686064701378433c25b2011d044a406f610ae085d092d83cbc10b20b5f044b8092c1f81011d833c84ce410e208a3008c8224410d204ef05f180aac1c2d006f8160821b40576089d04de8224410ba0869042c82a8c02fe048904a48255424b6006f099b8165c0239) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52100f28215c10ba125b0797821641ae208910434826fc0f920c2f0484827c413da09ef04f982284112608cd063480694038e019b01bb805e40582089f064481cd4180a0871052581c04002e068304ee82fd41482003f00db81ac410ea0285017ac3334112d00f784888055c0a3a052103e28079410ae085d092d83cbc10b20d7104568257c2682) (ReplayFast.packedGroup 1 0xcd612920331828482262035b089d00f28215c10ba125b0797821641ae208930466824dc23ba019500cc80b9c051201ad001f40c860f72091100ab814740a3e))))
def a8 : List (Nat × Nat) := [(18,0x1fc0c906002341080790348184092040), (55,0x1fe0c906002901080790348184092040), (92,0x7f032418008403c81a40c204902000fc030011), (106,0x26010805802200e006a02000c8044010005), (107,0x1d00c005b82c013008804201600880400140080022008), (123,0xc90638300122085030816009204402000a4040011), (142,0x5e01e20ec07403841a00c005802641100700348160092040), (193,0x14e07883bc19c05e028013c08c00e), (214,0x2e014c08803c01980c0034018409e0490220100060011), (222,0x6a0300108079030816009a04402000d4018008), (270,0x11106c02e013209604402100880350120030010005), (271,0x14e07883b01d00d006702c00e005e028013c08c00e), (310,0x78830016008e044010001a005), (311,0x2bf03c41d00e606483081700ae054829c12408a04400a004c010), (341,0xe006602b810006e03081700b0050026811007c030017809804000c), (343,0x3241800b805302641220840348124080011), (345,0x11804c02540b00380100064010005), (346,0x3f41aa0d0066831011804c), (347,0x2c00fe07003580fa06102c014009e020), (363,0x3e41d00e006b03401800a604882380e0058028012408c04001b80b802c011), (378,0x2f80fc06a030010007d0360184080035), (384,0x70033018008003e81840b00500220100040011), (385,0x1f20f706002dc0ac040), (393,0xef076034019e0cd063831011804c), (400,0x1fe0f1064831c180091030816009e0490220100052011), (406,0x15606b01d80bc05802b811804e007), (407,0x5582500d605401d80d005e02c015c08c0300148090010007), (408,0x1920c7060021c0ac040), (410,0x1920c7061030014409204502100ac040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x857092d83cbc16be08cb0218827cc0d4a0de5044b819f4249a08a307d18268c13360acd067d821c4121a051d04368058402d6016907e983fb412de04a302a284b04082609f904fd82874024204e1025c8106c1b0e0de705be802941cfa00eb05e44104e09520413025541516105e04c702a0c29040955038980f28226c0bce01dd04498079c02f6089d04f981a941bca089700e9822541496067d033c8059c10ba125b07978224410b2085704348227c1b1a0875002980e2427360fef07d941476137a066f0709413e61136125b099b8114c21f603d5044a807440392089d075f8224a09eb125b00f28078c039e01d9099b82274112a089304df8138e07aa10b68217c496c08a6133700ee8079c085e016100bd805a4048a07f7042b821741e5e0859071f8138c16be04310465813d410ea04e5007c8011411420b7d007482c7410d904f5892d8114c266e0857042e83cbc10b20e3f03fb8091402d2017b00ee810bc09c60b5f046583dbc112601d3044a8113c086a044900b08443c0fd2134d007f824441e0e0de701a38011c1602089703fa8139c22e212448272c21d401f211d88271c224c11220859042e821a409d60e2b04b3836a41c96086d043a82284122204d1818582a020983029d050380a64266e09110661812961e0e048f846284d0208ff05c9044c411e613e208a101de8228410ba125b07978216410ae09af04d9827cc112610cf08cd82d7c08d7087501ffc0ffc17f1045b842e8496c1e5e0859042b80794039e01d9099b82254112609bf085b827cc0d5203d5021bc1594260210ea8218c237c11b613c08211c051c10ba125b07978216410ae09f104f98107c11420893044b8433c09e20b5e820fc224c1136024b0484827c411420d0d01de80c2406f60a610841410361126089b04df830f407e608a08205c102c113609bf02cb8224410b20869042e828b424b60f2f042b80fd4192e0a3906998234c11260f6f05af8302412ae095502f78178c08621333021b81504189a089f044b82fb402860ce100de8293410e9040b84488216410d2085d0516849740bce0453096783dba081311a7044a40fce04a2093904df8224410ba086904d98234c185e137900ca8228c210602a309a180a54263a01d581348225203970891042c821a410ba0a2d092d84cdc0b36053d06048305c12ae0453044a8226c039601d5044982274137e10b681e6c338401fe07e5067e40ee61be2089c81c5c03fc1bd60cfc808cc02340126107e806ec21b401ba03a08004c04cc0286117c8003c2274126e01df02f081af40d7206bf043a8228404a2092701df80db406fa0377080580654112a000582828462a0007089f02658224410b20869042e828b4113a093700ef8000c1196094302f0824340df20e75037e80f341146032b008c80b341a8a0ead044a80bf40746050508c5835a4071608a10133847c4113208df08ae8451a00070943044f8178411220859042e821a4121a000900028001c0006086d042f8132c0ce20d9706268257412b2047107db814f40a7e0db509d284efc07e6064504ba816dc0b56045b037c839d40dfa0985045180cac07721087044a815f4113a0403884580da207e3089901efc107417c103d184f8826f4128e0945039882f7c153e09ab02448257408de053f01e1c13bc181903b7842e8496c1e5e0859042b821b4075f0911078640ea6107a03a5815d805ca0743085d092d83cbc10b208570436833941451039f845180e660c5a0cd281cac21b4156a0015024340e4e17fa132701b1c25f40c29036184df8163c0d49035f81b080d8c06be039185de84bf2071b08db015f84582071308ad046f80e16062a111c81bcc2d7c01fe08db067080dc616f6007681acc108c2091035582bd8174c1db5034d844f847a4057a02e881a5c44fc02e9034984b18163c1a45033d84dc80f741fcd032184bc825dc1add02a184bc825dc17bd021f824c835fc133a0997052181c740e0a0c0d0600813d418210185844e824241ada068f03498228c01ef03b30172400ae02ae051d028c8079410ae085d092d83cbc10b20d7104348224414a2091103d4800ac112a0505087582d7412be00f700468024c10be0c41043a823640376089d015f805e4030a00a5004c8425c10e101bb828c8215c10ba125b0797821640a0a10eb04348224414a20c41043a8257c0a020899028e81484137e07c901fd8159c149606a903e982424135e09f104f9831ec17f208a1044b8467c0f360927013f400ae02ae051d029081f1410ba125b07978224410b2085703dc806ec137e07c901908228c04d2002b007b82d7c119602a100e28224c043e06a504f882284066b03ab08824087e0f8a01e5042b8217424b60f2f042c835c4043d02a18015806ec064208a3013481f2402ae052103e28079410ae085d092d83cbc10b20d7104d98258c180e021f83e980c04051e08a1015081cf402f2002f81608227a005701bb01908228c04d207c904df81ee402ae051d028f8148403ca0857042e8496c1e5e085906b8821a411220a5100468024c005e002b042f80cd412920b5f04ad8255c11b6043f01fd81e6c13660b8d010f40cd6011a085f0015800bc037603210451809a40f9209bf03dc81ea412220157028e814840a3207c500f28215c10ba125b0797821641ae2086904488294412be0c41043a80714112601c100db80b64149606a903e9827c4220a08a080e0c224c038201c7065d831a4113e0c3d0450407160f9209bf028e814840a3207b704f981aa40aa6055704f4827140f6a12f280ddc1ee40f52091100ab814740a3201e5042b8217424b60f2f042c835c411220869044e80afc02f202fb00c280604034a01c5066582284035a096303db827dc0aae07b5019a802340126002b042f806ec050a0265056d8226411fa0dcb0051822340f620d30819ac2274122202bf00f28055c10ae085d092d83cbc10b20d7100bc80bec199608a100c080694035a07b7028e8146412c609f702a9839dc056a0897015081f1411220869007b829640669) (ReplayFast.packedGroup 3 0xb2b06ec822320657087504518224410ba0869044f839e41482088d0380812a40656107c8090c012c1c3d002d80f38227402f60a4b00ee8224c13e601d3044a8079411360891042c8217410d20a2d02f3800b403ca089b02f38224410b20869042e828b403a6089500f38227402f60a4b033e82b3403ba089304f98496c1e5e085707b782d7c0a0a054302748048407120ecb04504048610ae085d092d83cbc10b20b5f0465810c403ba089300f28226c03ce017b044e827cc0d4a0de5044b8074c112a0cfb0438824340a3a086d00b0805ac02420875065d812e600a60b7c8090c05ec03a6089500f3822741496067907b7821a4112201dd04498216410ba0a2d00f28226c0bce050502a1813a41f86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfa304d182b3406c20cfb0438824340a3a086d00b3805ac02d20891042c821a40a86064b065b8252c08be096f04bf8048410ea032b007f80e9c06120cfd06f7802b41482) (ReplayFast.packedGroup 0 0x657002d042f83794112e067d033c849341146))))
def a9 : List (Nat × Nat) := [(1,0x1e80f007403541920c0054826410e078030813408804001b80bc022005), (2,0x7403601aa0cf0668324110087), (3,0x7c83d41e00e806a8324180088043818409a04402000bc02200c), (4,0x74036019e0c9044013408a005), (21,0x32418e0c004881840b00490220100052011), (22,0x10007403241800990288124080011), (23,0x1f00c00348124080029), (110,0x12806002a008003701a80c004c011), (123,0x17007801fc0e206e03601840a0030), (140,0xd506482e016a0990440184042011), (144,0x2a013006802c015406a0300148080032008), (194,0x17007803b419e0c005f02bc11c061028010006002e), (221,0xf1067832418e0c005002641220610248110080011), (224,0x53c1e20e806803301800b005401c00c204f024811008003501800a4018008), (226,0x1e20ce066832418e0c20488230092011), (229,0x1d00d806483001320870288120080010), (234,0x19c0c003f81840be040), (271,0x10007f83f41f20ee07603981920c205f02c015e0a204702140f802e), (336,0x3fc1fa0f4076028413a07c), (400,0x2000fd07d03e41cc0c2051028413a07c), (405,0x55408003c41de0ec07403841bc0d8068033c19a0c906303101800b104e02140fa07003001440980490200044014007), (410,0x38019807f03e81840bc058027813408800c), (414,0x38419e0af0500244118088), (420,0x3c419a0af0500244110087), (421,0x7803200e206e03601a00a00490230110060008), (422,0x5c01f00f006001f40e206e0360100060029), (426,0x3841ae0cf0648310152048), (428,0x33c18c0b7053027c110087), (431,0x19407f03e81ec0cc064027012c084022), (432,0x4001e20ec0740334122070), (433,0x3801ba0da06a033012a05c), (440,0x4c02100b004401c009003201600a0030010005), (444,0x55404c022810807902c011005201900b005001800a), (450,0xaa80d404502100fa05c02c0154092035012005002200a), (453,0x15502500d5068032418c0a804502200f202f0148064014008), (454,0x19007102c014009a0490148050010005), (456,0x19407203501980c805a027012c084022), (457,0x3801ba0da06b83301840b8051028013209204502200b8018), (458,0xe806483001700a40440100050011), (460,0x7f83f41ec0ee06b833c17c07e), (463,0xfd07b03b81ae0cf06002f80fc040), (464,0x12806002a008003801a80c004c011), (466,0x14806401e40e20580280124088008), (468,0x5201e20cd03c81c40b00500268124088008), (471,0xaa812805402280d003801b80a402200a), (475,0x94030015006802000e006e011), (476,0x17007803000dc0680280134080030), (481,0xff07e83ec1cc0d506483141840a2), (486,0x15502500f904c82280f206801780a403200a), (488,0x3fc1fa0f407883a01b80d806a832415208804381f0090028), (495,0x7f83601ae0d2063026410e056), (504,0xff06c034818c0c004c821c0ac040), (505,0x1e20e807003401980c0048823411007d03801840b00500268110080010), (511,0x31016a0a404c8230110085), (513,0x3f81e00de06c034818c0c0057025810007f03881840a004001b80c005e026), (516,0xe0067030010007f03701840b0050023010004000e), (517,0x3c41d00c906002801320910240100032010), (518,0x7c83c41d00e0068033018009104682200e00580280110080010), (521,0x3d01780b50590290132034), (527,0x7883b41c00cc06001e40b00550280110080020), (529,0xf107683801920c506001e40c20580280124080020), (535,0x3841920c005082641000790288124080019), (536,0xc004c810004a005), (539,0x15501de0ec067833419208f045021809800a), (557,0x3c41d00d006483001100700308144092040), (565,0xc4060029013208c0440214080034), (572,0x1e20ed070031018009904401e40c20580280124080020), (575,0x7b03781b00c606002580ac040), (583,0x554013803c014004), (594,0x15502500a80340124070030014809c01e00a), (604,0x12904201540880350120030010005), (608,0x57e2aa058415009003401400920380148080014008), (616,0x3e015008003e81e40d005801a80c0052008), (625,0x6783341920b0048822010e010), (626,0x7c030016808003e81e40d00580200090032005), (634,0x6483001100870308144092040), (636,0x3f41b00c004c822010e0600288124080010), (654,0x4001e20ec0678324152070), (672,0x3e41d40e606102f01700b50590290144034)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125b099b8224c12c6085d04348216411220a5100bd83cbc10ae058f04508392c0a5604eb07b782d7c09f203d5042f843ec01fe0047022c816561c320cfc82c7c05a402d6016700138227c03ba0871029c822540afa089d04498242c10ba0869042c8224424b613370528805ec1e5e08570184847a408ea0a81042f821d40bce0da902298314c1edd057d892d84cdc1126096304858217410d208590448829441e5e085704df8434413e610bd0642811641dae03d5042f8225c21d600ff0090813ac19fa08750611802b40ac3004f0039414e61216085d0434821641122125b001384cdc14a2016700b5805a41e5e085700e880724113a089304f98325c1dae0453022c8225c10be0121007f821d419fa00ad0039836bc009e0b5f0270c13ac184501dd842e821a410b20891092d8009c266e0a5100bd83cbc10ae09b900f28226c08be089500e880724113a089304f9842f412c60ed701e98225c21d601dd02758392c1141045f80138217410d2085904488496c266e0a5100f28226c02f60d35055280f741366096304af8224c1ede01c900ed814142586089c80f2c496c266e09b900e78299c218501dd844f80c2410ba08910013805ec24b6133704348216414a20d3504dc8059c02d6016907978215c08a60459042f803fc01ea0b0108f480e9c113a08a30631841141366089305528074e03920894807ac0d14068e007506d780166140e002d846484d02004f016700b5805ec02d2085d092d83cbc10b2085700f28079c03a601dd044d82274112a0893001681d140e820749044f8228401ea03090013814e40cde05210296821b412220a81043a8016410e2045f05828028c06fe08fd047c8236c06da023305af4117e10da089f042e8496c1e5e0891042c8215c10d200ff06508217c195e0da908754016603ce089d0013819bc10da0911001681a640a5a0521029a814e403ca089b03a0822840e8a089f007a80c240e9201d3044a8077402c2016700b5805ec02d2085d092d83cbc10b2085702708217c00b20f6f05af8232c11b600a3064e832840836043b06c3818f408ae0b8f0057c3d940ad9002780f28226c03ce089d001681d0411420745044f803d406120739045181d2403ba089304f98074c112a016100b3805ac02f60169042e8496c1e5e0891042c8215c10d20f5104388243408be00af042f8179c004e134d0540821d41b520f6f05af81414119608db0051832741942041b062c810ec1b0e0457029bc2df425420e7d097f4028e014600fb81a382c12004f089f01848217424b60f2f042c8215c10da110f04de8009c10ea0c4d02448249c01f6052f84718263c24dd00af80f38227403ba089304f98074c112a0f5104388117c03ca089b001681d0411420745044f803d406120739045181d2402ce016b00bd805a410ba125b07978216410ae04e104de8009c015e048904718263c131a04e505af402be03ca089b00f382274005a0741045081d14113e00f5018481d2403ba089300b08059c02f60169042e8496c1e5e0859042b8204401fe131301a98148c09d600af0119842e20a470b5f002384a2a09c3089f042e8496c1e5e0859042b821b408eb00ff06f74117e01ea01e5044d8079c113a002d03a28074c112a01dd00b08056c02ce016b00bd805a411220859042e821a4145a0aa30297814dc0a4604e1042f403d603ca089b00f382274005a0741045081d14113e074900ee8224c13e601d3044a8058402d60169042e8496c1e5e0891042c8215c10d208970273817740bf60abf04698259c1ede0b5f0282803d41ea2118b0438828b41546090d042f821b401fe0def06f3810be061a03e58024816ea01eb01d3044a80774112601e7044e80794113605fb055f8259c1ede050504b48234c09ce09f3071e81774005a0745044f81d2402c2016b00bd805a40a72066f034c803d40ada065101f2811d4085e008f022f411d610ae085d092d83cbc10b20b5f04368236c12220f6f042f8115c1eca00ab05c78372c14fe040704468316410e900f580f3822740cde086d0488814e410ae085d092d83cbc10b201dd044980794113605fb055f8259c16be002d039c8228c0e8a089f03a48074c112a016700b4818f40c320899018d80cec01fe00f4819dc3a7c1e0d00f5842f821b4113e00f5064e841fc10e9002d80f38227403ba089304f98074c112a01e5044d8058402b6016700b5805ec02d2002d029c819ac0cae0661029a814840a5a033b044b817ec1bca06530501815841a85033b844f822741136089304f9833ec10e2090d028e821b410ba125b07978216410ae04e1042f801641ede0b5f046d8232c067600f5064e8328410ea041b062c8361c152a0b7d022b8029408ea12a0819dc215c10ba125b07978216416be0f6f042f821b41126089b0448821a419fa0de701a38014c00ae0875062c83e6c20a2088d019d82284155e121102adc2f441541033b844f80c2424c6033b045180c9c064a062102a2c30ac11310059844f821b4113a089304f98217424b60f2f042b822b412ce0c5709a08392c10ea12b5004c82284124e00f5054084dc4074e0059045183424256d04e1844f821b41126085d092d83cbc10b20857007f833f4068e032b04568250c12ce1341072580264001e08a105cd80c2400c6005f003080cec111a0fa1044c40cae16be08db0465836aa005b01e7044e80794113601dd0449827cc03a60895067d821c4121a051d04368058402d6017b00b48217424b60f2f04488216410ae086903528292c1bca0679044b800b410be032b05af8236c1196004706e882df41bce087506e5803fc111a089f02f2839e20657002d042f80774112601e5044d8079c02f6089d04f981a941bca089700e982254249a08a304d38147410da016100b3805a409d60e4b02a9822840c0a032b029b817941a12089f0027803fc074e03898184842e2065701dd044980794113601e7044e827cc02f606a504d3813ac0aa6060307258228403a60895052584c040ac2055d042b8217424b60f2f045680cac2681) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c902a18275c063e06dd019c8274c0762067907fa413e6113e01dd0438814e4112a085d0434821641122125b001384cdc14a2016700b5805ec1e5e085704498258c09f2089706f283b5c09ce05fb0680842dc135e0a0302298116407aa055f042f843ac01fe038b066a8386209f3016900b58059c004e089f00ee821c40a72089502be8227403c6) (ReplayFast.packedGroup 1 0x31f844e826fc113e085d04348216411220a51092d83cbc10ae08ad04af8335409e2134104d78265400c6005f003084adc111a08990451814040c32))))
def a10 : List (Nat × Nat) := [(19,0x1920c00288124080011), (22,0x554013805c014004), (44,0xaa812805401a007002900b8028010004), (81,0xf805402000fa079034015409203801800a4048008), (87,0x11007703781a00cf063021c09c0300100044018008), (122,0xaa817905402600d005802a81240700290100064014008), (125,0x12907c02000fa0790340154092038), (233,0x19c0c00288134092040), (238,0xf8064830015e0a80288124080029), (242,0x6002bc1100610288124080010), (399,0x5e01f00e106c03541a00cf064830012208503801a00b004001c006402e015), (405,0x155025208a042015408802900c8044014008), (413,0x7c02a010007903b01a00b004901c00c0052005), (452,0x7c035010007d03c81a00b805802a8110070014), (498,0xf406e03601aa0c402a006402a005), (535,0x3701b00d506201f40f207502a006402a005), (559,0x33c1920c00578144092040), (570,0x55407c02a011408003c81d009202f0148064014008), (624,0x3341920b504a0244110085), (636,0x1f00e106483001500510260124080029), (657,0xaa817904502100aa049014806402200a), (663,0x55405a02a414a08a03a015409203c01c00d402200a), (667,0x19e0c605a82a01440a104c825411008704201a008803001480900400140088030010005), (668,0x3841920c005401e40a204f024810005e029), (674,0x7b03781920c004c821c0ac040), (685,0x2000fd07303901c20cd06102f014409e04e024811407c), (688,0x11804c02540b005501c0080032008), (714,0xaa80a804c02280d005801c00bc05202000c8050014008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe9003c8048412e609d300568128c140e01010255402a60bca125b099b8224c12c6085f042e821a410b20891052883cbc10ae10b7072983bd407aa04590228843ac16ba04eb02a1814040abe089902ab8280c00c209af02fd82fe4112e004f010684b7c173200990577821b200cf0043042e821a410b20891092d8009c266e0a5100bd83cbc10ae09bf00338076c03c601d104498226c112a09f3085e81d1407aa04370356401d60aca13008033c009c10ba0869042c8224424b6133705288074c137e085f00218056c02ce016b00bd805a41e5e0857022d830f4113608a103a28179408b20451067982824159a0a4b04d7826cc13da089301fb80724112a045f01ea80f840ad2067d02b3821c421d60b5d0329832340a86139b027882544112e061104e18019c10da090b004c8048410ea0a4102548129c13fe04c9003182e6c19f90067842b8217424b60f2f042c8009c266e09bf00bd821a411220a5100218116c113607450679826cc07ee0a09044980724112a03d50875817941496056702a1813c4112e067d064682d7408be087104d78074c08a2044b061e8228402d6016900338242c01320819003a82a441c9a087504468012c258900758241832a42701006786a681224097e13808021c217410d2085904488496c004e133705288059c02d6017b00b483cbc10ae00430436826ec03b2089b00548227401d2066f00e98228408a6085f007c80d1400ce098f012c82d7a00cf125b099b8114c10be04590436822740cde09bb044f8217410d208590448829441e5e085706a68122402060477003a8223400ca005f00338226416ba050902e98255408de03f704d981a94246e063d04518080e063a0c24807cc217c10da00e90450822740cde125b099b826ec113e085d04348216411220a5107978215c01f208af09a0809641a9a048900818080a04b3089d044f826bc11c6098d03528094e0e9204e48101c250c113a066f092d84cdc1376089f042e821a410b20891052883edc12aa03f704d981a94246e074900e7c284c114500f9842f821b401d208a1044e819bc24b6133704dd8227c10ba0869042c8224414a20f2f042b843ac16ba098f04af83534091203f70081811dc162a088d06328027c112e0cd7018484984149500a98021821b403b2089b092d8009c266e09bb044f8217410d2085904488294402b6016700b5805ec1e5e085700ed807441126089508528258c216e0e53077a80f5410be0981022c8114421d60b5d04c78370c1c56004f0054803e401da0103043a82234194a048b0681814d40a420f35023681284095609f904fe8094c00c700630030831220153004304368496c004e133700ec8226c10ba0869042c8224414a201db04498429410be08570797826ec216e01d1044a80f5421d60e2b00278394c08b2016700b5802a402c3034500394013e081e004f044b402a60086086d00ec8226c03b60857042e8496c1e5e0859043482244004e13370528826ec112610b700e88225407aa10eb09638228423d210a5042f8227c02ce0169057b82c1410ea0c65044b4010e113e085d0434821641122125b001384cdc14a2015b00b3805ac02d20f2f04478219c10ae01cf04dd807641136134d042f803fc0086089d00ed8074412260893044a8258c216e0e53022f83bd407aa07fb0438843ac16ba12c7071580e04013208a103ed847a400e602ef005680d141732111301a6802a426260339002f80184058e02c9046e80c1c102e0fbe8021c227c039e01d9044d84d3410be00ff092d8009c266e09bb042e821a410b208910528805ec02d20f2f042b820540cde124b04508074c0ff6031f00218224c12c609f3050481d240c860b0502a980d1409d6005d86d782d7a008701cf040a807641136124b04508227c063e030904088009c10ba0869042c8224424b6133705288074c0ff6066f09a68217c01fe016100b3805ac02d20f2f042b8072404b2089509268228c074e0b05085f80d1406ae037f00238010c00ea0203058f829c42682005d0030824fc101e12e701b283c9a063f01cf00138217410d2085904488496c266e0a5100e981fec0cde0815044f807641136134d042f803fc1376016100b3805ac02f60f2f042b8225c0bba031f043a831941ede0b5f046d813e40392080d0467822540a0a03d502a180fdc09de09b3035281aa40c7a0643033c819f41c2e057306a88202c25de05a502df8104608220e10827cc224c09eb09f3076b4074e24b6133704488216410ba0869064b8434403a60892818fc073c102a01d9044d8492c1142066f044f84d3410be00ff092d8009c266e09bb042e821a410b2089105288059c02d6017b00b483cbc10ae0809046c80c2c124e031f05af8011409ca0a93040e811641805031f846c8202403b2089b09a68217c24b60027099b826ec10ba0869042c8224414a2016700b584b2c131e095f03fd8077619aa0a9280ecc217410d2085904488496c004e13370528805ec03c6089d03378116a039f089f042e821a410b20891092d8009c266e0a5100b3805ac02f6016907978215c03ba0871048580c7c113601e300e78076409ea089d044a8224c21d609bf08688116c12c609f3085e813ac26021343070e826040aca097903538117407920da9043a82a04061e030b044b80d1e056a08a0818fc077410e2090b044f8217410d2085904488496c004e133705288059c02d6017b00b483cbc10ae0539044a813e403b6089d04df8434408a60459042f803fc19fa00ad01a3801cc063e08970090836bc009e087505af8308c0a5a0c8109268163e114208a302bec0e9c1609031f892d8009c266e085d04348216411220a51044f8077410e20539044a813e403b6089d08688114c10be045900b3805ac01fe08570797805a419fa00ad003a801cc068e09bf00bd80c7c1ede0b5f01ea80114009203f704d9826c4256e08a302be822840e820c6d02fe84dd20afb09ad04d8821d410be089f042e8496c1e5e0859042b80e9c08ea06c9058c80ec6178612da818fc1774063d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa6f049a803e405de00ad017483c1c1b960333090b804041b06088c807cc21d410be007301ad804041afa088c8030c496c266e09bb04368224c1bca089707d18268c134a09a902f28258c10be085d04348216411220a5107978215c21d60b5d06e1813ac1a121301004c8150c0aa6004f02808157c0a060603096f8226421f60a410030811640896) (ReplayFast.packedGroup 1 0x1f308af04a180f540a0a1341087d8415c11b60047022c8112c08a212dd0090825cc10ea))))
def a11 : List (Nat × Nat) := [(33,0x1f00c90600144092040), (39,0x1800950428100032015), (46,0x155023009804502100aa04901c008003200a), (48,0x3e41d00e1068033c1920c0058826010c06802c014409804001800bc020008), (49,0xf606c034818c0c0020006402e007), (51,0x7883a01920c004c0144092040), (58,0x7783b019e0cd064823c10a04c), (84,0x7c83a01c20d006783241800b004c016009804602000bc020008), (124,0x15501f20f007403841b40d806a033c19a0c906002a0148098049024411408804381c40d005802a814409c04902000c005e02900c8040014008), (176,0xbc82600b00380100064028008), (231,0x5e01fc0f806002000f206802c0100070037), (233,0x7883001400880288124080010), (238,0xd506482d0148098046022010a07402c00f00700350120080032008), (257,0xfe07c03981bc0d806b831816c09603f81e40ac037), (297,0x2020f807883841800b403e81e40d00580200090032005), (419,0xd506803341880c004601f0098040), (472,0x3e01e80c005e02e416a0a804c025011a034), (520,0x1aa0b504c025410805802200e004802000c8030010005), (634,0x3c41c20d5066832412204c), (702,0x17807c01fc0fa0790340154092038), (711,0x5e01fc0fc07c03000f206802a8124080038)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89d03358165c137e0c3d04508226c10ba0869042c8224414a20027092d83cbc10ae04550030821d403920adf00218228c112603ab0128824e401420897005283dbc16be000902188233c26fa019500b7808ac240a10e08052c257c1ccd00a187598333200c3045500108132c0bde089d03358165c137e0c3d04508226c10ba0869042c8224414a20027092d83cbc10ae110f06c78346c103207e3005084ca4114603ab003082254014a03f703c98070412aa134105af8052c18ca0d79044b81f84172e0a528030c2284113603ab088781f8c113a059704df8217410d20859044882944004e125b07978215c008601d10449824e42126009904558435416ba0e03044b400860bde089d03358165c137e0c3d04508226c10ba0869042c8224414a20027092d83cbc10ae086d0010821d4098e0061022a8076415be004300e88228c112603ab0128824e42126009904558435426fa0b5d044b8090c045600b78202842120133087104858228411260939044d809440756085d04348216411220a5100138496c1e5e085709a082d7c0132095f063283364112e023505298420c053e037b0477823fc016e0a4700594076600420875003081154088e04c70436822740cd6059704df830f41142089b042e821a410b2089105288009c24b60f2f042b82254014a03f7086b8070426820b5f04578052c1b520c41063284b8c11260147044b8467c19120939011a8228c0756108305298102411fe037b099c832b4194e06a880e0c215c10b20895042e8496c1e5e10d702638346c0bde089d03358165c137e0c3d04508226c10d2089105288009c115608db05ae80f4c12a6095704388150c1216014700e08224c13e604e70354830bc26f20897099c8228c046a024d05298361c0812029d014f80a9c03fa015f00a484cf406121377044c84b4414e501c180a3822b4098e05ef044e819ac187a08a1044d8009c119e015d04f981fb409ce137909d28225c00ae0b79052940576119e089d044d8224410d210cf09948047e221608a28052c217424b60f2f042c8215c12be03ef005282d7a00c305ef044e8165c0cd6089b042e821a410b2089105288009c24b60f2f042b8325c15c20ee704498090c2126040c8010c216410ba125b07978215c10da0d1b044e819ac0b2e09bf061e822841136086904488294400c20bd5069a828e4192e10d10570834cc0d520c2f09bc821c411260895046982d7c267208a30485809a40042013308828070402ba0c328030c22740cd6059704df830f4114209270436817bc1136085d04348216411220a5100138496c1e5e088f04338215c08aa01c9056f8010c1146089301d58094403a2093904388242c00c2016d00b280ae40562028d09be80fcc2106029f01bd84d0411de08d101b78336401320f1b008f802da03a30597061f831da039304550223817bc113a066b02cb826fc187a08a1044d8217410d20859044882944004e125b07978215c112a016904568250c12be134101fb8052c21ae12e306448228c0756026900e48094412720291015280dec18660ccd099c8225c18f606a880e4c2254113a089b0449827cc09d606a902a984ce404ae017b80db805ae054a029080b4c22740cd6059704df830f41142089b042e821a410b2089105288009c24b60f2f042b83dbc16be00a504ab8150c028e00bf0449827cc23321379044b808d4049a031505298014c222100bf844e819ac0a860147042b8217424b60f2f042c82d7c187a08a1044d8009c112208690467802fc1146073506178292c158a09ed04f782fd4219e12e900b3c301401f306b10380402fe11420939044d8094407560269063580a442332037b017a40296113a059704df8226c10ba0869042c8224414a210b701fb809b4112609b30099830bc26f20dd30451401860bde089d03358165c137e0c3d04508226c10ba0869042c8224414a20027092d83cbc10ae0adf045180eac008608930128824e400c20f6f05af80f540a0a137d086a80fdc0a86022b044b826cc09de089903548385c083a0dc48030c2284113603ab0493821b411b20859042e8496c1e5e0857068d821a411220a510013822b41286095f09a080fdc154a03e1043880264014a029d005f80dd4051a029101b780574070e038306d882e6a0087059704df827cc217a06a901ea8159c041e10ea8013c496c11220859042e821a402f60027099b8294400860061044d8078c113a066b022d401860086006102f78217410d2085904488496c004e13370528805ac02f6016907978215c08a610fb069a8074c10e2089d04878076c03c601d1044982254214a0e3b075180f5410da08a104518485c21d60b5d049a80b3405d20da9004c80bc410ea00a9846c8029200c30043042e821a410b20891092d8009c266e0a5100b3805ac02f6016907978215c10be00610335819c40cb6052d044e821b403b601e300e88244c1126089b044a8258c08be08710054842dc1ca6098101ea8116421d60dc30600803e413261171043a80484112d00f984498056c12c60dc302288116410da085f042e821a410b2089105288496c1e5e085705fc8013c1c3e087506328340c148200f9044b4056e0a8e010182fa8280a015300430030819ac113a125b001384cdc03b6089304b1805ec0a5a01e3044d8392c1142093500e88225408be08710338821b41226065b029a8217c10ba0869042c8224414a2016700b5805a41e5e085704d48269413460de507d1838740aae0897030181524180200a906848013c25be0a41007c843ec1d4603db02b18228c242e0973032580b3405d204a3037980bc4153604aa807cc11640896012104b98128c095604c902ca402a6112e086d042f8496c266e0891042c8217410d20f6f098180f5421f6045902258048412e608750033c128c148204a88030c217c0086085d0434821641122125b001384cdc14a2015b00b3805ac02f6016907978215c00ce089d00ed8078c03a20893044d822540bca045f04388243c015209a306f2826ec1f4608970436803e400c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb5d042f8090c1c7e137d00ca80fcc26f2019d01fb826bc12aa0a9107268070610ea016f89d08223200c3089b00108217c0486089d02cb819ac137e085d04348216411220a5100138496c1e5e0857064b82b841a6608930914810320043089d02cb819ac137e085d04348216411220a5102f78008409960061064381f8c1acd006180108132c0bde) (ReplayFast.packedGroup 1 0xecc4de410ea028d00228237c16f101c980998233c113a09bf061e822841272089b01288215c10b2085d092d83cbc1156))))
def a12 : List (Nat × Nat) := [(16,0x1f20e006483001320910380124080010), (19,0xc90600144092040), (33,0x55407883a01b00cf066832412208a04401c002000a), (48,0x1f20e006483001400910380124080010), (51,0x7c83cc1d40e606102f01760b50520288128034), (76,0xfc07003401980c906002d41600ae04881fc09204402000a4040004), (80,0x3f01c008003e81b00c2055028012406a020), (82,0x3541920a904c8244110085), (84,0x9402a00d003501800a404c008), (91,0x1aa0c005c02d41320880438158080018), (95,0xf907003601a00c9063030016008804201c009e04d024810006a020), (124,0x8003e41ec0f307403601aa078), (128,0x3841b60d0066832818804c), (143,0x7f03801980c003e818409e04d022010004000c), (173,0x3841b60d0067833418804c), (174,0x1f20e807003601980c005c02d416007d038013c09a0490220100040005), (179,0x8003fc1f20f307503a01c80d806a8308144078), (180,0x1f20e006c032418009104201c009e04902000d4040010), (181,0xa7838010006102f01700a0020), (183,0x55408c030016c09804501600800350100064014008), (189,0x70033810006e03081780b8050027811804000e), (224,0x55408c030016c0b404c02280b00400100064014008), (228,0x1f20e807003401980c00548260122088038014009a0490200080020005), (232,0xf1074033c1920af04882200e0010), (236,0xf107603a01c00d006002d016008403e81840b8058028011008002000c8030010005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27044a8025c0d520a4b04d7826cc0e6a07d30451809a400660163042f8026c186e0897004c8426a02c708cd012180234052a137d014c80566268200c58008800fa00670021002682334113a066b02cb826fc187a08a1044d809440f6e0857042e8496c1e5e085906b8821a411220a510013800cc12220c6b0148821b41a9a0163014d82bbc03d204bf043a805bc10bd0097844a822740cd6059704df830f41142004d049c80084119a089b012881edc0f9a0857042e8496c1e5e085906b8821a411220a51001384ce4012e085f012180234018a11bb014684df41fe2013500ac80a6406f6134105af8225c0a860011063282774189e0409001f821d4114608f3039a803760da60c8e8062c233410ae085d092d83cbc10b20d71044e830f411420891043481d1c075613790451827b413de0c89060282fd410e2070104868005c0d62003f044b8066c21350097844e84ce40042004d046681edc0f9a066b02cb826fc187a08a1044d8009c11220869006281d1c075613790451827b413de0c89060282fd40cf60871038081bec1b1a090d03588132c09860875044b821b4111a109b004b8067c01b900c5844a822740cd6059704df830f41142004d049c80084119a089b012881edc10ba0869042c8224414a20027092d83cbc10ae009b045684d0402960011006283bc418ba089700b1831ec185e08a3013480a5402bb02a506194031600420895042b8217424b60f2f045684d040022014b03d1801340f6e089d03358165c137e0c3d044d821a410b2089105288009c038e009906198225c04d20c7b005fc30bc1145009b801081e8c113a066b02cb826fc187a08a10026824e4119a089b012881edc10ae085d092d83cbc10b20d7104348224414a2002707b782d7c0862013300ca8067c06ee0b9103cd80264112e009b043a8249c06da00c5005f8024c00660e27064882f6c087e04cb0446822641512095904a9821b40742022b00a48025c05ad00bf842b8217424b60f2f042c82d7c02660f6f044e819ac187a08a1044d8009c060200bf011580cc201370133044e819ac113604c7008c80572013303770151822841272089b01288224410b2085d043483fc4199a0a5f0049821d41df208988026c215c10ba125b07978216400420d71044e819ac0b2e09bf061e8228411360869044882944004e089304f981aa4185e13790451801cc0a560147027584e5409ce004d07b782d7c112e07a3021880264112a0269053480aa416f2079b0029821d4098e0c5906c3830d4111a0a89044c80ca4046a1046804cc22740cd6059704df830f41142002104498226c13e6137904488217410d20859052881aa400e6004d042b8496c1e5e04eb05af810c409ce089707b7813a4272a0147029581f341ae20027033e819e41c2e0fc500208294c16f2079b0029821d4098e0a410835401ce13e6096302cb819ac137e055302ab81f04138a07b50039827a425e6054302f0815941962097908d1401ce12c6006182ae80712009b089b042f8023410ae085d092d83cbc10b20d7104348224414a2002700a3813ac272a04e705af8225c008e0a53014d82de41b5e08e3046d81ec407290021844e819ac0b2e09bf061e822841136085d04348216411220a5100138008410be0243003084d0c009a089304b1827cc217a06a9061784de41302133904518117412da097902a9815540a56051902758159413d212f307b7822541b9e079501e98254c0812069500a48276c08fd004d804c821b41136006109a18008410be0243042b8217424b60f2f042c838fc113a066b02cb826fc187a08a104348224414a200270128801340136096304f9842f40d52137904c080a3408ba096d04bc825d400e601930295815640322025782b2806e613d212f280c9c04c4054a089d04df8165c13e60c2f045181aa42672085d04348216411220a51085e81e5c11360243042b8496c1e5e0e3f00138010c112a040901348055c029601b902a184d04032604eb046d803ce008e0b788039c225c0bc20af08026c22740cd6059704df830f411420939044d8094410da1343042f8217410d2085904488294424b60f2f042b821d4124e08d9007980724112e05e1003980114009a0b5f04af813c407ee0cd504c0826bc08ba137904bc80a3422f605ba8039c249c00e60a93014d81afc0616028d03a38326403fb0df5026940726124e03150025c012c1525009b804c821b41136006109a18008410be0243042b8217424b60f2f042c838fc113a066b02cb826fc187a08a104348224414a201c906328026c112e03150025803cc157a0b1280e4c22740cd60c3d0450824e41136025101218215c10ba125b0797821641c7e00270448821a416be08db0467804cc26fa10cf00ca81d1c0756137905c88292c114609ed04f78011c0cf60c05044b82904015b05e103804026e113a066b02cb826fc187a08a1044d809440132086d003084d0c0042085f01218215c10ba125b0797821641c7e0869044882944004e08ad04af8264c18ca134101fb8225c13020131022e825dc12ea0bf9029580724097604c904468026c00be0da300568067421360c3100ecc23ec014d01c9861e8129c267a06b300b481d1c077a12a9037d405a612720251084180a3411fe0c6e804cc226c00c2134300108217c0486089d03358165c137e0c3d04508217410d20859044882944004e125b07978215c02d20b5f04af8263c07ee0981022e825ac12ee0975071582fe41126052b00a3813c404a201c9057781314103208090994812b411460807004c84a14264901c9844b8224c10ea0927018a8012c181e04cf00798329202d3089b003084d0c0042089d02cb826fc10ba0869042c8224414a2125b07978215c115608ad05ae807241126096304f9842f4130203d504aa81174112a0a9104bc821d40aa6052b00b44072610ae0859042e8496c1e5e08ab05ae822b41136006109a18008410be0243071f822740cd6059704df830f411420869044882944004e02510467804cc0392080d04f983f3c03b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85d092d83cbc10b20d71044d821a411220a51001383dbc16be043100998065405460b91014a80a440f36022b0049847ca012f07b902cb8217410d2085904488294413da0697063d83dbc0a0a03d502b6815c4139200ee8019c22740cd6059704df830f41142004d049c80084119a089b012881edc10ae085d092d83cbc10b20d7104348224414a2) (ReplayFast.packedGroup 1 0x137009904af813c422de040102a18274c0ace06b108d1816ec0b7a044d02d28184a0133085f046681edc10ae))))
def a13 : List (Nat × Nat) := [(16,0xf907003241800910380124080010), (25,0x1f20e006c03381920c004881c0092040), (37,0x5a02600e805802a80f00700350120080032008), (38,0xf907003241800910380130092040), (48,0x3c41de0cd065832418e0c20488230092011), (57,0x1f80f907883bc1c00cd06483101840910440130092011), (75,0x10107883b41aa0cf06603241800990488124080011), (76,0x1c00c9060024410808003601780b804d0248100030011), (77,0x3f01f20f107783a81d00e607003601aa0d006783301920c206002c0144099048822010006c02f01700a804d0248100030011), (86,0x8003e41ec0f40740354192078), (95,0xf107603a01a00c005801f80e0040), (98,0x110028013c0600200088030010007), (110,0x5f02000ff07e03e41d00d806b835410007d0360170078035), (121,0x161042015408802400c8030010005), (172,0x155022005002780c00400110060028010004), (174,0xb083380dc05e027813408c00e), (180,0x7e038019808003e81d00c20580280134088020), (220,0x1de0da067032c18404a), (228,0x2d013007d02c01540700350120080032008), (236,0x9402a0070030014809801a008), (254,0x8003e41e80e806c03001720b405402600f0038), (299,0x1de0da065830811e04a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a501e4805b4119a0857042e8496c1e5e085906b88224410d20f6f0028806f401720ae7008d825740f7a02ab044a8150c04aa0679027782f8c13a60bd102df81c6400f305a5060c4009612be00248019c17bc126e085d04348216411220a5100b280afc18d20c5d04368228404aa09bb00f48132c0d72072f04d58345a005708cd00108245c0f920857042e8496c1e5e085906b8824dc1136002704488090c011a002b07f0801e4112e08a102f081ae40066072f045184c8c112a057f003e80bb405fa0305001f80a34051e0023073b81f0c04ce08990280815b40ae607b504f48066425de01350712401f61136008d00108245c0056024303e4824dc00f208a1001981cbc11461323044a815fc0f4608cd042b8217424b60f2f042c835c410d2089105288009c15b60ead00b2805fc057e07c70166821b410e209bb057780f74273e0aa9043a800fc0f621373014d80674051e019903e1801360f6a056e8019c0084122e002b003c822841136008d07f08225c0d7205e1012181e8c119a07cd03e48215c10ba125b0797821641ae2093704348224414a2002700198059402fe02bf06fa821b4111a09bb0577821d42742007d017780a6c033a003f075680a3c0332002300da81f1c0f8607b5044a815fc0add003380108245c0056007904508226c011a0fe1044b81ae4048608cd03e48215c10ba125b0797821641ae20027044883a6c05da02ef0182800fc051a028f0011839dc0f860a9f00198228c21a60267044a822640afe050102b6815cc13ce07b504e684bba006706b902f081e8c0f9a0857042e8496c1e5e085906b88224410d207050383830041a4e06f906fa81b4c0f62088d0704822620057089b00468090c119a0021048b81f2410ae085d092d83cbc10b20d7100138224410d207d301df80ecc114208a30019800ac112e06b9004b800fc0046004d044a8005c0022087109a082d74137213930456804cc01560463043680afc013213968055c1ae417ca139104cf82674132e071d0382830341802009b827782fa2013302f100cf806b2012f07a3048b81f3410ae085d092d83cbc10b20d7104348224414a200ab003e821d418ca0e5b073d82d7c10da088d046d8388200fb00ab003e8217424b60f2f042c8215c2742088d06fa805fc0ce20a9b04364013600420937046681f4c113603bf01d98228c0066002b044b802640f72057f04508009c10ba125b07978224410b2085704348008c0136004d014182ac4032e013303da84d040ade000f0347821c2009b0869044882284009a089903dc815fc0d72089b00468090c0f460021048b81f340f920027004b8349c0df20df5036b81ec4111a0065098c80a6c04360293010a839dc02ae0a9f0390815b2012f0937032d81994012e136d0182803be04aa0292804dc1ee40afe06b9046681f340c56062f02ba8026c1a4e0521032d819940ae2136d03da80954032d009b835c81b340da2072306c88339c14460a9e804cc22840d72089b00468090c0042091703e68215c10ba125b0797821641ae200270448821a405fa02a300ce8066c007e0023004c81f0c05260e77054f81c140e0e072306008349a013307b902bf81ae40f46091703e681f2410ae085d092d83cbc10b20d7100138224410d2004d044c8025c0df20df503d8838241119009780bf8148415f202e68026c1ee40afe07cd03df814040da6056d06938173c0d0e05a10600400ae0066089b001080ecc114603bf045081f4c011a024304668245c0f920857042e8496c1e5e085906b8824dc004e024b06b280bf40546019d00cd80a4c007e07c30026822540afe002a8026c02340f4607cd00138217424b60f2f042b80994002201b5044c84d04077206d306d7805fc0f6213608015c008c0262008d012181e8c10ae085d092d83cbc10b20d7104348224414a207b90026815b40a3205050015843ac10da095f04c78083401270501044c401360f4607cd00138217424b60f2f04488215c10d20691034681a3c0d0e03b904388290c02fe000f037c84d040f620dae8019c226c004203b3045180efc114207d300468090c119a0917042b8217424b60f2f042c835c4126e00270448821a40bae051f029881784113208970125835940546019b014982964007e07c3044a80f840ada0573034681a1c0f6a0a43097782734138a0a9e8010c226c004e089d04df819ac0b2e0c3d045080084009a07b7012882334006605d702f7817841132085f044b8023421360ff1015180eac14b208a3056f822520067089d03358165c137e0c3d0450801341272089b0128800840f6e0857042e8496c1e5e085906b8821a411220a510013800cc15be08a301d58024c0f4602430046801e41fe2137d014682444121a089705af80a6c10da0871063280f740d0a0c7f0230807020127089d03358165c137e0c3d04508226c00660adf045180eac009a09390128800840f6e085d04348216411220a51092d83cbc10ae085f004b833cc149609ed04f7819f413a6009307b782d7c01320505009981f0c04ce0543044c84ba40d9e0d6a8049c2274012e0cf3042f819ac0b2e09bf061e8228411360033056f8228c07560021002681edc10ba0869042c8224414a20c7b004d8225c0a86013107f88024c03750079849c823341136025103db8215c10ba125b0797821641ae20869044882944004e07a30121802341fe2137d01468225c26820b5f014c80a6c18ca003f043a8230c26e6005b802d801e2012f089d03358165c137e0c3d04508226c00660adf045180eac009a093900108233404a207b7042b8217424b60f2f042c835c410d2089105288009c10be009703e18099c1132050102a18051c032a009b07b782d7c083a0c2b021881bac1722079b09d24026e004e08cd0450824e41136025100a38065406ee085f02788225c1fe20ccd00498311c10e90097842f822740cd6059704df830f41142089b001982b7c114603ab0026824e4004208cd012881edc10ba0869042c8224414a2002708798225c012e06a9033e819e40135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x110f09c4810c410ea088d0070801f41a9a0489003782b9c12aa095d0451830a4004a087108d180c74121a00410223811340866042b00288224c233208970029c014c061e036a803ec0aec02fe09af06178228c017200c28028c3d3c02fe089f015d826fc0b2e0027044d81edc1f0608a104f881aa40582086d02448277c0f4e0c2f045180c742672) (ReplayFast.packedGroup 1 0xa308cb07b78227c0582086d02cb826fc1136017f00b88059402da08690448829440f46))))
def a14 : List (Nat × Nat) := [(16,0x7c83801920c004881c0092040), (18,0x1fc0c9060024411a0790348184092040), (21,0x3e41c00cc064830012204d0248100032011), (25,0x2980ff07c83541980c9060026412207803881a40c204f026812408000c), (38,0x3b81bc0d0067832412208e027012c092011), (40,0x3e01e20e0064830013209204882281080690248100022005), (41,0x1f008404001e40ec05802a81100700350120030010005), (45,0x11804c0160072035010006402c008), (60,0xfd07983541a60bd04f027012408a), (73,0x19e0c906383000ac040), (77,0x3d01d80e807283541920a4), (85,0x4001fe0fd07c83981aa0c906102c015e0a605102380f802e), (119,0x16007003740c205e02c014009a020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f022b8217a026b04f7009a4057e0b260cfe80a3c12ec1376067105ee404d609da04f3081e4045610ea00ed835e8293201c302e7006cc0bc405e60a36806bc19c400420e6b02a1401ee011a005589a1828e2008f087504d18269400920047051d8129a008b0e19078340106008a0e1e8019c2d7c008a08cf05bd400ae1d5a002581d182c9a004304bf098f4007616be08df002282e420007085d04348216411220a51044d80084113a0f4f015f821b41376000309a180074011a085f02f7807a40996098f0157810ec12b20f6e800ec226c00061343001280084113a02bf0436826ec10ba0869042c8224414a20f4f0577821d402fe017100b28009c24b60f2f042b842dc26ae0c1306b38224c11a609ad04af8225409960937024483dbc16be085f02318237c008a087108f082e441c0e0289062e4000e004a0021044e80afc10da09bb042e821a410b20891052883d3c15de087500bf805c402ca016d092d83cbc10ae000302448313411c6098f02658133c097e0b5f042f82234008a00d50722842dc16f608cf04494000e004a0021044e80afc10da09bb042e821a410b20891052883d3c15de087500b88059402da125b07978215c003a0b5f07db8237c000610b704498233c0056085f002084e8200570021044e8217410d20859044882944004a02bf0436826ec000610b70449824dc10ae125b07978007416be08cf07b78118c10e2090f07a782bbc10ea08df04ac811c4226a0fb7015d8226c02fe017100b2805b4004e05ef026584ea40afe089500158037c008a0b7b05bb801ec1c0e006509b1822620057002107a782274057e086d0265817bc11260937042b8217424b60f2f042c82d7c119e09bb04348224414a20aef043a8237c0576089b00b880594274a0367002a834bc16ee00330003c394411450003801082274057e086d000e83dbc08c6087104ae825641f6e0857042e8496c1e5e085905af80094137608690448829441e9e0aef043a80aec1136017f00b88059402da08cb001581e8c0bde04cb006180d9c1126000700014030e0b12096301fd81134088e12070947400ae10ae085d092d83cbc10b20b5f042f8037c01a9001d801280084113a02bf0436826ec10ba0869042c8224414a20f4f0577821d41136017f00b88057c02da0027092d83cbc10ae08ad04a18257c131e13410243807a4099e04bf042f8223400be009f072282e6405de029b000e822540afe0cd901fb80fec10e20917001581edc09d60e2b03cd825d408ba12df04c180ad4030a08a102a980efc0f82028c8015c00ac1125001d801083d3c113a02bf0436826ec02fe085d04348216411220a5104c78121c099e016d042b807a410be125b079782bbc10ea0171025f822341c8a019d014d822b42682005f04a18057c013e0b9904af8009411360165001380044003a1357085b80fdc10e2089302948119417f2004f04ba84b7c00ee0251012a822840d720c1109b6802f6114600b981d98286200ef0abb00d580a4a00df02490587400960042089d015f821b41376085d04348216411220a5107a782bbc10ea017f00b88059402be016d092d83cbc10ae002500378255421d60b5d04c78121c03d204cf025f8217c111a005f004f83914173210d701f08225200df086d04dd8217424b60f2f042c8215c09120c4d04718263c099604cf025f83dbc16be085f044680f5407a603d7002283914112a0871005e82dec121e02d10829400960042089d015f821b41376085d04348216411220a5107a782bbc10ea089b00bf805c402ca015f00138496c1e5e085709a18009409120c4d04718263c09960f6f05af8217c07aa03d301eb80234008a089504388394c121e02d104498233c126e11e105c680b94050a0c328012c226c26860021044e80afc10da09bb07a7805fc02e2015f00b68217410d2085904488294424b60f2f042b8255421d60b5d04af8263c090e01e90267812fc10be088d004684dec00be009f0609814a4112a0bf9086b8013c173200768010c05fc10ba0869042c8224414a209bf02cb80094004207c9015f821b400de00b903ff82b841a6609ad057f83dba0173006f03cc826fc057e085d04348216411220a51043682bbc10ea02df0170805fc02e2016500b68496c1e5e0857005c81224189a08e304c78132c106204bf07b782d7c10be088d01e9801141c8a0871005e8414c16f500b983cc80afc10da0aef043a805c402be016d042e8496c1e5e0891042c8215c10d2080304aa843ac16ba098f06a6807a4106204bf042f8223400be0b990722401be137e02bf042e821a410b208910528821b415de087503e48165c02fe017100b2805b424b60f2f042b828e407ee07ff0469826b412be0b070244807a416be083107db8217c11be0e450020c011416f5002582cb826fc1136017f00b28057c02da085d04348216411220a5100138496c1e5e0857044f80b040576086d0012822b41286095f04c784d041a9a0489023b82234013e006f005c84ce413be0cd709768468c0d02068500208228c185208950008810220173089b03548292c13e209f301e4822841126030109c58036200df017f044f80b0410da085d04348216411220a5104df80094131e0489042b8496c1e5e08ad09a08353408ee088d004f803c412be0943015d8165c1136016500b68009c1a6603f709a18335c0d5209f3020f8108c112e04790028c319416290025844f80aec0b2e09bf044d805fc02be016d042e821a410b2089105288009c1ede00510012826bc135a06a50354830bc15c203f701e484ce4114603d501eb84d0c0811002587b780b0410da059704df805fc10ba0869042c8224414a20489003782554004a03f68028c215c10ba125b07978216416be0f6f044f80b0410da02bb02cb826fc1136017f00b88059402da086904488294400a2085f00468035c111a00ed006a821d4131a0489003782b9c12aa0c29008a80094234609f104e081aa4136a009984f58025e267e007d84b5825bc08b90051842b8217424b60f2f042c8014416bd) (ReplayFast.packedGroup 3 0xb6105a882d1c16720b3b05a282d3c16c60b4304b7843c204b3087b012ac443c10c10251834d844ba011b07a10046828ca03bf059900ef84cdc049312f7064d4090e077a0c5a811ec08dc047a089b09a68217a045703ad010dc0c7414490215844683edc020704b70639403fe01fe010305534071e026201db06e040706266e0a4904af806ee08b20a8280dac0eec160901b184578091400bf005f07dd403ae10da00eb01db406be266e01ad84658475a03570139027d8225a033f10db099b40676124e11b880c9c1364032306e1072c40616211a06350395405fe119a013109348475a02e3008d0513405be0c360afa80b6c06bc036212cc80b2c0af423bd00a78231811cc014d016380c784bc2011f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9150999808dc045a08810441813c4186e040109238357c229e0967094e824dc1c6a08730243845f401e20e83043f8378415160919049184c5c1112010908b4831e4183e) (ReplayFast.packedGroup 0 0x3c610b60a65043b8218c078e))))
def a15 : List (Nat × Nat) := [(1,0x3801920c004881a4092040), (3,0x2e00fe07803000e206c030813c080030), (14,0xaa814d045021008803500c8030014008), (16,0x1f20e806102dc1600a90490228110028), (18,0xb883f810007f03d01b80bc037), (21,0x7f03c010007f03d01c40dc05e02680dc060011), (25,0x155023208a04201340880350120064014008), (32,0x2a013006802c00d40600290100064010005), (34,0xa804c01a00b004901c00c005202000c8050010005), (35,0xf906002e016204001a006402a005), (40,0x1f00e806a83241800b005482901300910440214070028), (42,0x34012208e0440184042010), (47,0xc804301a00b0050024811806e02600c8038010007), (55,0xa603300c205b028013c09a044), (59,0x1600a6038019806102e01600a004f026811004000f), (61,0x34012208e0440184042019), (62,0x1c00c005d8284130020), (70,0x440152099030814009a0300148064022008), (71,0x1c20c00508100042011), (75,0x7503801800ae0558284130020), (76,0x7783801800ae0558284130020), (83,0x128057829c10e03801800a4048008), (92,0x16007001fc0e206102c014009e020), (94,0x5801fc0e006001c40c2058028013c080020), (97,0x74036019a0c906302e01680b004c825812208e0450220108018), (107,0x7c83601a00c906203081600ae054829c1440920450220050026), (108,0x5c415c0a803701a006002f014809801c008), (112,0x1e00ae05401c40dc06c034014006002f014809801c008), (117,0x940300150079034010006e011), (118,0x3e41aa0b805a825011a034), (120,0x2e014c0a003241840c005a02a41480a204c822810c08503c81c40c20590240104068028010006002200c), (127,0x7402c01520a404381e4072019), (129,0x3a016e0b505802a414c088), (138,0x7c83541800b804a0234080034), (154,0x1920c5060021c08a040), (163,0x7c832416e0b50548244110087), (175,0x7c83a01c20c90630244110048), (177,0x36819c0cc065830809e04d), (178,0x3e01e008003e81e40e205802800d4060029), (182,0xf00678240100071036014009e04b0180044018008), (183,0x8003fc1f40f907703841ae07e), (184,0x16007002000c20550280134032011), (191,0x32012005702a814009e04d02480bc022008), (194,0x4001fe0fa07b03b81c00da06b03380fc05e), (200,0x7f835c17c0b705a829812c036), (201,0x7f835c16e0b5057829812c036), (206,0x7e03e016808003e81e40d005c02c00dc06a014), (207,0x15f81e20cf057822010a010), (213,0x19a0c5060012408a040), (214,0x8802400a004f0178044010005), (215,0x2bf044012005002780bc010005), (216,0x6401e40d0050024811806e02600c8038010007), (218,0x17807c01f40f20710340154092038), (221,0x3c41c20910460220042010), (224,0x15f81e20e106102a41440920450214042010), (227,0x14806401c40d005802a8134092007), (239,0x2bf03c41920a904c81c00c20510268120070018), (266,0xe806002d41600a90440210080036), (269,0x17807c02000fe0790340154070037), (277,0x17807c01fc0f20710340154070037), (286,0x30015207902c8154080029), (289,0xbc03e00fa07903401840aa038), (292,0xd0054826412207002400e0030010), (296,0xb803bc1d208003f81c40d0050), (298,0xc805a8120050018), (300,0xc802400d0050018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b05328347c1e5e0853057280bec1b320d71071f84cdc214a0453075d83bfc228501e380a78052c11060fcd043f4065e221e086f04358215410f20865042d82994099605eb01518199c0cda10e900c5821ec0e6e111504c78214c1a3e0f2f05ae80194122a088900cb830341bfe088100a08122c054a0d0b036a81bfc148606af06c58078c226211bf07394078e10f6023500f18214c10aa085b068f83cbc16ba1115048a80004001e009107b683f7c10fa0dc1014f8473412ce060103d98479a028307370444837fc1102087b068f821e410ca09a504dd8369c154213370304821f4000201e707ea8233422790065848a8443c10aa087904328216c10d60a65068f83cbc10a603cf01e380f2c078203b50443822141112088b0265817ac1dde0065088a82d740316098f095f821ec0546066d033380ac410de02a500cb8122c24e609bb043e84cdc02820df28158c303405521275052181ba4055f0689075540aa609be06270393839fc0e5102a58887821ac10aa087904328216c14ca088504458221c099605eb0151811f41112066706068062c10f61115095f8263c10a60d1f079782d7410de0d0b036a81bfc148606af06c58065c24f205f7038a80a9412e602a7846a8136c082e1355066d40a96133204d504da82874129a04af02214065e221e085b068f83cbc10aa0853022b8114c0892133700cb8000403ce018108d640a8e110e086b043c8216c10aa0865075b82aa405450065888780ed41116086b01e38221c0796088502f58132c1dde03c1044480f3c122a0855043c8219410b60a65068f83cbc10a609430918808ec1c72123f037c83adc15520ab5036981b5c110206b70439821bc19ba0959044184464020e02a5022b8114c0892044f099b84a3c03ce0d1900328038c231d02a582f5849e40c0e1144811dc48c41286088502f58132c11120855043c8219410b60a65068f83cbc10a6067108748199c10f60c0d06ff82204026e0227093c849cc255a0607043e84674229a093700ed8389c11061137071f83a02044f0881043d848c412860d1f042a8115c08a60449022784cdc03ce0fd1011d8089c24f6128e80cbc443c110e05eb04358132c11160889048b8215410f20865042d829941a3e0f2f0429822b4128612bf09a084874143e0881093a8290c0316087b00f38065c21d2029e80cbc2aa4032d029f843d800041116085b068f83cbc10aa085306cc84a04029e087f044181a1c02dd0197875b843b41569018b88878221c0bd6086b02658215410f20865042d829940ce20d97075b80a8a0283110f0442817ac1112019b043c8216c10aa0865093c849cc0bfa0609043e822041faa01e1043d83a54027f110f043e824dc119a086b08cb821d410fe0885043d8179c03360855043c8219410b60a65068f83cbc10a6019500cb804fc0282018b05af848c4131e114f014f80f3c078e03b504438222c0996067106cb83adc14f202a3868582ad2053f093704668245c221e086b08cb821d410fe0885043d8179c06e6019b009580bb410aa087904328216c14ca0877070380b941c6a086f016580b4c14620d9704db82aa4052a088b044381224099a087309b3811940e661291030d82acc0bee0b4705a282d0c169a029f008681c9c0e26071105f483032053f0b4105a882cec10ea08650431804a415160923048f8020422d20b6105b182ce412de029b85aa82d3a01cf0621031283ffc111500bb82ef8179c0bd605d50440844ec1ffa0882805ac18840c32062508c98222a012b012b01768443c10de010704878215410f20865042d821ac14ca0d1f01e58470c016a087b00f1802ec059a02d10445821fc0536048700738132c02520a8b04438240401220095073880a7621a21336814dc078c0796034301768243c10f20865087480a64120e0901049280b8c1112066d032c8198c110e10990072809041da10299887480f2c025602ed00838243c1a3e0ef707418355c110e0095033684d6423ba087c805dc0f2c025602ed04378243c10b60d1f0797821ac10aa0853005d843a405d60cc70480819b41dee0886805dc04ac0176010702438122401ce0cdd0749402d6221e086b08e180f2c025600bb0176821bc020e090f042a821e410ca085b05328347c1e5e085300f48221c01ca0cd105458240411da0091004a84cdc1826136b043f838bc05a20489066e802d2052f03cb042d8347c1e5e086b042a8214c10de02d10663819cc090e0ab504dd83374266e009107d740a56221e0855043c8219410b6086b053280a42052703cb08878214c10aa085b068f83cbc16ba0001012c822ec117e086b088a8263c10f2086505328245401e20e830092821cc099a0d4d0144821fc051e029184db82f9a051f00bb0176821bc1c0e028d816883dca050b087d02758259c0b0a0e4b071680a1411110289843e813ac10b60865043c821541c560967014c80bb414ca057705e78220c044a126b02f3822240a76028583398423a044b0225052b80a0e051a026b89ad8222201e3025908878445410fa04eb04b380f2c053202ed042a821e410ca085b043582994122a09010492838bc111209f70078821fc22fa057709998397c04cb135b0146403c6221e087d04928222413ee0259088a813ac12ce03cb014c803c426660e5f02ec80a3c04c702650441403c6221e086304328445410b60879042a821ac04b20e2b01fe8248c22d20b61059c80bb4122a03cb0480838bc123e04eb01a180a64131e0a65043b814ec1c5a0587050d80b8c05ca100b01358098c058a086f063c84d941b2e09b7055482f9c16a608a904438039c01e20269883b83502035302ed07178066c05320855043c8219410b60a65060a8092c0bce0a45078080a5c1c5a1227043f8065c03520eac8133c443c10d6111504c78215410f20865042d8299410ee086302788178c186e040109238357c229e117d04b384e2422d2087f043982d84262e0109059c831e4169e023785a882cec1a7500f1812c8066c05da110f043584454131e0855043c8219401e1) (ReplayFast.packedGroup 3 0xa0c0b341bfe0141066382204091602f3017d83374016208bb0815408d6221e086f0435821ec03b6066d087481cdc222a098f04298215410b60d1f079782d740bd604cb00328245410f20865053282b9405da02fb011a8122c137613370000837cc235a087d09238024408ae0a6304408377410fd0235848a843a40cda087b00ed82b9405da086f04298215410b60d1f079782d74222a05eb0265821e410ca0a65023e8342c0daa01e3011a822040802124707b080a7c0002000f074c80a96119a003e814fc4cdc08a6095f01fc83aec003f001f09714076e10aa087904328216c14ca0d1f00ed8079c10fa10a5099b408d610f604cb042a821e410ca))
def a16 : List (Nat × Nat) := [(15,0x33815c09e047821805e007), (50,0x1320810388104068028), (74,0x4441600ae05202640e206102080dc068028), (90,0xbf03841be0cf05b02d010007903880f806802f), (93,0x5e01c20d905a026410007903880e006e034), (115,0xbf03841be0cf05a02000f207102080dc06802f), (120,0x5002220c004c82180e206102a814009804802080f4068028010006002200c), (159,0x4441e00ce066028013207103001700aa05002400d0050011), (160,0x15502000ff07e83e81f20f007303841900b805a02b81520a4045022010007f03e01c40d005002480f806803001780a0014007), (197,0xff073038419209904301e0068028), (203,0x1fe0f9073038415c09904301f80f80780388104068028), (212,0x11106482d015209904282000f207103601840b00550280134090034018008002200c), (237,0x7082d01520990388144092034), (241,0x1ec0e106c02dc168099024811c068007), (274,0x2c00e006803341880b404602000c205702a8140068020), (275,0x1c20d806a03201700b4050826411008703881a0068030), (282,0x1fe0f907483981c20c8057026410c07d0388104068028), (283,0x31c18dcb4e0c205a02880b404201d00d004401e), (285,0x2000ff07c83a41cc0b4054826410e07c0388180068030), (305,0x1ac0b4030817c09e034), (306,0x16007e83801a00cd062023010006102c01540a0020), (307,0xa603a01aa0c904c82180d8061024010407e03a01a00a003800c), (308,0x38185e01f008003c81c40d406902c0154070037), (309,0x1a00cd06202d011807c03081740aa034), (321,0x5801c00d0066831016808c04001f00c205802a8140068020), (322,0x17007803841b00c905a02a411008504001c40c204c02400d0060011), (324,0x4441e00cf06482d015209904282000e206102a814009804801a00c0040011), (326,0x12e05701c40da04f01800bc04c00e), (327,0x8883c01680ae04001c40a004f01a00c004c00e), (328,0x2dc15e0a90520264110028), (329,0x280111060026410c07103081540a004c02080d005002000c0044018009), (330,0x16e0af0520264068028), (331,0x5c01e00c905c02d015c0a404401c40c20500278104068028), (332,0x8883a419e0c005a02c0152088038818409204101e00dc06802f), (333,0xcc060d05d02d0074034), (334,0xafc0f106783081440a00490228110010), (335,0x2bf03841840b0057028813c099049022811008604280bc020007), (337,0x7f83a01cc0e106c02e016808804301e0068028), (338,0x88014009a030010004401c008), (339,0x2000ff07d03d81c20b7050027c13207e), (340,0x4001fe0fa07c83901c20c2057828813e07e), (343,0x4001fe0fa07b03ac1c20af04e024811407e), (344,0x4001fe0fd07c83a41cc0e407083601840b8057828813809204501f80f8078)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b014780b9410fe02cd08be8222c1f2a0e97012584a9c1111003f8887821ac10aa087904328216c14ca04cb088a8263c029e010f04298347c1e5e0b5d02f580194122a012d04dd826dc10de02d70171800fc05da0671055a8337405be0001028b83da4109600b108d6821fc10fa0457075140b7e10a60855042d8347c1e5e0b5d04378003c222a05eb048a821e410ca0e2d043e83d3408ae008b0664845f40a7e0e6b04f283bfc252102d78096826941352010f0887844540bd60855043c8219410b6086b0532824d4126e0889043e81cfc0c020717037880b5c1c5a087a816bc443c10d60853042d8347c1e5e012d04db821bc10aa04cb043c8219414ca010f04d4824d41112073f04d2824dc10fa0601038b81bc4156a0cdd0550826ec222a098f00a782d740bd60065048a800040a2e00b1043f81c2c0e12062102bc809f61f2206548096c443c10d60855043c8219410b60a65026584454131e014f00878214c1a3e0f2f05ae817ac00ca01e902458121c10f609d9033381bc40dea0001001f824d4126e0889043e8491c0c021353044084db40892088b015f821fc0af20623032a400fe221e0853042a8216c1a3e0f2f05ae821ec0002086b043c8219414ca04cb088a8263c029e05eb00328245405c602ed00968220408021247001f83a64119a027586ea821ba025b110f04358215410f20865042d829940996111504c78053c00ca0915017180bec10a60d1f079782d7410f60001009683662029f09bd0621404b6221e0855043c8219410b6086b053280194099605eb088a8214c1a3e0f2f05ae8043c025a088900008263c122a014f00a5821fc04ea09bb04de80b5c2629027588878220c1112073f02f5821ac09960855043c8219410b60a6502458121c13b2066d033381bb40de2102907e5821f4083213528096c08e40002086b04c782454126a11cf04b38489405f6037d06cc837041d8211cd00a7804e410fe0bc102bc8392c26ce0605012682efc0ca606f502434043e221e086b088a8263c10a60855042d8347c1e5e0b5d02f58132c10f2086505328019423a60915043b8218c021e088b0096819c421d2066d043d8076c04fa08890492824d415ca02f9017d80df404ea00010058826dc052a003f0245821cc1102010b07418413c1b320a6d00438115c01020e9906788053c1fd203fd044182d4422d204190613409d6122a087b00ed8222415ca037d017f80bf405f20935088a8263c10a60855042d8347c1e5e0b5d02f5821e410ca0a65099b826ec214a045304af83aec0282087d043f8052c21ae02cb0890806dc04e60275013d8220c05be12bb08de842ca05bf087d04448249409960855043c8219410b60a6504298486c1dfe08810439829b421360e8301b2848e204fb110f0435804b40ce2087b00ed819b421d2010f044584454131e0853042a8216c1a3e0f2f05ae817ac0996087904328299400ca11d3048a81cfc257e02df099b826ec214a0453075d8122c0282087d095c821fc126e02f9017e80bfc029610d7016584d7c036e0273013e809d404f6064f0441817f40c1205f7044080afc02620e3f062e8436419e20eff04688261c10e60973088083a0a05bf073f0887821ac025a0671043d8076c0cda10e900878222c222a098f04298215410b60d1f079782d740bd604cb043c8219414ca006508e982454000200b1014a800fc10e60881015f821fc058e02d7074d80b8c10fa09010481818040af2105d083683e1205af087b0000817ac10b60d1f07978215410a602ed017d83664118e10f5001d8024408ae08cd0164c375c10f902c7822980b1612be033c815fc052c05960fdb06cc402c61116086b088a8263c10a60855042d8347c1e5e0b5d048a821bc18be02cd00078331c1d4a02f304dd802c405470cdd0245404b6221e010f0445821ac222a098f04298215410b60d1f079782d740bd604cb043c8219414ca006508e98245415520ab50243821bc18be09a504dd826f419ba02cd099b8003c016202f301cb804b41d5a087d09238065c1a1602a3044481cfc26c206f9055081b6c21560a428151c0b34122a0925049a82834159202e508058115c03ce087f0664845f410f5019784e78274413c606fd09b080b12021f05eb0887821ac0996073700878062e0da20efc8087c1cdc221e086b088a8263c10a60855042d8347c1e5e0b5d02f58132c10f2086505328019423a6018b0151821ec21d2066d03338043c136e02950245821cc032e0d71071f822ec117a133700a08114c07b20ebb02498398c0872043b01fe84cd4260a061b037f836540e59019784db821ec03b6111504c78214c10aa085b068f83cbc16ba0915043c8219414ca0197099b8429408a6095f075d821f410fe11dd00a580af605f6023580ba8366423790197811a826dc10f601db039b84454131e0853042a8216c1a3e0f2f05ae817ac09960879043282994007e0881015e8065c1b32015100a78052c11060bc1043f81b4c1f96041902e781a3c0dfe09fd015f812340e5a0c0d0162c22240583133d036540afe10fe068f0440821e410b60855058b836040ad6087d05fd8272c229e0972815ec21ec122a08c700088366410fe02fb00c48060405c60e9b04808240c10fa0e8307de8024414c5003f80ed8214c10aa085b068f83cbc16ba111502f58132c122a087904328299408021247074c84774119a0f59017683ef412be003f019e84902046b09b7043d8076c10a60855042d8347c1e5e0b5d088a817ac09960915043c8219414ca0497024a812440282000100078065c046a088102008491c1d3211dd015cc23341ead0235843d81cdc1b32015100a78052c11060bc1043f81b4c0b9e056b037f81c940b5a082704fe8272c26950197839b8245410f2085b042a8219405f60fdf074d82b9401220457093e821f202831337022983bea021f110f04358062c10f601db042a821e410ca085b05328132c0bd602a30333819b421d20737088a8263c10a60d1f079782d7400ca09150437808d41112019706068043c0281) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19b843d84744200601c70440400fe221e111502f58215410f20865042d821ac14ca003f00f08079c10fa087b0096c19c41c59003f8887821ac10aa087904328216c14ca04cb088a8263c029e010f04298347c1e5e0b5d02f580194122a003f09a280aec15720aa905838121c10f60e2d0437826ec1cce087d00078337411020937046680b7c05da) (ReplayFast.packedGroup 1 0x79e09160141043e846fc21d206ed037a821fc10f611dd086b80bdc05f6019b04c384b8c052a04670249821cc266a006d08138487c1115))))
def a17 : List (Nat × Nat) := [(31,0xf9070826410c07102080d0050011), (88,0x7f03c01700b4057022010c08003881a00a004101a00a0022008), (135,0xf9070826410c0780388104068028), (150,0xf9070836019a0c9054822010a048), (160,0x2bf0384160099047022010a010), (167,0x3e41e20b80548290110028), (197,0x8003fc1f20e706c02e0152078), (203,0x1f20e807383601a80b805a029c0f0034), (205,0xa403841900b805a028013209604402140f20710340134068007), (243,0x15f8aa80f907803a41c20ce06603201700b405802a41480a004c8244114088043021410007903881040680300140040014007), (282,0x2900c805a029013208c04402140d00500248118068008), (314,0x4401680ae02800d00600200088030010007), (318,0x4001c20de06e03681b00d005d026412408a), (337,0x15501700b0054829011408801780a004e00a), (348,0xb8814009a030010004401c008), (350,0x2e20c805a029013208c04402140d00500248118068008), (351,0x78032010007f03881a00aa0500278124010007), (352,0x7e03e41ea0f2072035016807d), (354,0x38419e0af0500244110085), (355,0x38419e0af04c8244110085), (356,0x1fa0f9070836019e0b40500180098034)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa65043d8179c1bee087f001f8221c00ca11d3043e824dc039a00b30266812f410e602270005826ec08a60d6302c9826b40a7a095706754002e221e086b042a821e410ca085b05328019423a6087b02f3837dc10fe087d049b80734007e0887005981334097a08730113848c4119e09150143821bc136e0ae704d7826ac133a099100058476c244e123504ab8142c02860be5024d8127c111611ed034e804440736039d090083a9c1dd601948005c2674135a09ab04378347c266e0873043d8179c1bee087f043e80734246208cf049b8250c122a0877043c8219410c6030101f18254c07d60e3300a184ba400160ead017680be405fa0f4d00ca80664010e008102ff824a41a96116905b182cec16a20c7900c7c247c213d000b8918821f40286099d04d6826ac10de0d1f099b80734119e0937048a8216c10aa02d30165812741116010d026b829d41a9611fd04b980c141d4e012b00d183c541e9a019900058115c031e043f02d58328c1ae6071f08b140c16135609af042d82154206608888180c21bc10fe0915097a82f940936088b08f680b642011028788878347c266e086b042a821e410ca085b05328019423a6087b02f3837dc10fe087d049b80734007e0887005981334097a08730113848c4119e0943048a821dc10c60853016880a1c15ce09ab04c880c0421c6100b0732842a4116a02f9017e80d7407460091004380204111210ad00ca806640c12091f04948063426ca0f2904548097c060a12e908a5838cc0e660307897a847b2060b01f900fd809a419f1030184398041c1a3e1337043f8005c10fa01cd09188233c126e087b02f38250c122a0855043c8219410b60a6502c88489c246a0829041084ba405ea039b00958068c23da0f4d00ca81ce408ae02ff82ff8192205eb0915054583a9c05e902878887821ac10aa087904328216c14ca006508e9800fc110e087b02f3821f4016604bd04398041c1a3e133706fb821fc126e01cd02668089c246208cf04a1824540476100b04de81644244e123502448050c132212e9014382a2c1d4e0091017ac115c05e31233044440a1e10e60107068f84cdc10fe00170168821f4039a0937048a80e6c03460d5508f680654012204570746408ee020e0915017980be421920d248113c21ec122a046302388257410de11db0853402ce10f60df7043f80734126e09150435821e410b60855043282aa4156a086f0234811c412ba02d104398476c020e00e50818400fe00ca091508878215410f20865042d821ac14ca0d1f0265817ac007e00b3043d819c41b2e0b07055a837dc10de046902388255412ba087f043983e341c160e0501688041c266e087d08bf83ab20167003f003282454221e086b00ed802cc047606710113408ee221e086b02658215410f20865042d8299423a60aa9055a821bc08d2095504ac821cc0476045307f1408ee2462094302f58347c266e023b021d8022c23520eb4811dc214c10b60d1f079782154266e0d7104658041c0bd6045702248113c1f7a10710095824941d6a0a8b044484a3c01ca11ee8113c0a1c0166110f04358076c007e123102f58132c00ca0915042a821e410ca085b05328347c1e5e08530874819b40cba0667016b84cdc11960d71011d81124089e022707de80bb415ca02ef844481cfc05c30bd106ff408ee221e0853042d8347c1e5e0855043580194099605eb001f802cc050e10e9033680b5c266e0d7109188232c03b6087904328299423a60915017080b8c15ca0cc70480822240e7e023b00488354c20e210e706fe821cc1bf20e55020d811a4261a04b5065c822040fce0cdf06ff81c34268d023b844481cfc0cba05eb011d8375c05cf088b0172c0b2c10fd02e188878214c10b60d1f07978215410d600650265817ac007e00b30143843a40cda02d7099b835c4246208cb00ed8245410f20865053280bb405f603a308e08455c01c6008b074c83f5c026e013d021d822041616041d04a98105412b202df043f847b41f3e073708b18484c10dd02df82fd815e422e20651053d8122a05af01db09188245410aa087904328216c14ca0d1f07978214c137610a50229845641fc6058d04b18232c1ae2095301e9810ec10de008b086f838da050f00b30887821ac03b6003f0918817ac09960065048a8215410f20865042d82994026600490874819b423ba02ed017d8038c2002045304718092a01c7085b068f83cbc10aa08530143402ce007e05eb0887821ac09960065043e801240ce200b28024c443c24620943042a821e410ca085b04358299423a60d1f07978214c15520ab50437811a412b20873002484cdc1ae21035021e810ec12ea0457022484674080e103a8024c443c10d60865043c8215410b60a650554821bc020e013304678474c1a3e0f2f0429826ec08a60d670243810ec08860d7104718022c01c600490087c2e1c151500b38887800fc2462087d00998233c126e086b00ed817ac09960065048a8215410f20865042d829941a3e0f2f0429843a40cda11dd017680bec05fa019500cc802cc021e0287899b8455c1ae204570045829dc24f6043a8087c443c10fe02fb0918804cc10aa087904328216c10d60a65068f83cbc10a609bb022980f541d7605830125836fc1ae203fb047180a1c14ee0961024582f04228a05ff0328402ce05f602f301768443c246201330467821ac03b60855043c8219410b60a65068f83cbc10a601e704dd8114c021e086f01688092c11c608eb04598122c02ea047100d3802ca0497110f0435826ec2462013304678250c10aa087904328216c14ca0d1f07978214c00e21155021d8110c1c7e004905bb401c605f6013304a1801c2021f110f09188215410f20865042d821ac14ca0d1f07978214c1b3e09ad04718043a03cf133706b884cc2021f02fb00998250c08a60dcd0038c36fc1ae21147003884714270d003f8887821ac09960065048a8215410f20865042d829941a3e0f2f04298445416ba098f00878053c007e133704dd8429408a60d67075d807a403cd) (ReplayFast.packedGroup 2 0x865042d829941a3e09ad04d1826741f1a1337046580c24012204570045810fc2532112a8185c2b4c252d0309868f84cdc03ae0915014380b4c17ca049b044580b6420c102d3800b8041c1b9200388143c347c266e01d7048a821bc05a20017008383554151502278439821fc17ca049b01808222c267210608005c443c10aa087904328216c10d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab50266812f410e6030f0573812241ac6086f0143826f4266e02d1000b8024408ae01d7085484204111201b7013b82a3a061f08830440821fc0bce123104a18215410f2) (ReplayFast.packedGroup 0 0x6de20c60585080f8314412ae050d04ae8256c1106))))
def a18 : List (Nat × Nat) := [(5,0x1d00e1066026410e0710240104068028), (31,0x3e41c20990388104068028), (36,0x7403841b00b804c821c10004d0248104068028), (56,0xaa817106c03201700a2050026411408804381a009a0490120044014005), (89,0x7403841b00c005c02d011008704001e40e204d0240104068028), (113,0x29011007083601900b805a026412008804381a00a00490220104068030), (135,0xc0042020008804101f00e004802000a0030010005), (199,0xa0030010004101d80e006e030), (219,0xafc0e8070836019c0cd06483081800b40548288132092045022010e08003c81c409e04802080d0060028), (243,0x15f8aa8148088032012008a034013c09604902200c001800a), (275,0x3381920c005b02d01600af055029813208e04382000f207102b813408203801a00b8040011), (285,0x5c41800ae04001c409e04101c00dc05e011), (293,0x2e20d806402e0140099048821c0d004d02480d0050024), (323,0x6002d015c09004001c409e04101c00dc068020), (361,0xc004802000a004f02080e006e030017808002200c), (363,0xf0070836019a0b805a02a413209104382000e20680260124082034), (367,0x1c20d806a833c19a0c405c02a414c0a00440180098028), (368,0x2000fd07c83981c80e106a830814409e04e024811407c), (370,0x19c0b403f81c40de034), (371,0x1fc0ce05a01c40de034), (375,0x1f20e607203841aa0c205a028813c09c04902280f8034), (376,0x1e20e106c03541a00b405001f00c0034), (378,0xa003c41c20d806a83401800b404c82000e206002080f8070034), (383,0x8003841b00d506802800c005d), (384,0x1e00ce06482d81680b0055029813208e04382000e204d02080d005c011), (386,0xff07083701680a504f02700f8034), (387,0x2fc0fe067032416c0b4053026411c08704001c4082034), (388,0x1800b405802a814c09004702000f207102b813c08203801b80d004000c), (389,0x3841be0dc06d03601ac0d0067028013c060)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed89188232c1d160f8900f0c075c10fd018d8445821ac08d20d1f099b8197c122a0879043282a2c1b120e55062f82224197209b706cf80fac1e6a0d9104d6826741f1e0ee3043e827a4028705850758400c6111608870284814141106087f018d8075c05960f3f0663821bc05f20f8b008882a2a002f110f068f84cdc10f6086b0005819bc0ce605e7001f8215410f20865042d8299400ca11d304398050c002e088b008580634006204570545809dc073605090282845b20063087304458042c246208cb043d819bc0ce605e704a18221c122a0855043c8219410b60a6508998389c08760883020a8256c04ee009100438020405aa088108ce8472c1ffa107504be825ec069e01e100f6800c415aa0129043e8392c11f21022816ac21cc246208cb043d819bc0ce605e7048a8215410f20865042d8299410ee086308f28341c2616030f043e845a40af60937071a82d8c151a02f9017e82cec09e6018f00ca80b8c033102778085821ec0ce60887042a821e410ca085b05328409415160881017c8341c1c6a087c80c6c347c266e087b04438216c1e5e085504298022c066e102501674005e0286110f04398347c266e000b043d8179c007e0855043c8219410b6086b05328019423a6001700c6807ac08ae107880f5c21fc0c42087b0282815ec1a3e13370337819cc0bce0887048a809dc08c6047104aa821bc0ada0107016a83a24254a01e100f5822241af6087c80c6c443c10fe0621043d814140af6086b0005819bc0ce605e7001f8221c10aa087904328216c14ca006508e98107412a603450441815b4020e02d500c68115c151602f901a78331c1ffa02cf88f282202031b087b043f814140bce057b0546818840cde0673042a821e410ca085b0532806341c6a0cc7043e807ac2031018d817e80d74059d001780a18443c10e60d1f099b821ec10d6000b0337819cc0bce1231001f8221c10aa087904328216c14ca006508e9824541e5e085300eb80ccc066e1133021d8220c12b60345000b8041c031a1075044040d1612b20953043580d1410dd034d868f84cdc03ae123104658245410d60287016980d16136e0d9f019cc267417c90337848a8022c1b720d108199c443c1a3e133700eb8050c10e612310465821ec10d6000b03348197c0cde067302f38250c007e0887042a821e410ca085b05328019423a6091507978214c08ae04490227849c4050e02d307a2836e4136e0d9f023182224135e09ab04ce81ccc181a0bc705f280ca612a6128e80a1c443c10e61231068f84cdc1196087b04358002c0cd2065f0337819cc0bce08af001f8221c10aa087904328216c14ca006508e98245410ee086304298121409020143022b81124089e04350214807ec11160277043f8075c050e0f7f093883d14116a0889001c8063c024a0a8b0483824041246010907fd838bc22d2087d017e82d8c05d3019500cc82cec05c70929063c82d4200730889068f84cdc03ae0669032f821e410ca02f90095838d40072087d000d8478c1ff50277842a821e410ca085b0532821ec0bce067303378347c266e01fb0445824540a0a0f03031082a1c10de03ed008383e3c1516087d01a78341c04ee088080fdc21ec110e010b081282a2c110202f908f28331c1e7e02cb043783c0c10fd014382408121410e60d1f099b821ec0cde067302f38221c122a0855043c8219410b60a6500a1815ec0a0a0a8d0825807ec05f202fd01ae80e8c059e088b008582a2c1d4e0091044482a3c01ce06190312821bc232203e9092740b3e10f6050502bd848c4119605e70443824540c4202770440847941b8e04f3043e824dc032a05ff00f982b4c23ea0888813bc221c1ffa0883061581b8c144901fb842a821e410ca085b05328120410f6050508258179c0af60a8d0242821cc0cde0673048a838d410fa0d070440807ec040a01eb013b818841d1e0ad3080c822240a9e03e9049a83e041fba086e813bc21cc110e091504458042c0456034f00948240405d211130167821bc07d20bf28102c221c122a02e30907824041112060100f98222c251a02050806407ee03ae0cc7090780b2c1112088b0300807ce0e660e6c80a1c21cc1a3e1337043d819a40cbe066f03398179c24620915042a821e410ca085b0532821fc03ae014304a98255c0036018d00f9838d4198e120f043e80b2c111205850445818040e6601f987fd83bb40ca901f38440848c41a3e133704658179c12860887048a821e410b602ed01ae800e41ffa022b00458220c1116043f030d844ac1856096d037182cbc067201f3019f406361a3e133700eb8232c10f6066f03398221c122a0855043c8219410b60a6504318214c1a0e087d049b838d41f1e02ed017c80bf406ba0091004380204007608b5045983174033205ff049480634020a018f07948097c03f201fb019b4041605f209150492842a41d4e0bb30082808b611d20f1c80a1c347c266e087f00eb81204090a087309188232c10f60669032f819bc0ce605e704438245410aa087904328216c14ca12f5044180c94061e0329044080ccc10fa0937071a8351c05da0ac70116809dc150e042500a140cce1a3e1337048a821e410ca0f0f08fa802441112030904cf83fea0653088701928245410f20865083a808a4020e0d470810821bc17ca093704448267c1ff6087c80a1c221c064a01d70240812141196087b0337819cc0bce0915042a821e410ca085b05328341c10fa0937071a8351c150a02fd01148050c0a4e031f02dd80c361d0a030d044440c7e05fa087d049b824540bfa05ff044480654124a10a9045c847ec10dd0143854682b4c0286031582ff8317204ef12f504418179c2462091504ad8146c087e0277056983c3c0bfa05ff043e82224244609370492842a405fa086f00ca822e423f5030f843f8222c23da02cb079c409de2462094304438245410b608810895841d412fa010b00dbc2b4c1115000b8887821ec0bce003f04438215410f20865042d821ac14ca006508e9824541a3e0df7043f806dc0015) (ReplayFast.packedGroup 2 0x1231068f84cdc1196087b0337819cc0bce094307978214c05f2012b071a807b410fa086f0683838dc0032087f001e80d641b72130d00c6c113c251d00318887821ac002e0469020d8347c266e087b02f383f5c097a000b032f819bc0ce6003f04438215410f20865042d8299400ca11d3048a8222c03f60031055580634025601ed0437800641f25))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x86f04db800e203db0887043c8219415160d8900928395411120907065c81ccc181a0d9105e382adc007b0e8508d54006610aa087904328216c14ca046905558106c097a) (ReplayFast.packedGroup 0 0x661fae12310465819bc0ce60915017c800640a0a087f00eb838dc1e8a))))
def a19 : List (Nat × Nat) := [(5,0xe8070826410e0710240104068028), (11,0x38416c099048021c0e204802080e0068028), (12,0x2820ff07483841b00c906002dc1680a9053026412008704001e40e204802080e0068011), (24,0x3f81c2099048021c0e204802080e0068028), (30,0x7e83e01ea0e406a02e016e0b405302580f2036), (130,0xb883c018008003e81c40d806a02d014009e04101c00dc04802200f007001800a), (161,0x7e83b01c20cd065032411804c), (198,0xe106c03501700b405082781320960450220108018), (219,0xe106e03601a00b405001f80c0034), (240,0x19c0b40388144068011), (245,0x7f83e01d20e106002d015209904b024010e080038813809004101c00dc068020), (246,0x5001fe0f807303901c20c005c02dc1680a604b020008203801b00d0060020), (249,0x7f83f41c20dc06c034019e0a0), (252,0x8003fc1fa0e607203841b80d806803341840a2050024811407c), (258,0xb803e01e00e106c034019e0cd06002d014008003881a00aa05002080e006e034), (278,0x6a02d00e805c02b011007803800a), (359,0x3601920b4044021c0e20540288120068011), (372,0x5d30a603301840b4036014009a04402100e806800c), (390,0xf505a01e40ea034), (391,0x7f03c01ac0ce05b02d01000710340140082034), (394,0x2980e106e835419806c027813408800c), (399,0x17107803841ba0d506603001680b00530238100071028013c08203801b80d0018005), (404,0xd806a02e016809e04e026411e08a044021c108018), (411,0xaa80f0060024011408003881a00a004101c006402200a), (412,0x3fc1600af053029411c02e), (422,0x1fe0c005c02d014c090047022010e080038813c08203801b80d0050020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87904328216c10d60a65025e8106c08d20db502208122c110208e3002b8391a02af110f0435826f40016123100998006410a6085b068f83cbc10aa133706b88232c007e0887015d8076c1286087904328299400ca11d3048a8220c0baa01570439812f408d20fd70245843f422ae0f9d04718091411020b8f020384a7202af088302ea810742462013304298216c1a3e0f2f042a84cdc1ae20887015d8250c122a00e500ab809dc0122008700408022c087e01a306c2808e420ce005701a8837a4063a01b5095a80c44111609f103a083b1c24c901a3844181754083a12310099824dc1a3e1337048a82204080e02d504458042c0346058b098880bd410fe02f90171c0b2c1d9101a3848a8250c24620d1f099b8232c10a6085b0797821541ae2013300858068c11020937016c80b8c03320929017480be4025601890764800ec03ce01750166821fc25460bc10287834fc1a9102e9848a8063c1d4e11fe80d1c068c17a60b908171c04cc11960ab1083482b8a05b30937048a817f40bfe0889076f82ac205ab05d504298216c1a3e0f2f042a835c41d3a0739056e8186c10fe110d02ff816a415620cbf0567409de10a6085b068f83cbc10aa133706b8843f41f3a103b0122848841101015780728214c10b60d1f079782154266e0d7104658115c0892044f0837840dc25120f9d04838042c111208810073c2f141115001988878214c10b60d1f07978002c10aa133706b8800fc110e02bb04358076c2462087904328299400ca11d3048a8179c0032087300728039c10fa093700998055c08ae103709388499c24060e6900858164410920883030480736201e088a80abc443c10d60065042a821e410ca085b05328474c007e000b000c821cc01ce087d04438039410a60d1f079784cdc1ae202bb00ed848c41286091500ab8499c1a22103b044181fcc0fbe0bda80abc002c221e123104358019410aa087904328216c14ca11d3001f8006410e600e7043e804cc126e088700728214c1a3e0f2f099b835c4119602bb00ed824540122008b00e68164404ee0ec9099c80b5404620ded01a180d4406a6003b00bc806640f32015700a4820e40ae2087e816ac4ce40b22110f0435819bc137a0853042d8347c1e5e0855099b835c4246208cb00ed8250c10f2086505328220c17b607df016a825540f3204890471847da05ab0883028484bd408c6086f0168821fc1782056c813bc16442462087d0099824dc0bce0853042d8347c1e5e0855099b835c411960887015d8076c05da02f3017e80d7400760ab106f681e64108a0883097a82b740ca2046302388222c178201fb88d8821ba039b0d1f099b8022c010200870048848c410fa0133049b8221c01ca0853042d83cbc10aa0d71046580aec115e0915043b821e410ca0863074d80bb405f202fb017e80d740076018f0558806641bda0929044183ca41e460c79020e8142417b60b51059d80734047208810585817fc22d2025f05b183abc07ce061d008682a72039b02bb06a3805e4064601a780d384bea01cf088700728179c24620d1f099b8232c057601db048a8161401ce01cd0048807ec04ee0889030082a3c15a6088b0946808c411060bc1030f80b2c24120cc6813bc221c01ca02bb048a83b641d5e08810085808a61e1e088a80fdc02440b0a088700728179c057601db048a8215410f20865042d829940cde0ebf044482494126a01eb039c8222c0216100d00948468405f2034f08cc80bac1bda095704ae80b2c203501eb804883afc111208870886841741e16088080e6c214c10b60d1f079782154266e0d71048a841c41a2209250424822240e820aae8073c214c10b60d1f079782154266e0d71015d8076c122a0457094483ef424e20b2d044480bb413e607410175800d626721308800cc179c221e0853042d8347c1e5e000b042a84cdc1ae2003f044380aec10d601db04a1821e410ca0a6500328474c122a04bd020d811a41fae0ab508ab819bc0a66052d017683e941eb2131b0986810f410fa088902248113c233a0e4b000bc379422a5000b84a1822bc221e003f044380194122a0855043c8219410b6086b05328347c10ee08630429821ec0bce000b0339819bc002e04cd0072803f410e6041b098680064087a045702248113c266e119d08f2800d410fe0f7f043780a54135e09ad04ce8039c10fa011182c28376a01cf086f04db8347c266e0469048a838d41f1e03a3000d8319c17ca049b024f8220c111602d9001cc044418c10035868f84cdc08d2087b042a821e410ca085b0532814141b8e0fab001c4005e221e087b04358002c0cde0673001f8215410f20865042d8299400ca11d3048a8005c1376045302c98006410e60035069a84c74147210a30437821fc07ae087d016880734219900358439821ec0b26045304dd819bc0ce605e704438245410aa087904328216c14ca01250048800d410de00310083821fc22b20e35017c80e8c1d4e00e7054782222006b0855043c8219410b60a65043d8114c10e60125001a80204010e009109188232c0b2609bb0337819cc0bce0887048a84e3408c603d304b18258425ea087d08b48220c126e0e3501928351c05f202fd01d1808a4031e088100f5821fc23da031f0569407ae10fa087b042a821e410ca085b0532821dc10c60505082582a3416c604f301744049603d604630092407ae1376066f0339821bc0062010708ac82a2c03af02f9071a404961376138d01e98268412c6087d071a80be4205a0a8a8018c21bc04760e36800cc443c10f605930229821ac1376000b0337819cc0bce123100328245410aa087904328216c14ca0d1f07978214c097a041b023484c34232a0c1d0245821bc10fe09ad07c680fd4004608cb07eb836e403ae0f57071b4005e221e087b04358002c0cd2065f02f3800fc110e0855043c8219410b60a6500328474c122a0d1f099b8005c097a0fd7020d811a40062001906c48049403da08890483807ac1ff6034d000d800e61f1e087c800cc11a41a3e1337043d8179c0031) (ReplayFast.packedGroup 2 0xfa507ac83a6c205205ed01188115c05da02f9017d822041fae08830071805d410e6041d026681444087e040708f0823e4215a086f02318482a02af000b0887848c40266001904298216c1a3e0f2f042a84cdc1ae208cb001f8221c0576086b00ed80194122a09bd00ab829dc0462018107a483cec011601a3043980394245901a38887848c410aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb8b00abc23f4262900e3800c8443c10a6085b068f83cbc00160855099b835c4246208cb001f8221c0576086b00ed8250c10f2086505328019423a6091500998055c1ece) (ReplayFast.packedGroup 0 0xabc47e423ee02ed00ab409de05f6))))
def a20 : List (Nat × Nat) := [(5,0x70826410e0710240104068028), (11,0x3841aa0cd06482e01520a60468220098028), (12,0xe106482641200870388104068028), (24,0xf006002d015c08003881a009e04101c00dc068011), (26,0x4001e20ec070832415206f), (28,0x2fc0fe05f82000fe079037015c09e041), (113,0xe104c824010e0710268104068028), (115,0x7e83c41aa0bc05a027813809204501f80f8034), (136,0x3b01c20d5066832411804c), (146,0x1d20e106483001680a9050024411008704001c408203801b80d0040011), (171,0x3c015e090047821c108079038814009204402080c00280110070030010005), (209,0x6402dc1600a004c821c0d005802801240880340140060018008), (211,0xa303180cc056025811c01e006), (230,0x1e20e106e03601ae0d005a01f80c0034), (235,0xa083a41920a904001c409a011), (245,0x4001f00f107083601a00cd05a028013208003601a009204101c00d0042011), (253,0x12e05a02b80fe04f01b80d004c011), (276,0x1c20d806a83341920b405001f80c0034), (315,0x14907802100f2071028012408804100a0030010005), (364,0x3841ba0d50660300168071026812408804101f00e0068011), (369,0x17004001fc0e20680278134060011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125d03ec81f240002059d04af8114c110e02bb00a583ae4110605d5011a80bec05d602cb094d8222a0033110f001f8221c10aa087904328216c10d60a6500328474c122a000b00ed80aec003209bb02298006c1d7610a3043f821f4126e013302ce8431c15060d3504aa80f5c135a086f024580b44099a04bd01758432c10e5013380058443c2462001902298215410f20865042d821ac14ca001b0851821f4026608cf049b826ec1d76087f001f8221c057601db00328474c122a11dd017d80bf406ba019500cc824a4029208730072837b401760883020e804a4251a0d4700b98425411150129848a821f4057611dd017c80394031e03a3042980904048a02390440817fc0212092504918222404be0ec707948222c04f601b28084c245423ba02f900c780bf4126e0129095e8042402eb0f050789405ce11060887007280aec122a128d06a3805dc1116032707f94052605f6110f09188114c10aa087904328216c10d60a650851821f4026609bb075d821fc097a0469002b8122c135a08e301fa8164c0496017702ea804de02920882800dc006408a6110f0435826ec007e0887000580aec03b6123104a18215410f20865042d8299400ca11d3068f83cbc10a608cb06b88006c02e60873025e8106c08d2005702458238c02ea10e5043e80b5c0bbe05d504408220c026e111b08ba405d608a605e703d184c3202e7045304dd8221c05761231048a8215410f20865042d8299401ca0173049b804cc1d3602fd01ae80e8c02ea07b7005d837b40f8a0593055881f0415a60651044581f0c178201b3816582f3202eb0887015d8245410aa087904328216c14ca09bb02298039402e60e9b017d80be42462013304298347c1e5e0d7100ed8250c245a0f6708148220c20220245044081074087e017502038144423c208f908568457c10dd0173843e845640b1a09630691800c200af086502f68471c2391001b800c8114c221e003f04438002c0576086b00ed848c410aa087904328216c14ca006508e9816740f920057000d8106c083a095304398220c1fc600e509174015e0fb207c902ce8114c13760887015d8076c24620915042a821e410ca085b053281334097a0873002b822040bbe12330444824d401fa0ea7017c80bac2672013d04378118c07a60bf70691404f6126a02eb087f80b440277088b074e821fa024f09bb03d68356a01fb09bb00868041c0216086f04458038e0d020d5a802bc214c10b60d1f0797821541ae20887015d804dc1b0a023908338055c1bd20351018e8220c256a00bb09558222a003707a503e48443c10a6085b068f83cbc10aa0d7109188232c10d609bb015d8250c10f208650532836d408821003044081e742256013704b08391c07f608e3067440066221e003f04438002c0576086b00ed848c412860855043c8219410b60a6500328474c122a0d1f07978214c266e08cb06b88006401c6087d000d821cc097a041b023482ad400ae00fd0093826f413e6058b03508198c091609ad0471804ec22ae0f9d04408177c0bf6043d02a98101c027a0b8e8093c21cc083604bd043e8214c10b60d1f079782154266e0d7109188232c110e02bb00ed8250c122a08790432829941636017304408177c0bf6130b06da83f5c08920fbd0176804ac263613150663822241212090100938395424fe0d5d050f81ccc0dbe0c5480b9c232c05760915009b836141f3a0277022b8446a00af110f000d821cc0836086b025e8006410a6085b068f83cbc00160855099b835c4246208cb001f8221c057601db04a1821e410ca0a6500328474c122a017307d2849c408820db50440804dc00ad01738887821ac00360873025e8215410f20865042d8299408d20ab5020d8038c00320853068f83cbc0016133706b8800fc110e02bb00ed8019423a6091504de81a840cb2066302458267402761157059680bb4025602eb0545807b41caa0c5f050b8222a0277087d02c58024408ae008b088681104234a0880800dc443c01c6087d000c8214c10b60d1f07978002c10aa133706b8800fc110e02bb04358076c2462087904328299400ca11d3048a803940036013704408177c0bf6013b0441808c41bda0eb9093380d3c10fe0091022b815e415a6088b008580bd42519013b8887848c40016086b00328215410f20865042d8299423a6003f000c8038c10fa001b009b822040bbe013b045c8221c01ca0853068f83cbc266e0d71046580aec03b6091500b98344424e200910043802042622087f001883e7c136e046300d98222c1d8e08890492824d4241e11fb0176847e203670887015d8039410a6085b068f83cbc10aa0d71048a849c41102010b018e80b2c1d5e0cc704448483405f2035d01d18063c067e0bcd01c783a1404e6093b00c4c3cac062d017388878038c10fa12310005821ac00ca0855043c8219410b60a6508e9800fc0032001b009b822040bf605df009e8221c01ca0853068f83cbc266e0d71015d8076c13e6058b02a982684135a017300488115c20ba100f075f84c440d42088b0444821fc15ce010b049a846dc10dd017384de8214c10b60d1f079782154266e0d71048a8455c165a02ed009580bac1516133900838042c10de0d9d04454006e110e00e504298216c1a3e0f2f042a84cdc1ae202bb00ed848c4122a01570441817540036115707ce834440256018104408162c1516017302fd8042c048201cc800dc221c03b602bb04298216c1a3e0f2f042a84cdc1ae200e500ab8220c0baa123104658245401220457000d8162c1d7e08890492824d403d6073904458042c201a012908d080be402560189098880bac0076017500d9821fa02af1007053b4006e1a3e133700458115c10a6085b0797821541ae21231046580aec03b60943043c8219414ca041d02ea810fc00360881002bc361400ae0276800dc215410f20865042d829940baa0d1f099b8022c08ae041d021f8024401ca08530797835c4246208cb015d8076c1286091509888101c10fe00310231809dc02ea051105438006c02ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1f099b821cc122a02f5021f804bc0256006d001d8033e118a00ce80a4c2334000202bb0098808e40456034301a8804ce007600238463805e2003708870072824dc05760915092e8114c12be130700118006c10fe033d043780274020e0133044580b34215e02ea8099c1f540fb2059d0229824dc1d3a109d02ef802ec0fae088101a982c0a0037) (ReplayFast.packedGroup 1 0x12f8532810040bbe0ced06c981954012205fd09014022e1a3e1337046680004110e08730072824540216031d081c80244011601490440810040bbe))))
def a21 : List (Nat × Nat) := [(12,0x3841320870388104068028), (13,0x1f00f107082d0148099048822010a080038814009a04902080dc068007), (17,0x14803401600a0049022003c010007), (43,0x3841700b4050026411008703c8164092034), (69,0xf807883841a00c005b02d0140099048022010a08003f81c40a004d0248104068007), (103,0x13605b01d807c03801b805801e007), (113,0xff07882f81600af054824410e02e), (126,0xf105a02a412208702080fc06e034), (132,0x7803301800a004001c40d006002d014009a049022010407803801b806002000a), (147,0xf107702f815e0a9048821c0e2011), (148,0x1e00e106c035c1980c005a028010007903881740b4059028013c09204402080dc068010), (151,0x8003841bc0d506803081800b40548288140099049024011408504001c408203801a00c0022008), (153,0x14808802400d005802801240880300088030010007), (155,0x1ac0b4027812408e034), (157,0xf107083601680a003f018009c034), (158,0x5c01e20e106c02d014008003e81c40d006002800d006002f), (171,0x7c0320100079034015c0a004902200e006e008), (186,0x5301980a003601800b4050026811007402100f006002000a), (196,0x7a01f00ea07203201680a803a01a007803800a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x45304af834e40b26087f00a5808d41c7e08bf045e8409c1116061b0009842ec04820239001d8220411fe0ec5008482c441111003b815d8245423ba02fd049b806540332092900944004e026211bc8008c2454057611dd017c821cc01ca018f017d80bdc05e602ed00ed8263c10aa087904328216c14ca0cb3043180004119a000f004e83da41eaa003b004380204002608c704628230c00221027043f8222c0d1e0d8108bb82d5c046a0b5104d0825941676049908b48137c16c5009d84c78215410f20865042d8299412be02c7043f8052c046a00a50440804c4047201788007c21bc020e009d08568003c17ad010b8887800fc110e02bb003282454003611dd017e821ac03b60019088a8263c10a60855042d8347c1e5e0b5d043c8219414ca04bd014a821bc021a09bb02298042c0bce05930052801b41102000103e281edc1faa00b1012d82b4a021b0f69099b4042e221e086b000c84454131e02950437812f4007e0887015d80194122a001b08ee80bec10a60855042d8347c1e5e0b5d043c8219414ca131f0245827640cea09d5008584cdc053e0453020b8066a021702bb08ee80bb410aa087904328216c14ca000106f9841cc1a2a08808036c347c266e045308984006e221e086b00ed80064222a098f001f8221c10aa087904328216c14ca006508e98347c1e5e085304de8006c097a137f098f80a54091606a1034f81a6c0d46086f066e801b40117125d099b401b610de0937015d8214c10aa085b068f83cbc16ba1115048a80004119a000f08588222c00da087f03108027c01160453022481114089e0fbd0970834dc0256018102b68222402a21383011a825340879008b815d8022c0302019a804fc12c4096607248045c1884001e08cd0000824541a5a0e4903ea83a74213a0ced02f681f5c11020fd500d28071a00db0853042a8216c1a3e0f2f05ae80004126e02bb088a80b4405d602ed017d845941e76042100cd4006e126e110f001f8221c0576086b00ed80064222a098f04298215410b60d1f079782d7410f2086505328019423a609150439803940036133700008233401160011001d80bb4068601810175837b40176133901658220c1116061b039c8042c00da024104248473200db073900c08443c10a60855042d8347c1e5e0b5d00a58000410d609bd015d8076c222a098f043c8219414ca064b075e81a8c046a11cd024482534048a009f021f801b424bd010b84458233401ca085b042a81124089e10370944804341da608888045c347c10aa087904328216c14ca098f00ed821cc00361337046680004110e00e5049b80aec122a087f00458115c0892044f07de840dc251212670176804340216088905e080bac11160741050f80246267207268045c16041a3e0855043c8219410b60a6504c78076c10e6001b099b80004110e00e5015d8022c111607390310804bc11020091074e8179c0baa10a1044140246122a00910424829f2025f0d1f099b8245410aa087904328216c025d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4868072c000424da112d08e64021e1a3e133700008221c0472087d04b380aec135209bd04db821bc00760fa7009c834240102126b02bc821fc1c6e02fb08e64020600020887011c821f405760915044484ad4124a120f07be80bec0c0a11cd08f3400ee137a09a9043e8259c122a0879042d8215410ca0e2b02758161424d60553044484ad40c0a001b849283df20023110f04298215410b60d1f07978006416ba003f0443821ac0036001104dd826dc266e0f69043740046221e003f04438042c10e600e5015d80194122a001b08ee80d741bda0883005d80bf405f602f704358076c0032111504c7822b410a60855042d8347c1e5e0b5d043c8219414ca11d3043b8218c0022133700a08429400da) (ReplayFast.packedGroup 2 0xc076c0022124704408021c266e00010443808e410fa0967015d8263c122a008102f3816141c960889095a82494241e102107be80bb410e60605012680a5415aa086f022b846b201030d1f099b8221c0472087d015d8245410d600e5043f815e41c960889095a80204126a0d2b04fa82a640cea))))
def a22 : List (Nat × Nat) := [(0,0x15f8aa80f807803841880c005a02a4132090045022010c08504001c409204101a00a0014007), (7,0x14009703001680ae040010407003701a00c0022007), (8,0x7082640e204d0248104068028), (9,0x1680a404c8230110085026812408a034), (13,0x3f01e008003e81d00e206802e0140082030), (29,0x3841920b405882a410a08003c81c40d00550280130082034), (54,0xe106802d01600990440214068010), (69,0x15f81e20e104c822010a010), (72,0x8003fc1f40f106f02f80fc06f), (78,0xa403841680af054826412208503c81a00a004d02480d0010007), (79,0x8003fc1dc0de05b829c12e07e), (114,0x1e00c804802000e206802c01540a004f02480c0022007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2537 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2537 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2537 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2537 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2537 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2537 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 57, outRef (384+i.val) < 2537 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 441) : outRef (i) < 2537 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 441 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 441 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 441 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 441 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 441 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 441 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 441 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 441 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 441 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 441 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 441 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 441 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 441 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 441 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 441 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 441 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 441 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 441 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 441 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 441 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 441 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 441 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 441 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 441 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 441 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 441 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 441 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 441 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 441 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 441 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 441 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 441 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 441 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 441 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 441 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 441 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 441 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 441 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 441 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 41, newAt (2496+i.val) < 441 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2537) : newAt (i) < 441 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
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
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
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
          · by_cases hp23_24 : i < 1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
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
    · by_cases hp30_35 : i < 2240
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
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9075
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9075 < 441 := by omega
    have rr := routeEq (i-9075) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9075+(i-9075) by omega]
    change Replay.Sat f (wantedMask (i-9075))
    rw [ne]
    exact good _
