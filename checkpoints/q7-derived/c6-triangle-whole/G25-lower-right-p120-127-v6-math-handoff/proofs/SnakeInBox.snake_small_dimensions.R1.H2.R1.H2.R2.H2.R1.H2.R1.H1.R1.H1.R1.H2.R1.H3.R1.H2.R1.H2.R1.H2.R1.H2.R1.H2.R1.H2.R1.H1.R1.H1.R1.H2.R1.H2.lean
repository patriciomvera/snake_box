import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x88261ff87d21e52674f022750f2b273a1fe87ce1e41e6079937387e637e87df1874ed43f14eb741a8ec23eae1f2878e1e285f0f230af8f1e3c6a17b060818137d018037b017e37a8de932c85d925285882b305aa2400bb816ecaa62edc9c385ea17905d87da17604330a4c4250554352 else (if page < 2 then 0x544221e88094661048419105c450887551f877217f0b254d953454d088714c05120250511143e50f617e51d546f061546c51ae1ee876a1b2867410b515810951401075124106511e212882a20087d61e687321bf86a90be32e4c9e3274ca0327cc9a328cca53271085476d0774add1bf else 0x897a248888221688121fa87a909842a95a442b15a6425d0ae56a15a356956f03f68fe754a0fde54856bf3f955265bb8ee83bc94c73bb4eec53096bc3b9ceee53116d5887ccc62f85593565a23c877a1b52bcd51e2bc5644546497f52f54bb25e961d52e94b5545463455fc62d52c5511)) else (if page < 5 then (if page < 4 then 0x62b5a866a05a80687da2c60b9a21686d828662d98864e594b650193b64e981d627989d62653fc4ff54044ff9405501d3ff501940889ba26d89ae24b888e219884620787f61ed89aa222886221059516554b352cf4b6964a4b392d94b796f389a625f88851e747a51f147a11f047cd626 else 0x47ed1fe47e1bd84809bdd76f5b5e6cd5b336d25b486cb9b516d41b306d09db476c59be78f59bc66e99b978d19546549db7634d8d26345dab76a9ae36bd5ad56c09bd46a35a8c6a41bcf6f39bcd7205c8266b5c7d66a9c7a66a59446521b996f19bcb62e9bc86f1d8b96c6d93c64c9935) else (if page < 6 then 0x55695c356f55c156eda3b68e9a39805e016805201367199c567119c3817a05d656a01080298db80bd8d7517945d5191463518585f803a00d748d42850b142650b542750adcfd740dcfa7419cfb7405d0d7a85cfc7c45d027a61f687415f0871bd2894a392e74ba92eb6ee919a4651195 else 0x842210b851df7c7e220f57e2a0f884fa0ea83a60ed84d5f197c85f187c81f24837a12f8511eb984b213b79e208b7a0e08f8229e81823a1397879e25816a11d789205984a5d5c7585d19747dd20746207e732e0c581f60817171c66719204f6db604a6dc1b6f81edb6a6dc9b6b6db9a7e))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x11813ec801943b5dc576e5da575c5d657465d0572b5c396fe5bd16e85b716c75a9166e596964d58f162758415dd54a54e3532547e4dd9328452513442d0f323bcce0336d0cce2fd09d926087ec1dec4530d902cb096010f7fddffb8441ffc8445ffe845614a8449fff845a14c8565fcd else 0x2964a58295ca4128d4a272860a1128249fd27f09e027708c122f48bc22a88a3227c88621e4869216c854210081c206c8191fe87f91fe07f41b6c6a51a506881a1c677151453c14ec53314c853014bc51d145851413d84e613644d313284b9127049b1224488121c48411c847111c046b) else (if page < 10 then 0x36cc76f36b923d36b51454511143368cd2019f866f0a5027c057c15b052014405380d102e62ab5a0d67e59e549a525948e520526b49b926840ecf5b39f8e7a39e4e5e38f0e122e20b832e08b782dbcb672d38b432cd8b252c78b122c24a8b2a1ca8229fca7929e0a7629d4a6d2990a5a else 0x62ad8a1627d89c625d85560bd82360798a2609181758356c35b0973e5cc0f2e3cc54e23cbd4e05bbcdfe3808e0051ed6d636bd45936c54585aed6f25b696d75b056be5ae89d5275964653756431fac7e851e87e95879478515d45551506eb589561f02dc0b84c70adf3f3d2a63b651bc)) else (if page < 13 then (if page < 12 then 0x84aa128763a022808602084ae11f846dc937249c9183ca06583c1be280cdbe1836a032807a01d83060d783120c06035e6d7e91cc379b1f6572f5f647139c3f7d45c4d7c15c46782df046e3dbad7645ba37ea5ba77d51ef46e95eed7629d85760dba26e79b9c66b999e666d98c6625984 else 0x8aa22a18a8229f8a7629c8a6e29a8a662988a5e2958a50037472133a4a418917ca9f2c2685a6f824a08c815d870264d1e01e45d9704d20466e410652e150ea1e24c82371d2234d150e94d2d0ee0ce1bb56b0d4af832a12483261557bce14e7921e4781a613c84e9dc180da12d76fe034) else (if page < 14 then 0x4b510b943e952d428852e43811da5ab959e347d7074d396de3ef4fe28a8c07f567d09201f5bae6135c9e738d88f194865900700141d291ae4160fa43a4d29c5a695e855dca9323656d35ae164058015ff54357115c9d6ec01494a85d5172d5cb9fd455adf624a81f0246d176d5d9a2a9 else 0x7915ff483e5f2842fd86531696677cf959729e8a0f4ac4fe447bd1eb3750d8175dd2036dd84f001edf8e7bd5ba44bb522941859af3b3926d7b1cef1787d5234db62a56ea54656054e9c2a548125a29be861fd83669d9a6d6ba0cbc00c9785824215230f90de6d999cc5e9179f60d574b)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x7e75aae6f8d90e6465915769597f78b9dc36489a117d35f457d01f4271cdfbe7e71fc67e85bef63dc269082162b7261c997269a6b76660ac751d92963e190163ad8de67358dd638dd497b51ed87b59f4163edab17efdfc3695da4f6941a605dd5893774ddd7774603767f1d715e65796 else (if page < 17 then 0x2b6d08c48992f61f9d0e62b78bd80aea07764a9f92045821c50cc218086433750d12244c4930929840020fb004432015c5360c20207fd22048a033b4d1934857210f043c43f96909a4c60c1f3004adf897cdd8f96425e7363f9f81649db847369e857379e876f0e0ab6ab59e17f5e10f else 0x6102c481cd86860f942f3714dbb3ed90b64b60d69485cddc1f10f0f377c9b61efd2c04ce1ec46409e1971d5e7a75298cf70859a063d12d567458417121c3e7dd4c4c6ced8f6098026404bc32b48e4a3a7fb5f777c01eff6221889622988c65bdf5f83b9f5d62098805f895c43b71adc)) else (if page < 20 then (if page < 19 then 0x70c9b86684dcc737206ff5cda2ad4cd455e4ce5f275a9913c5a9d5e57cbd59070c1f1e4b45f667519f3c0851f3d7ced86b5b295ee59ccbdb5ae4fa53a5105952a550e3e98e955a656424a791b041694aa57a4e1c387563d0b14bb57e109905791f6a57b530b7e3107926a83f83735c45 else 0x5ab0cb036010e50fd55244bbcd7976a22a6359870031dc7aa6e0d2d01e296d13234c8c7790c8a4b115f408292dd37ed8b43cb054908456984cc13315639dcc43619e3523148d4c45c11567461b1bf864960fdc3661201fe23fe2aa4c351c64ab406801bc0765aac69e01a932d01d15df) else (if page < 21 then 0x5c7d17c45f60897bb0d68024c06d0180eb019342dc19190bc1eb90ba35f5207360879536e040908592ac1ed804d3c9cdb74cddb7875012b54ad8efa3b803ae4b1820374cc96747c97c578a10d05644fbc3ed4956566d19c50c4fb97ce18453b853503abc7546dd51d75c95112436dca0 else 0x435cfc3417d1c7068505d420896d3ea52a15a51a5f2afcefb00acc711e75333235d31017dcd754afd0ef1ec91ed4b6d21641e91e44b292cc4798ee23f4caec74258432fa18c666dca7c57b13f92bb4098026c09c026591a7009e1814f84976ffdaf112b04812311d9627c0b1b7795bb3))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x5b18ecd1ce075560cd6c566a1b7e0451efc833113d7cb9b1f77340816c1403644dd6740cb0d7f0cb52b0434d4143b4d6b236e4f033811f2d4c08e9b0401a7d4a1933d69953566969b0d5089d674335d2156714183b25f3202a1dcb5ff16b13618c404acd0da08343230ff093a4b58eba else 0x189bf76e01a454485adf6421c696b85138017d21e4fe8ae26bc10e7102a0ce66e174a803203832d4dcf0ffd6141e796c85618ed0849c1127cad28b31c0c6c01c586931a922175e512430f53fb3b3d6126b8121025f881a8414a56428c210429d3ef506cf336de9b636c3d4121061d10) else (if page < 25 then 0x7f4ccb77111cd54c3d0945681f296515b7b7c7508d1fcca906d3854a6cbcb8b3a048dc2e98a9684c06457b2deb57ad20a433cd7e933d0af98465e208295eae5dfe11874451d17a2970a62d9ac473b106d78410ec5cddf467131a123ee99f37420ea46b29b1c5860c5156dceaa31d005e else 0x73acc887fe8d6b6eed424561d7267e15ed55305b98477df71320410d1069ac2781190d00056a87605ef750456ff71e1071691197856a57ed26adf9926603ea6474fc1269d06206885da3e3cdd2102006b7a8d1968495bbd80153f702c006902c500777a864401b134236ad05e74395ea)) else (if page < 28 then (if page < 27 then 0x53200087f79f9643517af7f00dff622db61647ceea767533642f5b2001858147a0981082fdfdb8208c7c36d47b459c956d4468cc1176ccab6df1c7144611207fc511c32fdff055cdb1029c8cb160ddbf16d90cb632b908f6b798f53f85bb171c993067e51d06979e5f6e14d6a6754d31 else 0x698d7b7695a0bd5e4dfbb61d97bd60157ef74697c2690dfad64b9877672d7c019b44558261d1b83420e25efdd1582e577844d91d2629577b66017b14a007ab640d8e912b91175ea999170ad78d4fd0cb450c13417a9532e41cd7c35fcce2057ccee37e413447f694674d0dd314cf1fe8) else (if page < 29 then 0x2e9df956ca578069010ce5f79add6ec95497e517ea77ad5672ee57d55e1d7177981df87c3977d674e0bb6588bd95f6987d70b57955fb17eb6c1992d5f657ae416d2415fc9d377eb96965e821481215b445ef17f9844db006b9e07f6cb5b436dfe1148524a8559fca74709dc655f05ca1 else 0x8ac91cf50c97865e9da5c7d117d0767d7896b697d15e6883e5e747ee5fd97db4a15803119dc4f77b1f2574e9f0a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x6c91a2e50689a80679b2b38a0afd48b62fc63b8a323d982f857112d27630de2510d0eb50e4f1f5f15aa671c110b5f7980747a56a94b702100c391f411a1b258339147456ccdb5ad4f0518f47ac32b8cd332bc0003364ccc335192d3334ca87c6141750821983b74c60506d6c73358ada else (if page < 2 then 0x5d04e198bf22fc0ff0cc98bf0cc103c910643d545e17c62fc337a028437d1e332b62fc61f148d8bf1bc81fbc2b65f94cd032e1fb36ff5a556c4e2fc59312094359b588bf1c045108ef17159b183361a088570c643908cab8bf22fc4aaa2fc5e71b37331000133015cf02adf726d649ab else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf141f8bf22fc8bf22fc8bf22fc279a2fc8bf22fc8bf22fc8bf17bf6a5db0e8bf22fc8bf1f76606a2fc7f7e2fc50f87aa6ca5a835d0e2fc6c8d7c86ade2fc2a0e2fc32b22fc8bf22fc)) else (if page < 5 then (if page < 4 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf1435478a2fc8bf22fc8bf1d258bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf0c808bf22fc8bf22fc8bf12e68bf22fc8bf22fc8bf22fc8bf22fc8bf1977) else (if page < 6 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf109a8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc) else (if page < 10 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc)) else (if page < 13 then (if page < 12 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc) else (if page < 14 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else (if page < 17 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc5bba2fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc)) else (if page < 20 then (if page < 19 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc) else (if page < 21 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc) else (if page < 25 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc)) else (if page < 28 then (if page < 27 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc2b322fc) else (if page < 29 then 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc else 0x8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc8bf22fc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9d84de7612f9d84b6761299d02e807c03c01d80c805401a9d02e80f403e01e00ec06402abb03d80ec0377607b01d80aeec07602b00dcdc25f37096cdc2533603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d6e07701b805edc0ee037013db80dc04e017e2041018804788104062029e204101880b6080c405a029e204101880be080c405e0298203101780b65e12d9784a65a12995843f580ec05e02bec05e02b005eb01d80b4057d80bc05a02b93843f380dc04e007ce02f013801f380dc05e027dc05e027003e701b80a404fb80a404e007ce02f014809f701780a404f02061020808708104042011c2041010806608084032011c204101080760808403a0118202100e80670810404201f8202100f80460808403e01d8203f010807ee808403a01b8d843e2e10fae03700b801eb80dc03e017820310108046780bc03e00f9e02f007802e780bc02200f9e011007801e680b403a00d,0xb400b2a0b140afe0ae80a840a2009f109c20993097d0967095108ed0889082507f607c70798076a073c070e06e006b2068406560640062a061405fe05d005a3057505480532050404d604a8047b044d042003f203c503960368033a030c02de02b002820254022601f801ca019c018601700142011400e600b8008a005c002e0000) else (if page < 2 then (0xc205102781369e141a784be9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0be04f007d34283f40da05d026d2c24f4b087db027812c017ac0b604f025eb02781340976c09e04d025d24283e40d2059024e902c812408b44092045004d9028812408ba4092047022d9024811c08b47087e702b813c08f9c0ae049023cf024811c00f9c09e049023d7027812408f45095d1424f4508dd1422f8a0550228017140ca055022e5026811400b8a055026811714092045002e28194092045ca0490228017140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0018008002080f8078038018608204082021c102080c404302041018808704082039010c081040720218203901880870408203d010e0810407e0218203f0188087f810407e02ffe04101f80de080fc06e02ffe04101f80ee080fc076037,0xad40aa60a900a7a0a1609b2094e08ea08bb08a508770861084b081d07ef07c10793077d074f072106f306c5069706690653062505f705c9059b056d05570541052b051504e604b70489045a042b03fc03ce039f03890373035d03470331031b030502ef028b025c022d01fe01cf01a001720143011400e600b8008a005c002e0000) else (0xb88586e214fb88506e213bb884bee212db884a7f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813ff81c40de06be206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065e206d03580b7881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029e20690328127c81c40d2065d206702480a7881a40ce029e20690338127c81c40d2067b08507081740b2021fe05f027807ff817c0ae04ffe06102f813eba14bae849eba11bfa06102e8077e81840ba04dc205d02d8077e81840ba05bc205d02d8137c81840b2019f206102c8127c81640ae049c205902b8067c81840b2057c205902b8127881840a2049e206102881378814409e011e2061028813e8813c092011e205102781278814409e04d,0xa780a620a4c0a360a200a0a09f409de09b009820954092608f808ca089c086e0840081207e407b60788075a072c06fe06d006a206740646061805ea05bc058e05600532050404d604a8047a044c0436040803da03ac037e03680352033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x2bc13e08f043e782bc12208fcf04f824411f5e09f048823ec415a091046e682b413a08dcd056823410b9a0ad04882373413a091046d6824411a085cd04e82341179a091046822e84132091044e482a4132089c90548244113920990488226a4132091044e48244112085c904c822410f52099044821e64122089043c081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0308106040fe071020c081fc0f2041bf85f6fe179bf85c6fe14fbf8506fe13bbf84defe12fbf84b6fe129be85c6fa141be84eefa137fa0750368177e81ec0da05df606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f606bbc85c6f2161bc8507b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057,0xa0609d709a80979094a091b08ec08bd088e085f0830080107d207a307740745071606e706b80689065a062b05fc05cd059e056f0540051104e204b30484046e04580442042c0416040003ea03d403be03a80392037c03660350032202f402c60298026a023c020e01e001b20184016e01580142011400e600b8008a005c002e0000) else (0xf705b825c06fee0b705380dedc14e09701bfb82dc14e097f705f82dc06fee0bf05b825fdc17e0b7053f88304162091f105882a4123820b10548247c41620ad048e082c415a091b105682a4123e20b10578247041620af048d882bc152091b105782b41237e0b1057829ec415e0ab053f582ec15608beb05d82bc157760af055822eec15a0ab045d782b415608bbb05782b4157d20b10548227a41520a7044f382dc15e0a7b7057829c10fce0a9053821edc1520a7043f382bc1520a7b705782a414fc20a104c82478414209d048d08274132091e1050827c123be0bf04f825f7c13e097047df827c12e08fdf04f826c11fbe09f04d825efc13e09b04bd0827c136097bf05d827c137b60bb04f826f6c13e09b045ed82ec13a09bbb04e826c1177609f04e826e7c13a09b045ec826412a089d904c825c1134209904b82568413e09904beb82dc132097b704c825c10fae09f04c825edc13e09904bcf826412e087e10688284123620a104882268412208d044d0824411e089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x77037819e0ca063023809dde0df067813fbc19e0c7027ef834419e04fd1067831c09fda0cd06282377419a0c5046e8833418a08ded068833418bba0d106683177419a0cb062e883341960c5eb067832c117b60cf065822fac19a0cb045ed833419608beb0678334197b60cf066832fa41920c5044f483441920c5e9064831c18bce0cf063821f9c1ae0cf063e7832418e087e5062821408baa0c50428117941aa0c5022ea833418a045d5064831408b9a0c906282179419a0c9062ea83341920c580030417c0bc05c02c01410106082c40830106082f4083820bd0588106020c105f81070417e0b1020e082fc17a041ff05f82bc13ffe0bf05b827efc16e0af04fff82fc17609fbf05d82bc13f7e0bb05b827ffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb05bfd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb0590268075f60bb04d80efec1760ab01dfd82f417603bf605f02e016e0b2053025bd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036,0xd230ccd0c9e0c6f0c400c110be20bb30b840b550b260af70ac80a990a6a0a3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a074b071c06c5069506650636060605d705a80579054a051b04ec04bd048e045f0430040103d203a303740345031602e70291023b01e501b601870158010200ac00560000) else (0xff07b83bc1bf0107f83bc1bf0107f83ec1dffe0fb06d82effc1f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075c041f20e906cfc83dc1d20d98083e41ee0d9f907b83d41d3fe0f706b82dffc1ee0e705bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bff83e41ee0e78083fc1e20efff07883bc15ffe0f1077839ffc1e20ef075fe83b419a0adfd076839419bfa0f107682b7f41e20ed066f883b41ca0cdfd07683ac15bfa0ed0758337f41e20ed075fc83a41920a9f907883a4153f20f10748327e41e20e9072fc83a41ce0a9f9074839c193f20f1074839f841be0d1050f0837c1ba0a1ff06f833c13ffe0df06d827ffc1c20df04ff0837c19e09ffd06e835419bc20dd0668277f41c20dd06af083741aa0cdfd06e836c19bf20d90648267e41c20d904cfc83641ae099f906c835c193e20d10648247c41c20d1064f8834419a091e10688334123e20e106883374419a0c9048f8834419e091d10678324123a20cf0668247b81bc0d0067832818c08e,0xbec0bbd0b8d0b5d0b2e0aff0ad00aa10a720a430a1309e409b409850956092708f808c9089a086b083c080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x7002400c001300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e681372c09792049c7023df80fef407b66033b1018d780beac05752029a7013d28096840433e01f9b00dcc80665c02f2a0158f007c680362c0171200985002c041f20e1060c041f20f1060c041f20f1070c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0f1070c041fe0f9060c041fe0f9070c041fe0fd078c041fe0fd07cff83dc1de0bf,0x71706db0692067c06660650063b0626061105fc05e705d205bd05a80593057e05690554053f052a0515050004eb04d604c104ac04970482046d04580443042e0419040403ef03da03c503b0039b03860371035c03470332031d030802f302de02c902b4029f026f023f020f01df01af017f014f011f00ef00bf008f005f002f0000) else (0x1c00c804e018009001cce064027009c04800e66032013804c02400738017409c03000e8039c00b604e018006c01ce005702700c002e00e7002b01380600160072b815809c01700b0039c00a804e018005001cf004e01c004601ce004e018004601cae04f027005c01e00e54027813802800f0073f01c009803e0180031c00980398180031e00e004c01c00c0018e006602600c004c00c7003201300600240063301900980260120031c00ba04c0180074018e005b02600c003600c7002b813006001700638015809803000b00315c0ac04c00b8058018ae054026005c02800c57027813002e00f0062b013c09801600780315009e04c00a003c018ae04e026005c01c00c56027013002c00e0062a013809801400700313c09c04c0078038018e00640180090013e00540180050013e004f018003c013f004e01c0038013e004e0180038013e004c0180030013fe07e02400fc07c0087f03c012007e0380043f01e009003e01c0021fc0e004801f80c0010fc07002400f80600087002400e60600087803801200700300043801980900300130021c00c80480180090010cc06402400980480087002e812006001d00438015c09003000b8021c00ac0480180058010ae056024005c02c0087002a01200600140043801200600118042b013c09001600780215009e04800a003c010ae04e024005c01c00856027012002c00e0042a013809001400700213c09c0480078038010ae04c024005c01800856026012002c00c0042a01300900140060021380980480070030010,0x11b11168111f10d6108d10440ffb0fb20f690f200ee40ea80e5f0e160dcd0d910d480cff0cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8087c0840080407c8078c0750070706be0675062c05e305a7055e051504cc0483043a03f103a8035f031602da0291024801ff01b6016d012400db009200490000)) else (if page < 10 then (0x75012ca015f404bd4073c8097d019f2033ec06e033b4052025cc047b009dc0272c01e00bf006802e3803c00f3803c00f7004801fc012007b003d801780178b1c0ff81c007e0398183f81e00e003f01c00c1e00e003981c00c1fc0e006401f80c0048f007003200e00600247003381900600270123801980c80300130091f80e005d01f00c003af307002e80c003af007002e80e006001d78038015c07003000bb801740ac03000e8059f80e005401f00c0028e005401cc0c0028f007002a00e006001470032015006002400a38016c0a803000d8051c00ac0540180058028fc07002780f806000f7002780e606000f78038013c070030007b8019c09e030013803dc00cc04f018009801ee006402780c004800f7002e813c06001d007b8016c09e03000d803dc00ae04f018005c01ee005602780c002c00f5702b013c02e016007b8015009e03000a003d580a804f00b005001efe07e02700fc07c00e7f02700fc07300e7f03c013807e0380073c01380730380073f81c009c03f0180039f80e004e01f00c001ce004e01cc0c001cf007002700e006000e78033813807002700738019809c0300130039e00c804e01c009001c,0xd970d830d700d5d0d490d360d230d100cf00cd00cbd0cab0c990c780c5a0c390c190bfa0bdc0bcb0bba0baa0b920b560b0d0ad10a880a3f09f609ad0964092808df0896084d080407c8077f073606ed06a4065b061f05d6058d054404fb04b20469042003d7038e034502fc02b30277022e01f201a90160012400db009200490000) else (0x4b823c10f8e089043d3822410f2e089043c7822410f8a0a5042e2823410b8a089042ca822410b160878b042c38217e81d40abf40ea065f2075032fd03c81d7b81cf5812c057ec0d602bf606b025ed03580af681ac097ec0da06bce047013f7033809f4819c04fa40ce047ee069033e502280976819408ba40ca025d2065022ed0348197981af9819f5819f981975819738196d812c037740b601bf605d02ddd02d812ef81740b7dc0ae017ae04700bf702b811ec815c02fdc0b2057b2057023f502a8116e815408b640aa045ae013e6057b6057a203100c805402401140094406201900a804c0228013e810407b0407a01d8203d016c101e80ee080e405304072037,0x80f07ed07cb07a9078707650743072106ff06dd06c806b3069e067d065c063b061a060605e505c405a3058205610540051f04fe04dd04bc049b047a04590438041703f603e203ce03ba03a60392037e035d033c031b02fa02d902b80297027602550234021301f201d101b0019c01880174011d00c600a500840063004200210000))) else (if page < 13 then (if page < 12 then (0xf7074839fbc1d20e7e50628297d41ca0c5ed0728317a41ca0c5eb073f583979c1cbf60db04def836c137ba0db04dfd83741b7ba0db065ef83741b7ee0d704bfb835c18fbe0d704bfb837c1afbe0d7063ee835418bb20d5062ee83641abb60d7db06aeb8357901a80cc0640314109fa0bd056fe830417b820bd04ee082f415bfa0bd05dde82ec13b820bd05dfc82e4133720a904cfc8304173820b904cfc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d412bea0a5a504afa82f6f412bea0b9f5059d98256ec16e0b3e50568297941520a5ad05482975413a095d504c825674132095ab04d822f2c11e08bab047822eac11a08b9b046822e3c11a08b,0x81807f607d407b20790076e074c07370722070d06eb06c906a7068506630641061f05fd05db05b90597057505530531051c050704f204a9048704650443042103ff03dd03bb0399037703550333031102ef02cd02ab0262024d02380223020e01f901e401cf01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1c08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff55010c0840030012fc08003f81f40dc05e01d80defc08003f81e80ec04f01f7982f817609f04e80eb981ac0c8063821a000f9072836018a0b88003e41ec0e506282e27407a01f00f007602a00d7702f81600af053023bf81e00ef075039819dc507283378a0e5064e7027812008f045021a3c05902b80f804001f00d6082dc0820378f01780b603e01d808003e016f507402c01520a6a301980ac048023801b8a0cd064fa03041760b70520252e008003881a00c204f01800be020ff06082780f006000f5c00f207103701a00c20500184780bc03e010007c034016b002000c205e02e01400412e03700f806002f015009af007903b01d00e205801c5f80fe07a03b01b80bc03eb801f40ea07103701740a0030bf02000fe07a03b017807d7004001c40d806802800c29806c02801340940440066f02f814009f04d025aa414009904b0250123c50268127f41ea0d5fd07a8397e41ea0d5fd07c83d7cc167ee0f3fb07582afbc1d60abef075832fec1de0ebfb07683afdc1ce0a7f7073831fdc1de0e7e9073829fa41ce0c7,0xd950d7d0d650d4d0d350d1d0d050ced0cd50cbd0ca50c8d0c750c5d0c1e0bba0b630b1a0ade0a940a4a09f309aa0961093e091b08d2087b084c07e807ac0762073f06f60692063b05d70580052904d2047b042403c00369031202bb02720229020601e401c201a0017e016901540132011000ee00cc00aa00880066004400220000)) else (if page < 14 then (0x2f808003e81e80e206501dd0018008002080f80760380187803a01800b805702b01520a605200c38019c06a03301900c004eeac70303881bc0c802fe004801a80cc0640300042e008003881b80d004d0185f810007f03d01c40ce03e01bf5638181a80cc064eac70303881bc0c804f9701b807c030017808fab1c5c1ca07f03881befc08003f81cc0dc03eeac70307201e40e206a034f5638185c01c808003881b80a004901800b7ab1c0c1c8071036819805bbb0d5f55010804f017803c009d58e060e403f81bc0c804feac70307201bc0c804f017d54042013c03e00f0026c02e013e09d04c825b7019a0bc04e826810bf80e006e83681a809ce006f83681ac0ce04f6b03381900c70437203501980c805a02b01500440128b81c80b405602a004a96022009002800c0048b808802400a00300128207401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a6b0343833809d6a0afe09c00e5a82bf8260031cb0e2e0e603372c38183900c9bb0d860da02d6da35883500a9b60d5e0d402a6b03438330099da8e7e0f207801c80e1d58e820f003875639683a80d55501140840050013441974190048ed60f803c76a3a083c80e5d5c1e4072e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce286ed,0xfd20f7b0f170e9a0e440df80da20d4b0ce70ca80c5c0c120bc60b7c0b230a960a3d0a2509d90980092708db08920849080007b7077b070c06c20678062e05d705a505730541050f04dd04ab045f042d03fb03c9039703650333030102cf029d0251021f01ed01ae017c01570125010000dd00ba00a4008e00780062003d00180000) else (0x7903bc1d20e4055fe83e81f20dc060c001fa0fa0760372000f9074035418a0b8cbc6350a0030010003e01e00e0061c506482178808003f81e80dc05e02080835883540fe06102fc001fe0f907a039c1b00b8d620d5030817c09fc5070035413806000e7141aa0a804e00a00397e04001fc0ec06102d80f8077d58e0607d036819805b7804001e40e807103380def008003c81c40ce05801bf1026c05902b810404d2c02680f006002d0150093c41d60bb05802b4149c505b80df601700a004c82581296c09001b0042aa00bc03e00f0024001fa0fa07a033418a0bce202cf8a0fa05f02ec154095e282ec0777804001f40f207603400e3ab1c0c2e008003881b00a004501800bfb817c0b0057826c117d58e0617004001c40c804f02680c0053c00cc06402e80c003a8003c41dc0e506282c3ab1c0c1c807903501a40530007883b81d80d0054f140ca04de2010407fc08d63c80cc064031412bc40628117c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e5a804e0260038018e283f01c00cc06401f00c10007c03841b80d40680320140098d604f026012e086b705782a4122085ee05f02c015e0aa0477702f815e0aa053023a000e106f0324132091f30700270120041010d540050018009a00cc050027012208e0450220109fc0e006f83681ac0ced620f3a003000e204101f00f0070020b802000fe071036013c09a030f30608247241600a00488238119980ac04e023c11a084d006402c01500a004c0244118084d006282c0140091042f6b08083040f8078,0x11eb11af1173113610ec107910560ff20fb30f5c0f1d0ed30e890e250dd90d820d2b0ce10c8a0c410c1e0bd50ba60b670b100afa0ab00a8d0a3609b6096d08ed08a4085a080107b7079407710759071d06fa06a40640061b05dc0585051404d8049c0453040a03c00377034502d5028c0274021001ac018a014100f80088003f0000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x2000fd07a03b01b80bce0060028413c09804870030014209e04e0263a01700a90530290111d00b805802a414c088e805c02c01520a40447b03b81d00e7063029b2815409a0470230117f40ee07603ac1940aaf006002c415c0ac0546c03401920c60620223b01b80d006683281190007c83d81e80e805c4001f20f607a0360171f20f607a03a01b00b88003e41ec0e806c02e3e81bc0dc06d8328135fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80ec05e7003641ac0d40640262e014009904b02501114a035016809804b0054a00d003001480980117804001e40ec06802c7003741b40d40660273f01ba0da06a0330139f80e006e835019809cbe05802bc1540a60477702f81600af055029a000f107703b01d00d08003841b80d80680283a01b00d00648318111b00b804c8258128088d805c02801320960446802c01400910470223401400910470230111a00b0050024411c08cb0050024411c08c0446802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c028013209404470030014209e04e0242000ff07b03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede050027c1340960476f02f814009f04d023b2015009004482181098c0a604b0238110087f807803a41c80c80547c03c01d20e607202a3c01d20e60720320151e00e006883381980c8ec05e02c015a0a40467602f01600ad05502933015809c04682281095809c0480234114084,0x1252120811bf1176112d10e4109b105210090fc00f770f2e0ee50e9b0e510e080dbe0d750d2c0ce30c990c4f0c060bbd0b730b290adf0a960a4d0a0409bb0972092808de0895084c080307ba0771072806df0696064c060205b8056e052404db0492044803fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 17 then (0x2740ba03f816c07c03b0190076e0071034018409e041017de010007903b01c40ca038be02000fa07a02a81140797804001e40e805701c005ee008003881b00d004f0185f010007d03a016c07601db001f40c204f026810403f2e03700f806002f013002e000fd07883b81d00cf066fc839c1b00d006783241110007e83d01e20dc06682f21c02e00f004001e00a0035200d0058028012408c008a401a00b005002481180894802c0140092046022002290068028012408c0440045300b8050026812808800ca601b00b805002681280897804001e40ec07402c00e2f808003e81e80e806c01e5f010007d03d01d00b803cae01f00ba05a02a013003908014006002000900300125c06e01f00c005e02600743005801c0080034014004b002000c205e02c01400416004001840bc05c02c01425806c01e00c005a02a0124a00d003801800a40480089400e006002901300900117804001e40e806802c00e2f008003c81d80e806801c5300d805c028013409400cbf02000fe076037017807d7e04001fc0f406e02f00fae008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003b3c1920b0050026412208eed06683141600a0048823b4018a0a0048823810bf20f607283601920b88b015803c01800b801a000fd07d03d01d80bb8003e41ec0f406482e38417009904b0250111b00c105b827c1320888003f41e80dc06682b6e014009d04c82581110007e83e81e80dc05df4036019a0c90630223701780a004e8268129fc0bf05d02d815c09efe06002fc1740b60577f030017e0ba05b027bc01de0ea073033815dec0de06c035c18c0968003841bc0dc06c0343801800a104e0260121b80bc050027412808c8083f81f80f00700302020fe07e03e01e00e0,0x149e143a13e3138c133512de1287123011d91182112b10d5107e10270fd00f790f220ecb0e740e1d0dc60d6f0d180cc10c6a0c130bbc0b650b0e0ab70a600a0909b2095b090408ad085607ff07a8075106fa06a4064e060505bc0572052804de0495044c040203b9036f032602dd0294024b020201b90170012600dd0094004a0000) else (0x4d816c07601f00e006e032003ce817407f03580f807803b019002e000fd07083781b00cf066f1419a085c505c0280132096042f1018204197013c07c03001780a804d280340194070030014809ae0080038813c09a02f016d0018008002080ec06e030be02000fa07403881ac0772802480e00600290130092f008003c81d80e804901c4bc0ec06e034019c08c026bf81d80bc05802b811802d4103d01b80d806b02500aa8207603701a00ce0460135040f405e02e016c09401aa081d80bc05802b811802d7e03f81f40ec05e02080eefc07f03b01c40c204f01f4001e20e50678314161b00c1050026412c0888003e41e80d806482a7e81c20db06783341350007883b81d00d0056fc83841bc0dc0680283a01700b0054829010fb00bd05b828013e099d00580280136091045dc02b41520a60488222f807f03e81c40ca03bd006082a41320910466c03141700a004c8216000ff07c835416e099e203e41920b00548266000ff07e83d019a0bba002ec10004101d8083c41ca0bc05682a81238209f04c82581280888d016803c01c00d802a5406a01700b005600a93019805c028013801a5803b01780b405200cd505b02a0082039d505b027006c01cfd07c83a01b00c1ff07e83e419a0bbfe07c03dc1ac0b6fe07b83981ac0b6b605702a014e086e605702a014e086e605b02a014e086e605b02b814e086da05d027013608afe07e03ec1b40bafe07e03ec1d40dafe07d83a81b40bad605b027812e086d605b026012e086d404e026012a084e2033c09f8008003881b80a004902080f80780298003c41820be05e027c132091,0x126f120b119a1143112010d710b4105d10060faf0f580f010eaa0e530dfc0da50d4e0cf70ca00c490bf20b9b0b510b080abe0a750a2b09e209990950090708be0874082b07e20798074e070406ba0671062805de0594054a050004c40488044c041003d40398035c032002e402a8026c023001f401b8017c0140010400e100640000))) else (if page < 20 then (if page < 19 then (0xe204001f20e806c02801339a0bb050027c13a094f1075837019e0cd0467c835419a0c904ecb809e03e01d80c005e02d013702357804f811abc0e7da8e07c0c2fc0fe07202000fe07d03301900bc04f01f4780bc04f01f008003e016008df810007f039813c07df20f6074035418a0b8e060e403901a80cc0649d02e80fe05d02d80f807803b01976a35781c80d40660326b102d01580a9f20f607403541920b8e046af03f817c0a804fe106f037019e0c90500267fc1fa0f906c02def808003e81c40d605c01dff83f41f20f606f02f8177fe0e106e03601a00a0f907b03d01e20e106c02e25007103280e00600290047e83e41ec0e106c02e3f41f20e80708360171ab838a085d5c1c5032eb106b81680a9d001c006a03301900c1abc1c00d402f815009e01fe280e40325d305600b2e982a00517ec15c02ecbe0c80246890660132fc02b00597e0150028db60e00306db06d016b2e02e80758d016c036c680ae01768606401235883581a805602a5d105602a0058028bf40ac05400b0051b641c00da030016a7406b02d80f807803b005f102fc11e04001fc0ae02000fff83f41f20dc05dc780c205701f00dc04001f00d70235781680ac054fd07d03e01e80f107003701800bbe046af06b81680a97c04001f40f407902e00f3f81fa0fa07c03d01c00dc06002f2fc08003f81d80bc04f01b80bf8a13a03d00f807803b01b806a5c07f03580f806002f015003ad810007f03d01d80dc03e01c00dc0640268003f81f20f4070835816c099,0x1160110910c01077103b0fd70fb20f8d0f750edb0e770e2d0de40d980d270cdb0ca90c600c140bbe0b820b2b0ad50a8c0a3609df0996094d0928090308d10885082c080707e207bd07980773074e0729070406df06ba06950670064b062605e705a80569052a04d3046f043303cf0390032002e1028a021a01b6015200ee00640000) else (0x35881a80cc064fe070027813807e030010404328038819c0820370148092e008003881a00ce06102780c25c07103700f806e02f014803b5881f40da066026c001fc0fa07303701b007c03c8003881b80d806801b80bc052024c705702a014fd5cd63ac4047ac40276004001c40c205c02d813c041c409b019c0ae038017805b880f906482a4132094eac7030be02000fa0710330170077ac438811e030815004001f00d005bab1c0c0fa071036819b880fe07c83c80fa020e203e41e40e103e8083880fc07802e015e0ad054f100fe07d0105f010007d038816c09a03be0468706701fc0be054bf45d109402b01500370180098011d58e0617c07801fc0fa06f01de362e882b8150037013ec02dc140099048821f1a02b815803b015d7e0480042000fe07a038819c07c03701800a4011ac41c0060e0617e07f039010007f03e81900bc05702780fafc08003f819c0ae04f01f6af07001fc0be054027c001f20f407803901b00c805c02a3ab1c0c2e007f03e81c40c805002480c36c19a0bb04e8250119ac0cba1c50260123570714098048be02000fa07303600f3880f906482a413a099ed46af03881bc0c804fb802000fa0710370134060011aa8013bf03f810007f03e81b80c005a02a013807c03b01b8078025b00c905c026412c085f906482c01520a404cfa03141780b8059026410b2801c00c00520230044700fa05b01d808003a019e7c6edbe02000fa07a03481940797e04001fc0dc06b02f00ec06fd58e0617e07f02000fe07d032017809e03e01df56381955025c06e03200f806002f0148038009d58e0655409702b80dc06401f00ec06002f0070012aa013c02200f00276a35781a80cc0649b02d807c03801b8098027d58e0655409701b80c803e01800bc05a00e0026af0bf03f81c80e004001fc0fa06e03201800a804f01f554017804401e004d5e0e003001680ac054,0x158e155c14f914a2143e13da139b133812c8129912811269125111ed1196114c10d91066101a0fd00f860f2f0eff0ea80e5c0de90d830d370cee0caf0c8a0c0d0be80b4e0af70aab0a3a09ba09710932090008b6086c082007bc07a406e5069c065305fd05b3055c054404ed048903ef035502ae026f023001d9013f008b004c0000)) else (if page < 21 then (0x73f07e03c00f8070e005b02140c0036e006a82d80c0036fd07d03c41c20cdf205d02d8167c0c0477e09703f819e0ae04001fc0e406402780dc06002f0168098044012002756381955025c071037019007c03b01800bc01c0049702b80e406e03200f806e03001780b402400e0025c41a00ac050024411c06c03400f007003001680a6fc0fe04001fc0fa06e03201780a803e01b8088025740ae03d01b807c03b01800bc05a02a0070032f008003c81d00d006002d015009003800c004b0010007f03b01b80bc04101f00f0070030b604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f00700309782000e206e02481140700300148093ab1c0c2f817803e81e40ec07101d80e3881b80d806802800f006002d0150093b01a007c03701900c0052026012005a000fa07a038819407803801800a404d0007f038819c0bc05001f00c005e00ebc04a010007903b01a00600290044001fc0fa076036017009e03e01df102fc13604001fc0f4067020805b901a80c8037017809c02400a0024001fc0e206b02f014007c030015fd03881b807c03b01780b4052026bf02000fe07d035817809e03ef206f83501700a004d8264129c508083e41c20de06e03341417e04001fc0ec06e03580f80777e04001fc0fa07603700f80777f04001f40f406c01800b40557004001c40dc05002481040531e02f00ec04001f00b003af808003f81f40e804d01dca00f204901800a40480088003841bc0d806683141417804001f40f205701b8066f008003f81e40e806801bec03201700a805002641280900427f03e81e00ec07583381940ae0555c010007103701b00920450186ec03f817c0a804feac7030b803c010007f03e81c40a004502080c005b7004001fc0fa071024811408202f016ca00e204901c00c005a02900cf4007001c40de064030013f1a03d817c0b8059025806dc507c83cc083e00c004001c40dc050026810407c03801800b7fc1fa0f907b0324171e80bc05c02c815a099042dc01e008003881b80c204902080a7ab9a1c2fc0f206702000fe03eeac7032aa04b0250071035019807803801800b40534103481940780380190053880f9048df810007f038819c0bc03e01beb107801c2fd02b015007102080c6e008003881b80ce06102480c3880ff07e83e41c009c,0x1a771a3819fc19c019841955193d185717b0170b166615c1152a14921408137e12f4127611f6117a10fe108110040f930f230eb20e430dd30d640d000c9d0c390bd50b710b0d0aa90a5209fb09a4094d08f6089f082f07bf075b071c067505f70593053a04e104b1041a03d1037b030a02a401fd01a60183011f00fa00ae004a0000) else (0x76a35785c010007d038813c092030eac7030e2050410007d03300c005bc40bf04b810007f03380f806002f8003f81f40e806e0360178076037fa07103400e006002d01480300116e08003f81ac08203b01b80c005f7e07f02000fe07d03b01ac07602fc003c81d00d006102080f8078019e202000fe07a03380c005e02dbe02000fe07d032811407803bf9070837819a0c506082640c1e40d406782f814009f04d023af811c04001f40b603b0100076f812c03e81e80e204101680aaa008803801800a802800c004b001f40e206102b81340413605b0104076037013005afc07f03e81c40b604f01f71015209d04c8244108018be01fc0fa07403881ac07928034012406e02f01480465004901b80c005e0290125f80fe07d037017808203bb801f40e206e0340140061c509b01d808203b01b805af008003f81e40e805801bdf010007f03e81d00d803bbc01e40e807103081240717e04001fc0f406701b80bef008003e81e40b005701bdf010007d03601840b603bbe02000fa074030816c0777807c01f40f206102b80dee007903881b009e041014dc00fa071034014008202dbe02000fa06c02a8077fc1b80db06502ec13fe80bc05902a4132085d5e0e003f817c0a801fd806482dc140099043f583341600ad052022ed415541c009c03000735881a80cc06402d0152f007d03c81d80b0041be02000fa07a02a80761205400e006002a004a3815003801800a80129605400e006002a00486815003801800a8013e41ca0a905302233417609f04e8267f41ca0cd06482a7a083c01200700085d204e0240038010c905b827c13a099e203c813e09d048dd204f024003c010ba409804800600215541c00980300063e41ca0b0054829ae9027813801e00e5a7054027805001ecd05d82bc15a0a9f906a8280132096,0x14b3144013cd135c12ec127d120d119c112c10c8106410010f9e0f3a0ed60e740e1d0dc60d6f0d180cc10c6a0c130bbc0b650b0e0ab70a600a0909b2095b090408ad085607ff07a8075e071506cc0680063705ee05a20556050c04c20478042e03e4039a035e032202e602a70268022c01ef01b00171013200f600b70078003c0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x9f048823c0cbc406002000f206502080c0053c406001fc0f206502080800294103681940780380190052dc14009f04c824410bac038a085032f101f40bc0578268117ae0c905c02dc14009904a6ae0e28016000fe07c83d01d00e607003581900c505b6b032e87141ab3a05d01bc0d603e01e00ec0650007c83d01ce0c705c7c83241820a905202478a10007c83c01aa0b805455402780bc01e00480030417c0b8056827c123978c6a13a05d01e80b403e01e00c805e02200f007000c0049b02d80de06701f00e006e032f2070033815c07103781900c12c03e813407803001680a401928037819c07003001480925806c01e00c005a0290067403811abc2fc08003f81b80c805e02a00f80777004001c40dc06502280c3b81a00cf065031818208e020f5638185c010007d03881b80a0030014e8706701fc0e206f0324a00ca04501c00c00520269d02e80fe07d01f00f007603201563405b02b81500278003e41ce0d806382e35887142f808003f81f40e206a03301580792c03e81c407803001680a80532802280e00600290130017dc1ce0be05802bc11dea0db05f02ec14009f04700eba01abc2fc08003f81f40dc06402f015007db20d705f028013e08efe07002d815c06002080ff6c1820be05b827c13208e80030417c0b80568280123b60c105f02f01760b20550107a01cc0b805b02c015c0a90524001f40e807103701700a004d02080c2000c105f02e015a0a90506af07f01c40de064027fe03e41c20cc0648304132041a082d80fe07103380f807003701800a6000ff07c839c1b00c905c55409701b807c02f01680a403e0048003e41e80f006c032018a0b80544001f20f007203301900c505c02a0109d58e060e607201980c9f808003f81f40e807101d80bc05a024c003e81840bc050026810407c0380107030bf05f01e407f03e81c40bc03e01df5638185c010007d03881b80a00490187802000fa07103701a007002d0148022000e206e036014007803001680900190007d03881b80a003e01d80bc05a00ebc046016e08003c81a00b00370100067ab1c0c2f807f03e81d00e206601dd5404001c40ca05001e00e005a029,0x18a81879181517b1175a171116df1695163f161a158f155d14f914af1466140f13d0137912b8125411f1118d113610df10450fee0f8b0f0b0ebf0e680df70db80d6e0ce10c7d0c260bdd0b7a0aed0aa40a4e09f809a1093e08db085e080707bb075806da06830610059f052104d5045803db035b02db025e01e1016400e600730000) else (0x15c08003901c40dc064028013407c03701780b402400e00266831418209d04d0266000f907a032418a0b80500264129a00cd058027c13a09104763405702a00820318003e41d00c905c0280132091d706482e014009f04c82234419a0c505e028013a09af907a8324140099048de026c0b604001f40f206701f00e006e032c005702000e406e032010407c03701800bc05a0120070012f008003e81e40d005701c5f010007d03c81b00b6041be02000fa074038813408201ddb066830413e09d048eae0e285c010007103701b009e0308003d81c40dc06b02800f806002f0076ae0e28357c81c80cf05802bc15a0a6045f6b076037018207c03c4001f20f607a03a01c00d6064031758197438a0cc0645d204c02400c2041010cd816c07601f00ec07003701375638184b80e206401f00ec06e030017803b5707140ab3605b01d807c037013005b58197438a065d6065d0e281c40a204feac703358197438a17004001c40dc05002780c0053ab838a0e5d6065d0e28017e41ec0e50708314171f40be05d82a813403ad6216004001e40e206102f01500a004d0106b10b002000fa06102f01500a00490106b12aa053819c06e02f01500a004f0268038009ac0cba1c5042eb10b002000f206102a013c092020bc02000fa0790340160071a20cd06282f01600ad05263405702b0082031c004001fc0ec06e02f010407c03c01c0082f808003e81e40d805c020f563819ac0cba1c50b802000e2064028013c060029d6065d0e28157d41b00c90500264123ac428208003e81e40b805802080e35881e40b405900cdc82dc13c02800f00638810007f83e81dc0defc07803801380810300104039a1c19c07f037819005f80080034010407c03b01b80bc052008e2a0fe078033815c06f03200bf2018209f048823c0980418003e41d00d806082c015c0a905001072e02e815c0ac015fc835c1700a004f8264129fa0f10740334182091f9078830417c0bc05c0280123c404f824411e084020eb10a703380dc06402f01500a004f024803b5883fc1f20f1072035018209f,0x17a916eb16a2163115db159c153814e2148c144313b812fa12a3124c11e8119f112c10af108a10270fdb0f6a0f2b0edf0e7b0dee0dc90d720d400cf40c4d0c280bf60bad0b640ad70a5709bd098b091808c1086b082c07a2074b06a40672062905b60577052e04e40481043503b8035202fc027e023f01e901a0013d00f300660000)) else (if page < 25 then (0x7101fe0bfba409e04e0184082021e283fc1fa0f9072036c1800b604cc001fe0fd07a036c13bd58e0617c04001f40f40740388198079d58e0606f032013c05fd58d5e0f003f81bc0c804f8003e41ca0d706282e35813c09804b8227601820b704f82641290007f83e41e80d805bf1018008003881b80d805002080bee902dc13809700f00700315541fc09c03f0072000f907903c419e0ad048dd00480043c81cc0cd05e02b4152091aaa0e004f018003d5541c00a803000a2e8026003174013c01eba009c00e7c83c81e20ea074ff03f01f20c0008c001f20f207883b81c80d006682c3fc1e40ef07202bfc81e20ef07202bfc81e20ef072033ee8169c045bc0cf05d828013e09b04c8212e916a40456a413c02200f7f83c81e20ef0724001f20f607903a81b00a9ff07903bc1c80cff2077839019e0afbb04f826c10c084f207503981c9c20d5060827fa01c08d5e17e04001fc0e206e03201780a803e01bff03c01de0ce05765d0e283f81aa071037ec02e014009f04c825010fb00b80548280132094048c001820bb05c02c014009fbf40ac048010406202f8003e41e80f106c02e01537004001c40dc06502800c35881ce000fd07c83d81b00b88003e41e80f106482e0133fa0ec06d834019e0cd0464e82580ba03f81c40d603e01e00ec06002d8003f41d80dc05e028013a08cfd06f03701b60ca05d827f7013408a03e01d80dc05e02d014fe833414009d04a0247901a80cc06283041520a605202477607140b4056a003000f206102080f80780208003841aa0cf062828009f2c03e81ac05e02d014d8010006102e016009e020ae03f81c80dc06402480dc05e02d014804801c004,0x132b130812bc124b12011181113510dc10921056100d0fc30f520ef90eba0e630e3e0de80da90d6a0d450d200cfb0cbf0c830c120bd60b9a0b5e0b390ad60ab10a7f0a4309ec09b009740938090908da083307f707ab075506ff06a8065c060505ae0596054c04f5049f041403b0035a02eb02a202320200019c014500fb00a40000) else (0x7101fe0fd07c827b5887100fa0780300083f41f20f60740306000e206e03401400700300148098049c507b02e016e0b2053025b8a0f907883b01c80d006782c0083abc1fc0e0030817c0a804fe060f00384001fa0fa07a03c81e20e605dfe83c41dc0e806802c35883581a807902c8127f41e80d806a8334192094d6214103e81e40c205a02080dffc1fa0f106e0334177ac42c00f804001840bc05a02800838a04d002eb10a703380dc06402f01500a004f026803b8a0f0070034419c090e204001e40f105782a7c81d40c905c02dc1520a605202235887101fe0fd070f0303901a80cc064e406282b01500a58003f81f20f407403981700b6ed60fe07e0204083ab819c0ba05702b01380900376582e813809b9b02d80fe06701f00e006e032017e7833416009f04e824411dda0b105702ac115d58e061c505702140e206f027f9035019e0be050027c132084e284e81dc0ec075832817403e01e00ec06e01a8003f41e80eb06e02f2740ba01f00f007602300d7563819ac0cba1c504001f40e206402780f806002f013003ba01820b005682a4111d58e066b032e87142e00e404001c40dc04f01800b67407f03580f807803b017806bab1c0cd6065d0e285c0100071034012006002fc680b605702b00760290060022e8037018208c0208084023c00bf05882b00c002ced613a09b04001dc0de05b028013e08e03f010407c03c01d80dc04dd58e066b032e87142fc17003f81c40bc04f02080f806002f007756381955025c06e03200f806e0300178038009c405f82bfd817c0b7053025806dac0cba1c5072f101ec0be05782a412dd80e807283701b00d50626002fc0c2055020f56381955025c06402780f805e02d0148013ab1c0caa812e037019008203e01780a401c004ed46af2aa04b80e406402780f807603001780132e02fc13e03a0177f83e41e40f106a033c18a0b005682a7f81f20f50600047ab1c0caa80c004001b80c804101f00ec07003001780380097e438a17e05b02000fe07103501780aa03eb802000e206502800c004bac438817e09702dc10007f038819007c030017f1017e09fd620f803081680b2054,0x187f184217f617ba173d16e61675161c15f71593154a14fe14a8144213f91386136312d6128c124211d211931154111810b41075100f0fe00f6f0f190edd0e770e140d7c0d320cdb0c1a0bd10b2a0ac60a2c09c6096d09240849077b06e106be0675064305f905a3056704da044003a6036702ea02ae01ed01600109006f004c0000))) else (if page < 28 then (if page < 27 then (0x76b07e83d818207103481275880b803c010007802800c0048003f41f20f207783901920c18003f41ee0f4079037c1a80bceac7030b802000fa071032013c092030f206f035017c0bb050027c11c084ff07d03e41dc0de05f5e0100079033816004fee0b6054029c10d0007c83841bc0c906082479c1920b805802bc152088b802000e206e0360140053fc0f807803a81d00e706b033818c0b6057029afc08003f81e80d605e02780fa800c0030810407c03c01c00c3e41e20e406a033018a0a90520247ab1c0cd605f90e284b816c0ae039013c07c03001780b402400e0027c83c41d20d406603141090007f83f41f20eb056c001fa0f907883b81d00d4068033c1900c50426c20e28352000fd07c83d01e00e707203601900c18003f41d80eb06d8336c008003c81c40c205b02c01400417e8ba20ac054009788136034819c07c03800b6af07001a80cc0640307f83e418204ef005702b0120041018f141fe0f906081380437481380980208084023c00ce04e024009c041010ec03241700a90500264129c507d02f81780bb055026bc015c0a804801040638d8ba20ae05401040630007e83e41d60dc060f141e00e505602a0082031e283941c009e04e01040430007f83f41e80ec06d83072e871419c0cc064013bfc1f20f106082ec140091e283381980c804e0138039c5070035413809803001040438a0c105d02b815a091042f0037c1b20d40640263fc1f20f106683041237481380980308104043c00ce04f027009c041010f030b803f81e006c034010405f0007c83441920c505c0280132091f206682f01700b705682a4122088ed46af03901c40da066016f9030017c0b7050027c132096e203e815e0ad04d6002f015c0ad055029c1480900460227f419a0bc05682a814808cbf02000fe07a03c813c07c037de05b828013e09a0474001e40f107603901a00af056ee03341780ad04e82681290007103701a009a03801800a404c024c105682a81480910464e817407a01f00f0076023,0x16df1686162015bc155814d81468141f13d51399134212ec129511fe119a113610c60feb0f950f4b0eb30e8e0e100dc60d550d160cbf0c730c440bfb0bb10b650b0f0ab90a620a1909cd0983092c08d5087e083207dc0785072106cb0682063905ed0597053104c0045003f70394035702da0284022001d70173011d00a000570000) else (0x3c81c20d405f02ec13e09d0477903c41c80be05782a411c084f7070035017c0a004f825811dfe0f2070837c1a9bc0be050027c12c0890424001fe0fb07c83ac1bc0d405f56824411a0869f048823c109e40e406f034019e0ca06302bc109e40d4067830417c09f04e8213c81c20df06a027f3c13e08f0426803341600a004c824411dfe0f907703901bc0d406082fb2415208a044e682b411a086d006682a414009104702333c12208f04257e2aa804ac015541200120087f83c81be0d4067ff83c81be0d404ffe83c81c20dd06b7c83c81c20da06cd7824411e084f206f835019e09ff206d03581a9140860424d81dc0ed06f036c1740b605802bc1580a004f823810007f03b01b80bc03e01c00dc065ac42fc08003f81b80c805e02a00f806fc507f03e41bc0c005f82b81520a4050027c13208e043f141fc0f9079035019a0c005f82f015c0ad052028013e099048023810c084ca05f82ec15a09f0470230117fc0f907903901c20de067833418a0c005f82d81600af05682a414008e0427e83c81c80cf05f02ec16e0af0550210075800b604001fc0ec06e02f010407c037018005b6014009904b0223c01a00c005702a01400910470223e41920b004f02400c204101600a0042010f207803a81c80b70538240082031e406a034019e0cd064031c18a0b0050024411c084de06d82dc14009f047022fe41ec0f206f03681ae0c604f82673c19a0b00500244110084d6214103e81e40d806802a010678130090030810404397c182041d621c50bf040418207803201840a803eff07c83c81c80de06a030415fac42fc0d404001fc0fa06e032015009e03ee284e80fa06b01e00ec06e02fc105802b415208f04279035019e0be05d828013e084bf45d107903bc1c80cd06082e01600ae01600a35887141f206102f8152e008003c81c40dc05002080a6000fd07a036c1960bcd6217e08003f41f20e4066831418208003f81900bc03efd07c83441920c5060e890a703380dc05e028012808d7e04001fc0f406e02b80fa000fd07903841a80cf0648314141ac42fc0d404001fc0f206e03201780a803e8003f41f20f2070837c1a80c1,0x1886182317c0175d172116cb1667163816091599153614fa14cb1475141213e313b4135e132f130a12cb128f1253121711db11ac11701141111f10050f850ed30de00d7d0c8b0c010b6a0b2e0abe0a3409c4092008ca085a0804079e0755073006b0064d05c0055c051304b0041603ca0366031c0268021f01b9016200f100640000)) else (if page < 29 then (0x2e804001fe0f907903b81c80d405f007a000fd07a03c81be0d906a02f3fc1fa0f907803901c00d906603201820a8048c001fe0fc07c83c81a80be04f826c10c084d906683141600a004c825412208eff07c83341820ad05482440e20410187f83c81c80c105782a4122084e203c818009f04c8247c81800be05b828013e09904b55407903b81c80de06a034019e0c5047021009d0007e83d01e40df06b0350179b80bb05b82a414009d04c8213880f207603901600ad054eb032e87141e40f1067827c09d7401760b7048821008202100ff2035019e0c505802a41400910426783341400910460220109ac438807c03c01c3880f207882bc15bc407903c415a0a98003fc1fa0fa07903c41c80d405f02dfc81ac0b8050027c13609904b0218109a00cf06282c01400910467d837c1ac0d4d805c0280132094046822b5887100fe061027810403fdc0d005f02c015e0a00488213880f906c02f816e0a004f826412c086e203c81c209f04ce282c01520a004f824411808a0426f033c1820bb050027c132084de06782f81760a004f8264109f20f2070833418209f048e48244114089cf06682c015a0a00488213c81bc0d406782f81760a004f82381098d0afc13609704a016c0ae05402100dc04f02280f807003701800bf8a17e06082f01760b805b821010007f037017807c03af206a033c17c0b7050027c1090007903841b00d40678324141fe0f907903b81c80e106a030417d0007c83c81c20cf06682800c1a00cf058028012208c0427101fa0f907903c6e807101e401e00e0043880f105782b4123c407702c015e08e04279039019e0be05782a814c084e203f41f20f2070f883341520a004f8246000f9079038419a0b804c8247c81c20dd06b0337880af05502a4123c407903c015e0ad048fc83c81b40d405b8280132094e203fc1f20f2070f101fe0f907903c6e915541e009c0380072aa83c81e00e003801838013806a03301900c001cf907903841760b704f8267e41e40da06c8266bc13e08f0427101e40cd057828013e09d,0x176216e2167e15e7155c14ec146f140c13c2135f12c5126111fe11a7114110db106b10150fd60f990f5c0ede0e610e0b0ddc0d860d2d0cca0c4c0c0f0b9f0b3c0ad90a830a5409fe098108a607f40791072d06bd0659060305c6057a053d04f304900453040a03a6036a032d02e302800243020601ba016e011800c2008600570000) else (0xed66b10e204701fe0e1057028412205b01d80b804001e00cdf80fe079038817809e03e01be5f0e28107c81e00e406f034019e0c606002a01400910458220109b00d706803341520a004c824411c084f907903c41c80d7068033c1940a004c823be41ec0f40788360171a00cf066832c18a0a004c8244109c507c839c17c0b805b82c814db00d0066828013e0990488238110084f906b832414009f04c82478a0fe07c83c81c80de06b834019a0c0050027c1380910426f035c14009f04e0238114084fd06682b813009104600b805802800c4001fa0f2078839019e0c705d027013608a0427e83341500a004f024405001e00e0063c81c80cf05d82c015e09f0427883b81a00be0578280122084eb06d82f817608b01d7903b81c80cf05f02c015e0ad0425b024010007f03b01b80bc03e01c00c802c010fd07d83e41b20bb04ceb032e83f41f20f407903901600ad054c001fe0fd07c83c81c80d4066831417c0bc05c4001fe0f907903841a80cf06682838a0ff07c83c81c80de06a030417c0b7,0xc0c0b4b0ae70ac20a110994090a08c1085107ed0770071a065b05f8057b04e30466040303a0035702e702500207018700ef007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1882 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8882 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000100000008000000200000000000040020002000000000000080000000800400142000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8883 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8883 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8883 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8883 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8883 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8883 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8883 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8883 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8883 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8883 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8883 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8883 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8883 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8883 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8883 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8883 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8883 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8883 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8883 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8883 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8883 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8883 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8883 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8883 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8883 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8883 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8883 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8883 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8883 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 26, refAt (1856+i.val)<8883 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1882) : refAt i<8883 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8883, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1882) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8883, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1882
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda3004fc19e4013f067d004fc1cd4013f0971004fc282c013f0697004fc0744013f08b5004fc08dc013f018f004fc06b4013f009f0103c081c04930cf10124c0814049306830124c23ac0493013d0124c05441b4d0205833c808160cfa0205839a8081612e202058757808160d0e0205839b8081614160205834b808160d1a020583458081603a20205845a808160376020581038081619e202058758808160d0a0205809980816015a02058282808160e22020582e08081619ae020581b9808161382020585d980816047202058083808161aa20205849b808160a22020584f3808161776020581e9808161246020581eb808160a5e0205829680816126a0205832b8081607720205810280926189a0249830e80926069a07da8102c385c040b03090102c1a24040b03650102c328c040b0a0b0102c1f74040b05d90102c0804040b07bd0102c1fac040b02c30102c0b14040b078d0102c373c040b0249038e4080603ba020181028080604020e228103c3abc040f068d0103c1a2c040f06790103c19f4040f07350103c25c4040f0a0b0103c1a5c040f01d10103c22d4040f01bb0103c063c040f06870103c1404040f07370103c0994040f02070145c1a14051709d50145c060c05170d0d0145c20ec051706830145c067c051701a10145c0f9c0517016d0145c2aac051705630145c28bc051708e70145c0f84051709370145c0c4c19d9020781328081e1946020783468081e0d160207839a8081e12e2020785058081e0d2e020780e88081e116a020780d68081e031e020783438081e0a02020783888081e06aa020785788081e0d06020782b08081e047a020784b08081e0472020785f48081e1382020781f08081e040e028b81c581e9a047b0735011ec25c4047b0711011ec2bc4047b0683011ec1a2c047b0689011ec1444047b0ac1011ec248c047b09c1011ec0d94047b038b011ec37e40f3d01d1839a8074612e201d183888074603a2023d80e2808f60396023d8503808f60d0a023d857881a0a046f0679011bc19f4046f0735011bc25c4046f0eaf011bc282c046f0697011bc1a2c046f0505011bc1cdc046f068d011bc1a1c046f0711011bc22d4046f00a1011bc02b4046f0133011bc05ec046f018f011bc06b4046f01bb011bc08f4046f0511011bc248c046f0449011bc1a14046f02370145c27040517023b0145c281c05170af10145c1a0c051705610560408ee0a0a023b8083808ee02ce023b8029808ee0c7a023b84f3808ee1842023b809a808ee0a5e023b8296808ee13fe023b80228195a046f0735011bc25c4046f0a0b011bc1a5c046f068b011bc08ec046f02370145c335c051706830145c066c0517028b0226c33c4089b06ff047541126030609088145c1cd4051709710145c282c051706970145c1a340517068b0145c1a24051707110145c275405170ae70145c066c051706850145c2a1c0517090d0145c31fc051703650145c37e40517038b0145c14bc0517079f0145c1e74051706570145c30fc051702890145c0a2c0893003f0224c22cc1279023d8757808f60d1a023d8345808f6116a023d80dd808f6035a023d80c7808f60156023d833c808f60cfa023d839a808f612e2023d8505808f60d2e023d8353808f60d0e023d8280808f60d12023d84f6808f60e22023d8496808f612c2023d80c3808f61212023d8342808f606f2023d811c808f61382023d866b808f61bf2023d811e81126046e04498341811260ac20449852e811261462044985628112611ce04498503811260ebe0449849b811260716044981da81126005a044985cd811260892044d85ce81136187e044d81a8811360b2a044d80f1833620473068d011cc1a2c047308b5011cc04cc04730735011cc25c404730697011cc1a1c04730711011cc339c04730ce3011cc1a0c04730107011cc2bc4140d009f839a8027e12e2009f85058027e0d2e009f83458027e0a0a009f83438027e0a02009f839b8027e0e22009f804f808e61ce20239811e808e60472044d84e08113608d2044d80e9811361812044d809981136031e044d80dd811361336044d86c1811360d06044d808381136140e044d8578811360d0a044d80c1811360ece044d8582811361902044d82b182162013f009f0226c1cd4089b09710226c282c089b06970226c1a2c089b05050226c1a1c089b05010226c1cdc089b07110226c113415230a91072bc08dc1caf0447072bc27041caf01d3072bc30241caf0133072bc063c1caf01bb072bc266c1caf0683072bc360c1caf0107072bc281c1caf0af1072bc1a141caf0183072bc1d9c1caf0b05072bc32041caf0563042c4360e0c6a0d83808f8338a133701ad04cdc0284133701d304cdc2b9c19cd009f839a8027e12e2009f85058027e0d2e009f83888027e013e099b85038266e13360d8380e28360e03960d8383428360e15e2068284cdc1cd41337097104cdc282c1337069704cdc1a1c1337050104cdc1cdc1337068d04cdc1a2c1337071104cdc22d4133700a104cdc063c133701ad04cdc06ec13370d8304cdc1a1413370af104cdc1a0c1337056104cdc28c41337096104cdc2b041337099b072bc27041caf023b072bc08dc08d10d8380c18360e1a1a0d8380d08360e160a0d8385cf8360e0ac608588582c360c160b01690582c05b415550af1834682bc60d120af1863f82bc606e60af181c282bc61cae0af182f782bc60c3a0cee804fc1cd4013f0971004fc282c013f0697004fc1a2c013f0505004fc1a1c013f0501004fc1cdc013f01d1004fc1c3c013f0133004fc063c013f01ad004fc06ec013f0eb1004fc1a14013f009f0578c23ac15e306830578c335c15e309c10578c041c15e301190425423ae0d1608eb8343823ae0ac208eb847582bc60ec609fe804fc1cdc013f068b004fc1414013f0687004fc1404013f070f004fc063c013f009f0578c028415e307350578c25c415e30a0b0578c1a5c15e301d10578c1a2415e3013d0578c158c15e30b050578c2bc41d670b9f0759c3acc1381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20780998081e015a020786518081e0e9e020783468081e0d120207833c8081e0cfa0207839a8081e12e2020783888081e0d2e020780e88081e1d62020783428081e02a2020783418081e0b820207866b8081e06e6020784e08081e17660207811c8081e020e020786a88081e126e020782888081e13ce020785dd8081e07a6020784918081e07ae020782978081e0a5a0207849a8081e06ca0207832b8081e0772020781498081e040e023783ee808de189a0237830e808de069a07da8103c0d94040f0dd50103c1774040f07fd0103c1e84040f05b10103c268c040f021f0103c0a1c040f024706e440546035a015180c78054611d60151809e8054602a20da6804fc3abc013f068d004fc1a2c013f) (ReplayFast.packedGroup 2 0x11bc1cdc046f068b011bc1a24046f0687011bc1cd4046f0971011bc1c44046f0e1f011bc2704046f01d5011bc041c046f084b011bc0f4c046f0959011bc1a14046f0163011bc235c046f0773011bc062c046f01a104b04081e1b46020787578081e0e6e020783458081e0a0a020783438081e0a02020783878081e0376))))
def a0 : List (Nat × Nat) := [(79,0xcbe0d405082440bc054027810404001e), (168,0x6b10e2050410007d03c81c40a8041), (232,0xd621c406a02040f2041), (256,0x7101dc0c90578284122089), (258,0x197c1fa0d4057828412205e02a013c082020), (259,0x32f83e01a80af05082400e205e02a013c082020), (283,0x35887102fc16007e83e40e205e02a013c082020), (284,0x35887101fe0f806a02000c205e02d013c082020), (285,0x1ac42e016009d02000f2071030816c09e04101f00ec05e020), (286,0x35887102f80ff07883b81a80be04001d00b6054), (548,0xbf02000fe07902f013c06e02f), (1141,0x6b10e205f02f008003e81e40e2064), (1400,0x3880ff07e83c81e20d4), (1410,0x35885f81a808003f81e40c805e02d015009e03e), (1729,0x6b10b003e010006102f014004001d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb83af807ae1ae601eb81da807ae1baa01eb82f1807ae0bd601eb8143807ae0ffa01eb83d0807ae041e01eb810a807ae0b7e01eb8369807ae136a01eb80f583722044307350110c25c4044309d50110c1a140443068b0110c1c4404430ac10110c0474044305610110c279c044306970110c383c140d021181e9808461d5e02118346808460d160211833c808460cfa021184e080846039e0211845a80846035a0211839a8084612e2021184ea808460d0a02118353808460d12021181088088606f6022181bc80886125a022185608088607d6022182b08088618d606968108c0f4c04230eaf0108c1a340423068b0108c19e40423067d0108c2704042301cf0108c22d4042301ad0108c1cd4042309710108c2754042306850108c1a2404230da30108c1c44042302110110c37540443037d0110c1ff4044307a10110c16c4044305bf0110c0884045309450114c2b04045303eb0114c158404530c6b034b4088606fe022181be8088607a6022187578088618fe022183a7808860d1a0221833c808860cfa02218388808861b96022184918088607aa022182f580886021e0221811c8088605260221849b808861052022183bf81f82042303e70108c0f4c04230eaf0108c1a340423068b0108c19e40423067d0108c2704042301cf0108c22d4042301330108c1cd4042309710108c2754042306850108c31fc042306890108c368c042302290108c248c042302210108c043c04230211049b408a6128a022981b2808a6023a022983ce808a613ce022981ab8281a0443068d0110c1a2c044308b50110c04cc044300fd0110c22140443067d0110c1cd4044307110110c372c044309230110c0f54044302250110c1474044302390110c383c04430cf10110c041c044306350110c3624044303d70110c0f240fbd021181f3808460d1a02118345808461382021180e780846116a021180bd808460e6a021184b88084613aa021183428084618fe021183a7808460d12021184f6808460e22021183fe808460f42021182d8808460b1a021182df808460422022186e58088607aa02218110808a6047202298149808a61c1e022981ae808a61052022984d6808a60c2202298678808a61a760229861a808a6020e02298419808a607be09dc8108c1a24042305b10108c31fc0423074f0108c0d94042302110114c202c045302870114c1eec045301e504f740726040e01c9804f807261d5e01c98442807260d1601c98282807260d0e01c98280807260e6e01c983a7807260d1a01c98344807261b4601c9833c807260cfa01c9839a8072612e201c98388807260b8201c980e4808a60d0a0229863f808a615e20229866b808a606e602298678808a6138202298387808a603aa02298083808a6015a0229807e808a60266022980dd808a610960229831a808a6046e022981e9808a619020229834b808a60a2202298297808a60a5a02298295808a6176602298491808a60cae0229849b808a606ca022981dc808a605260229810f808a60fba022981f3808a61b12022981e2808a6101602298114808f6042207fc810fc0d94043f0dd5010fc1774043f07fd010fc1e84043f05b1010fc268c043f058d010fc087c047b0287011ec1eec047b057b06e4407261d5e01c98343807260a0201c9839b807260d1a01c98345807260cf201c9833e807260e6a01c984b880726047a01c984e0807260392028b845a80a2e0266028b80c780a2e0376028b812480a2e19e2028b875880a2e046e06968124c0fcc0493068b0124c1a1c049307110124c0fa404930e290124c3974049301830124c1d9c04930b050124c320404930563042c408f61d5e023d8345808f60a0a023d8343808f60a02023d839b808f60d1a023d86d1808f60cf2023d833e808f60e6a023d84b8808f60e22023d870f808f60d2e023d80e8808f60306023d845a808f61756023d8053808f6031e023d80dd808f607ce023d80b4808f602da023d80b8808f602c6023d8686808f613fe023d8503808f607e2023d80d0808f600e2023d82b1808f616f6023d81c9808f6128a023d8517808f6159a023d8473808f609fa023d86e9808f607c2023d829f808f607a6023d849b808f60ef6023d8188808f60696023d8676808f61012023d81de808f61bd6023d84238126a040f009f0103c3abc040f068b0103c1414040f06870103c1404040f07370103c1a34040f0da30103c19e4040f067d0103c1cd4040f09710103c27b4040f07110103c0734040f0a070103c396c040f0207011ec1a0c047b0e5d011ec2bc4047b01d1011ec1a14047b08b5011ec060c047b0bab011ec029c047b018f011ec06ec047b062b011ec0f9c047b0169011ec05b4047b03f1011ec0684047b0071011ec2aac047b0945011ec2584047b03dd011ec158c047b0b7b011ec28bc047b0acd011ec239c047b04fd011ec0f84047b073d011ec0f4c047b0111011ec24dc047b09c1011ec0c44047b0393011ec29e4047b0dd3011ec33b4047b0cdb011ec24d4047b0809011ec0ef4047b075d011ec37ac092d020786518081e0d4e020783468081e0d160207839a8081e12e2020783888081e13aa020783428081e1c1e020781aa8081e0d2e020780e88081e0ac20207845a8081e035a0207811e8081e125a0207811c8081e06f2020784e08081e0716020786fc82e6a039b0eaf00e6c328c039b067900e6c19f4039b06a700e6c1a2c039b050500e6c1a1c039b050100e6c1cdc039b074f00e6c1a34039b068900e6c368c039b073500e6c25c4039b071100e6c1c3c039b00ab00e6c04cc039b01bb00e6c081c039b03ef00e6c16cc039b023700e6c1a0c039b09db00e6c2764039b01cd0124c33f40493035d0124c041c0493084b0124c18d404930b110124c2ee4049303d30124c0f5c0493011d0124c24d4049309370124c24b4049309610124c20a4049303790124c1d7c04930c4d0124c35cc049303b50124c3754049305eb0124c0a1c049307fd0124c1e840493020f0124c16fc04930b730124c1b4c1b91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x68d004fc19e4013f067d004fc1cd4013f0971004fc1354013f09ed004fc1c44013f06a7004fc027c0393020700e4c072403d7068300f5c275403d7068500f5c07ac045303db0114c37e404530cfd0114c0744045308b50114c02ac0453018f0114c06b4045301510114c281c0453038b0114c0844045303d30114c0854045309450114c24b4045309610114c33ac045303790114c148404530be90114c24dc04530b9b0114c3534045303110114c0d4c045303510114c1ab4045308090114c1a74045303d70114c0664121902158282808560336021585f380856121a021580768085607ae0215849a80856061608088108c06b40423018f0108c02b4042305050108c140404230bb10108c2aa404230ba10108c2b14042301850108c25840423019b0108c2f9c0423052f0108c265c042306570108c155c13fd01eb833c807ae0cfa01eb839a807ae12e201eb8757807ae13aa01eb8342807ae0d1a01eb8345807ae0e2201eb84e0807ae039e01eb845a807ae026601eb80d6807ae044201eb811c807ae1c1e01eb8678807ae020e01eb8425807ae0cf201eb833e807ae138201eb8757807ae0d1a01eb8345807ae039e01eb845a807ae026601eb80d6807ae044201eb84b0807ae0e6a01eb8388807ae12e201eb84ea807ae0d0a01eb811c807ae1c1e01eb8678807ae15c201eb849a807ae0d1201eb81ae807ae0b6601eb8353807ae125a01eb81bc807ae015601eb863f807ae0e9e01eb86d1807ae0422) (ReplayFast.packedGroup 0 0x13f0eaf004fc1a2c013f0505004fc1a1c013f0501004fc1cdc013f))))
def a1 : List (Nat × Nat) := [(79,0x65f06a02840bc054027810404001e), (230,0x197c1a80af05082400e205e02a013c082020), (264,0x1ac428208003e81e40b005402080f8076037), (266,0x6890be04001e20e106f036010007d03c816c08203b), (271,0x7f83c81c00df06c035c1a80c906002f81760b70590284136090), (272,0xd621c40be058010007d030816c09e020), (292,0x1ac438817e0bc03f41e20d404001fc0c205e02a013c07c038)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9849a8002612c20009867380026001a0009848a800260d2e000984b6800261472000981d68002600e6000980378002614160009870780026001201cd83fe807360f4201cd8678807360b1a01cd82df80736020e01cd8572807360c6a01cd85dc8073607ae01cd849b807361a0e01cd84bc80736039a04188087c3abc021f06790087c19f4021f07350087c25c4021f009f0087c3934021f06850087c31fc021f03db0087c0ebc021f068d0087c1a2c021f00a10087c22d4021f018f0087c05ec021f01330087c03f4021f00ad0087c2214021f05050087c1a1c021f05010087c1cdc021f074f0087c1a24021f0da30087c27b4021f07110087c0fcc021f05c10087c0dcc021f0cff0087c072c021f0bb30087c24dc021f010f00eac33c403ab010700eac212c03ab063500eac338c03ab0d8300eac2eec03ab03d300eac046403ab011100eac0f5c03ab052d00eac14bc03ab052b00eac191c03ab023b00eac24d403ab065700eac0ea403ab006100eac0ee403ab087b00eac0a4c03ab06ed00eac364403ab0d8900eac0f1403ab01c500eac248c03ab036500eac202c03ab021f00eac081403ab01d300eac0fac03ab061d00eac20fc03ab03e100eac1b9403ab081700eac010403ab020300eac079c1d3101d3849c8074e0d1a01d382e08074e0e9e01d383ed8074e07ca01d381a78074e106601d3802b8074e140a01d382288074e08e201d3855a82b6a038b061f00e2c33a4038b058f00e2c16440ff5010f83468043e06e6010f863f8043e0d12010f85788043e070a010f82e68043e0b9e010f830f8043e0d9e010f86778043e06c6079c8050c1cd4014309710050c043c014306830050c047c014309c10050c074c014301d5072e4027e1d5e009f833c8027e0cfa009f839a8027e12e2009f80508027e0d06009f804f80716023e01c584e08071603a601c580ea83972023f0735008fc25c4023f0711008fc387c023f0cd7008fc1a5c023f01c503424027e013e011f833c8047e0cfa011f839a8047e12e2011f80508047e0d06011f830f8047e1d5e011f839b8047e0d1a011f83458047e0d0e011f845a8047e0376011f80e58047e023e01eb84e0807ae19ae01eb8190807ae0d0a01eb8686807ae1d6201eb81f8807ae140e01eb81c982062039701bb00e5c04cc0397073500e5c25c40397068300e5c1a5c03970237072e4047e0cf2011f86d18047e1d5e011f839b8047e0142011f804f8047e0cfa011f839a8047e12e2011f83418047e0c3e011f83468047e0d16011f845a8047e0266011f80dd8047e0396011f81e98047e07b6011f80bd8047e015a011f82e08047e0a0a011f83438047e07de011f808b8047e0232011f86408047e126e011f80e78047e0d0a011f81b98047e03d6011f81eb8047e0236011f808f8081e0a5a020782978081e1222020783ed8081e126a0207832b8081e19e2020781f28081e19d2020781dc8081e04760207855e8081e0b1e020782c88081e100e020782218081e1c2e044680f5c19f403d709e700f5c18d403d70a0700f5c03fc03d7038500f5c22dc126901cf80d083432039703db00e5c1a340397067d00e5c1cd40397097100e5c1a0c039705c100e5c1a1c0397071100e5c212c03970c0300e5c03fc0397010700e5c0f5c0397093500e5c281c03970e5d00e5c339403970e2900e5c1a140397090b00e5c0fc41a1900a1804f802861d5e00a1839b802860d1a00a18345802860d0e00a1833c802860cfa00a1839a8028612e200a183888028613aa00a1834280286021e00a1845a80286014201cb80998072e042201cb834b8072e19fa01cb87078072e109601cb8083833c2021f01cb0087c073c19f900a18757802860cf200a1833e802860e6a00a184b88028613aa00a183428028618fe00a183a7802860d1a00a18345802860d1200a186d1802860e2200a1845a80286015600a1809980286035a00a180388028607b600a181108028612c200a18640802860ebe00a1808780286141600a182d9802861c1e00a181ae80286076a00a1849b8028619e200a181438028615c200a1849a8028612f200a183d080286042608068038c3abc00e3068d0038c1a2c00e308b50038c06b400e3018f0038c02b400e300a10038c0f4c00e306790038c19f400e307350038c25c400e309d50038c1a1400e305050038c1a1c00e305010038c1cdc00e30da30038c1c4400e309c10038c33f400e305610038c054400e30a070038c0e2c00e3007100f5c2b9c03d7019b00f5c2f9c03d7021500f5c243403d703e500f5c03b403d7032900f5c0cbc03d7033100f5c14bc03d7093500f5c195c03d7055700f5c050c03d7018500f5c1d2403d708e700f5c0f8403d7093700f5c1f0403d702c100f5c326c187d0143862b8050e07ca014380d68050e031e0143863f8050e0d0e014383458050e09e2014382828050e0a02014383468050e13da0143839a8050e0e22014383b28050e13fe014381ee8050e132e014385bc8050e187e014383a48050e074e014383d48050e0e76014381f68050e077a014383ec8050e16fa014381448050e051a014384908050e1a0e04668038c19e400e3067d0038c3abc00e301510038c281c00e3038b0038c158400e301ad0038c063c00e300ab0038c0f4c00e30c7f0038c1a2c00e305050038c1a1c00e305010038c1cdc00e3068d0038c1a2400e307110038c258400e30b9f0038c148400e301150038c2fa400e30d4d0038c24dc00e303e10038c0c4400e301c90038c0f5c00e308090038c0ca400e3007100a1c215c028703e500a1c03b4028707c100a1c24d402870c3f00a1c0b0419350071862b801c60622007181f0801c6071600718053801c609e200718388801c607e2007180cc801c6034a007180388050e13fe014381ee8050e028601eb82a1807ae141a01eb861f807ae173a01eb81d3807ae0fb201eb83d3807ae119a01eb813f807ae077a01eb8423807ae089601eb8490807ae03ca082080e4c14140393090d00e4c2ea40393019900e4c14fc13fd) (ReplayFast.packedGroup 3 0x1cd810a8073600e601cd832582582021f06790087c19f4021f07350087c25c4021f0eaf0087c2754021f06850087c0284021f068d0087c1a2c021f08b50087c0544021f0a070087c0e2c021f06870087c1cdc021f02110087c0f4c021f01ad0087c063c021f00ab0087c1404021f07110087c37e4021f02150087c2514021f09610087c33ac021f000d0087c2fa4021f09370087c3534021f03110087c0724021f03d7040440026013e000981d7800261d5e00098346800260d160009833c800260cfa0009805080026116a000980d680026026600098053800260e6e00098343800261b460009839a8002612e2000983888002607b600098726800260d0a00098087800260d0600098438800260442))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5610006c06b4001b018f0006c02ac001b05050006c1404001b09e90006c1c44001b09610006c2e7c001b0a670006c003403ab064b00eac0f8403ab0d4d00eac01cc03ab01c900eac215c03ab03e500eac03b403ab07c100eac24d403ab0c3f00eac0b04193501cd81e980736116a01cd80d6807360a0a01cd833e8073607ae01cd819780736121a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8b50006c33f4001b01510006c281c001b09c10006c0c44001b03c70006c1cd4001b09710006c2754001b06850006c0e2c001b06870006c1cdc001b02110006c0f4c001b) (ReplayFast.packedGroup 0 0x1b067d0006c0284001b068d0006c1a2c001b))))))
def a2 : List (Nat × Nat) := [(4,0x65f08f02840c205e02a013c082020), (6,0x6890e204781b80d506481f40c005a02a010404001f), (56,0x197c1aa0a104001f40c005902a010404001e), (79,0x32f82840bc054027810404001e), (80,0x6b10e20204082020), (135,0x65f07083500fa07902a010404001f), (143,0xd621c407e8384102041), (161,0x6b10e205042000ff07883701a00cd060027810007d03d01e40da06a033010403c01c), (226,0xfd07003601aa0cd064830014209e), (228,0xd6217c04001f40f2069033017008203b), (229,0xd621c40a081f00f005e02a013c082020), (230,0xd1211e08003c41c20dd05d828410007d03c81640a804101f00ec04001f), (231,0x17e04001fc0f205b02780f8076037), (233,0x1c40b803f41f40f406e033415c09104001c40dc05002080b8038018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13d002dc04d400b706ed002dc27fc00b700f5002dc362400b70833002dc010400b703a5002dc0f1400b703bd002dc016c022708170089c043c022709390089c044c0393009f00e4c078c18c10123830e8048e069a07da8089c0fa402270d3b0089c113c02270ba300e94043e189a071e8075c1a3401d7068b0075c028401d708b50075c05ec01d70abd0075c1d3c01d705c10075c1cd401d709710075c1a1c01d707370075c06ec01d70eb10075c1a1401d70c7f0075c0dcc01d702930075c063c01d708850075c140401d706890075c27b401d707110075c18a401d708370075c0ef401d7005b0075c015c01d703e70075c1bb401d703dd0075c21ec01d703ed0075c018401d707dd0075c191c01d70e270075c027c01d709390075c1f0c01d7071f0075c1d1401d702470075c08fc01d7022f0075c3a540c99009f835d8027e0d7a009f81a78399a00e700090039c003400e70eaf0039c1a3400e7068b0039c19e400e7067d0039c028400e708b50039c06b400e7017b0039c04cc00e700ab0039c1a2400e706870039c368c00e707350039c25c400e707110039c275400e702210039c1a1400e709450039c258400e70ce70039c31fc00e706970039c282c00e705b30039c383c00e7035d0039c33c400e701070039c2b8400e7084b0039c18d400e70bb90039c0f4c00e705210039c044c00e7075f0039c147400e703d70039c048c00e709370039c0ed400e708290039c027c00e703f10039c066400e700730075c069401d709df0075c03ac021f03e10087c0cfc021f03350087c18a4021f08370087c34ec021f0c350087c0ef4021f03e70087c095c0f8500eb81da803ae0cfa00eb839a803ae0e2200eb8707803ae19e200eb8344803ae06ba00eb82d9803ae141600eb863f803ae0d1a00eb8345803ae014200eb845a803ae02f600eb83f1803ae12be00eb82d1803ae0b5200eb86e5803ae01d6010f83148043e106e010f81de8043e00b6010f802c8043e07ce010f83228043e1ae6010f86ea8104201d7067d0075c1cd401d707110075c383c01d70cf10075c31fc01d7068d0075c1a2c01d700a10075c22d401d700ab0075c1a1c01d705010075c1cdc01d709eb0075c353401d709ff0075c050401d700eb0087c0f9c021f0d730087c3754021f05eb0087c3104021f08150087c1ca4021f09e30233403ae0d1a00eb8345803ae0cfa00eb8050803ae116a00eb807e803ae110a00eb8079803ae1b1200eb8634803ae09c200eb8273803ae0fa200eb8075822aa013f067d004fc0284013f068d004fc1a2c013f08b5004fc04cc013f0735004fc1c44013f0971004fc2754013f0685004fc1a1c013f01ad004fc0884013f0ce7004fc1a5c013f0e0f004fc33c4013f0107004fc212c013f03d3004fc1a24013f05b3004fc0d74013f0829004fc1474013f017b004fc03f4013f0885004fc1414013f09ed004fc1bfc013f06ed004fc1aac013f00f3004fc3624013f009f0087c215c021f08370087c0fac021f03e103f14027e09ce009f83468027e0d16009f80508027e116a009f80558027e0266009f839a8027e0e22009f84b88027e13aa009f83428027e0d0e009f80d68027e0442009f86738027e0d2e009f87078027e19e2009f80838027e1096009f83af8027e09c2009f863f8027e0e9e009f83448027e06ba009f82d98027e076a009f81438027e0a42009f85708027e1416009f80bd8027e0a02009f839b8027e13da009f80ac8027e13ba009f80a58027e0066009f84f28027e1a9a009f84fc8027e0d3a009f83e88027e077a009f802d8027e06ee009f80748027e18c2009f84338027e075e009f831b8027e075a009f804f8043e1172010f819f8043e18de07f6804fc2484013f0d13069d400361d5e000d8346800360d16000d833c800360cfa000d805080036116a000d80d6800360a0a000d839b800360d0e000d839a8003612e2000d84e080036001a009f83418027e13aa009f867e8027e0d0a009f80a88027e0422009f85038027e07a6009f804f8043e12c2010f80cd8043e17ce010f84868043e01da010f81eb8043e126a010f81858254a013f03d3004fc1584013f0679004fc19f4013f0735004fc25c4013f0eaf004fc2754013f0685004fc1a34013f068b004fc0284013f08b5004fc06b4013f018f004fc02ac013f0687004fc1404013f0737004fc2fa4013f0877004fc0454013f0d4d004fc0724013f0937004fc0f5c013f031104a9400361d5e000d8346800360d16000d833c800360cfa000d805080036116a000d80dd80036031e000d8282800360d0e000d8280800360e6e000d86d1800360e6a000d84b8800360e22000d81f98003619ae000d80e5800360d0a000d80c1800361a1a000d875880036039e000d85d580036033e000d850380036128a000d80b6800360726000d86e98003613fe000d82b180036159a000d84738003607a6000d849b80036062207be8004c3abc0013068d0004c1a2c001306790004c19f4001300a10004c22d4001301bb0004c1cdc001306870004c1cd4001309710004c027c001300090006c2704001b000d0087c1a0c021f01cb0087c335c021f06850087c073c021f091904b0400360cf2000d833e800361382000d8757800360d1a000d8345800360142000d845a80036031e000d8343800360a02000d839b800360d12000d839a8003612e2000d84ea8003619fa000d8342800360ac2000d80a8800360422000d8503800360716000d808780036039a000d800680756126e01d5808a8075611ce01d584b08075600c206468006c19f4001b07350006c25c4001b09d50006c1a14001b09c10006c0284001b068d0006c1a2c001b08b50006c33f4001b01510006c281c001b038b0006c1a1c001b07370006c0844001b03d30006c06b4001b018f0006c1414001b05010006c1a24001b07110006c0c44001b000d00eac191c03ab019b00eac2f9c03ab006100eac243403ab03e500eac03b403ab074900eac24d403ab03e100eac0b0403ab07c100eac326c187d) (ReplayFast.packedGroup 3 0x52d002dc14bc00b7052b002dc0f5400b7023b002dc24d400b70657002dc0ee400b70123002dc016c00c303e50030c155c00c307db0030c1b9400c305a70030c167c00c305a90030c0fac00c3061f0030c1d8c00c3083f0030c372c00c306e10030c018402270b710089c191c022700eb0089c343c022701f50089c07cc02270de10089c1104022704470089c07fc02270dd506ba403ae08a200eb8222803ae1c02044a802dc1a3400b705c1002dc19f400b70735002dc25c400b70687002dc1cdc00b7068b002dc028400b708b5002dc06ec00b70eb1002dc1a1400b70373002dc048c00b703b9002dc31fc00b7017b002dc03f400b70885002dc27b400b70711002dc2af400b700eb002dc0f8400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c1002dc1a2c00b7067d002dc028400b708b5002dc06ec00b7018f002dc05ec00b70133002dc02b400b70505002dc1a1c00b70501002dc1cdc00b70689002dc1cd400b70971002dc27b400b70711002dc3ac400b70107002dc1a1400b7084b002dc18d400b70ce3002dc360c00b70bbb002dc31fc00b70373002dc0f4c00b70119002dc0f5c00b7) (ReplayFast.packedGroup 0 0xb703ef002dc1a3400b7))))
def a3 : List (Nat × Nat) := [(4,0x32f847814205e02a013c082020), (6,0x32f82800c005e02a013c082020), (45,0xd121c408f03f41920a003c81c40c205e02a013c082020), (57,0x32f84780fa05e02a013c082020), (79,0xbf45d10e203f41e40e406682c0058028), (117,0x7101e40cd056028013002e0160078038018), (135,0x7f83c81c80be05802bc15408e), (145,0x1fa0fa072837019a0bc)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b0033c04cc00cf00fd0033c02ac00cf00090033c221400cf068b0033c13c400cf05010033c368c00cf00610033c1a5c00cf01510033c21ec00cf06830033c335c00cf09c10033c008c00cf01070033c320400cf0d910033c212400cf07610033c214c00cf09ff0033c049c00cf05530033c156400cf0c690033c362400cf00f50033c138c00cf05250033c22ac00cd006181f8801860cf20061833e801860e6a006184b8801861d5e00618343801860e6e006180dd80186007a0061834280186126a006180d68018602f6006180998018601fa00618055801860762006183458018609e200618282801860a0200618346801860d12006186d1801860e2200618505801860b66006181ae801861c2200618450801861382006183418018600520061800e801860046006180838018603320061801d80186034a0061841b80186106600618634801861ad2006181f080186077a0061802b8018600c2006f84ff801be027e006f8506801be126e006f81d3801be12be006f86d9801be12fa006f86e5801be044a006f8207801be1a26040c8030c221400c306870030c033c00c30d4d0030c362400c300f30030c003c00c304e70030c1f4400c300e90433400ee020e003b8442800ee0d0e003b8280800ee0d16003b833e800ee13da003b839a800ee1092003b84f0800ee0a42003b83af800ee0a3a003b84f2800ee0076006186c48018601e600618273801860fa2006180748219a007b0163001ec062c1075001180dd80046001200118757800460e6e00118345800460d0e001186d1800460cf20011833e800460e6a001184b88004600e600118008800f60d0a003d80b1800f61076003d841c800f60316003d80d0825820023067d0008c1cd4002309710008c0184002306830008c04040023017b0008c04cc002300fd0008c03bc002300ab0008c2214002306870008c1a2c002304f10008c1414002305010008c1cdc002309ed0008c1c4400230cd70008c2704002300290008c009c0023001d0008c008c002300a30008c1a5c002300dd0008c00f4002308490008c3204002301110008c03840023006f0008c21f4002300b90008c0534002301530008c1bb4002309ff0008c337c00230d890008c0614002304e30008c1544002300670008c209c002300bf0008c0044018708670061c1364018704e50061c2174018707310287402e6020200b980bd802e601fa00b98077802e613da00b9839a802e60c5200b9841b802e610b600b9841e802e600ae00b980b0802e60dda00b982a3802e6017200c382b18030e0d8600c385518030e153e00c384268030e09b600c382728030e0c8600f68037c038400df068d0037c1a2c00df09ed0037c1cd400df013d0037c04d400df06ed0037c27fc00df01a30037c053400df08dd0037c01bc11c1003d833e800f60d0e003d8080800f60e6a003d84b8800f600c2003d8341800f619ae003d84e0800f60e22003d8051800f60d2e003d806e800f6003a003d8014800f6031e003d807e800f601de003d8055800f6110a003d8345800f609e2003d8280800f60e6e003d84f6800f60262003d808d800f60ec2003d84b0800f6030e003d843d800f60f9a003d8376800f613fe003d80a3800f619be003d80a6800f601c6003d8634800f61b12003d8271800f60a4a003d8033800f61156003d8061800f6007a00ed8433803b609b200ed8272803b60c4e00ed83988143a01bb018f006ec04cc01bb0117006ec051401bb0849006ec1f3401bb011b006ec061c12c100a3863f8028e0d1a00a383448028e0b6600a3830c8028e06ba00a381c18028e12b200a3848b8028e140200a3863c8028e12aa00a3850b8028e1c0a00a382e98349200c301010030c06b400c3017b0030c04cc00c300ab0030c1a1c00c305010030c1cdc00c3068b0030c1cd400c309710030c27b400c307110030c0184014701510051c055c014709d30051c1a5c014709610051c3844014709c10051c0484014708490051c2784014705210051c058401470d4d041b401ce035a007380c7801ce015600738004801ce1d5e00738345801ce0a0a00738343801ce0a020073839b801ce0cf20073833e801ce0e6a007384b8801ce0e2200738503801ce00b600738030801ce1c1e0073834b801ce0ac2007380398028e01da00a384fa8028e121a00a380c28028e033600a383a48028e12c200a3843b8353200e706790039c19f400e70eaf0039c1a1c00e7068b0039c1cdc00e707350039c25c400e707110039c383c00e706970039c084400e703d30039c06b400e703b10039c2ea400e70da70039c0f5c00e701310039c037400e709c10039c24dc00e7031104a9401860376006180d6801860e6a006184b88018613da00618342801861326006182b2828da00b70679002dc19f400b70a07002dc06ec00b7018f002dc002400b703b1002dc3abc00b70687002dc140400b70737002dc1a2c00b70735002dc25c400b70711002dc1a0c00b70e5d002dc003400b70685002dc060c00b70d0d002dc073c00b7083b002dc067c00b70945002dc258400b7016d002dc27fc00b70563002dc2b3400b708e7002dc0f4c00b70111002dc24dc00b709c1002dc0c4400b70393002dc374c0f7d000d8346800360d12000d863f8003606e6000d857880036070a000d830f8003619de000d81b18003606a607d88004c3abc0013068d0004c1a2c001306790004c19f4001300a10004c22d4001300a30004c3abc0013068d0004c1a2c001306790004c19f4001300a10004c22d4001301bb0004c063c001301330004c1a1c001305010004c1cdc00130da30004c1cd4001309710004c0024001b000d002dc01cc00b70683002dc072c00b703ef002dc2ecc00b70937002dc016c00c30a070030c0184022709350089c03fc022706350089c046c19c5006181f78018607b600618346801860d0e0061839a8018612e2006183888018600c2011383428044e1a1a011381248044e07e20113830f8044e064a09108030c1a3400c30af10030c0c9419c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6f8083801be004e006f8033801be0e6a006f84b8801be0d0e006f839b801be0376006f84b0801be007a006f8342801be128a006f8008801be126a006f80d6801be031e006f80bd801be0266006f807e801be015a006f81d8801be110a006f8345801be0a0a006f8344801be13da006f8037802e60d0600b980a8802e618ee00b984ee802e613c200b9834b802e607d600b9841b802e6106600b986b4802e6026200b982d9802e606ba00b981f0802e6077a00b9802b802e60fc600b98039802e6126e00b98063802e6170600b9846d802e61b1200b98007802e609ce00b982ae802e610ce00b9832b802e6002608ae8039c1a2400e7035d0039c16cc00e70a0b0039c008c00e7001d0039c009c00e700290039c0ec400e7068d0039c257c00e70db30039c0c6c00e70dcb0039c089400e700eb0039c101c00e703790689401be1d5e006f8343801be0a02006f8346801be0d12006f833c801be0cfa006f839a801be12e2006f84f6801be0e22006f82e0801be1142006f81b9801be0d2e006f8640801be1b22006f8424801be0f9a006f8318801be07ae006f80a2801be07d6006f8091801be126e006f83ed801be162a006f81f2801be069e006f8419801be077a006f802b801be013e006f8490801be01d6006f849c801be0b5e006f80f2835aa00cf06790033c19f400cf07350033c25c400cf0eaf0033c1a1c00cf07370033c06ec00cf09610033c00f400cf06850033c251400cf00110033c063c00cf) (ReplayFast.packedGroup 1 0x6f829a801be0cf2006f833e801be0e22006f8004801be0046006f8757801be003a006f8014801be1c4e))))
def a4 : List (Nat × Nat) := [(4,0xcbe05e02a013c082020), (6,0x1c407f83f41e40f1), (8,0x32f850410005e02a013c09a041), (29,0x6890e205f02c014e09b02000fa07103701a80c205e02e01680ae04f026010403c010), (30,0x17e04001fc0e205e02b813c07c037), (45,0x65f0a082000f807002f015009e041), (48,0x197c2820f906b02000f607103701780b40570278130082021), (51,0x32f850410007b03b01c40dc05e02d015009e041), (55,0x197c28208003b01c40dc06b03301840bc05a02a013c08202e), (57,0xe203fc1f20f207403641ac0cd06482c00c204101700b0050021), (81,0x3880ff07e83e41e40e0)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68d0003c19f4000f07350003c25c4000f09ed0003c2584000f003d0003c1a14000f00070009c1bb400270013001dc1a0c007708a1001dc1a5c00770187043d4004e0cf20013833e8004e0e6a001384f68004e000e001383768004e02c2001380bd8004e13ba00138009800ee00b2003b80a0821d200270013001dc19e40077067d001dc1cd400770971001dc3abc00770687001dc1cdc007701bb001dc25840077003d001dc1a14007709ed001dc001c007706ed001dc1a2c007701ad001dc1bfc007703f1001dc31fc007703e7001dc054400770697001dc35cc00770689001dc0d74007705b3001dc282c00770009001dc003c007709c1001dc0584007709e1001dc04c400770565001dc277400770107001dc008c00770027001dc004400770935001dc05ec007700df001dc13c400770505001dc1404007709eb001dc1c4400770067001dc2aec00770629001dc0ef40077003b0030c24dc00c300c70030c218c00c308650030c236c00c300610039c151c00e700b10039c137c00e70ae303614004e0cf20013833e8004e0e6a001384b88004e1d5e001383438004e0e6e001380dd8004e12c20013801e8004e0d0a001384f68004e000e001383768004e0d16001380d68004e0dfe001381f88004e18fe001381f38004e02a20013834b8004e1ae6001383448004e06ba001382d98004e1416001380048004e001e001384e08004e02c2001384f08004e0262001381eb8004e13ba001380af8004e02ce001380838004e003a001380148004e00220013849a8004e02f60013807e8004e01be001380528004e110a001382808004e0e220013802f8004e0a460013802e8004e002600738033801ce157600738314801ce00c2007381de801ce0fa20073801d801ce01ee0073849b801ce10c600738432801ce01620073826e835f200cf0eaf0033c1a2400cf035d0033c16cc00cf0a0b0033c007400cf00290033c1a1c00cf068b0033c13c400cf05050033c140400cf06790033c19f400cf07110033c0f8400cf013f0033c283400cf09370033c0e9c00cf095f0033c375400cf0da50033c278c08210061826c8018609b600618757801860d120061833c801860cfa0061839a8018612e2006180a8801860d2e006181ae801860b6600618505801860aca006180078018613820061801180186004e006180148018602f60061806f801860d0e006183458018609e200618282801860a02006183888018615760061831480186077a0061801d80186126e006184318018610ca006182a38018610a20061855281b0a00bb0059002ec050411e1001387578004e0d120013833c8004e0cfa0013839a8004e12e2001380a88004e0d2e001381ae8004e0b66001385058004e0aca001380078004e1382001380118004e004e001380bd8004e01be001383438004e0d16001382788004e0a0a001382808004e0e2200138009801761576005d831480176077a005d801d80176126e005d8431801760a8e005d805880176154206c2801dc008c00770029001dc36cc00770dd5001dc25e40077095f001dc0cfc0815001387578004e0d12001381ae8004e0b66001385058004e00460013800e8004e004e001380148004e0762001383438004e0d16001382788004e0a0a001382808004e0d1a0013833c8004e0cfa001383888004e07c20013809f8004e141a0013849b8004e1542001384af8004e073a001386ea8004e1b4a001382088004e1cd204088003c19e4000f067d0003c3abc000f07350003c25c4000f06870003c1cdc000f01bb0003c2584000f003d0003c1a14000f000f0003c2704000f01070003c0024000f00230003c0074000f00290003c2514000f00110003c24d4000f01ad0003c05ec000f01330003c03f4000f00df0003c02b4000f08850003c1a2c000f05050003c1a34000f06890003c368c000f09ed0003c1c44000f00070009c0fb4002701870009c06340027051f0009c148c002706970009c212400270d890009c03cc002705b30009c2284002700610009c139c002706830009c1bfc00270c770009c2774002709ff0009c0fac0027062d0009c20dc00270c690009c35a40027055d0009c0ef4002700570009c0f84002706570009c1f8c002708af0009c01cc002700c10009c004c00770937001dc219c007704d7001dc137400770861001dc1cc40a19000f839a8003e12e2000f83888003e19ae000f87088003e0d06000f80a881a5a000f06790003c19f4000f07350003c25c4000f0eaf0003c1a1c000f07370003c06ec000f09610003c00f4000f06850003c2514000f00110003c24d4000f01ad0003c04cc000f00fd0003c02ac000f00090003c0ec4000f08850003c1a34000f06890003c27ac000f09e90003c1c44000f00290003c0074000f00230003c041c000f00070007c14e4001f00cf0007c3624001f00f30007c0f24001f04e70007c1f44001f01290007c019c001f01510007c00ec001f06970007c0f5c001f01310007c282c001f05b30007c0d74001f08db0007c0174001f000f005cc237c017306c7005cc0f8401730139005cc04dc0173039d005cc24dc0173095f005cc372c01730ab7005cc369401730411005cc39a408110067839a8019e12e2006783418019e10a6006784508019e190208488003c19e4000f067d0003c1cd4000f09710003c3abc000f068b0003c1a34000f06870003c1404000f018f0003c06b4000f00110003c24d4000f07370003c06ec000f09610003c00f4000f06850003c019c000f006f0003c001c13fd006f843d801be0dfe006f834b801be114206828003c041c000f00090003c008c000f001d0003c019c000f06790003c19f4000f09610003c0044000f01330003c03f4000f00ad0003c02a4000f0eaf0003c2214000f068b0003c1414000f07370003c1a1c000f0da30003c27b4000f07350003c14d4000f006f0003c014c000f0c690003c2f3c000f00450003c001c017309dd005cc155401730657005cc3624017308af005cc147401730125005cc214c1091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6782d78019e03c6006786148019e1a3200ea8030c008c00c3001d0030c009c00c300290030c0ec400c3003b0030c16bc00c30d3f0030c369400c3097d0200400ee138a003b8333800ee0806003b8542800ee1526040a8009c1a34002703730009c31fc002707dd0009c389c002703e90009c1a24002703bd0009c015c0027009f0009c24e40027003b0009c2714002700130030c199c00c300610033c100c00cf0a850033c2a4c0815006183468018615060061864e8018604660412801dc1a2400770e15001dc0c2400770921001dc1c841c95001381de8004e0caa001380878004e04ae0db08003c19e4000f00110003c24d4000f01bb0003c063c000f0eaf0003c1a1c000f05010003c1cdc000f) (ReplayFast.packedGroup 2 0x30c05ec00c3087d0030c041c00c300230030c007400c300270030c1a3400c305c10030c0ec400c306870030c1a2c00c304f10030c141400c305010030c1a2400c30c870030c21d400c306c30030c055400c303a70030c018400cf0c0f0033c1cac00cf00670039c2a1400e70e7102214019e0d12))))
def a5 : List (Nat × Nat) := [(3,0x65f0a082000e205e02d015009e041), (7,0x6b10e205041fe0e104001c40a8041), (9,0x7101fe0fd07b03c81dc0e4066832414007102080c405c02800f0070030010), (29,0xc905b82a012002800f0070030010), (46,0x4a00e206502080e0052026), (48,0x7102820fd079036019a0c906002000e807103401940c204f02080c0050021), (55,0x76b0be05e01fe0cd05d82000f40760388194076038)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5847c803d6059200f58074803d60cee00f586ea803d6085600f5833d803d61bca00f586cf803d61d0200f5836f803d607ce00f5820e803d60d8200f5835b803d6161a00f5836e803d602ee0ca48077c23d401df0a1b0077c0fec01df03f90077c0a9401df00ef007ac008401eb0423007ac188401eb0425007ac194401eb02c9007ac30fc01eb0dd506f2403be054a00ef823f803be0ed600ef8310803be1baa00ef8241803be0ca200ef861f83792003700ef000dc006c01eb00210543403be151e00ef800c82a5201db08350076c1bcc01db01090212403ae026e00eb8081820d201d308f50074c0fe401d303fb0074c0b2401d306510074c286c01d305b70074c0e2401d305c707424039e000a00e780178213a01c703890071c270401c7067d0071c19e401c706b90071c19bc01c7066b0071c1a2c01c7092b0071c2dac01c70c9f0071c130c01c704a30071c0a941cfd00e182db80386071200e181ad80386062a07e0806fc1bf401bf009d006fc142c098900dd80c4828fa01a305b9069f4033e030a00cf80c78033e015600cf82808033e0eb200cf82788033e17a200cf85678033e17da00cf80198033e1ae200cf81d48033e08ca00cf82578033e091600cf825d8033e07a600cf82dc81b5201930d430064c2a540193001f0546403161bf200c586e58031606f2079c8061c16c40187058f03ab403060b020e4e805fc31bc017f0723005fc15fc0f6d00b9855f802e6022200b980c8821220163032b0058c08940c49006783368019e127a00678712824e200b701dd002dc2e140f65001383d38004e0f56001381a3830fa000f00090003c0ec4000f0eaf0003c1cdc000f068b0003c1a1c000f06790003c19f4000f07350003c25c4000f07110003c06b4000f01bb0003c0044000f09350003c001c00270a070009c016c002700130033c1a5c00cf02110033c158400cf03d30033c011c00cf06850033c017c00cf09c10033c2b0419cd005f81858017e12a6005f81c58017e063e005f86fc81eb2008f0183046c4004e0d16001382828004e0e6e001383438004e0e6a001384b88004e13da001383888004e1c1e001383428004e13260013846c8004e032e001382b28004e03160013842a8004e12c2001381eb8004e07aa0013808e8004e1382001381858004e072e001386e881efa000f00110003c06ec000f01ad0003c05ec000f01330003c03f4000f00df0003c02b4000f00a50003c0024000f0eaf0003c2214000f068b0003c1414000f07370003c1a24000f06870003c19e4000f067d0003c1cd4000f09710003c27b4000f00070009c0184002706850009c003c002709c10009c00a4002700270009c0074002700230009c041c002700130023c1a0c008f01510023c066c008f0ac10023c0474008f0ac30023c1a5c008f06ff0023c13fc008f03eb0023c2124008f09570023c2784008f01590023c282c008f05b30023c0d74008f06ed0023c27ec008f03d30023c1f8c008f03e10023c21f4008f005f0023c24dc008f0b830023c0324008f0d890023c039c008f05310023c195c008f08ad0023c0314008f00470033c219c00cf04d70033c137400cf085f0033c1cc40a19005f819f800ea002706790009c19f400270eaf0009c1cd4002709710009c1a2c002707370009c06ec002700070009c0184002706850009c003c002709c10009c041c002700090009c008c0027001d0009c009c002700290009c0044002709350009c05ec002703b10009c1a1c002705010009c1a3400270da30009c27b4002705c10009c2284002703730009c017c002706970009c1bb4002700b10009c24dc002700130033c019c0173087d005cc068c0173013504ff402c6031e00b180bd802c6026600b1808b802c6028a00b18564802c6109200b1841b802c607d600b181eb802c607ca07da8033c19f400cf07350033c25c400cf068d0033c1a2c00cf07370033c06ec00cf00610033c1a1400cf08a10033c1a5c00cf01070033c05ec00cf09ed0033c1bb400cf0d910033c0dcc00cf05c10033c1c4400cf00230033c007400cf00290033c389c00cf00270033c31fc00cf01330033c03f400cf00ad0033c0ec400cf08850033c141400cf00130033c21f400cf0c690033c0f8400cf01350033c27fc00cf00e50033c011400cf014f0033c362400cf03c50033c019c016306570058c14bc1091006783a78019e0d1a006781e98019e02620067846e8019e075a0067840b8019e052600678033802c603c600b186f1802c603ca00b181298101200cf068d0033c1a2400cf09210033c00ec00cf0253071e4004e078e0013833e8004e0e6a001384f68004e0dda001384b88004e0d1a001383458004e0e6e001380dd8004e00c2001383428004e11420013834b8004e020e001380bd8004e110a001382828004e0e22001380338004e026a001384fc8004e00ae00128033c144400cf00fd0033c02b400cf067d0033c27fc00cf091b0033c039400cf0d890033c03d400cf04e30033c219c00cf00d103214004e1b22001387138004e18fe001381f48004e0d1a001383448004e0d0e0013841b8004e0c72001381f28004e077a001380338004e00e60013804f8004e002600b1849c802c606c600b1813e802c6186a00b1812b81f0a00e705c10039c2a6400e706bb0039c248400e709390039c165c00e7024f03c24019e1c4e006783448019e00ce007382f7801ce0be20073854c801ce101a00738490801ce1c2a003a8033c027c00cf0c4d049c4018602c6006180d0820e200bf03dd002fc063c00bf017b002fc029400bf03b1002fc3abc00bf0687002fc140400bf068d002fc1a2400bf0da3002fc19e400bf067d002fc1cd400bf0971002fc1c4400bf000f002fc228400bf09c1002fc1a5c00bf0029002fc009c00bf001d002fc008c00bf087b002fc04f400bf0563002fc389c00bf03ed002fc017c00c3087d0030c210400c30ac90030c017400c303d30030c24dc00c300610033c0ef400cf00570033c004c00cf009f0033c31341271) (ReplayFast.packedGroup 3 0xd490077c03bc01eb00f5007bc008401ef047f007bc1dac01ef0489007bc315401ef046b007bc121c01ef0621007bc02cc01ef00b5007bc375401ef0693007bc19ac01ef0c43007bc120c01ef066f007bc2ab401ef0651007bc03a401ef0673007bc263401ef0de5007bc367c01ef0e81007bc122c01ef0677007bc0f9c01ef0475007bc11dc01ef067b007bc1b7c01ef06b7007bc329401ef017706bb403d611ea00f5850d803d607f600f581fc803d61b4600f5833a803d6054a00f586a4803d6082a00f58214803d6084e00f581ff803d618c200f58211803d6188600f58349803d60cd600f58310803d6016600f5805a803d6020600f58334803d60cde00f58212803d61bb200f58339803d60ca2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef82dd803be076200ef8077803d60eea00f58327803d60c8200f58163803d6063600f586ea803d6163a00f586f2803d6186a00f586bd803d61bea00f58307803d60f8e00f583ce803d606b600f586e5803d60fbe00f5873c803d6041200f580ed8234a01df08f50077c286c01df03fb0077c0fe401df02a50077c026c01df008d0077c026401df) (ReplayFast.packedGroup 0 0x3be11ea00ef850d803be07f600ef81fc803be054a00ef81c4803be0192))))
def a6 : List (Nat × Nat) := [(3,0x197c28208002f015009e041), (9,0x8003fc1e40f1074034019a0b0), (13,0xba409e04e0240082021), (35,0xbf01fc0fa07902f0104076037), (45,0x3880d006482c014009f0488230112041), (47,0x3fc1e40f1070836019a0a0), (48,0x17e04001fc0e205e02d813c07c03b), (51,0xba61c4078824405c02c), (57,0x17441fa0ec07283341920bb05800b8058028), (88,0x3fc1b60be05d828013e096), (92,0x1f008003e81e40c205e02e015c0a0037), (95,0x6b03401600a004f026012e091), (96,0x3601700a004c825011e08d), (97,0x1b00d505b8280132096), (98,0x10007f83d81e40e106b035017c0bb), (100,0xba409c04c0240082021), (103,0x7142820fc07002000f2067030010407c03b01b8078038018), (104,0x1b00c90548280132094), (110,0x17e04001fc0fa06e03380f8076037), (111,0x5001f80e006002e810006002080f8070030), (112,0x1fe0f9074035c1920c1), (113,0xff07c83b81c00c105d018007401e), (115,0x12e037019c09e03e01800bc052011), (116,0x3fc1fa0f9066830417c041), (117,0xb802000e206e033813c092030), (118,0x5c01c00cc04802000e206e034018009e030), (119,0x17481fe0f9070030413e09c0480180082021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb7007bc1e5401ef0209073c403be11ea00ef850d803be1baa00ef8152803be1bca00ef861f803be07ce00ef86cf803be07b600ef86a4803be07f200ef81fd803be07fa00ef8077803de073a00f7847c803de176a00f783c4803de13d200f7860f803de140e00f78415803de020e00f781d2803de172200f785bf82ffa01df08f50077c286c01df0dd50077c0fec01df02a50077c0e2401df0df10077c172c01df079b0077c1e5401df00e90077c08241cf10069862a801a60cd600698337801a6054a006981c4801a60b6e006985af801a60cea00698338801a607f6006981fc801a60c360069845d801a60baa006982c7801a6059600698166801a6058e006983bc801a60ede006983f2801a6114a00698614801a61856006983d1801a61be2006981f0801a6186a006983c5801a607da006983b4801a6112e006986a7801a6073e006981a8801a604e200698696801a60caa00698422801a60d72006984e5801a600d20bd08071c368c01c706750071c19c401c7066d0071c23d401c70a1b0071c0fec01c703f90071c0a9401c7009b0071c023401c7008f0071c026401c705b70071c0e2401c703af0071c0ec401c700ef0071c2d7c01c700f70071c007c01c701090071c270401c701010071c34a401c70b6b0071c186c01c708bb0071c175401c7058f0071c0b2c01c702cd0071c0b1c01c707790071c2a0401c706730071c1dbc01c707e50071c29ec01c70c290071c30ac01c70df10071c0f8401c703a90071c19bc01c70c350071c1e2c01c703ed0071c225c01c709310071c24cc01c703510071c09c401c70d2d0071c195401c704ef0071c038c02230b430088c13c414b1010180848040611ea0101850d8040607f6010181fc80406054a010182db804060712010186ea80406020201118327804460cb6011182fc804460bee011181678044618e2011183ea804461c0a01118698804461be2011183cd804460f2a01118104839e2020308f50080c286c02030dd50080c0424020302a50080c0e24020305b70080c2d7c020303fb0080c0fe402030d490080c379402030d9f0080c0f9c02030c3f0080c0404022303cb0088c1904022308f90088c03a402230b910088c35d40223079b0088c1e5402230e790088c082402230a8b0088c114c022304550088c11840223045d0088c1194022304590088c02d4022301030088c2d84160d0101847a804061436010186ea80406054a010186f280406187e010181f3804061d02010186cf8040602120101807b804060712010182db8040616be010186a48040602220101821a804061516010182298040608ae010182318040608be0101822a8040608c20101839c8040619c2010180808044e16c20bfe8088c23d402230a1b0088c3754022303fb0088c0a94022305b70088c0e24022301110089c1dd402270e9f0089c078402270d1b0089c37c402270dcb0089c1c540227022303ca4044611ea0111850d804461baa01118152804461bca0111861f8044607ce01118740804461b3e011184e0804460712011182db8044616be011186a48044607f2011181fd8044607fa011185ea804460b96011183c4804460ce6011182b980446117a0111841580446117e0111833780446124e011185a180446074a011185c8804461cf601118498804461266011184278044600020111839380446009a0b568084c0a94021303890084c16dc02130b5f0084c23d402130a1b0084c0fec02130da30084c19d402130d490084c30cc02130e3f0084c37e402130d6d0084c042402230e2f0088c367c022305cb0088c3a04022303e70088c30fc022301110089c0c641179011181fd804460b96011182ba80446073a01118338804460cda0111862c804460cd60111835e804460cde01118360804460d7e011183398044601fa011185ea804460e6a011184f48044613d6011184f680446140e01118621804460d5e011186ed8044616c2011184278044602ee011184778044608b60111808181b8a021308f50084c286c02130c330084c37e402130e3f0084c0a94021303890084c16dc02130b5f0084c0fec021303f90084c2efc0213065b0084c17e4021305fb0084c0b3c02130c710084c0d74021303190084c374402130df10084c221c02130d750084c1e6c021307950084c29dc021308890084c088c021305ab0084c15e4021307830084c0ae40f6100f78152803de071200f782db803de16be00f786d1803de0cea00f78338803de0cda00f7847a803de143600f781fd803de07f200f7862a803de0d7a00f7807b8042618660109871f804261bf20109808480446177e0111832d804460bf2011182fd80446059e011186388044606ba0111818c804461ba2011186f880446110e011186ba804460f36011183ca8044614ee01118444804460446011182d5804460af2011183c180446057207b08084c38fc02130c550084c19ac0213066f0084c19cc021303890084c30cc02130df90084c35b402130bd50084c27a4021306710084c19b4021309eb0084c310c021306b10084c376c021309ed0084c1cd4021302a50084c16dc02130b5f0084c1af4021303fb0084c352402130e2f0084c367c021305cb0084c3a0402130b810084c0f9c021306bf0084c0e74021305750084c1b0402130cf10084c2d84021300fd0084c213c021301770084c23bc0213047b0084c040c0dc500fd81da803f6181a09ca807bc315401ef066b007bc19bc01ef0673007bc19dc01ef067b007bc1b7c01ef02a5007bc352401ef09c1007bc1dac01ef0489007bc11ac01ef06b7007bc2ed401ef0c9f007bc2f0401ef0bc9007bc375401ef0693007bc310c01ef0de5007bc367c01ef0e81007bc2ab401ef03e7007bc30fc01ef0475007bc11dc01ef0487007bc1b7401ef0ca5007bc05dc196900f58014803d600460a948077c23d401df0a1b0077c0fec01df03890077c032401df05bb0077c0ec401df00ef007ac30cc01eb0df9007ac0c6401eb0aeb007ac1eb401eb065b007ac22f401eb05cb007ac362c1641) (ReplayFast.packedGroup 3 0x64f0077c194401df03fb0077c0fe401df0ce10077c02d408f500e381d88038e071200e382db8038e1b4600e3847a8038e012a00e3804c8038e011a00e3804d8038e054a00e3833a8038e07f200e381fd8038e143600e383388038e0cda00e38071803be004600ef8690803be01ea00ef862a803be16be00ef8335803be0d7a00ef8034803be1baa00ef8077803de0cb600f782fc803de0bee00f78167803de1c0a00f78698803de1be200f783cd803de0f2a00f78104839e201df08f50077c286c01df0dd50077c19bc01df06730077c368c01df06750077c0a9401df03890077c3a0401df0de50077c367c01df06c10077c1afc01df00ef007bc1dd401ef031b007bc078401ef0d7b007bc37c401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf78335803de0cde00f78339803de0bde00f781ee803de0bea00f782fd803de059e00f7864f803de198200f7839a803de13d200f784f5803de13da00f781e1803de055e00f78155803de056200f78621803de0d8200f7835c803de0d7e00f78358803de0a0200f7863a803de1bb600f78077803de16c200f78645803de077a00f78594834e201df) (ReplayFast.packedGroup 0 0x3de0cea00f78348803de07f600f781fc803de18aa))))
def a7 : List (Nat × Nat) := [(52,0x32f07141fe0f907903541820a004f827013209101f00e006001c), (113,0x3fc1f20c104f8270082021), (119,0x1c50728270038005), (122,0xba409c0480184082021), (123,0x65e2e907141fe0f207283501800b8050027c138099040013c08201c), (126,0x31b17441c80d406603141820ae052024406e027)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109862a804260cd601098337804260ce6010981ed8042607de010985ea804260e6a010984f48042613d6010984f680426140e010984b8804260d0a0109807f804260212010b82e68042e0b9e010b81e78042e0baa010b82c78042e0596010b83b88042e0226010b83b48042e0f46010b86158042e162e010b81cf8042e1b92010b815e8042e056e010b83808042e022e010b8085804761ca6011d81e6804761696011d80df8047602e6011d84a7829aa02170c550085c0e8c02170df30085c1af402170d4f0085c056402170af70085c2c24021701490085c042c08f5011783c48045e0e260117846281e5202130c550084c19ac0213066f0084c19cc02130a0b0084c2f5402130a070084c03fc021309e90084c3abc021306750084c19c40213066d0084c27ac02130c430084c1ac402130ddb0084c192402130df10084c16ec02130a1b0084c0fec021305cb0084c17bc021305f10084c17d4021305f90084c03bc02130cd10084c0af4021302b70084c330402130d2f0084c1e24021306530084c1edc021307b30084c392c0213039f0084c077c021301d70084c1afc021309cb0084c1aec02130df30084c2d84021309cf0084c012c13ed00ff85ea803fe0e6a00ff84b8803fe0d0a00ff826a803fe13da00ff81fd803fe185a00ff83748172a009306490024c37c4009305bb0024c282c00930eaf0024c19d400930a1b0024c0fec00930c550024c19ac0093066f0024c19cc009302710024c0e64009301190024c046c00930bd50024c1cd4009309710024c1a1400930049007fc34ac01ff00ff0084c0f9c021301710084c1cfc021306bf0084c172c021301110084c0a8402130dfd0084c1954021307790084c075c02130603044b4012602360049808c801260b7600498505801261d5e0049833a801260ce20049850d8012607f60049862a80126060e004986318012611aa00498715801260f6e0049867a801260d7a004982e5801260212004981d180126073e004981f2801260ed2004983bc801261a9e004985a98012607c2004980248211201ff0c55007fc19ac01ff066f007fc19cc01ff0bd5007fc27a401ff0eaf007fc19d401ff0671007fc19b401ff09eb007fc310c01ff06b1007fc376c01ff0735007fc25c401ff0c27007fc1ae401ff04f1007fc192401ff0d2f007fc04ac01ff00ff008bc1afc022f02a1008bc0afc022f05c7008bc1a0c022f0663008bc065c022f01b7008bc06e4022f0907008bc01d4022f03ad008bc0ee4022f0799008bc1f14022f03a9008bc0ed415bd00ff8095803fe022e00ff823d803fe0e7200fe808bc0fec022f03f9008bc02cc022d011b82dd8046e06760bf4808cc0c3c1bcd011784f68045e0e6a011781dd8045e07f6011781fc8045e015e0117805a8045e1b8a011785b08045e036a098e807fc27b401ff0735007fc0eec01ff03fb007fc0fe401ff0ce1007fc02dc01ff00ff008bc2d84022f0bb7008bc03ec131d00858505802161d5e0085833a802160ce200858336802161a42008582dd8021618fa008581fd8021607f2008580118021618aa00858335802160cde00858339802160056008581d8802160eea0085847c8021616ee008582b9802160ae20085816680216059e008582ba80216176a00858360802160e6a008584f68021612e2008580428045e1a56011783488045e011a011780718045e0d0a0117808b8046604e2011986b0804660732011983d8804660d7601198613804661722011985bf8046603f201198693804660d720119836d804660d7e0119860881af2022f0c1f008bc27a4022f039d008bc19c4022f066b008bc0f6c022f0789008bc281c022f0703008bc20ac022f0107008bc058c022f0263008bc09a4022f03a5008bc2e44022f0b7f008bc1afc022f0bff035e4021600460085862a802160cd600858337802160ce60085850580216176a008584f4802161d5e0085833a802160ce2008583368021613d600858621802160d62008586ed8021607620085863e802161a42008585bb802160d8200858280802161436008581fd802160b760085845e802161c0a0085860f8021613da0085839a8021607f200858166802160ae2008582b980216073a008580158021603f600858415802160f62008581e680216060e008581de80216140e0085808c80216010a011781368045e04c2011781338045e0d1e0117835f8045e19860117835e8045e16c2011782838045e17d6011782a282982010b03b10042c008c010b0c550042c19ac010b066f0042c282c010b0a1b0042c3abc010b06750042c19c4010b066d0042c31f4010b03f90042c0fec010b02cd0042c3484010b0b770042c1b04010b05bb0042c22f4010b0e050042c07ec010b01190042c19cc010b0bb50042c20ac010b03070042c281c010b03cd0042c15cc010b05710042c1ec4010b09e90042c27ac010b0c430042c1ac4010b0ddb0042c1cd4010b09710042c23dc010b03a90042c27b4010b08f90042c1dd4010b039d0042c00ac010b06bb0042c0214022f00e3008bc0ad4022f0263008bc09a4022f0685008bc2ba4022f06bf008bc272c022f06bd008bc0594022f0225008bc17b4022f05e9008bc1ae4022f077d008bc29240d05008581de802161d5e0085833a8021618aa00858335802160d8200858280802160ce20085834780216010a0117835f8045e04be0117835e8045e0a0e0117808b8046e160206ec808cc0f0c02330081008cc2ba402330225035c4045e0a0e0117850c8045e1106047a8042c1404010b0085008bc2d84022f0167008bc00b4022f09f7008bc02a4022f006d008bc358c022f04f500324044e0baa011382c7830a2022305cb0088c1ccc022305d503d14042603be01098417804261b5201098730804260e66010982ea81e8a020303bb0080c3abc020306750080c19c40203066b0080c19bc020306730080c0ef402030d390080c014c0203004f0080c20bc020301df0080c1af4020307b10080c1edc020301ed0080c38ec020303070080c281c17a9) (ReplayFast.packedGroup 3 0xa070018c33c40063046d0018c29fc00630bc10018c2f2400630ba50018c274400630a6b0018c1c5c006301b10018c00c4022f09cf008bc210c022f03b303c34042e18aa010b87578042e0cea010b83388042e0d76010b815b8042e057a010b83358042e0cde010b83398042e0216011784d98045e1426011780a48045e02e6011783e78045e108a011781da8045e1396011786a78045e04a207c48085c0fec021703f90085c1cd4021709ed0085c25c4021706850085c1c0402170b4b0085c06fc021701730085c05fc0217094f0085c3684021705170085c1464021700af0085c21240217012b023e404260092010986f8804260b7601098505804261d5e0109833a804260ce2010981fd8042607f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10b83358042e0cde010b83398042e0cee010b833d8042e0922010b85038042e091e010b82428042e1792010b8349831ca006303a10018c315400630eaf0018c19d4006306710018c1aec006302bb0018c0af40063066d0018c19ac0063066f0018c19cc006306770018c19ec006306df0018c26640063010b0018c1244006304390018c38340063) (ReplayFast.packedGroup 0 0x42e18aa))))
def a8 : List (Nat × Nat) := [(24,0x7142020fe07e03c01d80ce064030415009c047023011608003c01b80c2050026010407c03801b80c0038008), (36,0x3f81f20f1060828013e09c04c8244108080030810407c03c01c00dc06001c), (66,0x3e41380910428184082021), (127,0x32e87141fc0cc06402100e206f), (128,0xba21c50678280132091047010406202f), (132,0x7f03e41980c8060828013e09c04c8244108080030810407c03c01c00dc06001c), (133,0x1c507f03c81e00ce04e01c00de01c), (136,0xe4066032018a0b80500264110084), (137,0x35418a0b80548280132091), (140,0x3c419a0b0050026412208e), (141,0x4001f20f10648280132091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5835d80356076a00d5859d8035611e600d584bb80356008600d5835e803560d3600d586ed8035613d200d585ea8035603e20e5e8024c2a0400930dcd0024c16ec00930a0b0024c372c00930e050024c384c00930dab0024c36dc009309c90024c166c009302d30024c077c00930899067b400c6141600318757800c60cea00318338800c60cda0031863e800c6010a003186f8800c61a42003182dd800c6143600318011800c618aa00318335800c6003a00318013800c60056003181ed800c607620031804a800c6013200318047800c6011a00318071800c600620049836080126053a0049863380126165e00498540801261c26004986fd801260b3602848018c37c4006305bb0018c3154006306490018c00c40093031b0024c3a7c009301e10024c2fbc00930db70024c082400930dc90024c012401ab02bd006ac2fd401ab07e5006ac0cd4113900498505801261d5e0049833a801260ce2004982dd801260636004980f0801260f46004982d28012616ca0049835d801260b36004982d0801261b6e004981d4801261436004981fd8012607f200498163801261b96004985f7801260c9200498335801260cde00498384801260f6e004981d1801261be6004982c2801261a360049816c801260d7a0049815b801260fc6004985958012607da0049844e8012616720049835c80126159e0049835f8012600d608a88018c37c400630a0b0018c286c006303fb0018c0fe4006301090018c0b24006300310024c3304009303030024c0ad41bcd00318024800c6021200318018803561be200d582dd80356141600d58757803560cea00d58338803560cda00d5850d8035618aa00d58335803560cde00d58339803560cee00d5833d803560dbe00d584cc8035607de00d580858035601aa010d8248804360872010d870680436140e010d867880436091e010d8350804360902010d8242804361782010d85e480436174a010d84e8804360d26010d834f80436021a011d81318047604d2011d8092804760d7e011d835e804760096011d85b0829ba021b0df10086c0fec021b06730086c19dc021b067b0086c379c021b082d0086c309c021b02f10086c0bb4021b02e90086c1ae4021b07b10086c2f64021b04f10086c065c021b0b510086c075c021b01b90086c3724021b0b450086c241c021b03b90086c0eb40fe100d5850580356143600d58085803560ca200d581e5803560b7600d58757803560cea00d583388035607f600d5862a803560cd600d58337803560ce600d5833b803560cf600d5808680356178200d585e480356174a00d584d9803560d6600d585e38035601aa011d8342804760926011d863280476023a012780b98049e02ee012780928049e1bce012786138049e05e20127835c8049e0f62012786498049e073e012780ef8049e0d7e0127835d8049e0542012785af8049e1a9e012780a482112024b06710092c19ac024b02630092c09a4024b026d0092c1afc024b06bb0092c353c15a9012185058048607f2012181fd80486059201218328804861436012182e3804860c32012183a8804861aaa01218702804861cfa0121818e804860bda012183ff804860f2a0121815a820b2023b0493008ec1a14023b0a0b008ec3abc023b0675008ec19c4023b0a1b008ec3154023b066b008ec19bc023b0673008ec19dc023b067b008ec20cc023b0a3b008ec280c023b011d0090c345c024306bb0090c1254024306bd0090c09b40243061907434035607b600d58335803560cde00d58339803560cee00d5833d8035619e600d5832480356141600d58757803560cea00d5833880356143600d581fc80356024200d580928035612e200d584b9803560d2a00d5861880356037a00d580df80356106a00d5841980356140600d5806a8049e12c6012782aa803e2024b05bb0092c282c024b0eaf0092c19d4024b06710092c0fec024b06830092c171c024b06190092c1d44024b03f10092c20e4024b01bf0092c20d4024b0a3b0092c0f84024b0d7f0092c1aec024b0cd10092c1824024b026d0092c077c0fed01218335804860cde01218339804860cee0121833d80486023a012180df8048614220121801e804861412012185238048615ba012183778244a023b0ad1008ec20cc023b0a3b008ec0f84023b0159008ec1aec023b06bd008ec09b4023b01df065b404361416010d850d804360216010d81fc8043607f6010d8164804360ca2010d862a804360e6a010d84f68043612e2010d834280436023a010d80928043608fa010d805780436021a012186c9804861b8a012180908049e037e012784db81a0a024b07350092c25c4024b06850092c27b4024b0a0b0092c1944024b0eaf0092c19d4024b06710092c286c024b03fb0092c0fe4024b012b0092c041c024b01210092c1a0c024b01250093c06fc024f0a0904b740496106601258512804961696012584ee804960d7a0125835d8049607be012582e18317a024305bb0090c171c024306190090c3634024307510090c06fc024308350090c20cc024303e10090c0f94024307a50090c1ffc024305e70702404760e6a011d84b8804760b76011d81fd8047607f2011d8299804760a6a011d805d80476169e011d8059804761b26011d80df80476035e011d823e80476007a011d846b804761246011d859f8047607da011d818b80476183a06828085c0fec021703f90085c31540217066b0085c19bc021706730085c19dc0217010b008ec045c023b0735008ec25c4023b0685008ec058c023b0b49008ec02cc08f900318505800c607f2003181fd800c60592003181e5800c61be20031850d800c618aa00318335800c60cde00318339800c60cee003181f7800c6057a0031815b800c60722003186f3800c6105a00318660800c6079a00318178800c60f62003181cf800c603be003180eb800c61b9200318018804760216011d808b804760e6a011d84b8804760d0a011d80b1804761692011d8059811f2022f0677008bc19ec022f0bc9008bc2c8c0d65) (ReplayFast.packedGroup 3 0xd580568035601aa010d865d80436188606b08084c37c402130a0b0084c1a4402130a810084c373402130d0b0084c3454021302ad0084c0abc0213068f0084c16ec021303fb0084c0d84021302730084c372c02130e550084c36b4021309c90084c075c021303690084c0dac021307d30084c1e44021305a50084c0bdc021302fb0084c370c021307150084c1ed402130db50084c0bd40f8100d586f880356141600d5834880356150200d586e6803561a1600d5868a80356055a00d5815780356078600d58347803560b7600d581fc803560cd600d58337803560ce600d58024803560ba200d586d6803561caa00d584e48035603ae00d5818d803560fa600d582d2803560b3600d586e18035619ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd58338803560cda00d5850d8035618aa00d58335803560cde00d58633803561a2a00d5854080356078600d5815780356055a00d58153803561b9a00d5835f803560d7200d58685803560a0a00d581d680356021200d58024803560ba200d5872a8035603ae00d583e9803560b4a00d586e1803560d7600d58281803560dfa00d58052803560152) (ReplayFast.packedGroup 0 0xd58505803560d2200d586f8803560b7600d58757803560cea))))
def a9 : List (Nat × Nat) := [(24,0x3e418209c0488184082021), (36,0x7c83d81e40da06782dc15c0a004f826412c091), (106,0x3e41800b7050027c13809904882101000410180078038018), (132,0x7c83dc1e40c005b828013e09c04c8258122084), (133,0x1c507f03c81e00ce06402700de01c), (139,0x1ac0cba1c507f03380e206f), (144,0x2000fd07c83c01ce0cd064030414009f04c824411c041)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab0086c02b40219013380eb804ce1b92013381d0804ce18aa01338505804ce1d5e0133833a804ce0ce2013380ef804ce0d76013380f0804ce073e01338335804ce01aa01338040804ce07da01338083804ce024a013381e1804ce0d8201338280804ce0d22013386f8804ce0b760133850d804ce07f601338337804ce0266013783cb804de188a01378665804de1caa0137835c804de07a2013781ad804de0bbe01378278804de11da0137808e804de102201378052804de015601378274804de024e013784ce804de11fe01378077804de0d8a08268099c075c02670dc90099c078402670c990099c0f0c026703ed0099c3abc026706750099c31540267066b0099c1b040267068f0099c1a4402670df10099c19bc026706730099c19dc0267067b0099c0f6c026703a90099c08340267011d0099c372c026706b90099c0b94026702ab0099c33cc0267089d0099c03dc026706050099c181c02670303018040496078601258757804960cea01258360804960d1e01258337804960ce6012585b5804961502012583b6804960e6a012581d48049612e20125808e804960d72012581548049605560125835f804960d0a012580b8836e2023b08ed008ec02ac159d010785058041e1d5e0107833a8041e0d82010783478041e0d220107850d8041e0cde010783398041e1982010785b58041e1502010783b68041e075201078083804761c82011d835c8047611da011d805582b3a020f066f0083c19cc020f0b6b0083c1cd4020f09710083c3abc020f06750083c1b04020f068f0083c1a44020f02f90083c0cb4020f02fd0083c1a14020f00870083c36e4020f0c2d0083c05c4020f0a070083c3a440d7d00818505802061d5e0081833a8020618aa00818335802060d8200818280802060d1e00818348802061be2008182dd802061436008181fd8020607f200818337802060ce60081808e802060412008186e480206024a0081866080206079e008185b5802060c36008182ea802060b1e0081816580206059200818163802060226008183b4802060eda008184b4802060e6a00818753802060f46008181f0802060f16008184b880206140e008181cf802060c060081808380206010201338196804ce0d0a0133807f804ce010e0133841a804ce037e013380b9804ce129e0dc48040c19d40103066f0040c3904010307950040c1ae40103058b0040c020402670b950099c38840d7d0125808e804960412012586e480496141601258348804960b760125850d8049607f60125862a804960cd601258337804960ce6012581e18049619320125811a80496024a01338099804de06360137809a804de17aa013786c9804de0baa00f7862a803de0cd600f78337803de0ce600f785ea803de0e6a00f784b8803de13da00f78104803de1b9200f78106803de075200f78757803de0cea00f78360803de0d1e00f78348803de1be200f78338803de0cda00f781fd803de0cee00f7833d803de1b9600f78172803de0b9600f782f7803de07ba00f7807b804de12460137832e804de0d0a013780c5804de1b72013781f3804de18e60137818380c02026b01e9072f404ce141601338348804ce1be2013382dd804ce07f6013383d1804ce0252013382d4804ce0fc601338753804ce026201338750804ce0e660133819f804ce05ae0eac8098c0c1402630303039940496046a0125811580496078601258104804961b920125810680496075201258505804961d5e0125833a804960cd601258360804960d1e01258348804961be2012582dd804960ce20125850d8049607f601258337804960ce6012581cf8049603c2012580ef80496042e0125835d80496025201258092804c60d7201318154804c60d7e013184e5804c60262013386e5804ce0b9601338172804ce03d2013383f8804ce1b7e013381dc804ce139e01338025823ca026303fb0098c2dac0263061b0098c25a4026307350098c3a9c026303e10098c33c4026307cf0098c05cc10f9012585058049607f601258094804960786012586e4804961d5e0125833a804960cd601258360804960a0201258347804960d22012586f8804961436012581fc804960cde012583398049607b6012582788049611da012580558049602f6012580328049613960125815880496024a01318095804c616d60131830d804c60592013184b4804c60e6a01318753804c607c201318678804c601fe01318083820d202570dcb0095c0b94024d012982fa804a60bf207e28093c172c024f030306f740496141601258347804960d22012581fd8049605ee0125832e804960c02012582f7804961682012584b4804960fc6012582e5804960c32012586d78049604ca0802808ec282c023b0eaf008ec19d4023b0c55008ec19ac023b06c1008ec1a44023b0df1008ec16ec023b0a1b008ec0fec023b066f008ec2a04023b0cc1008ec3734023b0c99008ec1e5c023b0c45008ec1ae4023b08ed008ec02ac023b00ad008ec0434023b0dcb008ec3814023b0b8b008ec3a7c023b0dab008ec36dc023b05a9008ec0b4c023b01df008ec1f8c023b0ea7008ec17d40f15010d86f8804361416010d850d804360d22010d8540804361b9a010d83cb80436075a010d8660804360786010d862a804360cd6010d8337804361d5e010d8622804360d72010d8282804360cea010d83608043609e2010d803b804361996010d8280804360d1e010d82dd804360ce6010d82e8804360446010d872a8043603ae010d86db804360636010d808680476023a012580928049e0f22012781da8049e04ba012785e88049e15be012786d48049e0a4e0127849182f52024b03fb0092c0bdc024b02fb0092c0b54024b07150092c1944024b02f50092c32fc1869011d83da804760f62011d817b8047604ba07908086c3154021b066b0086c19bc021b0eaf0086c1ae4021b06910086c3304021b068f0086c19d4021b06710086c19b4021b03fb0086c1afc021b08110086c00fc021b00f70086c1af4021b05cb0086c07c41cbd) (ReplayFast.packedGroup 3 0xf78089803de0ed200f7861c803de1d1a00f7802a81af201ab02a9006ac3a4c01ab02cb066040206141600818347802060d22008182dd802061d5e0081833a8020614360081862a802060cd600818337802060ce60081833b802060cf6008181ed8020601aa0081836080206010200f781f6803de020e00f781e1803de193200f78092803de1b9a00f78099803de021a00f781d4803de041200f78106803de023a00f786e4803de0d7200f7809a803de055600f78679803de113a00f7807b804de063601378182821aa021b0a0b0086c3abc021b06750086c3154021b066b0086c1b04021b06910086c37c4021b0a1b0086c19bc021b07970086c36dc021b0c450086c3814021b06b90086c23b4021b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1b0083c0fec020f03f90083c3154020f066b0083c19bc020f06730083c2dac020f061b0083c1754020f02cb0083c044c020f07690083c0164020f00550083c281c020f06bd0083c3a9c020f0d6f05ed403de18aa00f78335803de1d5e00f7833a803de1be200f78080803de0d7e00f781de803de0ce200f781fd803de07f200f78660803de0596) (ReplayFast.packedGroup 0 0x20f03bd0083c16ec020f0a0b0083c3abc020f06750083c19c4020f))))
def a10 : List (Nat × Nat) := [(64,0x3e41800a004f827013209104202000c20410180078038018), (106,0x3c819e0c505d82c015e0a004f8264108045), (123,0x38a0f206782f81700a004f8270132091042010406201c), (131,0x1f20d506782d815e0a004e026412208b043010406201c), (142,0x1c506002000ec04101d80dc060016), (147,0x7903901bc0d406783281900c606282bc122084), (148,0x1f20f6072836018a0b8), (149,0xf207203781ac0d4067832018c0c50578244116084), (152,0x1c80d1067831412a091), (154,0x33c19a0a0048822c110084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ad0005c002c005303bd0014c309400530d390014c014c00530c8f02134002e09e2000b83448002e0d1e000b863a8002e16c2000b82808002e12e2000b86528002e1916000b80368002e00fa000b81fb8002e120e000b803b8002e1952000b82ad8002e00860a4c8002c0074000b03b10002c3154000b066b0002c19bc000b06730002c19dc000b067b0002c1b7c000b00050005c1a2400170eaf0005c1a440017068f0005c19d4001706710005c1b040017066d0005c140400170a950005c002c005300290040c27040103076b0040c1224010304370040c11ac010306b70040c327c01030bb50040c2f0401030bc90040c330401030dcd0040c1a4c01030c430040c25c401030de90040c0f0c01030aad0040c2634010300810042c1e5c010b03ad0042c3114010b06b90042c1414010b04f10042c021401ef03f5007bc0ac401ef0c3b007bc1afc01ef0c75007bc329401ef0c8b007bc01b401ef007d007bc0fdc01ef0907007bc01dc01ef0ca9007bc156c01ef004305264021618aa00858335802160cde00858757802160ce6008584e080216176a00858348802160ed6008586e6802161bd2008583cb80216188a0085835c802160a0a008586608021607860085833b802160cf6008585d2802160d4a00858244802160d26008585e480216193e0085836f802160d6e00858497802160a02008583478021607f6008582dd8021618a20085864680216091a008584dd802160db600858042803de0ada00f7874d803de112600f7835a803de0bda00f782f4803de031600f78532803de07ee00f780e3803de0ef600f78243803de069200f7860d8172a010b05050042c0eb4010b05bb0042c3724010b0e550042c088c010b03170042c2474010b01a10042c241c010b00ad0042c06e4010b08ed0042c18bc010b03f70042c0fb41839008183448020618aa00818335802060cde00818339802061382008185e0802060d1e00818757802060cea00818338802060cda008182358020618860081855680206131a008181e1802060d22008185da802061bd200818244802060d26008183b5802061b9a008185d28020617920081864f802060cee0081833d802060dbe0081835b80206125e008183608020607f6008182dd8020607520081810480206041a008186e4802060cca0081835a802061b96008181728020600620081862880206191a008182468020613760081836d802060316008186dc8020607ee008180e380206090e008183978020618920081860d802060602008186ac802060c02065c8018c0f0c006306890018c3abc006306750018c1b040063066f0018c0ac4006302ab0018c1afc006306b90018c31d4006300350018c263c0063006d056f400a60d1200298347800a60d22002981fd800a60b7600298193800a606320029845e800a6005200318106800c60056003181c3800c6180e00318716800c61c620031832d8172a00570c510015c32340057038f0480400a60632002982dd800a61502002983ab800a60052002b8628800ae071e002b847d800ae1b0a002b832d81cca005303870014c3a0c00530e310014c196c0e650005862a800160cd6000582dd80016003a000581d88001604160005868a800161502000581e18001619060005815780016055a000581538001607f600058757800160d22000583478001611ee0005833a800161b9a000586f4800160ce20005835f800161a160005833680016152a0005862880016001600058002800a60052002b81c7800ae1c5a002b818c800ae1b0a002b832d8172a00530ccb0014c3abc005306750014c19c40053066d0014c31540053066b0014c1afc005305bb0014c0fec005308f70014c37a400530a810014c37340053066f0014c1ae4005306730014c19dc0053067b0014c1b7c005309c10014c12240053046b0014c1adc0053048d0014c327c00530bc10014c2f2400530ba50014c1a4c00530c430014c26ec005301710014c2ab40053098f0014c06d4005301770014c329c005304870014c1cbc00530c490014c3aa40053038d0014c0c0400530e550014c15b41d2d001d81d88007607b6001d801480076004e001d800e800ae0046002b8015800c601ea0031838c800c6080200318204800c60cda00318338800c60cea00318757800c61b4600318344800c6190600318105839ba005700230015c31540057066b0015c0074005700270015c00ac006303db0018c0ec400630a0b0018c286c00630eaf0018c19d4006306710018c19b400630c7d0018c3484006305bb0018c021400630df10018c00c4010306910040c020401ef0101007bc1afc01ef00f70083c0ab4020f0c550083c19ac020f0a0b0083c3abc020f06750083c37c4020f06910083c0404020f06bf0083c286c020f05bb0083c03dc020f02b10083c0fe4020f03fb0083c0ef4020f00d50083c20bc020f01070092c2a04024b0dcd0092c1e5c024b0ccb0092c0494025705cb0095c049c0257030306d7404961416012581fc8049607f60125850d804960d22012581de804960cd601258757804960cea012586f88049602020125835f8049601aa012582dd804960ce201258337804960ce6012582f7804960be201258328804960bea012582fc804960bee012582fd80496193e0125866880496024a012b82b6804ae03ae012b8464804ae0e2a012b835d804ae060e012b802c8281a024b0df10092c282c024b06910092c2a04024b0dcd0092c1e5c024b05bb0092c3724024b0e550092c2314024b02230092c2e2c024b03070092c2234024b07cb0092c1684024b07db04014041e18aa010783358041e1416010787578041e0cea010786f88041e02020107835f8041e1436010782dd8041e01ee010781588041e077a010784178041e07f6010781048041e041a010786e48041e046a0107808380496021a012582f7804960bea012582fc804960bf60125844e804960fc60125810b804960f62012583db804960fea012586f980496060e0d348086c172c021b012b0086c0c0c1b5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x298334800a61bb200298214800a60d2600298630800a60cd600298337800a60ce60029833b800a60cf60029836f800a60d6e002982dd800a61a2a002981e1800a6190600298156800a6054e002981fd800a60d2200298347800a6193e002985da800a61782002985e4800a6174a0029835f800a60d72002986e6800a60db6002986f4800a60d56002984dd800a616c200298685800a6075a00298665800a60052004384c78010e036a004380bb8010e00fa004385698010e194e004386598010e0856004382138010e0d3a0043830c8010e0e5e004381c68010e1836004381a08010e1d52004385ea8010e1aa60dca8014c320c005306910014c31840053066b0014c19bc005306730014c270400530bb50014c37a400530a810014c37340053067d0014c19e4005306750014c1afc00530c9f0014c0fec005306710014c16ec00530c250014c34e4005300530014c164c00530dc30014c109c00530e550014c1cbc1d51000b8005800a6055e0d148005c2a0400170dd50005c0fd4001703ff0005c1054001709c10005c19f4001706790005c19d4001706710005c19b400170c430005c19a400170dd90005c10a4001706930005c31840017066b0005c19bc001706730005c19dc0017067b0005c1b7c001706b70005c1a24001707550005c0fec001706910005c327c00170bb50005c2f0400170bc90005c330400170c3b0005c37a4001703c30005c0ac4001702ab0005c1e5c001706bf0005c1ae40017) (ReplayFast.packedGroup 1 0x298005800a6085a00298540800a607fe0029820a800a613820029833e800a60cf20029833a800a60ce200298336800a61886))))
def a11 : List (Nat × Nat) := [(2,0x1f20f2060027c138099048010404201c), (5,0x1fe0f907903801800a004f826412c0900300104078010), (14,0xf904e0184082021), (20,0x3e41e40e006002dc14009f04e026412c0900300104078010), (21,0x7f03e41c20d606002d8132011), (24,0x3ab1c0cbf255407f82fc16c09f032013c08203000b003800e004), (134,0x3c81c80de06b035019e0c806282c015e0a00488238116084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd0078c2a9c01e307c90078c2b6401e301970078c17a401e306b90078c342c01e302a90078c1d5401e30c890078c1afc01e300f10652403de1c8e00f78757803de0cea00f78338803de0d2200f781fd803de0b7600f7818c803de117a00f786f4803de064e00f78630803de0cd600f78337803de09ee00f7827c803de0a0200f78281803de0eaa00f7835d803de041600f78703803de118e00f78685803de055a00f786db803de0eae00f7835c803de0d7e00f780ec803de0b4a00f782cd803de162600f786e4803de1caa00f7835e803de0b0600f782c5803de06c200f78688833da012f09ed004bc0e5c012f0cf1004bc058c012f038f004bc25c4012f0683004bc0f0c012f03f7004bc19d4012f0671004bc0fec012f03f9004bc3184012f066b004bc19bc012f017b004bc06b4012f01bb004bc2d3c012f0d77004bc3674012f00b7004bc2a9c012f0ab9004bc1084012f0197004bc0564012f0a43004bc1ae4012f06bd004bc3864012f02f3004bc0bac012f0dbf074d402160d22008581938021607f6008582dd8021606320085845e8021607f200858630802160cd600858337802160ce6008585b580216059200858163802160bae00858540802160e6a008584f680216140e0085807f802161196008581058021612e2008581e6802160eaa00858341802160a020085804380216013a008585308021602f6008582a28021602ae008584db81082008703870021c391c008703fb0021c16ec008703190021c22f4008706910021c31840087066b0021c19bc008706730021c010c010b06850042c0f0c010b09710042c3304010b073505b5400c6180e00308021c391c008706910021c0c9c0087068f0021c3abc00870c610021c19ac0087066f0021c19cc008706770021c19ec008705090021c0fdc008703870021c0e3c008703970021c1a14008704330021c10c4008709710021c1cd400870bc90021c2f1c008709ab0021c010c010b03c70042c256c010b09b30042c0f5c010b01570042c2c9c010b04f905304010e1c8e004383398010e12e20043839a8010e174a0043833e8010e07ee004383488010e07f6004382dd8010e06320043845e8010e1bd2004381938010e0d1e0043833b8010e0cf6004385ea8010e0d32004385218010e15fe0043870c8010e02f6004380d78010e041a004384878010e0eee004383cb8010e09f2004386228010e10e606b88018c38b40063065b0018c38c40b95000b80028002e0042000b86308002e0cd6000b83378002e0ce6000b833b8002e0cf6000b836f8002e0a12000b800e8002e0762000b84e08002e125e000b835b8002e0852000b81ff8002e082a000b833e8002e12e2000b83498002e0cf2000b833a8002e0ce2000b83368002e1886000b83348002e1bb2000b8005800c6075200318105800c6041200318106800c60d12003183aa800c607f600318348800c60d1e0031864f800c6176a003185e0800c61792003185d2800c616d600318660800c61b9a003186f4800c60cca0031835a800c6078600318021800c6010a00318342800c60062009781588025e16c206be8042c3724010b0dcb0042c0b94010b0c610042c19ac010b066f0042c19cc010b06770042c19ec010b092f0042c1ad4010b05010042c10a4010b06930042c1b7c010b06b70042c25c4010b05bb0042c0fd4010b06db0042c26ec010b018b0042c2994010b03f70042c333c010b01c70042c1864010b04270042c1cbc010b0c490042c306c010b03010042c2d9c0cb9004381e18010e0eaa004382808010e18c2004383358010e0cde004383398010e1382004383448010e16d6004385d28010e17920043864f8010e07f60043833e8010e0cf20043833a8010e0852004383498010e0cee0043833d8010e0dbe0043835b8010e012e0043802180216085a0085836d802161376008580c58021600520085841d8021609e2008580db802160d72008585e58021605520085801a81afa008703bd0021c27040087067d0021c19e4008706750021c19c400870c610021c19ac008702b10021c1afc00870d390021c3094008700530021c323c084d0029836d800a61376002980c58298a0017001d0005c27040017067d0005c19e4001700050005c0084001704290005c1a4c00170c610005c19ac0017066f0005c19cc001706770005c19ec001706df0005c1adc001705090005c0ec400170a810005c002c0053042d0014c00a4008706890021c1d54008706910021c1a3c00870c9f0021c2ed400870bc90021c2e94008705010021c021c00870cc10021c3734008706db0021c37a4008706ab0021c1a94008709bb0021c1e5c008703ad0021c311400870ccb0021c1ae4008708110021c30e4008700430042c0ef4010b00970042c0204010b042b0042c021401ef01b9007bc265401ef083b007bc06241a95008582788021613760085834480216120e0085843f8021600ee008581f8802160ab60085848e802161302008581dc802161a960085834e802160316008583f780216137a008581a280216036e0dc68040c198c010301970040c06e4120d004382848010e0052004383aa8010e18c2004383358010e0cde004384e08010e0cfa0043833c8010e0ce6004383448010e176a004385408010e0d22004386e68010e1bd2004383cb8010e188a0043835c8010e09e2004380058010e1982004384088010e085a0043833b8010e0cf6004383478010e174a004384dd8010e0dbe0043835b8010e1792004382148010e0d260043864f8010e0db6004380438010e0a02004381fd8010e125e0043802180206084e008180e38020611da0081853280206015a008180c58020610fe09808021c30e400870a810021c373400870de90021c1e5c00870c450021c332c008700870021c1404008705bb0021c1cbc008703010021c3aa400870e550021c1ad400870dcb0021c15b40087057d0021c0b44008702d50021c062c008705e90021c044400870c350021c29940087097b0021c0bd4008703f70021c34240f01) (ReplayFast.packedGroup 3 0x9780428025e1982009781e18025e0d1e009787578025e18c2009783358025e0cde009783398025e12e2009786788025e0d06009780b18025e01ee0097804e8025e02f6009780dd8025e012e00bd8373802f6178e00bd8349802f614c200bd8586802f602ae09b2804bc0fdc012f0e47004bc0fe4012f0397004bc33c4012f0163004bc05ec012f0b4f004bc06ec012f01ad004bc02a4012f0675004bc19c4012f066d004bc29d4012f0c43004bc19a4012f038f004bc25c4012f0683004bc0fec012f05bb004bc0c64012f08bd004bc3304012f03c3004bc37a4012f0327004bc3184012f066b004bc19bc012f09e9004bc27b4012f0dd9004bc025c017b0d9d005ec1904017b095b005ec146c017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68f005ec19dc017b067b005ec2f1c017b0a61005ec20d4017b0553005ec0f84017b0549005ec1f8c017b098b005ec16a4017b03eb005ec1a0c017b0b8b005ec1d5c017b0be5005ec372c017b022b005ec233c0d45009787238025e07f6009782dd8025e06320097845e8025e0d22009782848025e07ee009781c38025e071e009781cb8025e0086) (ReplayFast.packedGroup 1 0x5ec0fc4017b03ed005ec1424017b0e47005ec0fec017b05bb005ec0c64017b08bd005ec1a44017b0cc1005ec0f0c017b009d005ec06b4017b017b005ec2f24017b))))
def a12 : List (Nat × Nat) := [(5,0x1f20f2070030013e09c04c8240082021), (20,0x7563819abc1c80e005b02000fe06402b815009e03e01c00dc064016), (24,0x8003e41e40e106c033c18a0b805002100c004f), (33,0x2020f907903841800a004f826412007e02080c003a010), (64,0x71410007f03e81b80bc03e01e00ec06e01a), (66,0x38a0fe07e03e41e00e106a830014009f04c824010007f02080f0060010), (75,0x1c0c2020f907903841800a004f827013209002080c003a010), (94,0x35819741f80f907903841a80c0050027c13208003d81dc0e206e02080e006001d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b818c8022e0cda008b83388022e0cea008b833c8022e0cfa008b83888022e1d5e008b83468022e0b76008b84a88022e072e008b82d38022e12fe008b86298022e067a008b83ad8022e1276008b802a824f2010b066d0042c19c4010b06750042c3abc010b068b0042c19e4010b067d0042c1c44010b0e110042c1cd4010b09710042c1a14010b0e1f0042c1a0c010b01970042c333c010b03190042c27b4010b07370042c1a1c010b05bb0042c23b4010b00ab0042c06b4010b01bb0042c293c010b0afd0042c24f4010b00430042c2544010b03970042c3964010b0e5b0042c16a4010b097f0042c24ec010b09390042c1e8c010b03e10042c0e7c1729004380cb8010e13da0043839a8010e0e22004385038010e139a004385818010e161e004384f08010e1b0e004382b38010e0a520960801ac19c4006b0675001ac3abc006b0679001ac19f4006b0711001ac387c006b0735001ac25c4006b0683001ac3844006b0685001ac333c006b0319001ac1cdc006b074f001ac1a2c006b0689001ac1a1c006b05bb001ac1d5c006b0287001ac16a4006b0ca3001ac2544006b0939001ac281c006b0053001ac23b4006b00a9001ac06b4006b01bb001ac23041909000b83368002e0ce2000b833a8002e1d5e000b83458002e0cf2000b833e8002e0e22000b87088002e0e6a000b84b88002e0d0a000b870f8002e0d06000b80cb8002e199e000b818c8002e0a0a000b83438002e0a02000b84f68002e0e6e000b83448002e0b76000b81da8002e04f6000b86db8002e0eae000b81cf8002e0ade000b82bd8002e0b52000b83f18002e12a2000b83018002e0496000b85038002e1276000b83c98002e00b2000b84e18002e1052000b852b82c52000b05bb0002c0ec4000b00050005c1854001706170005c286c001707190005c1a2400170c830005c0c640017020b0005c392400170db70005c15ec050d000582dd80016003a000581d880016000a000b80108002e0a12000b86308002e0cd6000b83378002e0ce6000b8005800d61c8e0035818c800d607f2003581fd800d61d5e00358348800d60d1e0035845e800d60cea00358338800d60062003581fb800d6070e003581c7800d6072e00358021800d6077a00358045800d601220035801a802160b9a008585b5802160b1e0085816580216058e0085854080216140e008583d180216185600858516802160416008580298021600ae008586e4802160d7e0085835e8021617b6008581208021604960085844e825a2006b03bd001ac391c006b0eaf001ac19d4006b0671001ac1a44006b03fb001ac16ec006b0319001ac22f4006b0de9001ac0c9c006b0c61001ac19ac006b066f001ac19cc006b0cc1001ac00d4010b06850042c10c4010b09710042c0164010b00530042c015c010b07350042c1aec010b06bf0042c1af4010b02ad0042c164c010b09a10042400d61c8e003581fd800d60b760035818c800d6117a00358348800d61982003581de800d61d5e0035833a800d60ce2003586f4800d6064e00358347800d607f200358630800d60cd600358337800d6006a009784b88025e19e2009783418025e00b2009780298025e00ae009780b18025e0d760097835f8025e0d7a0097806a8025e055a009782c98025e0d72009783aa8025e1342009780cb8025e09e20097804b802f60b9600bd85df802f6151200bd81f6802f6076a0902804bc1a44012f03fb004bc19441b79008583488021607f60085864f802161b7a0bd4801ac0fec006b05bb001ac22f4006b0691001ac3304006b0de9001ac1a3c006b0eaf001ac3184006b066b001ac19bc006b0673001ac19dc006b067b001ac19fc006b0735001ac25cc006b0bc9001ac2e94006b0693001ac31cc006b095d001ac00d4010b083b0042c0214012f06b9004bc0a9c012f0227004bc1d54012f0797004bc062c012f020d035a4021612e6008585698021616a20085834181a52006b068f001ac3184006b066b001ac19bc006b0673001ac19dc006b067b001ac1cd4006b0ba5001ac2574006b0973001ac1a4c006b0bc9001ac31cc006b0bc1001ac25d4006b067f001ac0fec006b05bb001ac22f4006b0691001ac3304006b0eaf001ac19d4006b0671001ac37a4006b01b7001ac06e4006b00350042c08ac010b0c450042c0214012f0db7004bc1ae4012f0197004bc0684012f042f004bc243c012f0059004bc3954012f01d9035d400d61d5e0035833a800d60ce200358336800d618c200358335800d60cde00358339800d60cee0035833d800d61a16003583cb800d60eaa003581d4800d6041200358106800d60d6a003580c5800d61d1600358567800d6179600358276800d60d7200358621800d6055200358334800d60d7e003586ec800d6006a06648042c0fec010b05bb0042c22f4010b06910042c3304010b0de90042c3abc010b06750042c3184010b066b0042c19bc010b06730042c0eb4010b022b0042c3114010b0db70042c1d5c010b06b90042c1684010b05a50042c241c010b07550042c0ab4010b0d390042c351c010b0dc30042c0794010b0dc105ea4010e072e004381c78010e070e004381fb8010e1c8e004387578010e0cea004383388010e0d22004381fd8010e0b760043818c8010e117a004386f48010e064e004383478010e18c2004383358010e0cde004383398010e0cee0043833d8010e0a120043802180216010a009786608025e07860097804b802f60e6a00bd84b9802f6179200bd85d2802f60d2600bd8639802f612ba00bd805e803c609e600f18280803c60a0600f183aa803c60d7600f18105803c61c0e00f18685803c61b6e00f1835c803c603b200f1872a803c6121e00f180d0803c610fe00f180dc820e2017b0e47005ec3184017b066b005ec19bc017b0673005ec2e94017b0bc9005ec0fec017b05bb005ec0c64017b08bd005ec1a44017b0cc1005ec0f0c017b0677005ec19ec017b0509005ec0274017b0a65005ec06ec017b0839005ec02f401e30a970078c2cd4085d) (ReplayFast.packedGroup 3 0x8581f080216067200858629802160aee008585ca8021612720085812b802161896071c802bc19b400af0671002bc19d400af0eaf002bc1a2c00af0679002bc19f400af0735002bc25c400af0683002bc065c00af0737002bc1a1c00af0a07002bc00d400af08ed002bc06b400af01bb002bc1bc4008500358336800d60ce20035833a800d60cf20035833e800d6140e00358757800d600b200358029800d600ae0035849d800d61272003584eb824f20017066d0005c19c4001706750005c3abc001706790005c19f4001707110005c387c001705bb0005c002c006b00350042c0ea4010b00850045c022c01230a070048c0164012300530048c015c0123093b0048c24e4012309d7049e4022e077a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb87578002e0cfa000b83438002e0d12000b83458002e0d1a000b839b8002e0e22000b839a8002e1382000b87088002e1c3e000b84b88002e0632000b86678002e0d0a000b80058021604ee0085813f8021604fa008586db802160eae008581cf802160ade008582d48021600ae008581cb802161836008586118021612fe008583c9802161276) (ReplayFast.packedGroup 1 0x16003a000581d8800160b76000580028002e0036000b83368002e0ce2000b833a8002e0cf2))))
def a13 : List (Nat × Nat) := [(2,0x3e418009c04c8240082021), (26,0xba60fc07802e0082031), (33,0xd6217e0be03c010007f03e819807c03b), (43,0x2e983f01e00c005c02000fe041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5586d1801560cea00558338801560cda0055800d8015601c6005581d8801560192005580278015601e2005580458015611ea0055850d8015607f60055804d80156011a005582db80156117a0055802a801fe00fe00bd82d1802f60b5200bd830d802f618da00bd85c5802f60f4600bd8615802f60eae00bd8516802f6012200bd86e5802f61b9200bd81d4802f6017a00f780cb803de025600f7807b804ce1bd201338118804ce1a820133815f804ce049a013383f0804ce07da01338567804ce036e06608095c0ea4025708f50095c16dc025703d90095c08d4025702bf0095c0934025707e10095c0fb402570acf0095c06dc11b100f7800e803de076200f78002803de1b4600f7833a803de0ce200f78336803de019200f7800d803de009e00f78045803de01c600f78078803de00fe00f7847a803de143600f7830d803de0b6e00f782d4803de171600f786e5803de07f600f7845e803de185600f786e4803de017a00f780cb803de0e9600f78111803de07aa00f783ab803de075200f78636803de012200f7832d803de00aa00f782e5803de145a00f781f5803de0b4e00f781fc803de013600f78046803de011e00f783ca803de056a00f78150803de171e00f781b3803de066e00f7861e803de0cba00f781f1803de155e00f78095803de15da00f7843c803de01ee013380db804ce037201338567804ce120e01338680804ce0abe013380c5804ce03120133827581b2a025704f10095c1d2c025709c10095c06a4025701ab0095c2b3c02570b450095c157c0257018b0095c062402570b8d0095c1a4c02570c0b0095c2f2402570b15035b403de07c600f780cb803de05c200f786d1803de0cea00f78338803de0cda00f7800d803de044600f781ea803de11ea00f781fd803de07f200f7804d803de011a00f78047803de15da00f7842a803de07ae00f783ef803de0c1a00f78309803de0fe200f78178803de169a00f786a0803de0cc200f784b5803de031600f780c4803de12ce00f7835b8302a00ff0055003fc0ec400ff0005003fc23d400ff03fb003fc368c00ff0675003fc19c400ff066d003fc032400ff05b7003fc22f400ff001b003fc013c00ff00e3003fc1f9400ff07a5003fc17fc00ff00f7003fc227400ff05db003fc083400ff0db7003fc01fc0257056d0095c15dc1d35007f800e801fe0762007f8002801fe1b46007f833a801fe0ce2007f8336801fe0192007f800d801fe009e007f8045801fe01c6007f8078801fe0b6e007f83f2801fe0f4a007f82ff801fe11ea007f81fd801fe117a007f802a801fe01ee007f844e801fe041a007f82ed801fe1b6e007f86fb801fe052e007f8083801fe032e007f8048801fe09e2007f82e8801fe1122007f8150801fe0cb6007f82e6801fe0b96007f82ef801fe07a2007f850d801fe186a007f81f1801fe07da007f81d5801fe07f2007f804d801fe011a007f8047801fe012a007f86e4801fe0f26007f8171801fe1846007f8092801fe0f2e007f81d6801fe120e007f80dc801fe00fe012b80d5804ae147e012b8330804ae15da012b81f3804ae16b6012b817f81be2024b01970092c13c4024b03af0092c0fe4024b0de90092c161c024b0d410092c28ac024b03e50092c2944024b06610092c1464024b01b70092c06e4024b01c30092c2b3c024b08ff0092c2594024b09af0092c13a4024b06c904134041e083e01078010811e201ef029d007bc207c01ef0c6d007bc082c01ef08c7007bc0afc01ef058f007bc37ec01ef024d007bc15dc0f2500558002801561b460055833a801560ce200558336801560036005580718015601920055847a8015607f6005582db8015607620055802a803de0f4a00f78042803de05b6081e802ac001400ab08f5002ac0fec00ab03f9002ac0b1c00ab03b1002ac368c00ab0675002ac19c400ab066d002ac032400ab05b7002ac22f400ab001d002ac006c00ab00e3002ac013c00ab00f1002ac022c00ab0a1b002ac16a400ab0c6d002ac2e2c00ab0c2b002ac024400ab0dcb002ac372400ab0055005e403c6091a00f18010810b2017b0da3005ec19d4017b0671005ec19b4017b001b005ec0ec4017b0097005ec107c017b0021023c4025e0446009782ce8025e0b460097814b8025e166e009782c380a42012307550048c008408ed008b82158022e0042048a8042c1f94010b07a50042c17fc010b02db0042c2fcc1139005580cb8015609e200558002801560c920055847a801560e96005586d1801560cea00558338801560cda0055800d8015601c6005580648015607f6005581fc8015601360055804680156011e005582db80156003a005581d8801560b52005581f5801561716005583d1801560eae0055816d801560752005583f08015607da0055844e80156159e005581ef80156036e0055803f8015603520055851f80156120e005585768015610aa005585b480156002a0e088028c034400a305a904684013e11ea004f850d8013e07f6004f82db8013e1866004f818c8013e0736004f86f58013e117a004f85198013e0cb6004f85908172a000b001d0002c0014009f00c90027c19b4009f06710027c19d4009f06790027c3abc009f067d0027c1a1c009f06890027c1a2c009f07110027c1cd4009f09ed0027c2704009f05b30027c3844009f0e1f0027c25c4009f0ccf0027c1a14009f06830027c015c009f01970027c0e5c009f002d0027c24ec009f0e590027c336c009f093d0027c24e4009f004f0028c2bbc00a30afd0476400b60cda002d8338800b60cea002d8757800b60d16002d80cb800b60a0a002d8343800b60a02002d833c800b60cfa002d84f6800b60e6a002d8388800b60e6e002d8344800b60016002d849e800b61cb6002d849c800b600a2002d80168015611da0055857a80156014a0055805480156035a005580dd8015615f6005584ff80156132e08f08005c1a1c001705010005c1cdc0017068b0005c0154001704ef0005c23b4001700a50005c06ec00170afd0005c2d5401b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3af007dc23d401f703fb007dc0fe401f7009b007dc023401f7008f007dc026401f70095007dc0ec401f70021007dc315401f70489007dc11ac01f7047f007dc19ac01f70693007dc310c01f700b3007dc02bc01f700b5007dc19bc01f70aad007dc19cc01f70983007dc19dc01f7067b007dc1b7c01f706b5007dc1adc01f7018b007dc04dc01f70107007dc0a5c01f70d97007dc350401f70b97007dc26ec01f70105007dc031c01f70ca5007dc03ec01e50137862a804de0cd601378337804de08d6013783a5804de032e01378278804de026e013b80db804ee0372013b847f82d72026f0197009bc2b1c026f0af30704404ce032e01338563804ce07f6013381fc804ce07fe0133820a804ce084601338621804ce016601338057804ce016a01338334804ce0dea013386ec804ce02d60133807b804ce16c209a48066c05bc019b013b0066c0334026708e50437404ae11ea012b81fd804ae11f2012b82b9804ae176a012b83e3804ae0ce6012b8337804ae0cd6012b86568318201ef0d9b007bc011401ef007d0418402ee07f600bb81fc802ee128e00bb805d81ad2017b0da3005ec19d4017b0671005ec19b4017b001b005ec0324017b0091005ec0a74017b020b0142401fe083a007f8010811d2002b04f1000ac065c002b074b000ac0fe4002b01b7000ac06e4002b01c3000ac241c002b0b45000ac2bb4002b0acb000ac2154002b0015003fc155c00ff0e09003fc332408e90055800e80156000a) (ReplayFast.packedGroup 1 0x1f70649007dc03c401f7092f007dc368c01f70675007dc19c401f7066d007dc006c01f7))))
def a14 : List (Nat × Nat) := [(2,0x1f20c004e0240082021), (5,0xeac7030e2030010007f03e810405a029), (10,0x1c50bf838016c0ae04e02000fe07d03a018007c03c01d80e006e021), (22,0x2e983c418008003f81f4082029), (39,0x7e03e41c20c1050027c132041), (40,0x4001f20d806482a4140099), (42,0x8003f01f20d804e0240082021), (63,0x7002b8138090030010405c021), (66,0x8003f81f20f406c032418a0b805b028013e099), (69,0x7e038013809003e0180082021), (72,0x7002d8138090030010406c021), (75,0x7a836c1820bb050027c11603a), (93,0xdb41c506b03500ca056), (94,0x3d81c00c105c02c8138090030010406c021), (102,0x1fc0ec06702b812407c03001780a404c00b), (120,0x7f038013809003f0180082021), (123,0x7140fa06e03580f807803b01b80c005e00e), (125,0x1fc0f207003581a80c8060827012008403e81800b404101b80bc042011), (131,0x7002e81380900300104074021), (146,0x1c507f03e81e00eb07003281740b6057027c138090047822c10808003f81f40ec05602080f807803b01c00dc042018), (149,0xd600fc070035018209c0480214082021), (153,0x2e907142fc0fe070032012008003f81f40c005a01f00f007603701800bc03c010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb0092c151c024b05450092c02cc024b09f1025a4036e0dbe00db835b8036e19e200db86a58036e029600da807dc19ec01f709b1007dc19dc01f70673007dc19bc01f70b43007dc19ac01f70931007dc23cc01f70c61007dc012c15ad00db836f8036e1a9600db835b8036e148e00db80df8347201af0005006bc192401af03d9006bc007401af08f5006bc286c01af0da3006bc19d401af0671006bc19b401af001b006bc038c01af03b1006bc032401af004f006bc015401af0399006bc031c01af0cdd006bc0fec01af05b7006bc041401af08bd006bc0adc01af02bb006bc0af401af00f1006bc022c01af03ab006bc026c01af008d006bc023c01af0095006bc380c01af0577006bc08bc01af0dc9006bc1e4c01af0589006bc161c01af0581006bc366401af0337006bc1fa401af0c35006bc0f9401af060b006bc27cc01af0d3d006bc1a4c01af0107006bc333401af0125006bc2be401af06df006bc062401af0565006bc2c540d6d000386d18000e0cea000383388000e0cda0003800d8000e0192000381d88000e1b96000381ea8000e000600d781ec8035e019600d787018035e01f600d780488035e103e00d78105837da019701330065c1e54019702090065c088c1b91000386e58000e11ea000386d18000e0cea000383388000e0cda0003800d8000e0192000381d88000e1982000380638000e0136000380468000e0132000380958000e165e000380998000e0122000381048000e000600ca8063c3504018f00f10063c058c018f010b0063c0084084d000386a08000e01e2000381fd8000e07f20003806b8000e0042000380638000e08d60003823f8000e000600db86218036e016a00db85568199201af0517006bc0ffc01af0415006bc108c01af0427006bc02cc01af00db006bc035c025b0a6b0096c06fc1069012b86e5804ae07aa012b86a0804ae01e2012b86d1804ae0cea012b8338804ae0cda012b800d804ae0192012b847a804ae07f6012b81fc804ae0136012b8046804ae0132012b81d2804ae1c06012b803f804ae01f6012b80b8804ae0122012b8063804ae103e012b8211804ae084e012b82bb804ae0f26012b8059804ae0206012b852a804ae1b32012b837a804ae0836012b80ca804ae148e012b80a5804ae14960a3c8082c0014020b00550082c0adc020b001d0082c368c020b06750082c19c4020b066d0082c006c020b00e30082c0ec4020b00c90082c013c020b00f10082c022c020b09c10082c23d4020b0a1b0082c0fec020b009b0082c0234020b00990082c16dc020b03d30082c1754020b031b0082c0c5c020b0e050082c0da4020b012b0082c032c020b0cc10082c0244020b00bd0082c3504020b020b0082c2cbc020b059b0082c1664020b0ca10082c0e94020b0e030082c22c4020b01070082c0ed4020b007f0082c37dc020b01970082c05c4020b03d90082c20e4020b01b5042740156003a00558002801561b460055833a801560ce200558336801560036005580718015607620055806480156009e00558078801560116005584978015613820055847a801561436005581fd8015607f20055804d80156011a0055804c801560b6e0055802a8041607a6010582ea8041606360105818b804161c0a010580958041601960105804880416053a0105871980416165e010586a080416074a010587018041600fe010580b880416020a012d8010804b6018e012d862a804b608fe012d8096804de0cd601378057804de0d6a01378337804de0cf60137833b819ca020b01710082c0fec020b03f90082c3184020b04290082c0ffc020b04150082c108c020b066b0082c1a4c020b0c430082c1884020b00b30082c02bc020b00b50082c19bc020b06690082c1094020b06730082c3764020b06510082c19dc020b067b0082c1b7c020b09850082c1adc020b01b50082c261c020b09910082c106c020b0b25020b4031e125e00c781fd8031e07f200c780108031e18aa00c7823f8031e0cd600c783108031e016600c780578031e020a00c783378031e090600c783398031e0ca200c7833b8031e0cf600c7835a8031e130a00c78063804de037a00f28065c0f54019700f10065c24bc01970da30065c19d4019706710065c19b40197001b0065c0324019708f50065c0fec019703f90065c026c0197008d0065c0ec4019700fb0065c0a8401970e030065c330401970d410065c04cc019703a90065c082401970dc90065c088c019707950065c0f64019701370065c008401970c550065c11ac0197047f0065c19ac01970c430065c1884019700b30065c02bc019700b50065c19bc01970aad0065c120c019706730065c1994019706510065c19dc019700cb009dc19ec027706df009dc1ad4027706b7009dc062c027708e304df404de125e013781fd804de07f201378630804de07fe0137820a804de084601378335804de188601378310804de016601378057804de016a01378337804de0cd201378212804de0ce6013786ec804de0ca20137833b804de0cca0137833d804de01960137836f804de0d6a0137835b804de031601378471826fa026707990099c17ac0f3500fb8324803ee01e200fb8497803ee138200fb86d1803ee0cea00fb8338803ee0cda00fb800d803ee075e00fb8064803ee11ea00fb81fd803ee07f200fb804d803ee011a00fb8047803ee013200fb804a803ee076200fb803f803ee01f601338630804ce0852013381ff804ce082a01338211804ce0cd601338349804ce188601338310804ce016601338057804ce016a01338337804ce0cd201338212804ce0ce6013386ec804ce0ca20133833b804ce0cf60133836f804ce0d6a0133835b804ce03160133809b804ce07fa013386e6804ce1c8601338732804ce020e01338213804ce032e01338278804ce0266013b837b804ee1206013b80df804ee0386013b800a804ee006e013b8514804ee034e09e0809bc19ec026f06df009bc1adc026f00f1009bc3504026f0b97009bc2d84026f0ca5009bc06d41309) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x386d18000e0cea000383388000e0cda000380648000e0b6e000380828000e117a0003802a8000e056e000381cc8000e003a0003800d8000e01c6000380278000e01e2000380458000e1436000381fc8000e0136000380468000e0132000386608000e1a82000380018035e0c9e00d783208035e018e00d7839c8035e016e00d7806b8036e004200db862a8036e090e00db83358036e02c600db84d48036e0cde00db80df8036e0ce600db84c28036e0cf60676806bc318401af0427006bc19ac01af0163006bc055c01af066f006bc1c3401af0673006bc06fc01af0677006bc26140cf500c782128031e004204828001c0ec4000700050001c368c000706750001c19c40007066d0001c03240007001b0001c013c000708f50001c0fec000705b70001c0414000708bd0001c0154000702b70001c286c00070cc10001c3504000702bd0001c0e640007001d0001c038c000700f10001c022c000703f90001c026c0007008d0001c023c000700990001c031c00070003006bc174401af03d1006bc083401af0b8b006bc1b4401af0db7006bc166c01af05a9006bc37dc01af03d9006bc176c01af07e3006bc04a401af00bd006bc0f8401af05cb006bc192401af03cb006bc035c01b70799006dc0eb401b70081006dc041c01b70c37006dc15ec01b701d9006dc1e2c01b705f3006dc0f7c01b705fd006dc223c01b70655006dc1d3401b7007f006dc0ee401b700fb006dc1b7c01b706b7006dc33c401b7) (ReplayFast.packedGroup 0 0x381d88000e000a0003847a8000e07f6))))
def a15 : List (Nat × Nat) := [(1,0x3f01f20d404e0240082021), (99,0x7003301380900300130082021), (101,0x6f036c17c0a004f826411c084), (153,0x1b60be050027c12c08e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3781a18354a006300030018c282c006306910018c3774006306190018c16ec00630a1b0018c0fec006303f90018c0ec40063065b0018c3074006307a50018c17fc00630c350018c00c4006f0641001bc0b24006f0303001bc0d0c006f02df001bc354c006f0dcb001bc3aac006f0ea904dc400c6000600318505800c607f6003182dd800c60cb60031850d800c6183a0031830c800c60f4a003182ff800c6186a0031800e800c6076200318002800c6138200318018800de0bb60037801b8010616d6004182eb801060ed600418540801060226004185b1801060ce60041800c80106068200418337801060ef6004183358010606de0041862b801060416089c801bc1864006f05bb001bc0214006f05cb001bc168417f500318505800c607f6003182dd800c60cb600318348800c61bba00318018800de0b96003786ae800de03c200378182800de00a20037816b800de1d5a07148018c282c006303fb0018c16ec0063065b0018c30d400630ddd0018c0fe4006305cd0018c163c006302c70018c2a04006301130018c2d8c006307a30018c15e4006303070018c312400630dc90018c1974006302e70180400160b76000585058001607f60005818c80016071e0005845e80016000a00318348800c60062068e8002c282c000b03fb0002c16ec000b038f0002c0c64000b065b0002c2534000b094b0002c17fc000b0c350002c386c000b05c70002c34dc000b03210002c0214000b071b02e54000e003a000381d88000e000a000382db8000e1b460003847a8000e0cea000381fd8000e1436000383388000e0cda000380648000e0036000380718000e0006003781c8800de009e0037801b8010618660041818c801061b020041845e801060cb6004185758172a006f03b1001bc0014006f08f5001bc286c006f0da3001bc19d4006f0671001bc19b4006f00c9001bc006c006f00e3001bc000c006f004f001bc1864006f0391001bc171c006f03fb001bc16dc006f001d001bc02bc006f0021001bc1dac006f047f001bc0214006f0621001bc120c006f08f9001bc1d44006f00370020c0a7400a900378002800de11ea003781fd800de07f20037800e800de07620037850d800de1b460037833a800de0ce200378336800de01920037800d800de01c600378001800de009e00378057800de00420037823f800de016600378310800de090600378328800de18aa00378335800de0cde00378339800de0cee0037833d800de0dbe0037835b800de0d560037830c800de0722003782e3800de0ea2003781f8800de091200378349800de01e20037804d800de011a00378047800de013200378048800de006e00418702801061d120041818e8010606ea004180838010610d20041840e801060ffe0041834e8010609e2004186788010608e6004181f28010602ba00418020801d61452007580bc801d2006f001d001bc0244006f00af001bc0084006f0c55001bc19ac006f066f001bc19cc006f0677001bc19ec006f06df001bc1adc006f0003001bc1864006f0005001bc0e44006f05c7001bc23d4006f03fb001bc0ec4006f0a1b001bc368c006f0675001bc19c4006f066d001bc0324006f001b001bc038c006f004f001bc11fc006f0621001bc120c006f0751001bc0fc4006f08f9001bc1944006f03f9001bc02cc006f0489001bc1a4c006f05b7001bc1dac006f0085001bc03c4006f009b001bc0234006f0095001bc228c006f0c1d001bc035c006f03ed001bc17fc006f02a1001bc0a5c006f0b15001bc01fc006f0107001bc05bc006f0037006dc13c4120500af800e802be000a00af86d1802be0cea00af8338802be0cda00af800d802be01c600af8078802be076200af847a802be143600af8064802be000600af8027802be0c3200af81c8802be0b8e00af81fd802be07f200af804d802be011a00af804c802be012a00af82db802be18c200af8214802be084600af8335802be0d2600af8310802be016600af80578036e0cde00db82128036e0ce600db83288036e059200db83a88036e0cee00db81f88036e0cf600db836f8036e0d6e00db83558036e01b600fb8150803ee052e00fb814e803ee00fe00fb8083803ee012200fb8278803ee01f60105845180416183a010581f6804160bfe0105858a8041602de0105801b8240a01f70c61007dc19ac01f7066f007dc19cc01f70677007dc19ec01f70429007dc1a4c01f7092f007dc186401f70317007dc381401f706b5007dc0c7401f70375007dc062c01f70869007dc1ffc01f7069d007dc109c01f703e5007dc05ac01f70a41007dc06fc145100db80028036e0b6e00db847a8036e143600db80018036e0b8e00db81c88036e07f200db81fd8036e003a00db81d88036e1b4600db833a8036e0ce200db83368036e019200db800d8036e01c600db80278036e084600db83108036e084a00db81648036e010a00db86308036e0cd600db83378036e0ce600db833b8036e0cf600db836f8036e0d6e00db830c8036e0ea200db81f88036e11f200db83288036e07fe00db820a8036e188600db83348036e1bb200db805a8036e015e00db80598036e085200db83498036e01e200db804d8036e011a00db804c8036e198200db86a08036e137600db836d8036e107200db80da8036e00aa00db80488036e01ae00db87028036e019600db81d28036e1c0600db8652801fa01af0391006bc16dc01af08a3006bc307401af05ff006bc227401af020d006bc37dc1b6d0085830c802161cd6008582ed802161cfa07e4802ac082c00ab0df7002ac189400ab081f002ac17b41c09004f830c8013e0722004f82e38013e07f6004f81fc8013e0b6e004f83ba8013e058e004f818d8013e1046004f80428013e1af2004f814e8013e103e004f8105837da000700050001c368c000706750001c19c40007066d0001c006c000700c90001c23d4000703fb0001c0fe40007001d0001c0ec40007004f0001c000c00ab02c9002ac0b1c00ab076b002ac031c00ab0021002ac18840845) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4181fd801060baa00418348801061bba004183478010607620041800e80106000a0041830c801060b7600418757801060cea00418338801060b9600418181801061bce0041818e8010605ba004181de80106103a0041801b80106186a004185b38010600a2004185eb8010606b2004181af801060c0a004183048010610da00418180801061cfa004186e6801061ca2004181e0801060b82004184fe80106101e004183bd8010607ca0041817a801061bbe004183f6801060e3a004181dc8010600aa0041800c8010609320041825580106094a004180a48010200ab0c55002ac11fc00ab0487002ac11cc00ab046f002ac353c00ab0103002ac058c00ab0149052d401460c32005182dd8014600060051850580146143600518018801461c0a0051818d8014607f6005182ea801460b960051801b80146186a005185b380146063a0051840e801460d22005186ee801460606005181d8801461bce005181de8014605ba0051818b801460d1e0051800e80146000a00518757801460cea005183388014607c20051862980146066e005182fe8014606020051873e801461b9a005186eb801461ca2005182f5801460782005184fe801460ef6005181f28014605ea005183da8014603ae005186e4801460fe2005181dc8014600820051800c8014618aa0051823f80146090e00518239801461a9e005180818014602c60a5a8020c1264008304ab0020c12940083049d0020c13bc008301030020c058c14b5) (ReplayFast.packedGroup 0 0x10600060041850580106143600418018801061c0a0041818b801060636))))
def a16 : List (Nat × Nat) := [(1,0xf904e0240082021), (2,0x7e83e41e40e10500264122060), (24,0x2000fd07c836018009c04c8210082021), (27,0x10007e83ac1b60cd), (32,0x2000fd07c839018009c04c8210082021), (39,0x38a0fe07e83e41e40c9060828013e099), (66,0x8003f41f20f206f83501780b8)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99003fc025400ff0619003fc16ec00ff0eaf003fc19d400ff03fb003fc0fe400ff007f005ac2e1c016b02bf005ac2cb4016b0263005ac09b4016b0cd3005ac2d8c016b0091005ac02bc016b0d55005ac0c5c016b0e05005ac035c016b00b7005ac172c016b09fd005ac0c74016b0751005ac1ffc016b0e89005ac0bd4016b02ef005ac29dc016b05ab005ac0864016b0e5f005ac1ed4016b0d1f005ac0e94016b00db005ac03ec016b0105005ac0064016b043b005ac12b4016b04a5005ac1274016b0499005ac12ac016b049f005ac02cc016b00b50090c2d641801010583388041607f20105862a8041608fe010582438041608e6010582378041602160105823a804161a9e010584e58041614be0976807dc128401f70019023b4036e094600db800c811e201af0569006bc222c11ed009185058024616c6009182e3802460c32009181fd80246012200d783c58035e137200d786688035e1d0a0e7a8048c1864012305c70048c30d401230cbd0048c0214012306410048c35ec012308230048c1f2c01230de50048c17441139007f82e3801fe0c32007f82dd801fe1416007f850d801fe07f6007f815a801fe0122007f814c801fe14ee007f84cf801fe016e007f861a801fe00fe00d786ad8035e0c8200d780f08035e1b1600d783d78035e0e0e07b6805bc1864016f05bb005bc282c016f03fb005bc1dbc016f00af005bc1754016f0e05005bc172c016f037103a8402460b8e0091830c802460b76009185058024607f600918048802de015e00b7806b802de114600b783bc802de062e00b78702802de016e00db847b8036e0b9600db818e8036e0ea200db83ff8036e1d1200db84168036e1b9e0812806bc02bc01af0619006bc16ec01af0a0b006bc0fec01af05ff006bc0ccc01af0337006bc1f9401af0b63006bc0c5c01af0e05006bc02dc01af08f7006bc172c01af031d006bc1d4401af07ff006bc3a2401af082d006bc373c102500b7810b802de111600b782b4802de0afe00b782e5802de1bce00b7817881ec2015f05bb0057c0cd417e90091830c802460b760091861a8024600fe0091818d8024603c2009184118024611a6009182f08227200ff0a0b003fc0fec00ff0619003fc171c00ff0cbd003fc175c00ff05bb003fc01d400ff05cb003fc1f2c00ff0569003fc23dc00ff05d10445401d60c32007582e3801d6197a007582dd801d61416007581fd801d6063a007583a8801d605da00758179801d61c0a00758306801d6189e0075845f82c62008300310020c171c0083009b0020c0234008300950020c1864008305bb0020c000c00830a0b0020c286c008303fb0020c0074008303b10020c038c0083004f0020c010400eb0075003fc334400ff05f5003fc30d400ff0cbd003fc175c00ff007f0048c0ad4012302970048c29dc0123099f0048c37c4012305cb0048c0bb41bcd007f8440801fe057e007f813681e2a00eb05c7003ac16ec00eb029d003ac2ddc00eb020b003ac37c400eb0a81003ac02140f350041830c801060b7600418020801d60c920075814e801d60416007581af801d605020075830181f9a008305ef0020c282c00830a1b0020c013c008306190020c16ec008303fb0020c010400eb05ff003ac0ccc00eb0337003ac1f9400eb0b63003ac01d400ff0df1003fc04840b9500758702801d60b8e0075830c801d60b7600758505801d607f6007582b5801d6133e0075853b801d60e960075814b801d6184e00758112801d61d12007585de801d604c60075866281f5a008305ef0020c282c00830a1b0020c013c008305c70020c1864008305bb0020c0fec008307790020c010400eb0271003ac2e2400eb0c27003ac172c00eb0a7704cf401060b8e0041830c8010614160041850d80106114600418702801061b1e0041867d801060c0a004181fd801060b76004183bc801061cfa004185b380106009e004180028010600ea0041803f8010605fe0040803fc07ec00ff0b91003fc188409910075867d801d607da00758505801d607f6007582dd801d60ef20075850d801d6009e007582e3801d6000a0075830c801d607f2007581fe801d60082007585c8801d61be2007585bf801d60c420075805b801d612920075847b801d6133e007581d4801d6077e00758266801d60996007584dd801d6164600758531829f200db09710036c00a40d09004182f7801061416004181fd801060242004182e5801060f12082a8018c0074006303b10018c000c00630a0b0018c286c006300050018c2704006306190018c16ec006303fb0018c0fe4006306910018c1a3c006300310020c1dd4008309490020c15cc008305710020c0b3c00830bb50020c2dd4008308bd0020c1b7c008306730020c0c5c00830e050020c1adc0083066f0020c25c4008306ab0020c19ac00830c550020c1424008300190020c315c008301fb0020c2ddc0083082b0020c1ec400830c7b0020c24a4008303cd0020c0c1c008303bd0020c1a14008305010020c021c00830cf10020c071c008301630020c027400830a610020c05ec008301bb0020c20d40083096b0020c0f84008306930020c2f5c00830b6d0020c0fb4008305f30020c198400830553034e400c6000600318505800c60d1e00318348800c6003a003181d8800c6143600318002800c613820031830c800c60b76003181fd800c61bba00318018801060baa0041818d80106062e00418702801060082006d82f7801b61786006d8328801b60bea006d82fb801b60bf6006d8699801b6193e006d832c801b60dbe006d8660801b61b9a006d8339801b607da006d835b801b60786006d8337801b600a2006d83eb801b6104a006d83bd801b60b92006d83a0801b60bd2006d82f2801b61a16006d83cb801b6113a006d8494801b60752006d8104801b60562006d81c0801b6159e006d832e801b6124e006d84e3801b600da007585d6801d6112a00758180801d6060e00558678801560df6005580b3801560e5a09308028c0dc400a305ed0028c342c1139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc5d001cc01fc0073009b001cc02340073008f001cc026400730095001cc24bc00730eaf001cc19d400730671001cc09c4007302b5001cc09a4007304ab001cc3a040073049d001cc353c007306f7001cc27f4007300b5001cc0f1c0073031b001cc2fd4007300af001cc2ac4007309b3001cc0f8400730b15001cc1994007300390682402d60cee00b5833d802d616d600b585d2802d60e9600b5830c802d60b7600b581fd802d6137200b585ea802d6062e00b58702802d60ea200b5835a802d6006e00b581f8802d61b0e00b5834e802d6036600b580dc8305a00ff0003003fc282c00ff03b1003fc007400ff0a1b003fc001400ff0041003fc34cc00ff0031003fc171c00ff009b003fc023400ff) (ReplayFast.packedGroup 2 0x1cc0ec40073001d001cc000c00730a0b001cc286c00730005001cc010400730499001cc270400730c57001cc19ac0073066f001cc19cc00730bc9001cc34cc00730677001cc19ec007306df001cc1adc007306ab001cc16ec00730031001cc171c00730b6b001cc021400730bc1001cc2ed4007304ad001cc1a4c0073))))
def a17 : List (Nat × Nat) := [(24,0x8003f41f20c004e0264082021), (28,0x8003f41f20b1054027013204101d80bc04201e), (32,0x8003f41f209f04e0264082021), (40,0x1fa0fb07b83981bc0db06b028013e08e), (42,0x7032fc04b81e00e806002e015c0ac053029009e03e01b80c005e02a), (54,0x7563819abc1fc0e407002d810006402b815009e03e01c00dc064016), (58,0x8003f41f20f2075839019a0c806082c0132091), (63,0x8003f41f20b604e0264082021), (72,0x4001fa0f907903c01cc0e4070030417c0b805b02a0138091), (87,0x4001f20e70648280132091), (90,0x7563969b68d6065d0e284001fa0f907903c01c80c805e02a013208003f81c40dc03e01e00ec06002d), (107,0x6b03141700b60500278132085), (109,0x7002e813c09c0300104074021)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c10022c19f4008b06190022c0fe4008b06770022c327c008b0bb50022c2f04008b0bc90022c2e94008b0b6b0022c19ec008b06df0022c1adc008b09710022c33c4008b06850022c014c008b09bb0022c0224008b00390022c011401f70267007dc01fc01f70bd5007dc1a6401f700fb0082c06d4020b01770082c25ac020b08390082c28a4020b00eb0082c1a4c020b05530377403ee141600fb81c8803ee0d2200fb80ef803ee026a00fb86e4803ee016e00fb81fd803ee1cbe00fb817a803ee05e600fb8181803ee000a00fb836f803ee0d6e00fb86ee803ee077600fb8347803ee138200fb807d804161d420105862b8041618ba0105821d80416095a0105824e804160cd6010585b0804160d260d5e807dc1b7c01f706b7007dc0eec01f70391007dc1a3c01f7092f007dc270401f70619007dc16ec01f70317007dc381401f7036d007dc1ad401f70515007dc144c01f70693007dc03ec020b07d30082c0824020b0c570082c3174020b049d0082c19ac020b0b6106af403ee0b4200fb82d2803ee0fb600fb83fc803ee06ea00fb8122830d2016f05bb005bc282c016f0759005bc2724016f020f005bc090c016f0369005bc188c016f059b0141401fe03be007f82dd801fe0636007f819f801fe01a2007f8182801fe10d6007f86db801fe0fc6007f82d2801fe0bc2007f83fc801fe04f2089c8022c282c008b0a1b0022c0014008b09c10022c1a44008b00390022c19dc008b067b0022c1b7c008b06b70022c33c4008b0bb50022c3774008b07ed0022c07dc008b0045003fc078400ff030503da401161416004584e0801160d1e004585e38011616d6004585da80116193e00458348801160cfa0045850d8011617aa0045834c801160606004581a7801161cbe0045860c80116073e004586e58011600820045824c801161b9a0e9c8020c140c008308830020c052400830a3b0020c13ec008301730422400e6176a003986ee800e6105e003985ea800e606060de68018c0074006303b10018c000c00630a0b0018c286c006300050018c2704006306190018c16ec00630eaf0018c19d4006306710018c0fec00630031001cc025400730099001cc02340073009b001cc171c00730041001cc34cc0073007f001cc02d4007300390022c036c008b02950022c1664008b0b870022c0afc008b0b2d0022c267c008b026d0022c334c008b0b630022c18fc008b00850022c3a04008b09fd0022c0114016f0c57005bc3174016f04ad005bc127c016f04ab005bc1274016f0499005bc19ac016f0d4f005bc1a4c016f0165005bc19bc016f0673005bc19dc016f0bc1005bc2f24016f067b005bc1b7c016f06b7005bc01d4016f0c95005bc325c016f03a5005bc12a4016f0131005bc39b4016f0d7b005bc2f54016f09b9005bc3a240ea10075833e801d60b7600758505801d607f2007580bb801d614be00758658801d60d32007581f082fd2008b00030022c0ec4008b02950022c2e1c008b009b0022c0234008b001d0022c2704008b0a0b0022c3abc008b06750022c19c4008b066d0022c398c008b00190022c19ac008b06bd0022c1aec008b046b0022c11d4008b04870022c19bc008b0c430022c0594008b06730022c2ab4008b06770022c2f04008b0ba50022c19ec008b0b1b0022c2acc008b01b5071a400e6076200398001800e60b7600398018800e60b8e0039803f800e6016a0039804d800e6011a00398047800e601320039804a800e6003a00398505800e6143600398002800e6138200398757800e60cea00398338800e60cda003981fc800e600720045800c8011618aa004582448011608d60045823a801160cd6004583498011618860045833780116155a00458339801160cee004585e08011617920045833d801160ea60045836f801160d6e00458022801d604e200758134801d604da00758678801d60d7a007586a7801d60d760075837b801d614e20075801f801d6009a0075852f801d60eba09b28022c0074008b03b10022c000c008b0a0b0022c286c008b00050022c2704008b00390022c0064008b0c550022c19ac008b066f0022c19cc008b0bc90022c0104008b0d330022c19dc008b067b0022c1b7c008b06b70022c1aac008b0eaf0022c19d4008b06710022c19b4008b046b0022c310c008b0aad0022c16ec008b00310022c171c008b007f0022c02d4008b04750022c2f04008b07530022c2e94008b04890022c1a4c008b009b0022c0234008b00990022c1864008b03fb0022c0afc008b029f0022c02dc008b09fd0022c2f54008b0ab30022c1d44008b00750022c0fc4008b069d0022c011401f7016b007dc241401f701b5041c400e6076200398001800e60b7600398018800e60b8e0039803f800e6016a00398505800e6003a0039850d800e6000a00398020800e61a660039804d800e6011a0039804c800e613820039830c800e607f60039862b800e618ba00398256800e60cd600398349800e60cde00398339800e60cee003985da800e61782003985e4800e6174a003985b5800e60cf60039836f800e60d6e00398355800e6093e0039801c803ee04da00fb8730803ee1d0e00fb815f803ee1a3e00fb824e803ee053e00fb805b803ee16c200fb863a803ee13fa00fb85ea803ee130e00fb84dd803ee0ea200fb803a803ee036a00fb81f8803ee1aca069c805ac098c016b029b015f400e6003a003981d8800e6000600398505800e6143600398002800e6138200398020800e618ae00398335800e60cde00398339800e6179200398699800e60cee0039833d800e60dbe0039835b800e60d5600398256800e60d26003983a5800e600fe00398018800e60b8e0039804d800e6011a00398047800e6013200398497800e60c32003982dd800e607f60039801c802d6057e00b5814f802d613fa00b5805b802d617aa00b583a8802d600ea00b5834e802d6111a00b580b5802d6063a00b5840e802d610d200b5824e802d6016a04aa805bc16ec016f031b005bc0784016f0823005bc09d411a5) (ReplayFast.packedGroup 3 0x8981dd80226013a00898054802260156008980dd802261312008984b5829ca00a70a0b0029c0e4400a706910029c0fec00a705bb0029c044c00a70dcd0029c186400a703830029c01fc00a701df0029c07ec00a70cc10029c014c011305cb0044c17bc011305fb0044c2a7401130dc30044c225401130dc90044c082c011302730044c36b40091005385058014e07f6005382dd8014e0226005381c88014e0d22005386608014e1b9a005380ef8014e03f6005381c18014e0606005387528014e1cbe0053809a8014e1d42005381798014e1b92005387028014e18260053805b82042008b03bb0022c282c008b03910022c1a3c008b06910022c0e0c008b038d0022c0fdc008b0a1b0022c0014008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x898347802260706008981fb80226143600898002802261382008982dd8022607f6008980ef8022600a6008981ce802261292008982b9802260aea008985ba80226117a008985bb8022614fa0089836f802260f62008981b6802260d6e00898133802260ff20089853a8022612e20089849980226076a00898342802261662008981de802260a02) (ReplayFast.packedGroup 0 0x2261416008981c8802260d22008980fd802260776))))
def a18 : List (Nat × Nat) := [(24,0x4001fa0f904e0264082021), (28,0x358197438a0cf0580280132091), (32,0x300100071037014009204101f00c0052008), (34,0x65d08083f41f20a004e026412206e030010405e01e), (41,0x4041fa0f907902b81520a004f8264122084), (58,0xeac703358197425e10007c828013209104001c40dc03801800bc052024), (63,0xfe07c83d019e0c90548280132091), (68,0x5f808083f41f20a9050027c132091030010407802f), (90,0x8003041780b805b82bc140091)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83862a8020e0a12008380418021e105e008782638021e06060de68041c29d40107066b0041c311c010706670041c1514010705410041c14d4010705330041c0ef40107025f0041c098401070b4f0041c24cc010709310041c05cc010701750041c140c01070a0f0041c29b401070ddb0041c0c14087d00598348801661382005981fd801660eea0059847c801660ae6005982b880166176a00598339801660cde00598493801660cd6005980fe8016618aa0059862b801661056005983d8801660a12005985bb80166079a005981de8016604be00598130801661252005984998016612620059828080166010e0059844180166143204c68029c0ec400a7001d0029c000c00a700310029c011400a70a0b0029c0e4400a706910029c286c00a700050029c270400a70eaf0029c19d400a70053002cc19bc00b306bf002cc19cc00b30039002cc097c00b300590041c141c0107050902394016607620059800e8016600060059850580166143600598002801660062005981fb801660722005981c680166070600598347801660112005980228016600c600598055801660dbe0059835b8016600a600598337801661d5e0059833a801660d7e005984e0801660d2200598339801660072005981de8016604be005981308016600b2008382818020e16d60083864f8020e0b76008380528020e1982008382568020e0d26008380568020e02f60083804e8020e010e008380418029e094200a7806d8029e1b7600a782cc8029e04b600a7812b8029e1d460c348052c140c014b03bd0052c2704014b068f0052c2f1c014b03c30052c32ac014b08830052c28641365005984e0801660ce6005985b580166193e00598347801660d22005987578016609320059825c80166096200598660801660d26005981568016605520059865a8016609660059835c8016602f608ec8029c282c00a70a1b0029c001400a703f70029c0e4400a7038d0029c0e0c00a7068f0029c022400a700450029c018c00a700ab0029c1b7c00a706b70029c1a4400a709c10029c16ec00a703fb0029c19ac00a70c550029c315c00a705090029c029c00a70cc10029c029400a706510029c193c00a705f50029c17ec00a70c9f0029c19cc00a70c910029c249c00a702ad0029c24a400a70053002cc0ef400b30059005bc24c4016f01df03fa4014e0786005385058014e1436005380028014e071a005381c18014e0722005383478014e0112005381fb8014e1382005382dd8014e00a600b78476802de02f600b780dd802de12d600b78349802de016e00fb8498803ee03be07f4805bc1d0c016f04c7005bc040c110500a7836f8029e0d6e00a785058029e0d1e00a784e08029e0b7600a7850d8029e07f600a781e78029e16d600a785408029e022600a784dd8029e0ce600a781058029e126200a784538029e125200a7802c8029e010e00a785328029e013a00a782af8029e031200a780c58029e037600a783498029e0dde00a784c08029e033a08388052c282c014b03910052c1a44014b0ddd0052c286c014b03fb0052c3304014b00a50053c014c014f082f0053c172c014f030306f34014e0722005381fb8014e14160053850d8014e014e005384988014e04c200528053c0f0c014f068f0053c140c014f009d0053c05ec014f01bb0053c25ac014f06930053c029c015b0bc705d34029e015a00a78053802de078600b78339802de192200b78493802de0e9600b78156802de04be00b78494802de126600b7858f802de182e06ee8055c1a3c015706910055c0fec0157067b0055c252401570bdd0055c2f0c015706770055c19cc0157066f0055c249c0157066b0055c315401570c570055c142401570cc10055c0f0c015702ad0055c3244015709290055c0294015708ed0055c05ec01570be10055c02ac016f0261005bc097c016f0931005bc24cc016f015b005bc26c4016f01030441402ae0cee00ab8339802ae0cde00ab86ee802ae1cc200ab8417802ae126200ab8492802ae020608828052c0ef4014b00590052c39841261006383478018e0d22006381fd8018e19e2006382678018e0956006382438018e1c160063825f8018e0d6e006383498018e03f6006382848018e0dbe0063834f8018e0cf6006384a48018e17ba006385e18018e179a006385b78018e128e0063833b8018e1aae006386e68018e1982006385138018e0ce6006381e18018e055a006386488018e0552006383378018e1252006382788018e0a02006380198018e1286006384ca8018e0376006380dc8018e013a0063843f8018e11fa006381de8018e0d520063834d8018e105e006382e880432006705010019c06240067083b0019c2994006701b70019c0ef4006700630019c398400670033049840226011200a580b18029602da00a580b48029619e200a58267802960d6e00a58349802960dbe00a5834f80296128e09428044c1a14011304d30044c1344011309710044c1a54011306b70044c287c011306df04a3401161416004581c8801160d1e004581c180116071a0045850d80116000a004580228022602ce008980b881342008b03bb0022c282c008b03910022c1a3c008b06910022c0e0c008b038d0022c0fdc008b0a1b0022c0014008b06190022c16ec008b03fb0022c0fe4008b00450044c19cc0113066f0044c19ac01130c550044c315c011305090044c07ec011300890052c02dc014b00a50055c082c01570a810055c042401570dcd0055c012401570d0b0055c1744015705ed0055c17a401570e550055c075c01570db50055c1f4c015705a10055c04c4015705f703ed402960cde00a58498802960a0600a581dd8029617ee00a5833580296166200a5849480296013a00a58052802ae015200ab8055803ee1c6e00fb8375803ee188e0666805bc19bc016f0931005bc140c016f0bf7005bc15cc016f0571005bc23dc016f0b77005bc29f4016f07b1005bc0ea4016f0b31005bc2d0c016f07ed005bc0274016f05c9005bc2854016f00ab005bc0efc00c9) (ReplayFast.packedGroup 4 0x18c000c00630a0b0018c3abc006306750018c19c40063066d0018c286c0063001d0018c0ec4006300050018c2704006300310022c0fdc008b03910022c0e34008b03830022c1a44008b068f0022c0224008b0045002cc0ebc00b30019002cc005c00b30d33002cc27f400b30c55002cc122400b3046b002cc121c00b3012f002cc19ac00b30693002cc310c00b3066f002cc2ab400b30673002cc19dc00b30bb5002cc2f0400b30bc9002cc00e400b30bc7002cc19ec00b306d7002cc0ef400b30053002cc1afc00b30a55002cc352c00b30a4b002cc2f7c00b30831002cc06d410710053862a8014e0cd6005383378014e0ce60053833b8014e0cf60053836f8014e0d6e005381de8014e0d1e005384e08014e04be005381308014e08e6005382378014e0a0e0053865a8014e0a06005380bd80272008b00030022c282c008b0a1b0022c0ec4008b001d0022c0014008b00310022c0e34008b03830022c0e44008b068f0022c0224008b03f70022c011400a70053002cc1a1400b304d1002cc25c400b300ab002cc1adc0dbd005381d88014e003a005380018014e0062005380228014e14160053850d8014e000a005381c68014e0706005381c88014e0d1e005380448014e0d22005381fb8014e1382005381fd8014e07f2005380318014e01560053836f8014e0d6e0053802c8014e1bba005380298020e0a6e0083839c8020e1792008380598020e0d26008383398020e0cde008384938020e0cd6))
def a19 : List (Nat × Nat) := [(24,0x1fa0f904e0264082021), (25,0x2fc03901a80cf062830016c0a0048821010007f037019c0bc04101f00f006e032), (41,0x3ab07141c80e006002c415e09c04882000e206e030010407c01c), (68,0xe283f81e40f007001bc0c004f), (86,0x3ab1c0cd6065d0e285c0100071032013c060029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f0025c37cc0e0d0045800e8011618ba00458001801161416004584e0801161782004585b0801160cee0045833d801160dbe0045835b80116174a004585e480116193e0045804d80116011a0045804c801160796004584d9801161aee004580df8011602ee0045802680116130e004584c880116093a0045873a8126200330677000cc19ec003306df000cc1adc00330971000cc270400330a0b000cc2dac00330ba5000cc2f2400330bc1000cc2ed400330c9f000cc16ec00330eaf000cc19d400330671000cc286c00330399000cc046c00330059000cc2f5400330685000cc0f2c00330119000cc0c3c00330985000cc0e9400330b91000cc373c00330c4f000cc06d400330c57000cc31740033049f000cc261c0033099106ca4005e003a001784e08005e0062001782dd8005e0006001785058005e1d5e0017833a8005e0ce2001783368005e1436001781d88005e075e0017800c8005e002e004586998011618aa00458245801160ed6004582448011608d600458335801160d2600458621801160cde00458556801160ce60045833b80116176a004585e080116174a0045833d801160dbe0045835b80116008a004b823a8012e1b9e004b80258014e00a6006381318018e00720063868f8018e0dae006384a08018e00c600758678801d607320075808d801d602320bd48031c347c00c7009b0031c026400c7001d0031c315400c7066b0031c19bc00c706730031c19dc00c7067b0031c1b7c00c706b70031c000c00c70a0b0031c270400c70ba50031c2f2400c70a1b0031c122400c706930031c142c00c70d330031c0ec400c70bc70031c018c00eb004d003ac06f400eb01bf003ac03cc00eb0835003ac20cc00eb054b04ee4018e04c6006384e08018e14160063862a8018e0cd6006383378018e0ce6006385da8018e1b9e0063833b8018e0cf60063836f8018e0d6e006385e48018e0912006383498018e0712006381518018e021e006387398018e165a006381dc8018e08de006382398018e015a006380ba82cf200a70c550029c19ac00a7066f0029c19cc00a709c10029c1a4400a700390029c099400a70b990029c014c090d004b800c8012e003a004b80228012e08ea004b862a8012e0cd6004b83378012e0ce6004b833b8012e0cf6004b836f8012e0d6e004b84e08012e0006004b85058012e1792004b850d8012e0912004b83498012e0762004b80258018e0d22006383478018e0072006383768018e04ca0cf08025c00640097001d0025c0114009704750025c31540097066b0025c19bc009706730025c19dc0097067b0025c1b7c009706b70025c2704009700030025c282c00970bc90025c2ed400970a1b0025c1224009706930025c1dac009703af0025c34cc009703b10025c098c009700390025c347c009706db0025c1bb40097048d0025c016419e10045800e8011600320045862a801160cd600458337801160ce60045833b801160cf60045836f801160d6e004584e0801160006004585058011617920045850d8011609120045834980116075e00458699801160762004580228012e0dee004b836c8012e19e2004b83478012e1a3e004b8138800e2008b001d0022c0064008b00030022c282c008b0eaf0022c19d4008b06710022c19b4008b046b0022c310c008b0aad0022c2704008b0c550022c19ac008b066f0022c19cc008b0bc10022c1d4c008b06770022c19ec008b06df0022c1adc008b0bc90022c286c008b04890022c1a4c008b00170022c0ebc008b05bb0022c0ec4008b00450025c0254009700990025c026c0097004b0031c00e400c70d1f0031c018c00eb0987003ac264400eb084f003ac11cc00eb06bb003ac0ed400eb01df04614018e01360063804c8018e003a0063800c8018e18aa006383358018e0cde006383398018e0cee0063833d8018e0dbe0063835b8018e0006006385058018e1382006385d28018e1792006385da8018e1436006382448018e0d26006383b58018e0062006382458018e075e006386998018e002e006381d88018e036a006380bb8018e009a0063802c8018e090e006385e38018e1aee006384198018e02ae09b2802cc0e2400b30a0b002cc0fec00b30d23002cc046c0b95004d84c2827f200970c550025c19ac0097066f0025c19cc009706770025c19ec009706df0025c1adc00970a0b0025c270400970bc10025c3abc009706750025c19c40097066d0025c11ac00970c430025c2ab400970a1b0025c1224009706930025c09c4009702bd0025c09a40097026d0025c121c009704730025c11bc00970d4f0025c01d416350045800e8011600320045800180116141600458757801160cea00458338801160cda00458235801161886004585568011613820045862a801160cd600458337801160ce6004585e0801160ea60045833b801160cf60045836f801160d6e004585e480116176a0045850d801160912004583498011600620045824580116002e0045833e80116076200458348801160072004586ee801160202004580228012e07ee004b80498012e1732004b808d8012e04de004b81358012e0d32004b82378012e1a9e004b82398012e192a004b802580136009a0059847480166180a0059801783352008b0c550022c19ac008b066f0022c19cc008b06770022c19ec008b06df0022c1adc008b09c10022c2f24008b0bc10022c3abc008b06750022c19c4008b066d0022c11ac008b0c430022c2ab4008b050b0022c011400b30cf1002cc09bc00b3046f002cc140c00b30c95002cc02a40139004583478011618aa00458335801160cde00458339801160cee0045833d801160dbe0045835b801161382004585e480116178200458757801160cea00458338801160cda0045823580116188600458556801160912004581fc80116178e0045865c80116008a0059866a80166005e005982a6801660d76005985688016604ce005980bb80166130e04728022c142c008b014b0022c2f7c008b07470022c2984008b01af0022c13e410ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3890022c011400c70dcf0031c0a8c00c7010f0031c39cc00c70b2d0031c0ee400c704990031c2cf409390059836f801660d6e005984b880166130a06848026c2f1c009b0bc90026c35dc009b08330026c055c1365004580018011614160045800e8011613820045833b801160cf60045836f801160d6e004581d880116002e0045804c80116011a0045804d801160062004584b8801160d060045800c8011619e2004585e38011616d6004585d2801161792004585da80116193e004582dd8011607f6004581fc8011607de0045824f80116008a004d82e580136094e004d818d8013603c2004d80ab8013611a6004d83a38013600a6004d80df801361a36004d831d8013200a707af0029c1edc0097) (ReplayFast.packedGroup 2 0x330031000cc007400330677000cc19ec003306df000cc1adc00330971000cc1a0c00330003000cc282c003309c1000cc2e9400330bc9000cc2ed400330c9f000cc026c0033008d000cc023c00330099000cc005c003305bb000cc286c003303b1000cc0064008b0cf10022c0134008b01bf0022c05d4008b00590022c038c008b))))
def a20 : List (Nat × Nat) := [(11,0x3e41c009c04c810404201f), (12,0x3ab19741f20e006082c0138099037013c082021), (37,0x330138097048823c11a084), (38,0x3ab1c0cd6065d0e285c010007d03881b809e030), (41,0xd006602c014009c04b8244110084), (44,0x6af0bf03f81c80e004001f40dc064030015009e03e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd005bc0c34016f02ed005bc02dc01a7092f0069c1adc01a700450069c25c401a70cf10069c1a4c01a701490069c1bb401a70bc50069c005c01a701730069c05f401a701930069c1a5c01a707cf0069c211401a70a530069c153c01a704ff0069c352c01a708410069c045401a700d3006cc1ad401b30981006cc083401b300e5006cc1e5c01b303d9007c402de0b6a00b786f8802de0e1600b781d8802de004600b7800e802de18aa00b78335802de0cde00b7835c802de0b7a00b78613802de052e00b786ba802de0f3200b786ea802de041a00b78400802de1b9600b78728802de166e07da8059c0edc0167068b0059c0fec016703f90059c0ff40167070b0059c0ec40167067d0059c1a64016706790059c09c4016702b50059c098c016707950059c1e6401670deb0059c37540167020d0059c082c01670c2f0059c372c016706cd0059c226c016703d50059c02cc016f0023005bc0074016f0c55005bc1e3c016f089f005bc19ac016f07f3005bc19bc016f0c35005bc3a3c0d7100b3804d802ce013200b3833b802ce0cf600b3836f802ce174a00b385e4802ce0d6e00b38022802ce011200b384c0802ce12e200b38678802ce0d2600b3800b802ce0d0a00b380a4802ce020600b385e2802ce0d2e00b380c9802ce022a00b380c081f32015f05b50057c23e4015f0df10057c1c2c015f03f90057c0fec015f02c90057c075c015f02090057c1f4c015f07b90057c39dc015f02b50057c2ccc015f013306e5402ae0d1600ab847c802ae1be200ab8385802ae0cee00ab833d802ae0dbe00ab8328802ae179200ab849f802ae0cfa00ab8320802ae0d3200ab81fc802ae07f600ab8164802ae0cf200ab86e4802ae186e00ab8111802ae03d200ab82c5802ae0d7200ab86e5802ae0cde00ab8055802be0f6200af83d9802be023200af81cf802be079a00af8186802be0d6e00af8022802be098200af8349802be029200af8376802be178a00af80b9802be108a00af81d9802be09de00af8681824ca0157020d0055c19f4015706790055c1ae40157066f0055c1a2c015703fb0055c0fe4015703fd0055c16d40157070b0055c19dc0157067b0055c1b7c01570bc90055c09c4015702b50055c098c015702690055c2ccc0157079b0055c249c015709330055c1d5c01570deb0055c3754015705db0055c2e4c015704ef0055c166c015706b70055c0114015704c10055c287401570ad50055c1a4c015701030055c05cc178900a982da802a611f200a981fd802a600d600a985fe802a604360dc88053c1c2c014f009b0053c0264014f00950053c0ec4014f03f90053c0fec014f02c90053c23e4014f06410053c007c014f0c590053c07bc014f00270053c01ec014f00a70054c38fc015303230054c0c34015307250054c0af40e0900a783858029e0cee00a7833d8029e0dbe00a7833e8029e0c8200a7834c8029e179200a7847c8029e0d6e00a780228029e0d2600a78053802a60e0a00a98138802a619e200a98510802a6020600a98376802a602e60bc48053c19f4014f06410053c1a64014f0bc90053c0f34014f030f0053c33c4014f0a210053c1bb4014f017305e2401ee11f2007b86f8801ee0e16007b833b801ee0d66007b804e801ee056a0cc6803bc19cc00ef092b003bc19bc00ef0caf0498401ae03ae006b81048206a00cb06730032c24ac00cb066f0032c24a400cb09270032c2d0c00cb04f10032c24c400cb09330032c019400d7006b0454400fe0cea003f8338800fe0cd6003f835d800fe0d7a003f8337800fe0d7e003f835c800fe1152003f801f801de09e20077803d801da00fb0591003ec175c100900798338801e60d7600798278801e60cd600798337801e60ce60079833b801e60cf60079836f801e60d0200798138801e604c600798134801e60d7e007984e5801e60d7a0079801f801e600ee0079803c801f600fa00a785a38029e172606328052c1ecc014b07090052c0afc014b039503c44009618b20025801283182013b0677004ec2ed4013b0b6b004ec37b40d650059833b801660cf60059836f801660d6e005984e080166174a005985e480166193e0059802c80276037e004c8049c16dc012703ef0049c1a0c012707010049c171c057d001f862c8007e003e0c548047c2a2c011f001f05564021e0dba098e8041c2ed401070c9f0041c312c01070e910041c0c4c0107030f05ea401261416004983488012603f6004982dd80126041600498156801260212004980248020e1a16008383118020e0ba20083872a8020e0b4a0dc2803ac16ec00eb0a0b003ac0fec00eb011305b14018e0786006381538018e007a09288017c133c005f0693034f400660e06001986f881eda000303a50000c2e440003000105344005e01360017804c8005e012a0017800b80066003a001984e08006600620019800180066141600198757800660cea00198338800661436001981fc8006607620019833b80066176a001985e48006616d60019833d800660dbe0019835b8006612e20019834180066008a00198349800660032002f86a2800be0d66002f8342800be0072002f8138800be057a002f815a800be04c6002f8134800be04da002f8678800be1982002f862b800be093e002f824e800be0932002f86a7800be00c6002f8017801d6027200758682801d619f200758585801d601b209b28031c282c00c70a1b0031c270400c70bc90031c19dc00c7067b0031c011400c706930031c1b7c00c706b70031c327c00c7067d0031c0fe400c70d4b0031c2c5400c70c050031c02bc00c701750031c288c0d310045829e801160a760d4a800cc00c40033001d000cc19dc0033067b000cc1b7c003306b7000cc25c400330683000cc000c00330a0b000cc270400330ba5000cc2f2400330bc1000cc327c0033009b000cc023400330099000cc005c003300190022c09c4008b02630022c09a4008b0cf10022c0134008b01bf0022c05dc008b00590022c038c008b0c5d0022c127c008b049d0022c2d84130d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x67d005bc1904016f0699005bc2f24016f0bc1005bc0fe4016f03fb005bc0b24016f0651005bc19e4016f0675005bc19c4016f00b70069c09c401a702b50069c098c01a702690069c09b401a7091f0069c24c401a706bb0069c19bc01a706bf0069c315401a706b90069c008c01a70d750069c30dc01a70deb0069c375401a707990069c1adc01a700450069c12dc01a7043d0069c316c01a700890069c082c01a706930069c040c01a706dd0069c1b8c01a7017706af402de0d1600b781fd802de07f200b781fe802de11f200b781d8802de015e00b786e4802de03d200b78054802de1be200b78385802de0cee00b7833d802de0dbe00b78164802de0ca200b78320802de0cea00b78338802de0f6200b783d9802de023200b780ef802de061a00b78174802de126200b7835d802de0cde00b7862a802de0d7200b78011802de052e00b786ba802de186e00b7835b802de008a00b7825b802de0f3200b786ea802de0fe200b78349802de0dda00b78106802de041600b7812a802de04b200b7800b802de0d9a00b7844d802de186a00b783c78359a0167068b0059c0fec016703f90059c0ff4016708f90059c0ec4016700af0059c3724016701e90059c02a401670df10059c1c2c0167009b0059c0264016700950059c19dc0167067b0059c1b7c0167067d0059c1904016706990059c2e9401670bc90059c0b24016706510059c19e4016700b3005bc20b4016f07b1005bc1ecc016f0119005bc0e7c016f) (ReplayFast.packedGroup 1 0x5bc1a2c016f03b1005bc02bc016f00a9005bc23e4016f0df1005bc1c2c016f009b005bc0234016f0099005bc19dc016f067b005bc1b7c016f))))
def a21 : List (Nat × Nat) := [(0,0xc806082e815c09f048823c0f406e02080f807603001780b405401d), (11,0x65d07c838018209c04c81b8082021), (12,0x34018a0b0050027c122088), (15,0x5d004e0260082021), (18,0x5d004c0240082021), (23,0xe820f207803800e0060), (31,0x1978ba20ba05702b015003e01e00dc03400c), (34,0x6af07001cc0c8060), (36,0x1fc0f907903781800bf05b82a414009f04e0264122084), (44,0x75632e87141fc0e004001f40e206e030013c07c030), (49,0x18d02fc0bf05d827c10007f03881780ae04f), (50,0xcb80ba05b02b81580a801f00e002c00c), (53,0x2e014009f04e8264122087), (58,0x4001f20f006a8280132091), (59,0x32e02e816c0ae05602a0018008), (60,0x6362e883f819c0c105d02c415009102280f807803b01c00dc06001a), (61,0xd6065d0e2833418209f04e824409c041), (62,0x1aa0c505e028013a08c), (65,0x6b032e87141e40f105f02bc140091), (67,0xeac7032aa04b815c084037019009e03e01d80c005e004), (71,0x2d415541c009c04c0180082021), (73,0x1dac1f20c105f02c014007c), (78,0x6b032e87141e40c105f027c13a04e), (82,0xfd07003381980c105f02f01700b0050024411c08c), (83,0xd6065d2e8071419a0c1054027c13009102080b4052021), (84,0xe283341820a004f8274132091), (85,0xd6065d066830414009f04d8264122086040018009e04101d00e0060029), (87,0x1c5066830414009f04c824410e041), (89,0x6b032e833418209f04d026412204f02080e8052021), (91,0x358197419a0c104f826412204f02080e8050021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x23833d8008e0dbe002383458008e07f2002381fd8008e0592002385d28008e0d4a002385e48008e11f2002383288008e0cfa0023833c8008e0cea002383388008e0cda002383858008e1be2002380118009e0156002780598009e004e00d386908034e003e00d383358034e0cde00d3835c8034e0b7a00d386ba8034e07b200d386f58034e1baa00d384978034e0d6e00d380228034e14ea00d383498034e188600d380478034e00da00d381128034e045a00d3848e8034e1bf600d38069803660d8200d982d6803660b3202848069c269c01a70bc90069c19dc01a7067b0069c1b7c01a706b70069c1c2c01a700450069c1a4c01a706510069c25c401a706850069c1b6c01a7066b0069c19f401a706410069c1a6401a70bc10069c23e401a706790069c19d401a706710069c02dc01a70cf10069c09c401a700830069c0c3c01a70e1d0069c1afc01a707050069c1aec01a706dd0069c07c401a70c01035e402de0cee00b7833d802de0dbe00b7835b802de12e200b78342802de020600b7802c802de0d0600b786bf802de106a00b780df802de107200b78504802de033a0d4a8036c1e6400db03a90036c177400db0e510036c1ad400db028f0036c0efc00db05990036c01b40d810027833e8009e0cf2002783458009e1792002780118009e0156002780598009e11f2002786f88009e0e16002781d88009e07f2002781fd8009e0592002785f18009e1b9600278013802de0cde00b7835c802de043a00b786ba802de0bba07988013c1714004f00230013c1a2c004f08f90013c37c4004f03b10013c0fec004f00a70013c2fe4004f0027005bc087417e100a783358029e04d200a781368029e126600a78053824c2004f00230013c19ac004f0c590013c009c016f01ef005bc1714016f068b005bc23e4016f0df1005bc0ec4016f03fb005bc2fe4016f030d005bc2fc4016f02ed005bc086c016f0805005bc3914016f05a5005bc24c4016f0baf005bc029c097900b38345802ce11f200b386f8802ce0e1600b3804d802ce011a00b3804c802ce076200b3833b802ce0cf600b381fd802ce056e00b3815a802ce056600b3814b802ce054a00b38416802ce0d7200b38337802ce0cd600b3800f802ce18b200b380f7802ce17f200b38013802ce061a00b38187802ce05da00b38260802ce011200b38022802ce182a00b38349802ce00b204c48055c008c0157068b0055c23e401570df10055c1c2c015703b10055c19dc015703f90055c0fec015702c90055c19f4015706790055c1acc0157007b0055c37340157001f0055c19ac0157066f0055c1ae401570297071c4008e0e16002381d88008e0cee002383458008e07f2002381fd8008e05920023847c8008e004600ab8359802ae007200ab815a833020047068b0011c0ec4004700af0011c02a40047009b0011c0264004700950011c23e40047067d0011c19e4004700b70011c02cc004700ab0011c30dc004700230069c1ae401a70c550069c19bc0cd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb386e5802ce0b3600b386fd802ce166600b3805e802ce0f7200b380c1802ce073e00b380ec802ce107600b380d8802ce038200b38473802ce09fe00b3851a802ce082e00b38010811ba015705b50055c0fe4015703fb0055c0b240157058d0055c291417f9009d838c80276153604c28013c026c004f008d0013c0254004f03b10013c19dc004f067b0013c1b7c004f068b0013c2e94004f0bc90013c19f4004f06790013c19d4004f06710013c19b4004f00250013c0324004f0bd30013c19ac004f05c50013c19bc004f06b90013c0874004f065f0013c37fc004f0dd50013c0274004f092f0013c1adc004f00450013c1a4c00d90023804d8008e011a0023804c8008e012a002381d88008e0cee) (ReplayFast.packedGroup 1 0x10c01b40043066b0010c318400430021062a402360b6a008d81ec802360136008d80468025601320095804a802ce076200b3861b802ce044a00b38522802ce045a))))
def a22 : List (Nat × Nat) := [(16,0x3ab1c0cdb46af31b03f81c80e006f835017c0bc05d828013e09c04d024011c080032015009e04101f00e8070021), (17,0x6b032e833418209f0488104074021), (19,0xd6065d072037c1a80c105f027c1300900470104074021), (70,0xf2070037c1a80c105f02ec13e09c04d826412008e04201fc0f206e0300124082021), (78,0x1e60e0066827c1320900300104074021), (83,0x3581974bf01c5066830416209f04c0244082021), (85,0xe283c81be0cd060828013a099), (91,0x1d58cba1c507f03d81c00c104001c40dc06403001780b604f02480f806e030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1882 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1882 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1882 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1882 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1882 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1882 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1882 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1882 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1882 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1882 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1882 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1882 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1882 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1882 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1882 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1882 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1882 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1882 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1882 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1882 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1882 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1882 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1882 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1882 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1882 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1882 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1882 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1882 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1882 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1882 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1882 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1882 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1882 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1882 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1882 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1882 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1882 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1882 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1882 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1882 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1882 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1882 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1882 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1882 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1882 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1882 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1882 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1882 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1882 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1882 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1882 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1882 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1882 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1882 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1882 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1882 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1882 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1882 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1882 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1882 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1882 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1882 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1882 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1882 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1882 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1882 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1882 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1882 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1882 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1882 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1882 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1882 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1882 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1882 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1882 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1882 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1882 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1882 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1882 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1882 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1882 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1882 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1882 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1882 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1882 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1882 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1882 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1882 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1882 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1882 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1882 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1882 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1882 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1882 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1882 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1882 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1882 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1882 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1882 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1882 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1882 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1882 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1882 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1882 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1882 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1882 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1882 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1882 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1882 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1882 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1882 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1882 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1882 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1882 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1882 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1882 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1882 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1882 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1882 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1882 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1882 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1882 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1882 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1882 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1882 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1882 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1882 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1882 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1882 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1882 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1882 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1882 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1882 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1882 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1882 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1882 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1882 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1882 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1882 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 60, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1882 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8956) : outRef i%2≠0 → outRef i/2<1882 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
        · by_cases he0_4 : i<256
          · by_cases he0_2 : i<128
            · by_cases he0_1 : i<64
              · have h := routePg0 ⟨i-0,by omega⟩
                rw [show 0+(i-0)=i by omega] at h
                exact h
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
            · by_cases he2_3 : i<192
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
          · by_cases he4_6 : i<384
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
            · by_cases he6_7 : i<448
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · by_cases he33_34 : i<2176
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · by_cases he59_60 : i<3840
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
        · by_cases he61_65 : i<4160
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
        · by_cases he96_100 : i<6400
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
    · by_cases he105_122 : i<7808
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
        · by_cases he113_117 : i<7488
          · by_cases he113_115 : i<7360
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
      · by_cases he122_131 : i<8384
        · by_cases he122_126 : i<8064
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
        · by_cases he131_135 : i<8640
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8956 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8956 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8956 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8956 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8956 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8956 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8956 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8956 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8956 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8956 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8956 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8956 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8956 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8956 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8956 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8956 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8956 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8956 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8956 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8956 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8956 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8956 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8956 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8956 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8956 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8956 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8956 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8956 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8956 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 26, newAt (1856+i.val)<8956 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1882) : newAt i<8956 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
