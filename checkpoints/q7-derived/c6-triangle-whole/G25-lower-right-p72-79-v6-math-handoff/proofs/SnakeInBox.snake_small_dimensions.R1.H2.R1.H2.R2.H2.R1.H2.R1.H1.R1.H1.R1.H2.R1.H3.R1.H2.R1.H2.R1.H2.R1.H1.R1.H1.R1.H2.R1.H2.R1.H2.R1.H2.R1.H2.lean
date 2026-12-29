import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2e150292dd11732de101c493cb7b408516383ea0b7821890539f490f83e60a08214d4f1c246f883b60b5827e0840e9cd6e82d20833a4c28a3a4a09d05acd7205a8d6935a209c820609b820092509ea07f1c9815e1c8c72205703a00e4838b0e28146051430b0bf82f80bdc2140820201 else (if page < 2 then 0x83d20e383260bb822cb912e74b9f2e80b8f2e70a6429b54d757b459b1655466166059a54cd46216594cf846608a50143830e183190c603174fb13eb4fa611708942234f89415503d3f303fd3f04fb80fc4f9d3e54f8610d84160fb83c20e083160b8828a0872f011b54bf11b14aa8b73 else 0x6281816604938e4e553964e7a16d85aa160847a114840a0f882a608f584a169857e11d84060be82395ff49bd27457d56a745fd5cd8576145846e11183fe0f583920ca82f20a6823158940d1033411955841055535a2d04355556a43da8f693dd14e23dc96a2398d47284c611a84420fe)) else (if page < 5 then (if page < 4 then 0x44f1151450d13f6ed5bbb7601a836a41d9f6a51da577c9d7465e590d6431dd8642d90a774d9097741908773d84875e984775b984475b5a647009a3871b9a4c6f8dca26961bf6718190371098ff70f58fd70e9b7862b9ba66dd1ba760c1ba46e8d82f67499c366f997265858e763958e2 else 0x79ede817a11fe08095dbf7711fe37321faf7209c8870b1f6c7f61aaa7d8daa77e999b9549951554599817ce99807cdd9117de58bf7cc58be4ff13fb500d3fa50094014fe54004ffdcd34efd3c14f1d3c24f213cc7301e2b72c9e7672dde247ae5cba78a1e7470d122548cd22b48a1c48) else (if page < 6 then 0xf7c3de0f6c3da0f5c4cc13244b8126845c0f9c3c14e1df284f697275c8d7095c116c15ad16a85a7168f59f565a586560457d95e556f958d538d4764c352bc432904d3aa4e6d35fcd392e8893f23947451b603be0c7429a08ac1757c6defa801a03a7b21eca7b51ff67fa1fe97fae02a else 0x12d84ac12ac4a1127849d12644981258495124c490123c48c122c489122046e11b446a11a4467119845b11684561154454114c452112c4461114444110843c10ec43810dc43610d043210c04151050411104040e103440b102440810183fd0ff03f90fe03f70fd43f00f983e50f883e0))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x1e4077c1dec7751dc87641d8c75c1d6c7551d4972919a16d519816d1197d4f8531d4c419294b5190c641190142918f9214481d12a43ec6243ff8ffa3fc4fea3efc6163bf860b3bc86031800ceb2d0cb342c305e82844a0c27f49ce269495221645d22124826173481d1fcc7e313204b7 else 0x25e097425cc97025bc96e25b496c25a8968259c950253c94c2524948251894525109412160846211484320f082b20948242088821207c81b2068818205c810203c7f11fb87eb1fa87e11f747db1f687ce1f347ca1f207c71f187c51f0c7bd1ee87b61ed47b11eb07a81e908271e4481e) else (if page < 10 then 0x2af4aba2ae4ab72ad8ab42accaab2aa8aa42a8caa12a7ca992a60a942a4ca922a44a902a34a8a2a20b0329f8ad52b00a7a2a6ca78282c9fa27bc9ee276c9da275c9d027349cc27249c8271c9c626cc9ae26b09ab26909a3268499e267499726589922644990263c98e263098625f497c else 0x590d4c93330ccb52dd4565148cc45118cc250a8cbf486112f329912b44490f13284c9a3fecc953f00fb7324ceff3218c853864c7d3830c7a372cb412cc0b2f2c90b232c78b152c2cb0a2c20b072c14b002bfcafc2becafa2be4ae12b80add2b64ad22b44ace2b34acb2b28ac92b20abe)) else (if page < 13 then (if page < 12 then 0x3df0f293c6cf1a3bf4efc3be8ef93bd0ef13bc0eed3baceea3b58ed53b40ecf3b24ec83b18ec33b08eb53abce18380ce0237e0df737ccdef37a4de63794dde3774dca3724dc53710dc33708dbb36e8db636d0db336a8da83690da33688da13678d9d3644d903624d875ca8cea3388ce1 else 0x477d1de476d1da47651d844a5119443510c442910343e50f843d10f243bd0ee43a90e943a10e743550d443490d143410cd4330ff93fa0fe73f74fdb3f30fcb3f24fc83f10fbe3ef4fbb3ee8fb83ed4fb43ec8fb13ec0faf3eb8f953e50f923e44f903e38f8d3e10f833e04f803dfcf7d) else (if page < 14 then 0x34e06cd1b48d3347086d134c90c91b40d3143150c334a4c711b0c260093c16d054413c03d40cb86cd6d058e150453dd4f653a94c352ed4ba52d14b352c5499526149652554505121444510d44150f143b50e543250c542e50a142750914235081213481920547f51fc47c51e947a11e5 else 0x7555e63797dd505f65d4e7495d1e744dd126dddaff6bc1aef64118f163b98e863998e3637984a60d1826608581a60457ba5eb9b1663e582c5f617c05ebd7a35bbd6ee3aa16a335f8d7d5a30d7c5a24d344fd93f524f47441d0d5ca57153f44fc93f14acca5d3d7d23e2340e5645786d7)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x41cd0686e492555d65d2d7c454608071de07791de380c5de280be02d7611d837609f558079f427d05d0f74d602174d20188051c4f7145ff47141ff27dfdff07f71bbe7f65f527f5db877d01f3f7cf9ae66d65b587f69b577f3dfcb5e75c7c7801eb57a91b6d6e2dd5b7b9dd577999b82 else (if page < 17 then 0x5a8004c51656ec5bb57435cea1ad86b21a586921a386861a0867e19e867619c866e199866003a4b2c2a015048ec409dc132ebde877e15e887439d021001ae90d399b11cddafe6c15fa55cf97305fc4e1e6c4da966d7cbb96655d5f5de9b6e5dfd00c5d786e72a3cd494b54bee36a52d4 else 0x86a58906e18e292d94a1f219ca7762957ff66d576500dd51741a42c465157bd3d44584129d06a4a556673274b804b5cf426248833869cc4740dd05a242090274117f75deda6f635df4400405bb16b91574010f35388523729d4c6f31b9650566152c219568659c166f532c3c017156e0)) else (if page < 20 then (if page < 19 then 0x7bc99a166699a75d8980d61e9d3c7645a057e2194b651dd455dad76677b1de16529e86730c1ca7a5445e01957326d842c586c16624a596dc46598226d8903c118d7636fb1ae701b5ae44af52cc4a0dd086b299025de42924aad77e6a0490b7cf47f525547685b659277f1c907599995c else 0x2ffccf7342c1d10b892d04b4434341c907941d50760d98372065417e0a8c1a919d81a60ad468e0af41865f4585f66d97df6d9d7f27859ce406b992f631da0061f1881636ddcb6559ea07a65c366f31866075dc5866759ad7585c980ba1ce7738185a61498517389e985d5586a7bbdef0) else (if page < 21 then 0xb18e3049b8cf621b82a1357cd6135786912fe92543d1ddbb738d65f055184370bd26b62019b406c59a466cc124269c7e51f998cc79b1806602179b7ac98ca60098006ed8bbf1b1c8fb21b17fd1a286734a3106e6a5c28909ccf6b4b48004378048507a52d84b592a04a5c36b3004c03 else 0x2be10f64eadd284999cdf1ba52674b4db6a0a09a3109ad596567153c7f20f8a59c4866388900548e145a53314cd3cdce2356b92394565006516d599365cd985279d24565159b2fc4fd046e5b262444af607b4b5070500700a6dac30c8592d44ed3cf2ec867d0a0db964a44d4006ccf46))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x6abc2ac6d8142b50b08634a7c51f55385864589ab50ca5682155858507344fe36705d6366d145564a1ae16b1acf7a4599471a41f30ac82d7599142217e04d81a1405e019d58f6af4034014a1b1138d50c45385575df565c1f4c5485654fd156819fe74bd66e0c555405cd153908650ec else 0x1e007c397966b36ad04045c16df352d6652034f4c0db928575acb9b29496835abc189146c6d66495d4168319881b192936849ac529a4a1a568527349c8ea41358a3e25447843af56104a1162159381f24b08582160051e14a9d437200b9a567c4e916041b5419020259b451d06f41f1) else (if page < 25 then 0x364b5c1070b60417905f3de179438e04e8228977355044fa020007140d8bc522ac04d3d3405903e11d72214f452d744e721f853d5a044752b91771078d39701f4b5b231809a694178a71e01db07719aa13e44626b49ad11374b5a46ccf534f41781152419013edcaf129853314d4534 else 0x514cffd40048295b50fc25644e1d2171d156cadd5c134d6db2d4ca1b797805616a02b30169792341d791415437834f437b2fb1778661cbb34b21b6314c924a2910349291833537ec35e3974b5f2fb525b3440a3911d92f50685dc748c85424ee4b8414044e513bc0766a48bd01dd0bcf)) else (if page < 28 then (if page < 27 then 0x3fa4fde525129e586d14005e456713a8d00494c4de41d070a43e902f49c469221d8b7a1a1c34a0b7c5583d8ca6758e4b4252d8b983cac81c2c0459f2c98e0405907d0566885e51514c84530b96451da7467d86de486887523b587d76d1bdc5cb16d810084190fa8b041e25d5e255c76c else 0x4ba52e64b9c1b44be47fa59a8bba0cacd0d14e5247419819e143c3334e3034009b432c0b81ada0dd5abe637c1a0260035b096c31f418d9ac1471ac86ad9ae221c48692db81970d1523168f04ec64f051927a8f4a0cbc6ea6698a3f09a45543921a4b1014b33212052476cca735285440) else (if page < 29 then 0x7d7904c00040734b3853c40e90454ac504a0199a9e3e7057b07093be4a6ce494ab1e8c40210202f490602ea9e684ab9152228cbef4ba12ea49352f26b5d2f0600d21b4bbd24e15792eb22a521e22a88a84bc47f85f252ed11d12f35fd12ee7258bd46b713b40e441c84ecc18e0d5dad6 else 0x86d8bad2eacbac4ac8bd32f44dcd66dd54d4edd2fd4bd12e1488d4b02f304ff4e24db040edac4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3964bb52980ab26764a5f2edcbbf2ef0bb672713b92d3d3f070acbca2f5c0764c5cbd52ff5322025c2d14f60ba02f613e04c68b944f78bae41d131641b04e821f9a933934bc176050754fbd31175e13d95ef131977850732dc8bd22ac507200011722f8532368a8be04c74bb92f74bd9 else (if page < 2 then 0x4c421f487d0bfc87d0b5e2fc21f487d131387d21f44570ba287d21f487d21f44c5068187d21f40c98bd649a9ae787d12602fc81c375a1c2887d13052f01929149d0765a60b532eb4bc8166452e2ebcbc987d00013f84b992e5a1f42ef61f42ee0bbb69a0e5e2e68b9d2ef8bba0781234 else 0x268e1f487d21f487d21f487d21f487d21f487d21f487d21f44ba61f487d21f487d21f487d1de787d21f487d21f487d21f487d21f487d21f487d21f487d02e787d21f487d180b87d21f487d1d7787d21f487d21f487d087d87d21f487d11d687d0ba1730a1f487d13e44c561f4674e1f4)) else (if page < 5 then (if page < 4 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d1c2a87d21f44fb809687d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f42f7a1f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4) else (if page < 6 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d101a87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x87d101987d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d1a9287d21f42f3a1f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f441061f487d21f487d21f4) else (if page < 10 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4019e1f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f402521f487d21f487d104e87d21f487d21f487d21f487d21f4742a1f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4)) else (if page < 13 then (if page < 12 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f43eaa1f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4) else (if page < 14 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else (if page < 17 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4)) else (if page < 20 then (if page < 19 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4) else (if page < 21 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4) else (if page < 25 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4)) else (if page < 28 then (if page < 27 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4) else (if page < 29 then 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4 else 0x87d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f487d21f4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1fc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f3b097cec23b3b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4dc25f3708ccdc2233605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c03801b809802d2f096cbc23b2f08ccbc223bc05e027007ef01780ac04f2d08ecb4223ac05e02d015de02d015802fb01780b40572908ce7017809c00f9c06e02f013ee02f013801f380bc052027dc05e029013c7c2331f088c742331d088f601f00e806fe01d00d802e32111ae03700c805eb806402e007ae01f00c805f700f806402ff00c805c00f3c05e01f007cf017804401f3c03e011007de01f008803ef008803c00ff008803c00f3405a01d006cd016804401b3403a011006da01d0088036480a403200992029008802648064022009,0xb050ad70aa90a7b0a4d0a1f09f109c30995096709390923090d08f70893082f07cb07b5079f0789072506c1065d06470631061b060505d705a90593057d054f052204f504df04b104830456042803fb03e503cf03b903a30376034a0334030602d802aa027d0251022301f501c7019a016d0141011300e500b7008a005c002e0000) else (if page < 2 then (0x58425b61094d8423f6108ed84223fc0be04f00fff02f815c03ffc0be05b00fff030817c03f840be04f00fe102f815c03ff40ba04d00efd030817403bf40ba05b026fd03081740b7c40c2051008f10288124023c40c2051024f10288134023c40a204f008f1030814409fc40a204f024d10278134023c40a204f026d3c2834f088d3819c06e02f014009e04a02353819c06e028013c09404600753819c06e02f014009e0460076d026811401b7409a045006d1026811401bb40a204d022dd028813408b7409a04b022d24283a4092045004d10248114013640a2049022e702b813c08f9c0ae049023e281940aa045c5026811400b8a0650268117140aa04d022e2812408a005c5032812408b8a05502481171409a049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418208102080e70410204101fe0810407e039c102080fc07bf80ec05e01f,0xacb0ab50a9f0a890a730a5d0a2f0a0109d309a509770949091b08ed08bf089108630835080707d907ab077d074f072106f306dd06c7066305ff059b056d053f051104e304b5048704710443041503e703b9038b035c032d02fe02cf02a002710242021301fd01e701d101bb01a5018f01790163014d00e900ba008b005c002d0000) else (0x548264122089a904c822410f32091044821e040e2061020c081f40e20418103f81c40830207f03e8106fe17dbf85c6fe161bf8506fe13bbf84befe12dbf8466fe111fe077037817efa171be8586fa141be84befa11dbe8447e81ec0da05dfa07b03580eff81f40f603bfe07d03d816ff81f40f606bfe07702b80dff81dc0ce057b88586e214fb88506e213bb884bee212db884a6e211fb88476e2119b88447881bc0da051fe06f02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06bfa06d02680b7881b409a02dfa07103680b7e81c40da04de206d03580b7e81c40da06be206902480a7881a40ce049b08526c2141b084eec212f,0x8b708880859082a07fb07cc079d076e07580742072c0716070006ea06d406be06a8067a0664064e06380622060c05f605c8059a056c053e051004e204b4049e04880472045c04460430041a040403ee03d803c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000))) else (if page < 5 then (if page < 4 then (0xbe05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c036f705b829c12fee0bf05b825fdc17e0b7053e082c4152091c105882b4123820b105682a7041620af048e082c415e0a9c105882bc15b620af055829ec415a0ab046f582ec15608beb05782ac117d60bb05782aeec15e0ab045f582b415608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157ce0af053821f9c16e0af053db82bc14e087e705782a414f5e0a9053821edc15e0a9053f08304142091e10608284133820a104c8247841820a104ee0828413a091c10508274133c20c1050827f0414209f048e0828413e099c1050827c13bb60bb04d822f6c17609f04ddd827c13608bdb05d82741377609d04d822eec13e09d04dec8284132095d904c825c113b20a104c825f6413209704aeb82dc132097b704c825c10fae09f04c825edc13e09904bcf826412e087cf057827c11f9e0af048823ebc13e091047e682b413a08dcd04e824411b9a0ad046822f3413a08d045e6824411a08b,0xc5c0c060bb00b5a0b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7c83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bff83e41ee0e7f90748324153f20e907382a7841be0dd06cf0837c19e09fff070837c19fba0db0668277841ba0db04efc83841b2099f90708364193f20e106c835f841a20cf048f0834419e0c9d10678334123c20df068833fb81bc0d0067832818c08eee06f034019e0ca063013bb81a00cf065031811c04eee06f033c1940c6047013b7419a0c5046f6837419a0c5d1066831411bba0d106683176c19a0cb045f5836c19a0cbd10648314113d20d106483172418e0c5044f2831410a045d5062821408bca0d506281173418a085022f2833418a045d5066831408b920c50428117941920c5022ea832418a04580030417c0bc05c02c0141820b105081070417a0a1020e082f4162041c105f8284083820bf05881070417e0bd020ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d5f82ec15609b,0xd470d180ce90cba0c8b0c5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca0974091e08c808720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd0187013100db0085002f0000)) else (if page < 6 then (0xcc04c024009801800864026012004800c0042b813009001700600215809804800b00300109e04c024003c0180087f024c12007e0087e024c12007c00878024c12007000866024c12004c00857024c12002e0084c024c1200180084c024003001300867831418204f02281078a0c4e28113ec0f7f2079f703bfa81d7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902cea8157440a39a04dc9024df80fef407b66033af017d580aea40534e027a5012cf807e6c037320199700bca80563c01f1a00d8b005c480261c00f0107c8384183fe0f706f82fffc1ee0ef06fff83ec1ee0effb075836c177fe0fb06d82effc1f60eb05dff83ec1d60dbf907a83a41b3f20f70748367e41ee0f506cfc83dc1ea0e9,0x8c4087b083207e907a00757071b06df06a30667062b05ef05b3056a0554053e0529051404ff04ea04d504c004ab04960481046c04570442042d0418040303ee03d903c403af039a03850370035b03460331031c030702f202dd02c802b3029e02890274025f024a0235020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7e03c012007c0380043f81c009003f0180021f80e004801f00c0010fc06702400f804e00878033812007002700438019c0900300138021fc0cc04801f8098010fc06602400f804c0086602400e604c0087803301200700260043381980900270130021fc0c804801f8090010fc06402400f804800878032012007002400438019009003001200219c0c80480138090010cc06402400980480087f02e812007e01d0043f017409003e00e8021e00ba04801c0074010e005d02400c003a0086602e812004c01d00432017409002400e8021fc0ae04801f805c010fc05702400f802e0087802b812007001700438015c09003000b80219c0ae048013805c010cc057024009802e0086402b81200480170043f015809003e00b00219c0ac0480138058010cc056024009802c0086402b01200480160042e815809001d00b0021fc0a804801f8050010fc05402400f80280087802a012007001400438015009003000a00219c0a80480138050010c805402400900280085d02a012003a0140042b815009001700a0021fc09e04801f803c010fc04f02400f801e00878027812007000f00438013c09003000780219809e048013003c010c804f024009001e0085d027812003a00f0042b813c09001700780215809e04800b003c010a804f024005001e0087f027012007e00e0043f013809003e0070021e009c04801c0038010e004e02400c001c00867027012004e00e00432013809002400700215009c04800a0038010fe04c02400fc0180087e026012007c00c0043c013009003800600219c0980480138030010,0x123311ea11a11158110f10c6107d10340feb0faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x32013004801180633013c09802600780319009e04c012003c018ae04f026005c01e00c56027813002c00f0063f813809803f0070031f809c04c01f0038018cc04e026009801c00c64027013004800e0062e813809801d00700315c09c04c00b8038018fe07e024c0fc07cfe07e01f80f8013fe078024c0fc070fe07801f80e0013fc078024c0f8070fc07801f00e0013f0067024c0e004efe066024c0fc04cfc066024c0f804cfc06601f0098013f0066024c0e004cfc06401f0090013f006401c0090013e00640180090013cc064024c098048cc0640130090013fc05d024c0f803af005d024c0e003afc05b024c0f8036cc05b024c098036c805b012006c013fe057024c0fc02efc057024c0f802eae04981cc05de00ae04981c005d980ae049813005d900ae02400b8027980ac0498130059980ac02600b0027900ac0498120059f80a803e00a0027c00a803000a0027f809303e008ff013c09303e007bc013c093038007b3013c093026007ab813c02e00f004ff813809303f0073f013809303e0073c01380930380073201380930240072d813809301b00727813809300f0073f013009303e0063f013007c00c004fc013009303800633013009302600633013004c00c004f201300930240062e813009301d0062d813009301b0063f81f809003f01f0021fc0f004801f80e0010,0xf820f460efd0eb40e6b0e220dd90d900d470cfe0cb50c6c0c300bf40bb80b7c0b400b040ac80a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806d9069d0661062505e905ad0571053504f904ca048e0452041603da039e0362032602ea02ae0272023601fa01be01820146010a00ce009200490000) else (0x2b815809c01700b0039fc0a804e01f805001cfc05402700f802800e7802a013807001400738015009c03000a00399c0a804e013805001ccc054027009802800e6402a01380480140072e815009c01d00a00395c0a804e00b805001cac054027005802800e7f027813807e00f0073f013c09c03e0078039e009e04e01c003c01ccc04f027009801e00e64027813804800f0072e813c09c01d00780396c09e04e00d803c01cae04f027005c01e00e54027813802800f0073f81f809803f01f0031fc0f004c01f80e0018fc07802600f807000c7802600e607000c7f038013007e0300063c019c0980380138031fc0cc04c01f8098018fc06602600f804c00c6602600e604c00c7803301300700260063381980980270130031fc0c804c01f8090018fc06402600f804800c6402600e604800c7803201300700240063381900980270120031980c804c0130090018fc05d02600f803a00c7802e813007001d00633017409802600e8031900ba04c0120074018fe05b02600fc03600c7002d813006001b00633016c09802600d8031900b604c012006c018fe05702600fc02e00c7e02b813007c0170063c015c09803800b8031c00ae04c018005c018ce057026009c02e00c6602b813004c01700632015c09802400b8031740ae04c00e805c018fc05602600f802c00c7802b013007001600633015809802600b0031900ac04c0120058018ae056026005c02c00c7e02a013007c0140063c015009803800a0031980a804c0130050018cc0518260098018cc04c0130046018c80518260090018,0x11f211a91160111710ce1085103c0ff30faa0f610f180ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bac0b630b270ade0a950a4c0a0309c7097e093508ec08a30867081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7038e034502fc02b3026a022101d8018f014600fd00b40078003c0000)) else (if page < 10 then (0x1f80ae04f01f005c01ef005702780e002e00f7002b813c060017007b3015c09e02600b803d900ae04f012005c01eba057027807402e00f5b02b813c036017007bf815809e03f00b003df80ac04f01f005801ecc056027809802c00f6402b013c048016007ae815809e01d00b003d5c0ac04f00b805801efe05402780fc02800f7e02a013c07c014007bc015009e03800a003dc00a804f018005001ece054027809c02800f6602a013c04c014007b2015009e02400a003d740a804f00e805001eae054027805c02800f5602a013c02c014007b2014609e024007b2013c048011807ad814609e01b007ab814609e017007ab813c02e011807aa014609e014007aa013c028011807bf81f809c03f01f0039fc0f004e01f80e001cfe07002700fc06000e7e038013807c0300073f819809c03f0130039f80cc04e01f009801cf006602700e004c00e67033013804e0260073f819009c03f0120039f80c804e01f009001cf006402700e004800e70032013806002400733819009c0270120039980c804e013009001cfe05d02700fc03a00e7002e813806001d00733017409c02600e8039900ba04e012007401cfe05b02700fc03600e7e02d813807c01b0073c016c09c03800d8039980b604e013006c01cc805b027009003600e7f02b813807e0170073f015c09c03e00b8039e00ae04e01c005c01ce005702700c002e00e6702b813804e01700733015c09c02600b8039900ae04e012005c01cba057027007402e00e7f02b013807e01600733015809c02600b0039900ac04e012005801c,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b1a0ade0aa20a660a2a09ee09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xfe070028c0fc060fe066028c0fc04cfe06601f8098023fc06601f0098023f0066028c0e004cfe064028c0fc048fc064028c0f8048fc06401f0090023f0064028c0e0048f006401c0090023cc064028c098048cc0640130090023fe05d028c0fc03afe05b028c0fc036fe05b01f806c023fc05b028c0f8036e005b028c0c0036c805b028c090036c805b012006c023fe05701f805c023fc057028c0f802ece057013805c023cc057028c09802ec8057028c09002ec8057012005c023cc056028c09802ccc0560130058023c80560120058023fc054028c0f8028fc05401f0050023f0054028c0e0028e00540180050023ba054028c074028fe07e02780fc07c00f7f03c013c07e038007bf01e009e03e01c003dfc0e004f01f80c001efc07002780f806000f7002780e606000f7e033813c07c027007bf819809e03f013003df80cc04f01f009801ecc04f01cc09801ef006602780e004c00f67033013c04e026007bf819009e03f012003df80c804f01f009001ef006402780e004800f70032013c060024007b3819009e027012003d980c804f013009001efe05d02780fc03a00f7e02e813c07c01d007bc017409e03800e803d900ba04f012007401efe05b02780fc03600f7e02d813c07c01b007ad813c07301b007bc016c09e03800d803dc00b604f018006c01ece05b027809c03600f6602d813c04c01b007b2016c09e02400d803dfc0ae04f01f805c01e,0x106c10300ff40fb80f7c0f400f040ec80e8c0e500e140dd80d9c0d600d240ce80cac0c700c340bf80bbc0b800b440b080acc0a900a540a1809dc09a00964092808ec08b00867081e07d5078c0743070706be0675062c05f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201b6016d012400db009200490000))) else (if page < 13 then (if page < 12 then (0x6402d815c04801b00bbf81f80ac03f01f0059fc0f005601f80e002cfc07802b00f80700167f033015807e02600b3f01980ac03e0130059980ac0398130059e00cc05601c009802cce06602b009c04c0167f032015807e02400b3f01900ac03e0120059e00c805601c009002cce06402b009c04801666032015804c02400b3f81740ac03f00e8059f80ba05601f007402ccc05d02b009803a0166402e815804801d00b3f816c0ac03f00d8059f80b605601f006c02cf005b02b00e00360166602d815804c01b00b32016c0ac02400d8059f80ae05601f005c02ccc05702b009802e0167f03f015007e03e00a3f81c00a803f0180051f80e005401f00c0028fe06702a00fc04e0147e033815007c02700a38019c0a80300138051f80cc05401f0098028ce06602a009c04c0147f032015007e02400a3f01900a803e0120051c00c80540180090028ce06402a009c0480147f02e815007e01d00a3f01740a803e00e8051c00ba0540180074028ce05d02a009c03a0146602e815004c01d00a3201740a802400e8051fc0b605401f806c028fc05b02a00f80360147002d815006001b00a33016c0a802600d8051900b6054012006c028fe05702a00fc02e0147e02b815007c01700a38015c0a803000b80519c0ae054013805c028cc05702a009802e0146402b815004801700a2e815c0a801d00b80516c0ae05400d805c028fe05602a00fc02c0147e02b015007c01600a3201580a802400b0051740ac05400e8058028fe07e028c0fc07cfe07e01f80f8023fe07801f80e0023fc07801f00e0023,0x11ff11b6116d112410db10921049100d0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c041303ca0381033802ef02a6025d021401cb0182013900f000b40078003c0000) else (0x1fc0c805d01f809003afc06402e80f804801d78032017407002400eb801900ba03001200759c0c805d013809003acc06402e809804801d7f03f016c07e03e00dbf01e00b603e01c006dfc0e005b01f80c0036fc07002d80f806001b7002d80e606001b7f033816c07e02700dbf81980b603f013006df80cc05b01f0098036f006602d80e004c01b67033016c04e02600dbf81900b603f012006df80c805b01f0090036f006402d80e004801b70032016c06002400db381900b6027012006d980c805b0130090036fe05d02d80fc03a01b7e02e816c07c01d00dae816c07301d00dbc01740b603800e806dc00ba05b0180074036cc05d02d809803a01b6402e816c04801d00dbf81f80ae03f01f005dfc0f005701f80e002efc07802b80f80700177f038015c07e03000bbf01c00ae03e018005dfc0ce05701f809c02efc06702b80f804e0176702b80e604e01778033815c07002700bb8019c0ae030013805dfc0cc05701f809802efc06602b80f804c0176602b80e604c01778033015c07002600bb381980ae027013005dfc0c805701f809002efc06402b80f80480176402b80e604801778032015c07002400bb801900ae030012005d9c0c8057013809002ecc06402b80980480177f02e815c07e01d00bbf01740ae03e00e805d740ae03980e805de00ba05701c007402ee005d02b80c003a0176602e815c04c01d00bb201740ae02400e805dfc0b605701f806c02efc05b02b80f80360175b02b80e60360177802d815c07001b00bb8016c0ae03000d805d980b6057013006c02e,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bac0b630b1a0ade0a950a4c0a0309ba0971092808df0896084d080407bb077f073606ed06a4065b061f05d6058d054404fb04bf0476042d03e4039b0352030902cd0284023b01f201a90160011700db009200490000)) else (if page < 14 then (0x75012ca015f402be8097a80e7900af2025ea033cc02b980979019f6037019da029012ca023e806402bb007802fc01a00b8e027003c7007801ee009003c501280162802400bd00e5bfc0fc07801f80f8070fe07e03800fc07c0307f03f019c07e03e013bf81e00ce03f01c009df80f006701f00e004efc07003380f80600277f03f019807e03e0133f819807e0398133f019807c0398133f81e00cc03f01c0099f80f006601f00e004cf006601cc0e004cfe06703300fc04e0267e033819807c0270133381980730270133c019c0cc0380138099fc0fc06401f80f8048fc06401f00e6048fe07803200fc0700247e03c019007c0380123c01900730380123f81c00c803f0180091f80e006401f00c0048e006401cc0c0048fe06703200fc04e0247e033819007c0270123c019c0c80380138091fc0cc06401f8098048fc06603200f804c0246603200e604c0247803301900700260123381980c80270130091fc0fc05d01f80f803afe07802e80fc07001d7e03c017407c03800ebf81c00ba03f0180075f80e005d01f00c003afc06702e80f804e01d7f033017407e02600ebf01980ba03e0130075e00cc05d01c009803a,0xd870d730d600d4d0d3a0d260d130d000cec0cd90cc60cb30c930c730c600c410c220c040be30bc20ba30b820b610b490b000ab70a6e0a2509dc0993094a090e08d208890840080407bb0772073606ed06a40668061f05d6059a0551050804cc0483043a03f103a8035f032302da0291024801ff01b6016d012400db009200490000) else (0x1660a5bd059dd82dc167ca0a9052d4829410b5a0a9052d9828eac1474e0a3a5051ce826412b3609397049ca824f2c13608bab047822e6c11e08bcb046822eac11a08b9b046822e3c11a08bc7053821e9c12e087a7047821e5c11e087c7044821e3c112087c5046821714112085a3049c9822e4c10f4608593042c582161c10bdc0e7d40e7ec0d602bf606d035f7033809f7819c04fdc0de067d2067013f7034819f2811404bb40ca045d2065022df02d806fb815c02f7c0ae017ee05f02bdf02c815fa815408b740aa045b2055022fd02080f6080f403b0407a02d8203d01dc101c8066080e405304072037ea015,0x76d07580743072106ff06dd06bb06a60691067c066706450630061b060605e405c205a0057e055c053a051804f604d404b20490046e044c042a040803f303de03c903b4039f038a03750361034d032c030b02ea02c902a80287026602450224020301e201c101a0017f015e013d011c00fb00da00b9009800770056003500140000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0xb802000e206c03401400617004001c40dc06c0278134061bc0be050027c134096c105d8104077440920450218109aa0c505e02e0147c20de06e03601a00c1e28134093f20f5072f5832c157f60eb055f783ac157f60ef075f683ac157f60ed075f783b41d7ee0e7053f7839c14fd20e7053f4839c18fde0e9073f6839418bd20e5062f903a81cc0e405173828fac1cfca0a3eb072f383976c19609bdf06d826fec1be0dbdd06d826fec1ba0dbdd06d832f7c1ba0dbf706f835f641ae097f706c835f641ae0c7df06c835f5418a095f506a8317741aa0c5d906a8317c81b40d606a024b6c127ae093db06bea824f6c1abae0d5e406a03301900c50426082f413b820bd056e082f4177f20c105cfa02f01700b20520253d412bea0a5f505ede8297d416766095,0x92c08d50871082807f907bd07810738071506f306d106af068d066b06490627060505e305c1059f057d055b0539051704db04c604b1049c048704720450042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520216020101ec01d701c201ad0198014f012d010b00e900c7007e00690054003f002a00150000) else (if page < 17 then (0xeac72d07501aaaa022810800a00268832e8320091da8e820f203975707901cbb583f80fddac1f807ce286ede046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b50581b4c57faa808604200180097e04001fc0f407602780fa2007102680bc040011007003280080038810407c03c01c00800237c08e01fc0fa06101d808003a01abf01fc0fa07a038817807c02f8003841820be05e02c013340038818408203e01e00a40410007c83941b00c505c4001f80e106f03681b00d40680332000f907b039418a0b8ff07903bc1c80cf0514001f20f607903a81b00a90517141980c804e0240038010f907903841b40d90494001840bc05802800f804001f00d003bb817c0b0057829811d5809e04c024c06e02c00bfc8384182099049ee02f014009d049ff03c01de0ea073033b8a0fe066032012607ee283f01980c804981f33813c090047822810d500930147f838418209f049c001c20c105f02f01700af048d54049f103701b00c205e02c014008202d0105f028013e0930477a83a01600a90535782881240910478213d01820bb05b82901299e0af051024811e084b802000e2068027812406002fbb051027c1360860424780bc03e010007c034016d9054027813207802400a003d2e03700f806002f015009afc07f03d01d80e206e03080fa000fe07a03b01840bc05802800f8041f80c105882b40f802e0145f810007f03d01d80bc03e,0x1090105e101f0fed0fbb0f960f710f4c0f340f1c0f040eec0ed40ebc0ea40e8c0e740e5c0e440e2c0e140dfc0dbd0d660d020c910c200bbc0b650b010ab70a4609fc09b3094f08f808af083207e907930757071b06d20688063e05f505d305970533051b049f0463042703de0395034c02e8029f024801e5018e012a00ad00570000) else (0x702358e282a41440920488228113c80cc064031412b2e03700f806e03001780a80536004001840b004f024808003f69813801cb4c09800c5d0051027804401ee406a033018a0a904882275813c09804b821bb817c0b005782a811d9809c0480234114084aa800a0030013b81bc0cf066831811c04eb802000fe071036013c09a030bc03b01b807c03a0190065e02c015a0aa05202334018a0b0050024410b7004001c40dc04f02680c005b7004001c40dc06b02680c0023c009003501980c80600085c010007103701a009a030be02000fa0740360170079d58e0606a03301925c06e01f00c005e023bf02000fe07d037017807601fbf02000fe07303700fae208003e81e80e203b01780b7241520a20490228113c80e004c01a80cc0640300063761abfc01c80d4069033019009002801174038b81bc09e02f8003e81e80e807103701b00d003c0184001fc0f407603700f807803b015006bd01b807c03c01d80c005e02a013006bc81da0e606682b41459a0ad051024811a086cf051024812208f04266830415a0a3048ed03381980cb04573035819c0c8063f202d01580a8022009002800c004a881c80b405602a004a1207202d01580a8012c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eae9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060db46af06b03500ac054d60687067013ad415fc130018e58717073019b961c0c1c8064e2c6ed0720193581a1c19804cb005550490240024010afc555049004bab1d041e0070,0x11d711bf1169112d10c910651040101b0fdc0f860f4a0f010eb80e860e300dcc0d770d2e0ce50c810c1d0bc70b700b190ada0a900a2c09e2097e093508d208ba084b080c078f07120696064d060405bb057f054305070498044e040403d203a0036e033c030a02be028c025a022801dc01aa01780146011400e200b0006400320000))) else (if page < 20 then (if page < 19 then (0x8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede05f028013e09a0476402a013009004482131814c096047022010f700b00548298148088e805c02c01520a60527803a41cc0e406402a3c01a20ce0660320121f80f007683a81c80ccec05e02c015a0aa0467602f015a0aa0520233b01780b005682a8149980ac04e024011a084cc056024011a08a0427e03c01da0e406602b3c81de0e907202afb01820ad0548232000f9074035418a0b8ff07083701b00c104fc600ea05801000640110007f83e41e80e706c02e38a0d5057024005c010aa801f008803c009d041f809303e6b1049c7007601f00e8064019d00e07abc12606a0330192f808003e81cc0b803ce820f004981c38a0b701bdc028013a099047821f601700a004c8258129d00dda071037819005f6c09001b00437817c0a2050027c12c0920448212000c105f02c013a099ff07903841be0d4049554017807c01e004f2070837c1a80cf0494001fc0fa06e03601780b604d01f4001fc0f407103701b00d005e02800fb8a0bb01dff83c81de0e4057828bc81c20df06a027c125dc0be05802bc13608ba204f824812208f0424b00e204d02080bc05a00bfc064027009004101ee7828813e0920478213b819e0be05b82bc1520919d02e80f403e01d80a80350007083781aa0d0062e6032017409801d00638a0cc064027813801e00e7141980c804e0260038018e283c01980c804981c3f01980bc04e824c119c08d5e0da06b0352740ba01f00ec07202a00d74037681a80cc064cc056024c12008d,0x11e01196114d110410bb107210290fe00f970f4e0f050ebc0e730e2a0de10d980d4f0d060cca0c8e0c440bfb0bb10b5a0b100ad10a9f0a870a3d0a2509e6099c096a094708fe08b50869083a07ca0780073706f806af063f05c2059f0556050d04c4047b042403db0392033c02e5029b025201fb01a4015a011100d2007b003c0000) else (0xb002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124a00d003801800a40480089601b007803001680900197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00eb801c40dc06c03401400617004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008c505e028013a09a042db82bc1520a40488223b81820bb05782b411d8a0bc05802b4154085dc05e028013a09a04a6702b812008f045021bc01de0ea073033815d0007083781b80d00504600b002000c8058011b80bc050027412808cce057027812008f0457802c415c0ac0540243a01700a90530290111d00b805802a4148088ca055026811c08c045fd03b81d80eb06502abb01b80d006683281190007c83d81e80e805c4001f20f60740360171f40de06e036c19409ae006c83581a80c804c5c028013209604a02225006801800a404c008fc06e83681a80cc04e6f02f813e09a04b023af81600af055029811ddc0be05802bc1540a6fe06f83681ac0ce04f4b00d803001680a80190007083781b80d80504001c20dc06c0340141a00b0050024411c088d0050024411c08c04458028012208e0460222000e106f03601a00a08003e41e80e806c02e3201300900448218109b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be,0x139c134512ee1297124011e91192113b10e4108d10360fdf0f880f310eda0e830e2c0dd50d7e0d270cd00c790c220bcb0b740b2b0ae20a990a500a0709be0975092b08e10898084f080607bd0774072b06e20699064f060505bc0573052a04e00497044e040503bc0373032902df0295024c020301ba0170012600dd0094004a0000)) else (if page < 21 then (0x11c02e00f003e01d00c80325807d03880ec05e02d014df010007d03a01c40d603b94012407003001480980491e027810406e01f00d006620049018008002200e0065c40ec06e034019c08c026bf81d80dc068033811804d6103b01b80d0067023009a3805c01d808003e01d00a5800fe071030816009e020bf01fc0fa07602f01040777003f81f40e205001780b6000f907a03601920a9f907083781b80d00507e024c0f806a03301923005800f8064022007e805c02c01520a4043ea83141780a004e826af807f03e81c40ca03be705c02c01520a40447702f815e0aa054823a300580208074032008de06082dc13e0990476082dc15e0aa054823a4c06601b00b804e006d505b027006c01cd505b026006c018e505b026006c018df04f027013608afe07b83981ac0b6e605702a014e086e605b02b814e086e405602a014a084fe07e03ec1d40baba04f027013608ad605b027812e086d605b026012e086c8063829c12f0007f03d01b80bc04101f00f00700300105d02000f404101f00ec06002000d00563a0ba04001e808203e01d80c004001a8f017807c037010007c034019e283c81cc0cd05782ac1240868c01a409204501c00800320148c012407002000c80580297c04001f40f405502280f2e008003881b00d004f0187f83841820bc05c02bc1232e03700f806002f013002e3805c01e008003a014005df00fa07a03a01c40c202dbf01fc0f4076038817807d0802400a00200090030012d007803481980c80480145400c00510270130090010a401a00b005002481180117e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00d803cbe02000fa07a03a01700792e03700f806002f013003ac008003081780b005001058010006102f01700b0020,0x144913f2139b134412ed1296123f11e81191113a10e3108c10350fde0f940f4b0f020eb80e6f0e260ddc0d930d4a0d000cb70c6e0c240be80bac0b700b340af80abc0a800a440a0809cc099009540925089b081e07a0073c06d80674061d05c6056f051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xa304f013009001eff06602f814607802600dbf01e00e00518204083ec0be05c02dc1477c04001f40e206b02e00effc1c20dc06c03401411e02f00f807602000f807402d7c04001fc0fa06c02e00eefc08003f81cc0bc03ee106d82ec14009d04a5601b809e03e01e00ec06002f016808003a00be106782f813e096048d700f8076030017809804001d00c8044017bb00b405602a6b106b81680a9ac41a807f02f815009fbb01b40d606a63605b02b806c02ee280e403258104c0062e982a00517ec15c02ec6e0ba01d65f0640123448330099ab819804cbf00ac0165f805400a36103500a997017403ac680b601b63405700bb430320091ac41ac0d402b0152e882b015002c0145fa05602a0058028d600ce0660138099fc0f005f02c015e0a3e046af02d01580a9c08d5e0d702d0153811abc2c00d404001f40c205e02a01400920450106b006702b809c02eb604c024c082039f907a030415a0a9049f1427407a01f00f007603700d7f027812604100f57e049811401e00a004f141ca09e049807a000fe07c83d01c20d605b02664c12004f00f803c0095f81b00c505c0280132094005c001e40e106f03501a00c905002741251e01f00dc03e01a00c804401dc20bc04e826812808cbe05c02dc14609601b710182041a001f40e204101f00a40411802c00dc04001f00c80528203b01800b404001d005f141820b705902bc14c096be02000fa06c0308154079280388194070030014809a3005801b808003e0190045c0100071027813405e02d,0x1174113810e21099105d10060fbd0f590f020eb80e6f0dd80d8f0d050cd30ca10c550c230be40bbf0b9a0b750b500b2b0b060ae10abc0a970a720a4d0a280a0309de09b9097a093b08fc08bd0874083507f6074f071006d4068b062705eb059f056204fe04b5044f03d1036d032402db02b80261020a01b3015c010500ae00570000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0xf2070835818a0bb05002741340940495540880140092030010007c02200ce046af049eb032e8714098048d5c1c50260122e80288130018be02000fa07303600f2f816007f03c81c008003f01f40e206a03301900b405401e008003a011ed46af03881bc0c804fb802000fa0710370134060011d5e17e07901fc0fa07103201780b405402080f8076037f907903841760b7051027c132092aa8110028013406002000c804401dda8d5e07d03881b40cd2c036013407803001680900237004001fc0e206b02680c00232801c00c0052023004554088013c09a0300100064023e00be04981c006c02e0144600b003801000640279701f20be04b00e806c02e0147c839c17c0bb05b825806dda8b4e0a202d01580a9cf8ddbe00e406002d01640ac054024004a000f907903841b80d006782801250007c83d81c20d505c7903841a80be05d827c13a0920474001c20d8068033c13e09daa80490088028013550220050027811406002000880328206c02e010405e02d0100074019da8d5e06a03301933019006a03301900980489b02d807c03801b80980271802c012407002000c8050023ac42300f907083640a803801b8080032014eac7032aa04b80dc06401f00c005e02d0070012aa00bc02200f0026af07001800b405602a7c83c81b40d904c824a4e06a033019004400a0030012aa04b815c06e02080f806e03001780b402200e00276a381c780bc04f01f008003e016008f703781a00cf06502b8144092048023410804e8003e41d40e807202f816e0af05100da5006802480c0052026008d7828813e09204782138183900e406a0330192e802b813002e00c58010007f030815c092020008eb102d01580a95c0a204f02480fe06102f815005dac40fe06102f8153f81f80f90518243f81f80c105f02ec147abc1fc0a303881bc0c97c04001f40e804d02280f001bc08d5e07f02f815009ff80cc064028c0f9c08d5e06102f815009f0007103701840a004f024811406002000f8027fc1900be05181e0090036,0x17141697162415ff15c0158e155c1512142c13e0137c12c8125811e51199113510d1108710210fcb0f810f1b0ec50e790e610df20d810d370cc70c700c310bbe0b4d0b0e0ab80a6109fd097008d60897084b0802079e06f706df067b05e40566050f04c6047a043b03d703a5033502f602ba0271022501c10175013900ed00560000) else (0x2aa0440120084028012406002f0100074022004aa811004802100a004901800bc05a0200088012e00f004001c40dc0610248104053fc0ce05701f80e206f0350192aa82b81500a204900b8051d00dda07f037819005f7e04001fc0e206702f00f806fac41e00709701c40d603e01d80c005e026d6206a0330193f81e009804081f4082018b4850410007d03601a80cc06401e00c005b2e03881b807c03701780a401d0007f03e81cc0dc06c01f00f31c15c0a8053eb103f817c0a801f8003e81e80d804d01e00c005a02400ef5638181f40e206d0337f033015807e03e81c40db40070030010006402c01400880380115500fa07103080f006002d012008003a011fe070027013007e0300057c81c20d605d828013a0920467c839c16e0b005482934015a0a9051028013e092048e802b41520a2050024812208ee046af07903841780a004e826812405a00c8057b51d00d5e17c04001f40e206a03301700790007c83c81c20dc0678280124091f207083741ac09d04968706601f40ba05a02b0076e8028813801ce0468706701fc0be054eac7030be03c00fe07d03780efab1c0c2f807f03e81c40de03bc680ae05600ec0575f8120010be047010007d02d80ec04001dba00c1051028412401e00e5d0060828814209200f00631a030416202e0166b0067028813c09203f81840bf0007f03e81cc0dc05c01f00f38019c0ae03f81c40de060d620e00305540148044014009e0617e07f039010007f03e81900bc05702780fae008003881b80ce0490180047ab1c0c2e007f03e81c409a0450180046000fa071037013406002000e8046aa04400a004901800b404001f008e682f01600ad0550292000fc07083781b00d4068033013bc08d5e07f02f815003fc08d5e07f030817c0a9c007d03881840920380100074032011eac7030b802000fa0710370190092030008eda35784601f20e106c83500a802000f8064011d58e0617003f81f40e206402801240617e0aa80f906c034019e0c90420064022009eac70303f81c40de064aa8110027812406002000e80463005702480dc04001900455400c8044014009,0x183e17a4170a1699163615dd1591152d150814a41472141c1391132d12ca129b125c11df1193113d10c110340fde0f7b0f320ecf0e6c0dd20d450cd40c8b0c320c000bb40b4e0ae80aa90a840a2009c7096e092f08c90866081007eb07ac071206ae062e05be054b05020491044503f9037c02ef025501d5014800fc0096003f0000)) else (if page < 25 then (0x6c02280f006002d010004401c005eac7032aa02000dc06c032011408203e01e00e006002f016808003fd58e060fe07801fc0fa0710320180098048022810407c03801800b404001f00875638183f80fe07d03881b00c804f02080f8070030010007ee00e004802000fe07103601a00c806002481140617004001c40dc06c024811406170079038015c09003f81f40e2064030012406002ef2072033c1820be05782a41440920425c02500f004001f40e2049022810407003001680a6301100248114082030016808003a019008f802a0100071037012408a04101f00f00600290100067c81dc0e406082f815e0a9051024811c084dd807f02f815009f550220090042014009e04501800b4040019008d5408f83380dc04f02481140600200088013c015c0a204902400e001f00780139f1c540de04f017eed31a03f81f80f0070830417c0b804f824c0e006402a01040700300106870bf05c02300fe079033810007d03881900a804f024811407c0300100067ab1ac4aa80d404001fc0fa06e036010406002f016808003e01d0070030009d58e0617007802000fe07d038814008a04101800b75895502f811e06a02000fe07d03600f807802000f807401c0049601b008a03c01800b400bfc0fc06082f812604c02400ebab1c0c28207f03e81c40c8049022810406001d00cdc010007f03e81c409204502080bc05b0007e03c81e00e106a030417c0b804e026012609104001fc0fa071032015009204502080c005a02000fc001c40d804902280e006002d0100074032011a083c010007d038812408a041016808003a019bf2170079033815c08003f81f40e206e032015009e04902280f8060020008f3e38a81a80cdfc0fc05702400f804101f8043f81f80ae04f01f008203f00f4001f20f207203601820be05b82bc1520a2049023810918057027013009302c010405c008fe07e024c102071020d54067021010007103701b00bc050027811406002d010004400955015c0ac03e81c409e04502080f006002f01680a404001ff003e81c40a004902080c005a02900cd3825c11e06701c80dc05e02a014009e04902080bc04001f0024001820be05c02c013a091ff079039017c0b005782a41440920488212000e106082f81700b004ef801f40e2050024810406002d0148023c00fa071034014008203001680a40110007f83c81c80de06082f815e0a9051023b8a0fc07902b81580a204e024810007103701600a004f024810406002c01000640230007f83e41e40e4070836c1820be054828812409001b0042000ff07c83c81c20de06d035017c0a9051024a000ff07c83d81e40de06c035017c0a9051024b7817c0a004f82000a004101f00e006002d0100074028011cb814007c82f812c080038810407803801800b405002000ff802d813007002080e6e008003e81c40d004f01800b78a0f90798107701980bc056028013a0940480212c008003081780b004901000477014007c030017809804001100700222004f02480c005e02000c8046000e106082f01700b0057827f3819009003881840a2010aa817009404401fc0f006402b813808003f01c40a004101b80c005c02901100800231007f03381900a805102700fc03001400800231007f03201580a805102780fc05001800a0040011,0x255b24ec2411230f224e21a9214520a020231f7e1ef31e421db81d791cdf1c521be21ba31abb19c618d1182a175c170516a215fb157d142f13981300120b11d91176111310610ff00fa70ed90e180d9b0ccf0c780bee0b970b1a0a9d0a120905084607ae071606580597054e04ea04ba044a03e6036a030602a2024c013d00a50000) else (0x2d383f019007c02455507e02b80f802eaaa0fe05701f805d74019809802600639f83f01e007c03855506602b809802ed5e09302d01580a95541fc0a803f00a2e803f013007c00c76030415a0a9051fc83941780a9049f4030415a0a90535d00510240021abc1e00930385d0051027803d74014409c00e7902e816c0b39702b80e406e03200f806e03001780b402400e0025f81fc08003f81f40dc06402f015007c037011004a820f006602000e206c02e013c09a0300100044019ac4aa811e06a01780a803e010007c03a00e0027e03c81ba0d4067833017c0a2050027c1240849782000e206e02481140700300148093c81a80cf06082f814409f04e8248109fc0fa07603881b80a004d01f00ec0610007d03a01c40d603e01d80c005e00e8003e81e80e206501e00e00600290134001fc0e206702f014007c030017803a000fa07a03a01840b805802800f0041bc0d705f02ec1440a004f8238109a00cd0580288140099049024411d7408003d010407603701800a80417e04001fc0fa06b02f013c07de40df06a02e014009b04c8252c008003f81840b004900f8046fc08003f81f40ec06e01f00eec007d03881840b005001000763c05702780f804001f00c803ac008003e81840bc05801000765c06e02080f805e02a008803b901c00a803501980c80600144b80dc03701800bc05201f0075c01000710370140092041014d0010007102080dc05a02000fff03b01c40c205802780f80417c04001fc0fa07402680ee5807103580ec06002d0127f03e81d80c203b00f8077f815c09e048010407e010fe06702b813c04e02080ff7817c0a004f82680b005001800800320110047f03e81e00ec07583381940ae0556d82f81780bb05902a80754003e81c408203e01c0080023c507903781b60d006783341820af0510248083f80b605701f008203f00ff6a0e2846014409c02d016009204101b8080032011a083c815c0a204c02000fa0710370190092045018008003e018008e702b80fa071037019009204502080f806002000f8064023f80ce06402d815c0a204e026012409003e01c40dc04901f00e006e030010007c0320110024001c20c105f02e015a091e283f01f20f0066830415806002080c0041e40e006a033c17c0ae051028012408403000b803c018e284001f80f907803341820ac0300104060020,0x1aba1a7b1a3c19fd19be197f1940190118c218831847180b17cf179d176b1739170716d81633158e14e9144f13b8133a12bd124111c4114710ca104d0fdd0f6d0efd0e990e360dd20d6e0d0a0ca60c420bde0b7b0b170ab30a4f09ed0996093f08ea0894083e07a7073706e1067d05e5058f04e8040f0351022b01d4014900980000))) else (if page < 28 then (if page < 27 then (0x6362aa83c015c09203800baaa838015c0a2049018005d9c0cc03501980c804e0265f00fe07d03a01c40d603cfe07001f80d40660320183e41760b705782a412c0368800bc05a020008802c01128034012406e02f01480463807d026808003a019008ca009203701800bc052024bf01fc0fa06e02f01040771c03e813404001d00a0046e007d03881b80d005001871426c07602080ec06e016c6c55506602d812404c01b5c00fe07103601a008202fbe02000fe07d03a01b00771c03e813405a02000e80523805c02080ec03e01d00cdf810007f03d015c06e01f8c01600ae03701000640291e02f010406e01f00c803a5806c02080bc05a0240064001c40dc04901480980237003e81c40d005002080b6f808003e81b00aa01daaa0fc07002480f8060aaa0fc04f02480f801eaaa0f006602880e004cd5e0e003f817c0a801faaa0fc05602880f802caaa0c804c0248090018aaa0c804f024809001ee006703200e2051008d55070028813c06000f55507002a01440600144600ae049010006400f55415c0a204c00b8031ac40d406603201680a95541fc0a204c01f80315541fc0c804901f80915541fc0cc05101f8099f20d705d82dc13e036e046af030817c0a801fbe05b828c13e09901b7403241820a90520247e41600a905182601211802c010403a01900b7282e814408a04300ea3005801b807c03a0198e01f40aa02000e806be41920a905302901110007f83e41ca0b7054e682ec13e09d04cf3f07f03f00fc07ce7e0fe07801f80e174813809000e0042e9027812001e0085d204c0240030010b4e0c804f012003d74813c09800f0063e41ca0b0054829ae9027813801e00e5d204e0260038018,0x135f130612ad1257120011aa115410fd10a6104f0ff80fa10f4a0ef30e9c0e430dec0d950d3e0ce70c900c390be20b8b0b350ade0a940a4809fc09b00964091808cc0880083707eb079f0755070906bd0671062505d90590054404fb04b20469041f03d6038c034202f902af0273023401f501b60177013800f900ba007e003f0000) else (0x6402e816c0ae024010407f900b6057027809004101fff032015c09e024010407fda82300f907903841b20a204e02480a8041010007c032008e284001f20e705c02b813c09803f810407ffc0ae04f026008203f00c75638183981c80660327f03881840b004f02080f00700300178082400dc05001f00ec05e02d010007402200efc04001fc0fa07403880ec05e02d012554088024010805002480bc05a020008f030bf05f01e407f03e81c40bc03e01df5638185c010007d03881b80a00490187803b01c00b403e01d00c80580220088003e81d00e205c016808003a01a008d04100071037012408a030010004401dc08c6a17e05d01fc0fa06e0308150083b80bc03e01800bc04c02000f805801d5c06e02800f806002f016808002200baa81100420140092030010007402200e8003881b80d805001e00c005a0240067f83e41e40e406a033c1820be051024a000fa071037014007c03b01780b401de40d406782f815e0a004f8268125b80cc05e02b01400940480234117f40a004d018008003a0190088022b014409c04901a80cc06401600722208003f81b80ae03e010007c01d4007803000f8074028011007002fe814009a030010007402801100776a35785c010007d038813c092030f206782f81760b005782b414a08e8003e81e80c202d012808003a011e283e41d60d405d82dc15a09f0497903841b00be05b828813e0990494001fe0fb07c83ac1bc0d405f024af012407c03b01b808003e01d00cce013c09a04101b807c03a01a00cff03e81d80dc04f01800bc04c01fbc05801f008003e01900b00380117007c03c01b807c03a01a00c803b6c19a0be05d82c015a0aa01d4001820be05b02b8152099048d5403e81c409a03000e8064023e40df06e03581780a004e8233f81f40e204f01d807c03a011e004e02480d406603201800397c09602000fa06b01d80c005b100278124082029010004401d1e03f818407602000f807402de40d406782f814009f04d023af811c04001f40b603b01000763803c00f8074028011005ca00e204901c00a4048011b802000e206702800bc053e40d606682ec14009d048d602a013c09001280780215541e40f004f02480e001eba4555078026012407000c4b00d8030016809003a0118003e41e40e706c02dc1535541500a204f00a004401ef006601c00b405602a0133c019007003501980c8048,0x1b231acd1a771a21196018d5187f183317aa172016a3162315a3152314a8142b13ad132d12b1123411b4113710ba103d0fcd0f5d0eee0e7e0e0d0d9e0d2f0cbc0c4c0bdc0b6b0afb0a8a0a1b09ab093c08cd085e07fb0797073106ce066c060905a5054104dd047a041603bf0368031102bb0265020c01b3015c010500ac00560000)) else (if page < 29 then (0x10007f83f01c20da06c035019e0cc064f3e38a81fc0de02f8003c81c20d806a033c1920a00497f03f01f20f007083241820ae049024010007d03801900a804101f00e006002f0100040009c08d0e17e08003e41c20d1064831417008003f81b80a803e8e04001f80f207803841b00d406603241820be05e02b814409804902400fe07d03801bc0c804d0178080023bb41fc09303881bc0c802fe2a0fe07e01f00e206f017fe02b013807c02080f79f1c540e206f017fe03e41c20c906082f812407c02080bc02200f0024001c20de06c0324182091fe07e02f81780ae049810407e02eb804b80fa071037019c09e03e01800bc0231808003f01e40f007083601a80cf06603240f007002601140820380100064011f80f907083301920c104c8107ab1ac42f810007c83901c20c905c01fc0fa07103301900794105b01fc0e206701f00e006e030014f142000fc07c83901b00d406602f81780b805b82b414408403e013008203d8003fc1f20e706c03241717e0be05c01f20e106c030410007f03e81c40d804101f00c005f7e0be04001c20d805002000fe07d03a01c407803b017fe03e41e00e106403041500410180083ab1c0ccbc6352bf05f02e0100070830417c0b805782000fe07d038819009a0450185001f80c805602000e204802080f80600290104001fc0f9072838418a0b805b7e033015804c02080f6000f907b03a017c0b805b829806d5009804001a00b004902080f80780300148080033e00cc06402e816c0ac04f027013008002c012008203f0107f032017409e024010407ffc0c805d02b809004101fff032015c04802080fc077980ba05b02b809804101ff142000ff07c83c81de0e407082f81700b7051024bf81980ba04f013008203fde06d82f81760b6050027c130086e283e41e40d405f02f01760b705702b013e09204500eb301740b604f013008203fcc05b027809804101f80efc00fa071024810406002d01480473016c09e03f813008203ffe07e033015809e04e0240100071026012408a04101f80e006002000cfc83dc1e40e406a02f81780bb05b82bc14409201d7f03f01980ac04e024010007e038813009204501c00c0040019fc06602b815809c04802000e204c024811407003001700800330007f03841980c105c02c015c04c02080fff81980ae04c013008203f00c7c838418a0b8050026410b980b6057027809804101fff033015c090026010407e010fe06602e815c04c02080fe000f907903c01c20de06703301900be057028013e092048022810dfc0cc057027809804101fc001fc0e106a834019c0c504f7e03e41e00e106683040820300107f83e41e40ee07203841a80c105f0288125e40ee07083501a00cf065030412408e020e7032013c048017804401f1806402d813c09c02c012008202000c80239f83f81f80f207802040830007102c014008203e01800800320110070022000fe06e02f010407c03b01c00c005e02000f803bfc1f20f207203841a80c105f02bc144092,0x221d219f216020ef1fc91f081dad1d541cfb1cb21c731bcf1b781b081a7d197d191a185917db16e8169115c515131496138712ef128b124211d1112d106f10190fc30f6d0f170e720e1c0dac0cfa0ca40c4e0bde0b880aa309ff0934086907de077b072506cf066c0616053d04e704830413038902ff02a9021e01c5012e008a0000) else (0x1cf8d8610007e03c81e00e106c03501920b605002480f807002080ec06e02f014807c033f80f907803841820a803e81040600290104001fe0fc07903c01c20d806603241820ba05b02b81500a004f02600e004c02080c0052020ff07e03e41c20cc064830417e07102080c0052020fc05d02700f804101eff03f01f20f007083041500410180083f01f20f0070830417c0a802080c0041fc0fc05402780f804101f80a3b81d60c105f02bc15a08ed5e0fe03881bc0c804ff907083241820be057828813e092020e3407f83e417c0b804f024c08203fff07c833817c0b804f024c09c04101ff141fe0f906602f817009e049813009004101fff03f01820be05d824c075fc0ce06601c40de06402650016c0a804c01f40e204101f00c0041ac0d0e5d02aa047022010007e03c81c20d806a03401980a204901f409a03001000640237c04001f40e807102e0134083fc0a803881bc0c802f0147f033815c071037819005f0007903841bc0d806b030413a092,0xb850a6909df08b8081407cb074e06d1066e061805cc054f04dc045f03c70371031b029d0181011d00c700710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1878 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8630 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011005000201100200004000010004000010010000000000020880820082000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8631 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8631 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8631 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8631 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8631 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8631 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8631 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8631 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8631 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8631 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8631 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8631 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8631 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8631 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8631 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8631 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8631 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8631 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8631 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8631 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8631 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8631 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8631 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8631 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8631 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8631 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8631 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8631 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8631 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 22, refAt (1856+i.val)<8631 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1878) : refAt i<8631 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8631, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1878) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8631, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1878
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x527858b8149e1bce052780b78149e1746052784fa8149e05ba08408205c2a44081702e30205c0b9408170c130205c3844081702670205c2b34081708c30205c2d4408170e070205c090c081702630205c1e9c081702710205c248c081704090205c1e3c081702970205c20e4081704db0205c12d4081704070205c04a40817070f0205c0b14081707070205c022c0817008f0205c02640817013f0205c102c0a4f04790293c0abc0a4f0a050293c0a840a4f097d0293c0a940a4f0d210293c26fc0a4f04a90293c02dc1021040b85488102e05c6040b81728102e1826040b87088102e04ce040b85668102e1186040b85a88102e1c0e040b83c78102e052e040b81218102e04c6040b841c8102e04e2040b83d38102e1246040b826d8102e0812040b825a8102e080e040b80948102e0e1e040b83838102e0116040b804c8102e119e040b80ac8102e027e040b81628102e12da040b82058149e1382052785028149e0f7e05278150825e2096b070f025ac1a4c096b06b5025ac110c096b06b9025ac2adc096b04b50293c028c0a4f08770293c1c1c0a4f08ff0293c313c011504db87118136e1c3204db81138136e03e204db83fc8136e035604db84b68136e0ff604db84bc8136e138204db83a78136e0f7a04db851a8136e0ef602048138c1c3c04e30a910138c304c04e30e110138c2b3404e308c30138c2d4404e30e070138c20e404e302c70138c099c04e302c50138c0b9404e302e30138c385404e303350138c101c04e301290138c138404e307070138c09c409b7008b026dc023c09b70099026dc04fc09b7016b026dc2d6409b708cf026dc136c0a4f051b0293c14bc0a4f052b0293c14140a4f00a10293c028c0a4f08110293c31d40a4f08770293c336c0a4f01090293c2f74161104db85488136e05ca04db87088136e0f4e04db83c78136e052e04db81718136e182604db81338136e159a04db84618136e16a204db87038136e1c2a04db81628136e107204db81638136e066a04db82038136e09c204db81388136e1c9a04db83cb8136e0e8e04db81218136e0eee04db83878136e0e0e04db80458136e027e04db804c8136e012604db80948136e003204db85028136e055e04db826d8149e12e6052784db8149e0596052780f68149e05a6052786aa8149e182a05d48270c111c09c30cf90270c10dc09c3044b0270c0ff409c308770270c216c09c300a30270c035409c300f50270c006409c3085f0270c332409c308630270c219c09c308870270c23fc09c30bed0270c2e2c09c3016f065f409c6152202718171809c605ca02718609809c61c2202718133809c6159a02718461809c616a202718703809c61c2a02718162809c6107202718163809c6066a02718203809c60e1e0271814b809c60f1e02718383809c6011602718046809c6027e02718138813860a3604e1829781386181604e1862681386064204e18643813b204e30a910138c304c04e30e110138c2b3404e308c30138c2d4404e30e070138c385404e3070f0138c1c1c04e3008b0138c05ac04e300990138c024c04e3093f0138c0b8c04e302e50138c0b1404e302670138c20e404e302c70138c0cd404e304070138c04a404e307a70138c090c04e302970138c1e3c04e300190138c281404e302af0138c11e404e304db0138c0b2c04e302710270c1f0c09c309f10270c0a9409c301ff0270c07e409c3077d0270c1e0409c302dd0270c0a1409c309c70270c27d409c30ce90270c389c0d3504db85488136e05ca04db814b8136e1c2204db81218136e0f4e04db81578136e08f204db81718136e182604db81338136e159a04db84618136e16a204db87038136e1c2a04db81628136e107204db81638136e066a04db82038136e025204db83878136e0e0e04db80458136e013204db84678136e02b204db809f8136e04c604db82048102a08f3078f023cc07c408f3022d023cc341408f30785023cc23bc12e5040b83878102e1522040b86098102e1c22040b85668102e1186040b85a88102e1c0e040b81218102e052e040b816f8102e1622040b84b68102e1382040b81648102e1286040b8205811e601aa0479806c80d7a081702af0205c0ac408170a910205c0b8c081709eb0205c27a4081702d30205c1c84081707290205c0434081701130205c33a4081708c10205c308c067d0409814b810260f1e0409861581026178a040980f88102612da0a628203c1c3c080f061b0203c2b04080f041b0203c0284080f00a30203c218c080f07070203c219c080f008b0203c023c080f013f0203c05ac18b50335870a80cd60e1e0335834980cd60c520335835a80cd608860335835c80cd6156e0335829380cd601420335843b80cd60e0e0335809380cd611fe0335858b80cd601160335800f80cd6011e0335809f80cd6137e0335805a8379a04870e110121c0a5c04870a910121c304c048702e50121c0b8c0487078f0121c394c0487022f0121c099404870e610121c3a7c048702bb0121c089404870ea10121c087c0487021d0121c0864048702130121c14e4048708250121c39ec048709310121c39a40487098b0121c2654048702c10121c090c066b02c9019ac2624066b09ab019ac0b6c066b0279019ac3a04066b0407019ac02ac066b040b019ac11cc066b0409019ac150c066b04e1019ac0cd408f30479026dc318409b706e306e24102e081604db82ce8136e0b8a04db82718136e0b6604db82d38136e08f604db87518136e003204db8014836ba08e701770239c3a2c08e7015907434101e0b2e040782e08101e080e047382df811ce09b6047382d6811ce0b4604738239819c60e1e0671800c819c600520dae829cc3a7c0a730ea1029cc084c0a730219029cc08740a73021f029cc08940a730e11029cc394c0a730e61029cc09940a730a91029cc0b940a7302e3029cc08bc0a730297029cc304c0a730ea5029cc3a9c0a7300a7029cc2b1c0a730ea9029cc0f840a730453029cc19040a730cf7029cc14e40ce3068d0338c3aac0ce1) (ReplayFast.packedGroup 3 0x40b80938102e023a040b80918102e0d36040b843a8102e01460b3e8203c186c080f0ac10203c18b4080f04f90203c18c4080f00a10203c028c080f08630203c21dc080f08670203c221c080f08ff0203c2c5c080f0b870203c379c080f001f0203c02d4137d02718548809c6182602718708809c6159a02718461809c616a202718703809c6107202718163809c604ce02718172809c60f4e02718131809c604860271814b809c605c6027183c7809c604e2040784918101e08120407826d8101e096a040782038102e0252040b82058149e088e0527867c8149e086e052782258149e10ee0527842d8149e0142052780518149e01aa0527842f8149e10c6052784338149e110e0527847f8149e15c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4db01b7c378406df036f0293c0dcc0a4f083b0293c21dc0a4f0d210293c313c0a4f001f05594136e002604db8442824ba096b013f025ac0a5c096b0a91025ac304c096b02e3025ac1e3c096b0c2b025ac2f14096b01ed025ac07c4096b0b4d025ac0b04096b09e9025ac044c096b05e5025ac0cfc096b001306f04102e159a040b81728102e05c6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa301b7c028406df040b01b7c1c1c06df008f01b7c2d6406df0acf01b7c21a406df086501b7c218406df085d01b7c2b3406df0c1301b7c2c4406df089901b7c216406df) (ReplayFast.packedGroup 0 0x1b7c0b8c06df02e501b7c029406df))))))
def a0 : List (Nat × Nat) := [(289,0xfc07c83c01c20c10540104060020), (312,0x3f81f80f907803841b20ce064030417c0ae05002480fa0710260104060020), (410,0x7f03c819c0cc064031415c09e04c02000fa07102d016009c04c0228104060020), (439,0xe285041fc0fc07c833019009c049024010007d03881680b004c024810406002f011008003e019), (515,0xb804601fc0f2066032018a0ae04f02000fa07102d016009804501800b8040019), (516,0x3e41e40f007083781ac0ce06603201820be054828013a092), (517,0xe283f81980c803881bc09802f), (569,0x5b02a013007d03a01c40b804d02080f8060020), (572,0x4001f20d406603141820be0548298140091), (602,0x5041f20e106b033c1980c806082f81520a004e824810007d03881b809804101800bc04001f), (621,0x2c0024812002f00f804801e004), (624,0xfe07903301900c504f026010007d038813c09804501f00c005e018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87702a1c12d40a87053902a1c1ff40a870b6d02a1c27a40a8702c102a1c03040a8700bd02a1c234c0a87070102a1c1bfc0a87095502a1c276c0a8709d302a1c354c0a8706d902a1c28540a87054302d1c229c0b4701c102d1c007c1a190543814b8150e0f1e054382938150e0902054382f38150e178a0b4c829cc049c0a73011d029cc048c0a730875059f412d60e1e04b58088812d61bf604b58045812d602b204b585b9812d602d604b5809f812d60a9e04b58560812d609ee04b58313812d610c604b5843d812d610da04b5847f812d617c204b585c3812d6146204b584fa812d611aa04b580a4812d60e4e08c08138c2a4404e30c130138c20e404e302c70138c099c04e302e50138c1e9c04e302c50138c090c04e30e110138c0a5c04e302e30138c1e3c04e30acd0138c230c04e308710138c2d4404e30e070138c09c4096b03d7025ac21cc096b0b07025ac18bc096b0449025ac15e4096b0699025ac1b14096b0b29025ac39c4096b0707025ac0284096b00a3025ac0294096b007d025ac23fc096b0ab3025ac221c096b0867025ac218c096b085f025ac216c096b0897025ac215c096b0883025ac0dbc096b052d025ac06d4096b0527025ac392c096b05f5025ac022c096b008f025ac0264096b013f025ac34dc096b0c75025ac239c096b010f025ac2874096b0b3f025ac0abc096b0ba1025ac11e406e1036f85ca80dbe003e036f849780dbe13e2036f86d880dbe026a036f805b80dbe016a09ea8138c384404e30acf0138c21a404e308650138c218404e3085d0138c2a4404e30c130138c2b3404e308c30138c2d4404e30e070138c20e404e302c70138c099c04e302e50138c1e9c04e302c50138c0b8c04e3027101b7c06d406df01c101b7c06ec06df0e1501b7c2c4406df036f025ac106c096b0447025ac0e2c096b0403025ac33e4096b0437025ac112c096b03fd025ac342c096b090d025ac102c096b0877025ac2264096b085b025ac0284096b00a5025ac004c096b00df025ac223c096b085f025ac220c096b0863025ac219c096b0887025ac23fc096b0be1025ac335c096b013506f340dbe1622036f870a80dbe0e1e036f856780dbe1826036f817280dbe05c6036f838380dbe0116036f804880dbe011e036f804c80dbe027e036f85ac80dbe080e036f820580dbe119e036f81b7812d610f604b5828d812d606be04b58254812d610c604b5852f812d60dc604b58529812d610be04b586cb812d60daa04b5842d812d611ce04b5844b812d610ae088281b7c023c06df070701b7c0dbc096b0321025ac243c096b06e3059c409c60e1e02718548809c6182602718708809c6159a02718461809c616a202718703809c6107202718133809c605ca027183d3809c604860271814b809c605c6027183c7809c604e204b58496812d60a4e04b5825a814e60a720543820d8150e1c420543821b8150e0896054382088150e0226054386268150e027e0543809c8150e02ba054380458150e0de60543837b8150e1bda054384fd8150e1412054384888150e0566054381708150e0f22054380d58080a0a73078f029cc0a5c0a730527029cc1c3c0a730acf029cc2a440a730c13029cc20e40a730263029cc0b140a7302e5029cc0b8c0a730707029cc14e40a87040b02a1c150c0b47008b02d1c023c0b47009902d1c04fc0b4708cf02d1c165c0b47069b02d1c15ac0b47087b02d1c17940b47086302d1c299c0b47085f02d1c0b040b47085b02d1c27040b47089702d1c2f140b4707bf02d1c23d40b4707fb02d1c0a941a410597809f8165e159e059784348165e10ca059784308165e01460597863a8165e0226059785ed8165e1596059784508165e0be6059782a68165e10be0597844b8165e10ee059784318165e10ce059784438165e11fe059786278165e1bce0597847a8165e0582059785e2827020a870e2302a1c38640a87007d02a1c07c40a8701ab02a1c1a6c0a87037302a1c037c0a870001064d414e60e0e05398387814e6152205398609814e6107205398163814e605ca053983d3814e6052e05398171814e60f1e0539830d814e615820539867a814e60c5a05398318814e60b9e05398050814e6014605398052814e610c60539843b814e6022605398433814e6110e0539847f814e6162e053985c3814e618ea0539809f814e6026205398045814e61a6e05398711814e61c3205398039814e600f205398473814e6044e05398300814e6053a0e34825ac1e3c096b0297025ac149c096b0acf025ac21a4096b0865025ac2184096b085d025ac099c096b0a91025ac304c096b02e5025ac0b8c096b0e15025ac12d40a73041b029cc111c0a73038b029cc100c0a730cf9029cc10140a730437029cc112c0a7303fd029cc10440a73040b029cc21dc0a73085b029cc22640a7300a3029cc02940a730c4d029cc217c0a73088f029cc04ec0a730863029cc220c0a730867029cc24bc0a730887029cc2cd411fd04b5870a812d60f1e04b5814b812d60a4e04b58387812d6152204b58609812d6107204b58163812d6058a04b58172812d605c604b58383812d6011604b58047812d6013204b5809f812d6080e04b58205812d6119e04b5825a814e60a3605398297814e6189a04ec8293c1e4c0a4f01ed0116412d6152204b58205812d60e0e04b58162812d6011e04b585ac812d6012204b58387812d6159e04b58609812d6107204b58163812d604c604b58171812d6096a05278293814e6157e053982b5814e610f605398254814e610c605398371814e61a4205398529814e610be0539800d814e6003e0539836a814e610b6053985e1814e6112e0539850d814e610ae053984418239a0a4f02630293c2a440a4f040b0293c12d40a4f013f0293c02440a4f0acf0293c21a40a4f0c130293c20e40a4f02c70293c0b140a4f02970293c0b8c0a4f078f0293c31d40a4f01130293c0dbc0a4f01f10293c321c0a4f0bc70293c08b40a4f04830293c2b2c0a4f02c90293c1e440a4f085f0293c356c1139) (ReplayFast.packedGroup 3 0x3ff02d1c10040b470b7502d1c341c0b470d4102d1c21dc0b47053902d1c22640b47085b02d1c223c0b47085f02d1c218c0b47087b02d1c21b40b4708ff02d1c014c0b47040f02d1c321c0b4701ed02d1c2edc0b470c2b02d1c2e741219005384978014e0e1e0053863e8014e166a005383798014e0dee005380298168e02ae05a385858354a0a870a9102a1c1fc40a870dfb02a1c04440a87070f02a1c2b440a87086502a1c21840a87085d02a1c2afc0a87086b02a1c0b940a8702e302a1c029c0a8700a902a1c02ac0a870c1302a1c20e40a8702c702a1c098c0a8702c502a1c0ac40a8702df02a1c1c1c0a87008b02a1c02440a87008f02a1c025c0a87013f02a1c05640a870b5902a1c2dcc0a87))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a3871f8168e1c8205a3803c8168e0f2205a380d58168e0bfe05a384bc8168e1c6a05a383bd8168e0ec20c9682a1c04440a870a9102a1c1fc40a870ad102a1c21940a87086102a1c21740a870abf02a1c21ac0a8702e302a1c0b940a8700a902a1c02ac0a87026702a1c0a5c0a870c1302a1c1e3c0a870dfb02a1c150c0b47043d02d1c10640b47) (ReplayFast.packedGroup 0 0x168e0c4e05a385488168e1826))))
def a1 : List (Nat × Nat) := [(41,0xeac7032aa02000fa06e036019009a04502080f806002f016808003e004), (312,0x7f03f01f20f007083641900c105f02b81240710260104060020), (439,0x1c08d5e55404001fc0e206e02c015c0a804902280f806002f010007c032004), (602,0x1d581fc0c8057027810007d03c01c40c8054026812008203801800b8050020), (659,0x4001820be05c02b41520a0), (668,0xd5e0fe03881bc0c802f), (673,0x3f81f20e106c83301900c105f02b815209e04902000fa0710268104060020), (715,0x5042000fe07903841bc0d606603141580a004902000fa071037013009204502080c0044019), (721,0xfe07c83781b60d4064030417c0ae056028013e092024010407e02e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa90060c02ac01830e110060c090c018300210060c09c4018302250060c0884018302230060c0aec018302670060c0ac4018302df0060c1c3c018301110060c0a1c018305390060c030406df008b01b7c1bdc06df070701b7c1c0c06df043d01b7c0ffc06df044101b7c100406df0b7501b7c341c06df0d4101b7c109c06df085b01b7c24bc06df020d01b7c217c06df089d01b7c053406df0d5f01b7c333406df08bd01b7c05c406df0a0b046040306022200c1838780306152200c183f88030605ca00c183d38030604c600c18121803061c2200c1814b80306182600c1817180306012200c1804b80306013200c1809f8030602b200c1819a8030616da00c183fe8030613d200c1806080dbe017a036f846980dbe0e02036f837f80dbe13a6036f86a980dbe0902036f819e80dbe0bce036f85e282f1a050f04190143c188c050f07070143c21dc096900cf87088033e048600cf80108033e04e200cf815d8033e152200cf86098033e107200cf81638033e04ce00cf81628033e05ca00cf81718033e159a00cf84618033e10e200cf85a88033e1c0e00cf806780a1e07ae0287843980a1e160e0287831780a1e0892028782bc80a1e0d320287836280a1e0a5a0287859480a1e1ce20287805080a1e014a0287847f80a1e15660287844380a1e06de0287843380a1e11060287843180a1e10ae0287842f80a1e10b608968138c088404e302230138c2a4404e302e50138c1e9c04e302970138c304c04e3078f0138c085c04e302110138c393404e30cdf0138c23ec04e307970138c1ddc04e307470138c1e3404e3028704da4033e1c2200cf85678033e10d200cf84328033e10c200cf842e8033e152200cf86098033e159a00cf84618033e16a200cf87038033e004200cf81128033e044600cf815d8033e107200cf81638033e04ce00cf81628033e048600cf81728033e05c600cf81388033e081600cf806781016088e040581c58101608060405867c81016080a05ad821b816b6089605ad81fe816b609c205ad843b816b610b605ad844c816b6014205ad8052816b6088605ad842f816b6111e05ad8431816b6110605ad8433816b6125e05ad8443816b617c205ad858b816b6087205ad809a816b602de05ad84f8816b60e3a09f4821cc33e40873085b021cc217c08730863021cc219c08730887021cc23fc087300a3021cc101408730acf021cc21a408730865021cc21840873085d021cc313408730de7021cc2e3c08730411021cc0b0408730d0b021cc2f34087308dd04594033e152200cf87088033e05c600cf81728033e182600cf81628033e04ce00cf841c8033e058e00cf80108033e057600cf85668033e118600cf85a88033e1c0e00cf81388033e081600cf83878033e159e00cf81128033e044200cf81118033e0f4e00cf81218033e0e0e00cf80458033e011e00cf804c8033e027e00cf85ac8033e119e00cf8067810e6157e043982b5810e60d2e0439843d810e60a3604398443810e610ee04398431810e611fe0439842f810e610b60439844b810e610ae04398441810e6066a043982f2810e60226043984f6810e60e420c7c819ac10e4066b07d5019ac25ac066b0797019ac1f94139100cf85488033e05c600cf81728033e182600cf81628033e04ce00cf841c8033e058e00cf81388033e081600cf83878033e0e0e00cf80458033e013200cf84678033e027e00cf806780cd60126033583d380cd604c60335814b80cd601420335805280cd618ea0335816b80cd602260335821c80cd60b2e0335827680cd60be60335816580cd6125a0335819a816b601aa0c30821cc1dd40873095b021cc259408730749021cc0acc08730797021cc2024087302af0682409c60e1e0271820d809c60e0e02718045809c6011e0271809f8101a00430a910010c304c004308390010c0b1c004302670010c0b14004302430010c3844004302970010c0b94004302e30010c1e3c004302710010c1fc4004300ab0010c029c00430abf0010c21ac004308c30010c2d4400430e070010c10e4004303d30010c21cc00430d130010c18940043043f0010c33fc00430b290010c01f4004301270010c1c1c004308570010c2acc004308830010c150c004305230010c06d4004305270010c17ac0043070b0010c04540043008b0010c023c004300970010c04fc0043091d0010c27a4004308e70010c03040043002102d6c354c0b5b06fd04ed4150e0e0e0543803e8150e172a0543800f8150e125e054384f88150e0126054380188150e01160543837d8276a08730a91021cc1fc408730abf021cc21ac087302e3021cc0b94087300a9021cc304c08730839021cc099c087307a7021cc0b1408730297021cc1e3c0873070f021cc044408730543021cc06d408730923021cc149c087305ad021cc14e4087305bf021cc17040873040f021cc10e40ce3013f0338c04e40ce3015d0338c022c0ce306f30338c1bdc0ce30b0b06a9410e61522043983f8810e604ce04398200810e6036a04398088810e605ca043983d3810e6052e04398609810e60ffa043985b6810e613d20439821c819c605fa06718160819c6169a067180f8819c611ba0cd482e0c04440b83070f02e0c1c1c0b83008b02e0c023c0b83013f02e0c05640b8309e902e0c0b040b8300bd02e0c27040b8308d302e0c1efc0b83070102e0c1fec0b8302a504ed416fe152205bf8609816fe00de05bf803e816fe00ea05bf8720816fe0cbe05bf83c8816fe035605bf871a816fe0ef605bf84bc816fe0ec20c9682d6c1e3c0b5b029702d6c150c0b5b01b502d6c149c0b5b0a9102d6c0b940b5b07a702d6c304c0b5b092302d6c04440b5b070f02d6c0b8c0b5b00a902d6c1fc40b5b083902d6c099c0b5b055102d6c2b040b5b041902d6c189c0b5b062302d6c218c0b5b070702d6c21dc0b5b087b02d6c21b40b5b08ff02d6c2e1c0b5b05a302d6c022c0b5b013f02d6c238c0b5b0b6d02d6c27a40b5b061d02d6c0d140b5b02c102d6c2d340b5b01f102d6c237419a9) (ReplayFast.packedGroup 3 0x5430060c216c018308e70060c14a401830a1d0060c06d4018302710060c0abc018305270060c11e4018305f10060c339c018300410060c2ccc1961002185488008618260021841c80086058e0021813380086058a00218121800861c22002181728008605c6002180108030604e200c18067803060fe200c1805580306014e00c1855f8030610d600c184618030616a200c18703803060182036f81e980dbe10e6036f868980dbe0c4a036f821f80dbe19fe036f829180dbe1652036f842b80dbe1566036f84418150a01830a910060c304c018300cf0060c1fc401830abf0060c21ac018308c30060c2d4401830e070060c2b44018308650060c21840183085d0060c0b94018302e30060c029c0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e30060c1e3c01830acd0060c1a540183062b0060c1afc018306bd0060c1114018305770060c1aec01830d470060c221c018308c30060c0284018300a30060c02940183007d0060c05cc0183070f0060c1c1c018308770060c219c01830d830060c022c018308810060c218c0183008f0060c0264018309470060c2fd40183085f0060c34dc0183) (ReplayFast.packedGroup 1 0x1830bf10060c099c01830a910060c0b94018307a70060c0b14018302430060c3844018302970060c304c0183))))
def a2 : List (Nat × Nat) := [(16,0x1fc0fc07c83c01c20d9064030415c0920388104060020), (96,0x3f81f80f907803841b20c806082b80e005a0260104060020), (312,0x3f81f20e106c83301900c105f82a413e041), (323,0x3f81e40c8057027813008003e81e00e206402a013409004101800b8050020), (410,0x12e07e03e41e00d4066032018a0c105e02c015a0a903700f806002f), (540,0xeac170067833018a0b0054828013009204001fc0fa071037013009204502080c005e018), (673,0x1c08d5e55404001fc0b005702a010406002f010007c032004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c384ac80b0e169602c3810b80b0e04e60a428138c044c04e3013f0138c2b2c04e30bdb0138c17cc04e3085f0138c21dc04e308630138c219c04e308870138c23fc04e30c4f0138c2e2c04e304830138c0b0404e300d50138c2d1c0bdd01f58383807d6036a01f58566807d6052e01f58548807d605ca01f58171807d60f1e01f5815d807d61c4601f5870c807d600fa01f5803a807d60a4e01f58113807d603e201f5843a807d61c4e01f58333807d6165201f58576807d6034601f58695807d614b6090680ccc1c3c03330a9100ccc38440333024300ccc008403330c1300ccc2b34033308c300ccc2d4403330e0700ccc03040333040b00ccc0b940333078f00ccc0a5c0333084500ccc23ec03330e1500ccc07d40333069b00ccc146c0333027100ccc022c0333070700ccc1c0c0333043700ccc1954033301bf00ccc387c0333093b00ccc0664058707970161c1e6c058707a90161c2654058709930161c096c13310271855f809c6110e0271847f809c6152202718609809c60d2e0271843b809c60f1e0271814b809c605ca02718422809c605c60271804c809c6027e027180ac809c602d60271872b809c605ae02718391809c6021a02718089809c61116027182f2809c610fe027183c9809c603da027183ba809c6066a027184b2809c60586027180eb809c617c202718466819d203eb070f00fac2a4403eb0c1300fac384403eb0acd00fac230c03eb0b5100fac381c03eb02e500fac1e3c03eb029700fac211403eb08fb00fac090c03eb027100fac022c03eb06f300fac1bd403eb06f700fac1c1c03eb070300fac0ff403eb03b100fac101403eb0e1f00fac261403eb093b00fac1e5c03eb017d00fac1e6403eb0b4b00fac07d4146d04058111810160e1e04058548810160816040581728101605c604058223810160896040582708101608520405843b81016088604058106810160872040584888101602de040580ae8395207fb0a9101fec0b8c07fb02e501fec029407fb00a301fec102c07fb0acf01fec21a407fb086501fec218407fb085d01fec1e3c07fb029701fec211407fb0c1301fec070407fb01bb01fec06fc07fb0b1101fec342c07fb090d01fec33e407fb038b01fec100c07fb03fd0202c10a4080b00130202c037c080b0dc70202c216c080b08990202c361c080b085f0202c223c080b07d10202c218c080b08830202c0b54080b08670202c2d14080b08e70202c221c080b0c0d0202c00ec17d903b183c780ec6052e03b1854880ec605ca03b1842280ec60a4e03b181b780ec61c3e03b183cb80ec60f3203b183cd80ec60f5203b184ca80ec6132603b1812d8266206df070f01b7c2a4406df02e301b7c112c06df042901b7c104406df011301b7c313406df0ded01b7c04e406df015d01b7c244406df09fb01b7c282406df079101b7c1dec06df02b301b7c0b84040d02718548809c605c602718172809c6014a02718051809c6014202718205809c6182602718566809c61186027185a8809c61c0e0271814b809c60f1e0271804c809c6027e027180b5809c618ea0271816b809c604e2036f83c980dbe03da036f83ba80dbe19da036f84ad80dbe066a036f84b280dbe0e92036f84ac80dbe0566036f83ad80dbe12ba036f816980dbe04e6036f840480dbe13ca036f83fb80dbe1022036f84f580dbe0fa2036f815780dbe0542036f816080dbe0fda036f84b980dbe1c26036f83a68095204e301130138c043404e308cf0138c2b3c04e308690138c219404e308610138c2f6c04e308a10138c2b2c04e303b10138c13b404e3054d0138c225c04e3085f0138c215c04e308630138c220c04e308670138c24bc04e308870138c281404e30bed0138c2f8404e3072f04fa40306152200c18172803060f1e00c1814b80306108a00c1847d803060c3600c18317803060182027180da809c604e2036f820d80dbe1c3e036f849d80dbe0f2e036f80c980dbe032a036f83d582a7a04e30a910138c0b8c04e3062f0138c0b9404e300a30138c304c04e3062d0138c21dc04e306310138c2b0404e308630138c219c04e308870138c23fc04e30b870138c06d404e3036f0138c04fc04e3070f0138c1c1c04e30271004540dbe1582036f843180dbe10ce036f844380dbe11fe036f82a980dbe18ea036f85c780dbe1bce036f808980dbe068e036f816080dbe179e05ce8138c1c1c04e301b50138c18c404e302970138c2a4404e30c130138c0b8c04e3078f0138c0aec04e30e230138c386404e300790138c149c04e302270138c07c404e306010138c389404e30d2b0138c2f1404e301a304e3403060f1e00c1814b80306152200c1817280306108a00c186098030605c600c18060809c60836027180df809c61c3e027183cb809c60f32027183cd809c60f52027184ca809c613260271812d8266201830ac10060c218c018308670060c221c0183061b0060c0284018306310060c154c01830acf0060c21a4018308650060c228c0183085b0060c338c01830be10060c3854018300a30060c18b4018308770060c23fc01830b870060c1c3c018307070060c022c01830a310060c023c0183013f0060c052c018304070060c02cc1bcd00218121800861c220021814b800861522002186098008605ca00218171800860f1e002181628008604ce0021841c80086058e002180108030617e200c18436803060182027183f8809c6015602718054809c6014e0271855f809c6087602718354809c607a202718310809c60ade02718355809c60ada02718356809c610f602718435809c60e0e0271843b809c60e1e0271803e809c602e602718431809c6118602718440809c601160271842f809c6128e027185fa809c6011a0271804c809c610b602718559809c6112e0271842b809c61106027182a1809c60a42027180da809c604e2036f829380dbe0bd2036f808b80dbe019e036f81b280dbe03e2036f861580dbe095e036f807480dbe001a0b408067c2ccc019f000b0067c32c4019f09e10067c01041701) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x40583cb8101605ba0b4a81fec1e3c07fb077501fec0cd407fb07ab03c640ec6036a03b1854880ec605ca03b183c780ec6052e03b1842280ec611f603b1860980ec60a4e03b1820880ec60a9a03b1870f80ec6127603b186dd80ec60f2e03b180ca80ec60f560a9e8161c2a4405870c130161c0aec05870e190161c38840587007d0161c01d405870b0f0161c2da40ccd01f58548807d605c601f58172807d6014601f580da807d60e1e01f58708807d6081601f58609807d6159a01f58461807d616a201f58703807d60f1e01f5814b807d6108a01f5847d807d6048601f58383807d603ea02c3804580b0e013202c3809f80b0e18ea02c3813880b0e0f2602c380f680b0e066a02c3829380b0e0f32) (ReplayFast.packedGroup 2 0xec6036a03b1854880ec6081603b1860980ec6159a03b1846180ec616a203b1870380ec605ca03b183c780ec6052e03b1842280ec611f603b1817180ec6013203b1809f80ec602d603b1863a80ec6022603b181d88101604460405811081016042e040581088101619be040581fe810160822040585ed810160bbe0405870f810161972))))
def a3 : List (Nat × Nat) := [(16,0xfe07e03e41e00e106c83201820ae0490104060020), (96,0x1fc0fc07c83841b00cc064030415c0a904902000e204c02080c005c020), (103,0xaa812e08801b809a04101f00c005e02d0100064022004), (204,0x7f03f01f20f007083201820ae04f02480fa0710260104060020), (250,0x3f81f80f907803841b00c806082b813e07d038813009204101800bc040019), (312,0x5042000fe07903841b00cc056027c0fa07103681900980490228104060019), (353,0x1fc0fc07c83841980c1057027c12404c02080fc05e018), (439,0x7f03f01980c806082f815809804001f40e8071026012408203601800bc048018), (472,0x2820fe07e03e41e00e106c03301900c1054827c12407d038813009204101f00c005e018), (510,0x25c0fc07c83c01980c806283041780b205802b415209403700f806002f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52700ccc08041391017f803e805fe0116017f8518805fe0132017f809f805fe140a017f84f2805fe11aa017f8399805fe0e5208c08060c2a44018302e30060c0b94018300a90060c1fc401830abf0060c21ac0183000f0060c14e4018302970060c1e3c0183070f0060c04440183003b0060c030402ff01b500bfc065402ff017f00ccc022c033306f300ccc1bdc0333070700ccc1c0c0333044100ccc109c0333021700ccc149c0333040f00ccc37b40333042f00ccc1e440333022d00ccc07c4033302fd00ccc036c0333000b06eb405fe1522017f8171805fe05ca017f8054805fe0fe2017f855f805fe10d6017f829c805fe0156017f815d805fe00fa017f8720805fe0882017f8697805fe0f22017f8116805fe03e2017f81b4805fe01b6017f85b6805fe1666017f809782d9a0183078f0060c2a44018302e30060c0a5c018302e50060c02a4018307f10060c2afc0183086b0060c14e40183070f0060c00ec018301110060c37ec0183008b0060c1c1c018307030060c030402ff01c100bfc06ec02ff01bf00bfc0bf402ff0b9d048640306152200c181718030605ca00c1805480306015600c183f8803060f1e00c1814b80306108a00c1860980306021e00c183cb803060e7e00c183a4803061c3e00c1821e80306084e00c1843b803061b0e00c18060805fe0fa2017f83c9805fe03da017f84e4805fe0fca095a8087c1e64021f079b0087c1ea4021f09950087c264c021f025b04cc4030615a200c184328030610c200c1842e803061a0e00c184798030607fe00c186a080306080200c1820780306112e00c180298030610b600c1847f8030610be00c184368030610f60862801dc04440077013f001dc0564007708d5001dc27a4007702d3001dc02f400770989001dc0b6c11a5000f85488003e0fe2000f85688003e10ca000f81718003e05ca000f80548003e0f1e000f814b8003e108a000f847d8003e1826000f82a88003e0a9e000f85608003e0c4e000f84518003e076a000f83118003e0c4a000f84318003e10b6000f843b8003e0e1e000f80888003e10f6000f844b8003e10da000f842b8003e11fe000f84418003e170e000f8007800ee036a003b80ca800ee1636003b8383800ee007600c1804580306027e00c184f4803060ffa00c18160803060c3a00c181378262a007701b5001dc2a44007702e3001dc0b94007700a9001dc304c007707f1001dc188c00770877001dc189c00770ac1001dc218c0077087b001dc21b4007708ff001dc2e1c00770297001dc1e3c007702bb001dc390400770079001dc1e44007705ff001dc08b400770d2b001dc07c400770345001dc2e7400770489001dc068c16fd000f85488003e05c6000f81728003e0152000f86098003e0fe2000f83118003e10ee000f83138003e1582000f84318003e10f6000f84368003e11fe000f85c38003e0a9e000f82a88003e15a2000f84328003e1146000f842d8003e112e000f842b8003e0222000f80538003e0156000f83c78003e052e000f84228003e11f6000f81588003e05be000f86fd8003e19c6000f81438003e17c2000f80df8003e1c3e000f84c28003e1536000f84958003e0f2e000f814d8003e02fe000f84738003e162e000f84a88003e001e003b86e4800ee01b609e28018c384400630a910018c0b940063078f0018c0a5c006300210018c2114006308fb0018c090c00630c130018c0b8c00630acd0018c230c00630b510018c381c006300c10018c102c006301990018c0f5c006308730018c2c1c006305790018c1a64006306c50018c2ca4006300a30018c01f4006308ff0018c221c006308670018c218c0063085f0018c216c006308970018c215c006308830018c00c40077052d001dc06d400770195001dc112400770707001dc00ec021f07930087c07b4021f05270087c085c021f02110087c337c021f06830087c0ff4021f07090087c02640115003b8439800ee159a003b8725800ee0bea003b8045800ee027e003b863a800ee021e003b859f800ee0212003b8408800ee13d6003b835b800ee0582003b81378262a006305790018c2c1c006308730018c2ca4006308ff0018c221c006308670018c218c0063085f0018c216c006308970018c215c0063078f0018c0a5c00630a910018c0b94006308450018c2b34006308c30018c0b8c006306990018c028c006308890018c1b0400630c130018c21e4006306d30018c01f4006300a50018c0284006308fb0018c2e540063092f0018c00c400770449001dc06fc00770e1f001dc24ec00770a9b001dc1e5c007702a5001dc239c00770959001dc37740077003b00fac09cc111900318439800c6165200318548800c605c600318172800c6014200318566800c6172a0031803e800c60e0e00318701800c60d06003183c8800c60586003180fa800c6041a00318332800c6003a003186aa800c601260031801880dbe0116036f837d8289205870a910161c0b8c058701c10161c06ec058703710161c12e405870de10161c1c34011501f58548807d605c601f58293807d6045a01f58725807d603e201f58045807d61bc2037080ccc2a4403330e1100ccc090c0333002100ccc304c03330acd00ccc230c03330b5100ccc381c033300c100ccc102c033302e500ccc1e3c0333029700ccc2114033308fb00ccc1c3c0333019900fac06d403eb019500fac07d4058704370161c1a6c058707070161c01f40587008b0161c02640587013f0161c05640587016b0161c395c058701130161c1794058707930161c07b4058705270161c0ff4058702170161c084419bd01f583c7807d6152201f58172807d6052e01f58708807d6004201f580cc807d6036a01f580ca807d60e1e01f58121807d6182601f58566807d6118601f585a8807d61c0e01f58060807d603ea02c3816180dbe0762036f804580dbe0de6036f837b80dbe0e06036f821480dbe042e036f829380dba032b084500cac23ec032b0e1f00cac24ec032b079700cac064c032b01950202c1eac153d) (ReplayFast.packedGroup 4 0x3e0042000f81218003e1c22000f814b8003e1522000f86098003e05ca000f81718003e0f1e000f80188003e0fe2000f80548003e157e000f84358003e1186000f85a88003e1c0e000f8007803060a7200c18060805fe07a6017f8439805fe1a26017f867f805fe1652017f803e805fe10ae017f847f805fe1106017f8436805fe10f6017f8431805fe10be017f842d805fe02fe019980da80666032a01998677806660e0e019980cc807d6027e01f58045807d60e1201f58385807d60cfa01f582f5807d60422052680ccc06d403330a9100ccc1fc40333078f00ccc0a5c033302e500ccc211403330c1300ccc2354033302d300ccc25640333098900ccc1e5c0333092300ccc1e240333074700ccc262c033309b500ccc0b04033301ed00ccc27a40333011502f5405fe1522017f8171805fe05ca017f8055805fe0fe2017f83c7805fe052e017f8422805fe0a46017f8497805fe02fe0199838380666087e019980df806661c3e0199808781e5a02ff087300bfc2ca402ff0a9100bfc1fc402ff0abf00bfc21ac02ff08c300bfc2d4402ff0d1300bfc0b9402ff02e300bfc029c02ff052300bfc2e5402ff007d00bfc15c402ff06af00bfc02a402ff053900bfc1e3c02ff029700bfc211402ff02b100bfc0b7c02ff0e0300bfc19f402ff017f00ccc1c2c0333091b00ccc17ac033301bb00ccc07b40333079100ccc043c0333079700ccc273c0333))
def a4 : List (Nat × Nat) := [(7,0xfe07e03e41e00e1064030415c0920388104060020), (29,0x14108003e41b00b804001f40e206e0268114078030), (135,0x8003f81c20d806a831414009e), (202,0x8003f81f20e106c03301900c505c028013e099), (353,0xfc07083301820a104001f00e206e026012408203e01c00c004000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16382938058e12b60163810a8058e0e920163872681e5a00c70a910031c0b8c00c702e50031c028c00c70acd0031c05dc00c7070f0031c07a400c702970031c304c00c7078f0031c0b6400c70e8d0031c047c00c701190031c2c3400c70bed0031c221c00c708670031c218c00c7085f0031c216c00c70ce30031c2dd400c707070031c022c00c7008d0031c023c00c7009b0031c04fc00c7016b0031c018c02c7084500b1c033c02c701c100b1c06ec02c7022500b1c339c02c70ce100b1c31c402c700df00b1c000402c70c4700b1c1ddc02c7074700b1c278c02c70acb00b1c295c02c702a100b1c3a6c0fa100cf80bb8033e152200cf81728033e021e00cf84968033e0f2e00cf84c58033e0eee00cf83a38033e0e9200cf81608033e136a00cf81698033e1a9e00cf83ff8033e159600cf816b8256a00c707070031c218c00c7085f0031c216c00c702d90031c2a4400c702e30031c0b9400c700a30031c028400c701e90031c0a5c00c70c130031c1e3c00c702c50031c20e400c702c70031c00c400c70c2b0031c338400c706e30031c347400c70b390031c2b0c00c709170673400c610c600318548800c6041e0031810a800c6158a00318561800c6003a003185b5800c602be0d648010c2a44004302e30010c0b94004300a50010c090c0043000f0010c07a400430e110010c0a5c0043078f0010c0aec004300850010c38e400430c2b0010c2ad4004307910010c2124004308210010c00840063044b0018c14bc00630d2d0018c0dcc006304bb0018c01dc006300df0018c00040063094f0018c1b8c006306670018c2f64006302a506ba400861c72002183c880086010a0021815d80086159e002184348008610ca002184308008610ba002180f4800861522002181728008605c6002183c78008600fe002187168008600f200218683800860386002183bd800861c56002180fe800861a0a002183ba8008619d2002181408008611f6078c8007c090c001f0e110007c0a5c001f0a910007c0b94001f078f0007c003c004307450010c1da40043079d0010c1cf4004307650010c1d04004307430010c1d9c004308310010c242c004308290010c20ac004307970010c1f4c004307790010c1fbc004308410010c211400430ceb0010c3934004308150010c0b74004302c50010c089c004307950010c0884004302290010c347c00430d050010c26d4004300730010c0534004302af0010c0a6c004300210018c206c006307fb0018c0a84006302cb0018c285c006301630018c059c00630c3b0018c049c1409002180078008610620021839e800860e8200218121800860f1e002185488008605ca00218708800860f3a002183cb800860fa6002183bc8008619d60021811380086136a002184c3800860442002183ca800860fde0021855480086059e00218414800860e1e002184a58008610da0021848580086187200218415800860ece0021815880086052e002186098008605c60021816f80086154a00218010800c60fe200318053800c6022200318143800c610f6003181c4800c6075e003181cc800c60e0e0031860c800c601d20031800682d0200430a910010c0b940043079d0010c1cf4004307970010c0b3c004308290010c242c004302e30010c0f34004303b30010c02841895000f81218003e1c22000f814b8003e1522000f86098003e05ca000f81718003e0f1e000f80108003e108a000f847d8003e001e003185f8800c610da003180188018e036a006380ca8018e0332006383f88018e0156006380548018e157e0063821d8018e0d52006381e88018e0c42006382b78018e0d56006382b68018e0d5a0063843d8018e10d6006383838018e10ee006383878018e00fa006380b98018e10c6006384618018e0116006384408018e10be006380468018e01320063804e8018e02b2006385fa8018e10b6006380bf8018e112e006382f48018e10ae006384418018e019e006381b28018e03e200638031807d6042201f583c8808b200c70bf10031c21b400c7087b0031c218c00c7067b0031c053400c70bb90031c329400c706f10031406660f1e019985488066605ca0199814b806661c2201998010806660062019980da80666032a0199800780666108a0199847d806660486019986098066605c601998566806660d2a01998315806660d7e0199835e806660d760199822280666118601998050806660146019980528066600fa019980b9806660e1e0199843b806660e0e01998440806660116019985fa80666011a019980478066601320199804e8066602d6019980bf806660be2019980cc807d60f2201f580fa808060422020181168080603e2036c80fac15dc03eb0d4700fac18ac03eb0b3300fac2cac03eb0c6d00fac29d403eb066300fac12dc03eb029f00fac34ac17a5019985f880666110e019984338066610c6019980b9806660c560199803e806660d02019980a6806661972019985dc806661ad60199848a806660e320199838f8360a02ff0a9100bfc304c02ff02e500bfc1e3c02ff079300bfc07b402ff052700bfc0ff402ff021700bfc084419bd00318007800c6004200318708800c6152200318609800c605ca00318171800c6018200318018805fe0fe2017f8054805fe014e017f855f805fe0876017f8354805fe0c42017f8355805fe0d5a017f86fd805fe0a42017f8435805fe0e0e017f843b805fe0e1e017f80b9805fe1186017f8045805fe1102017f80b5805fe128e017f85fa805fe172a017f8518805fe13ea017f80a5805fe0292017f8559805fe028a0d808018c2b34006306950018c18ac006306bf0018c1af4006305770018c1aec00630d470018c3854006305290018c1114006308c30018c0284006300a30018c0294006308770018c24bc006308810018c251c00630bf50018c2e54006100c183c780306052e00c1842280306037e00c1870f80306021e07968018c1c3c006301730018c1c1c0063008b0018c28c4006300930018c052c006309f10018c007c1b05) (ReplayFast.packedGroup 3 0xb380e1802ce13d600b382ea802ce016600b5805a82a0a02ff017700bfc2a4402ff02e300bfc1c3c02ff070700bfc022c02ff013f00bfc31d402ff011300bfc0b5c02ff008f00bfc0b9402ff02c500bfc05fc03a301c100e8c06ec03a3022900e8c066403a3033f00e8c120c03a306e3059c4066603d2019983ba8066612b6019984b2806660e92019980e8823a202ff0a9100bfc0b9402ff07a700bfc098c02ff017700bfc0b8c02ff070f00bfc1c1c02ff008b00bfc04fc02ff0c7500bfc044c02ff02d700bfc05ac02ff008f00bfc028c02ff00a100bfc0a5c02ff0c1300bfc058c02ff0acb00bfc152c02ff085f00bfc165c02ff086300bfc24b402ff086700bfc316c0bdd0163814b8058e0f1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13f0059c31d4016702d70059c044c0167017f0059c02cc016b01c1005ac06ec016b0229005ac0664016b033f005ac120c016b00df005ac1b8c016b0a2704f5402ce0f1e00b3814b802ce05ca00b38422802ce05c600b3863a802ce05ae00b380f4802ce021e00b380b1802ce0f2e00b38276802ce0eee00b383a3802ce136a00b384b9802ce05a6) (ReplayFast.packedGroup 1 0x16701770059c1c3c01670a910059c0b94016702e30059c1c1c0167008b0059c023c0167))))
def a5 : List (Nat × Nat) := [(7,0x3f81f80f907803841900c10570104060020), (16,0x7f03f01f20f0070832018209e04001c409804902080fc060020), (24,0x1abccb817e09b03c81820bf05781fc0fa07103781900b405402080f803e019), (49,0x1fc0f907803841980c806082bc15209e04c02480fe07d03881bc09804902080f8060020), (89,0x7f03e41c20cc064030415e0a904f02480fa071037013009204101f00c0040019), (96,0x1fc0f907083601980c8062830413c099), (103,0xbf017008003f81e40e4070836019e0cc06403041700b0054828013c09203e81c4082030), (177,0xfe07c83b01c20d4066032018a0c105782b41520a0), (191,0x7f03e41c20d906603201820af05482480fa071037013009204101f00c0040019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e900fac2db403eb00bd00fac3a1c03eb070100fac255403eb09db00fac1b6403eb0a1500fac007c114d0031855f800c610d60031808f800c6023200318586800c6170e003185f6800c6156600318436800c6003e0031843d800c61a4200318431800c6006201f5842f807d6185601f5842d82f0203a30a9100e8c0aec03a30e4300e8c30ac03a3079100e8c208403a301d100fac0fec03eb007f022040746015a01d1803f807461a5e01d18259807461b5203688056c2b44015b08650056c2184015b085d0056c34fc015b090f0056c36a41a19006385488018e1826006380108018e157e006384358018e1186006385a88018e1c0e006381728018e1c22006380608018e001e0063815a8018e0486006381588018e05c6006385678018e0d360063834c8018e0ad6006381e58018e0ad20063821b8018e0a36006384438018e10f6006383878018e0e0e0063803f8018e11fe006384318018e01160063842f8018e0122006380478018e027e006380ac8018e02d60063842d8018e112e0063842b8018e110600638031802b6015a01d180e080746037601d181128074606be01d18670807460dc601d186cb80746170201d185298074613b201d1838880746054a01d1800e8074617c201d186f482d5a015b078f0056c0a5c015b0a910056c0b94015b08450056c2b3c015b087b0056c218c015b085f0056c1a64015b0c130056c2afc015b086b0056c230c015b0b510056c381c015b01e90056c043c015b00b50056c033c015b07970056c1794015b06930056c1ddc015b07470056c3054015b02d304da4018e1c22006381e58018e0ad2006382b58018e159e0063843d8018e10c60063842f8018e10b60063844b8018e10ae006384418018e1522006386098018e157e006384358018e1186006385a88018e1c0e0063834d8018e00fe006383838018e0d32006383878018e0116006380ac8018e011e006380488018e0d2e0063843b8018e0486006380078018e03d20063814b8018e05ca006383c78018e058a006381318018e0f4e00638031802b6015a01d180e080746037601d181af8074619c201d18371807461b2e01d185c08294a015b0e110056c0f2c015b05690056c15ac015b0acf0056c21ec015b08630056c217c015b085b0056c225c015b08570056c220c015b0a910056c304c015b0abf0056c21ac015b08c30056c2d44015b0e070056c1a6c015b007f0056c1a64015b070f0056c022c015b01590056c04fc015b00970056c024c015b08870056c23fc015b06970056c21dc015b000f0056c090c015b02970056c0b34015b02e50056c0b8c015b00b50056c1794015b01130056c315c015b0c530056c27b4015b02c10056c1c84015b0c7b0056c31e4015b094f0056c1a4c015b0c550056c2d34015b0bc502544018e159e0063843d8018e10c60063842f8018e10b60063855f8018e110e0063847f8018e0ad6006385488018e05ca006381718018e170e006385de8018e015a0063833a8018e157a006381078018e003e006386158018e1a420ce08010c2a44004302e50010c3844004300c10010c003c004302430010c0a5c00430c130010c0b8c0043078f0010c027c004300a10010c028c004300a50010c2b34004308c30010c2d4400430e070010c008400c7006300e8c0f5c03a3087300e8c2c1c03a3057900e8c1b1403a3044900e8c14b403a30b2900e8c1c1c03a308ff00e8c2e5403a3088700e8c219c03a3086300e8c217c03a3085b00e8c225c03a3085700e8c220c03a300b300e8c074403eb084500fac222403eb01f50100c0704040302c30100c253c06e101f583c7807d6052e01f58548807d605ca01f58422807d61c2201f58360807d6182601f58439807d610f201f58369807d6018201f58224807d60e0e01f58362807d6159a01f58461807d616a201f58703807d6048601f58007807d603d201f58087807d6016a01f583cb807d61c9601f583bb807d60e8e01f58045807d612e601f5852b807d602d601f580e1807d6111a01f585f98199203a30a9100e8c0b8c03a302e500e8c027c03a30e1100e8c1b1403a300a100e8c2b3403a3087300e8c2ca403a30b9500e8c21bc03a3070700e8c304c03a308c300e8c2d4403a30e0700e8c029403a3000f00e8c090c03a3026300e8c1e9c03a3089300e8c063403a3008b00e8c1c3403a30e4b00e8c12e403a301bb005a40636003e018d8047806360126018d869b8063613e2018d8406806360dc208e68059c047c01670119059f4018e1522006381718018e05ca0063804f8018e159a006380528018e0146006380508018e0182006380f48018e052e006386098018e0f1e006383878018e00c600b3843a802ce0af600b38225802ce0afa00b38297802ce1a5a00b38594802ce0e0e00b380598063610de018d847f806360116018d874680636110e018d804680636011e018d809f8063610ce018d84318063610be018d842d80636112e018d842b80636031a01d180e8807d6108a01f58067807d6038201f585db807d601be01f584a78278a03a307a705c6406360536018d80008063619ce018d80e080636031a01d18130826420183026700604018e1522006381718018e05ca006380518018e0142006385678018e10d2006384328018e10c20063842e8018e02ee0063814b8018e1826006383c78018e00c601d180598074619f201d1868380746088e01d1842d8074610ee01d1842f8074610c601d1843380746110e01d185f080746033201d184f98074602c601d180a582c5a03330cf900ccc216c0333085f00ccc218c0333086700ccc221c033308ff00ccc2a44033302e300ccc0b94033300a300ccc2b3c0333086900ccc21940333086100ccc21740333017700ccc1c3c0333016b00ccc05bc0333008b00ccc31d403330b8f00ccc1c0c0333011300ccc342c0333042900ccc1044033301c100ccc08540a4d016384f98058e13ea016380a48058e028a0bec805ac07a4016b0793005ac058c016b07d5005ac25ac016b07e5005ac27240f2d) (ReplayFast.packedGroup 3 0x1630100c083c040302150100c1c640403071b0100c227404030d650281407d6022201f5809f807d611c601f58048807d60e1e01f58548807d605c601f58172807d6015201f5855f807d610d601f5814b807d6182601f583c7807d6108a01f5801d807d6023e01f5808c807d6161a01f585f6807d610da01f58448807d610f601f58431807d610be01f5842d807d6019e01f580e0807d6037601f58673807d61ade0bc08018c2a4400630c130018c1c3c006301110018c1c1c0063008b0018c056400630b730018c21dc0063016b0018c04fc0063009b0018c023c006302e50018c0b8c006300a70018c02a4006300ab0018c0a5c0063078f0018c0b14006308390018c2d64006302c70018c00c403eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1590018c2dcc006308770018c05ac0063013f0018c026c006302e30018c029c006300a90018c2b44006308650018c21840063085d0018c0ac4006301f50018c098c006307a70018c00c4040304d10100c133c04030ce30100c226c0403085b0100c215c0403085f0100c218c0403087b0100c21b4040308ff0100c2af404030e510100c2e1c0403) (ReplayFast.packedGroup 1 0x630a910018c304c0063070f0018c04440063078f0018c0a5c006301e90018c0b94006300c10018c0744006307070018c022c0063))))
def a6 : List (Nat × Nat) := [(16,0x1fc0fc07c83c01c20c806082781240710248104060020), (24,0x7f03e41c20cc064030415e0a904f024810007f03e81c409a04802080c0040019), (49,0x1fc0fc07c83c01c20c806082781240710260104060020), (86,0x38a0cc064027813809204801f40e204d02400c003c019), (89,0xed46af03f81c40de064), (90,0x1fc0fc07c83c01c20d4066032018a0c105782b41520a0), (96,0xfe07c83841980c8062830413c099), (177,0xd6217e04001fc0fa06e03201780ae03e), (198,0xaa814102f015c09203e010007c032004), (204,0x3ab05fc2000e106603041700af05482600fa071037013009204101f00c0040018), (232,0x4001fc0e106603201820b805802bc13c09804901f40e204d024010407e030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf847f8033e170e00cf863a8033e033200cf86b58033e141a00cf80998033e02ba00cf838c8033e176a00cf85e182bc2016b0297005ac3844016b0243005ac003c016b0021005ac1e3c016b01e9005ac086c016b0c2b005ac2ad4016b01b5005ac149c016b0c09005ac1df4016b0785005ac1e44016b0a91005ac0b94016b0063005ac304c016b02e3005ac027c016b0acd005ac230c016b0b51005ac381c016b0031005ac0ae4016b0707005ac022c016b00b50067c1b14019f04bb0067c311c0bed00b580f4802d60f1e00b5814b802d6181200b5815c802d60e0e00b58045802d6027e00b58047802d6011a00b58548802d605c600b58172802d6013e00b58566802d6014600b580da802d6043600b58293802d6185600b5805a8033e10e600cf825c8033e0bea00cf80598033e0dc600cf86368033e144a00cf85138033e06e200cf81528033e13d600cf85748033e01aa06b6805ac07a4016b078f005ac0a5c016b0c09005ac0ae4016b0707005ac022c016b013f005ac2a44016b02e3005ac0b94016b00a3005ac027c016b0787005ac06d4016b021b005ac149c016b0c13005ac02d4019f02710067c2624019f0c750067c0b4c019f0e8d0067c1ffc019f026f0067c0b04131500b58548802d605c600b58172802d6014600b5804f802d6043600b580da802d603d200b58609802d60f4e00b5841c802d602fe00b58491802d605b200b58092802d61d1a00b586e8802d6031e00b583e2802d612fa00b5841a802d6146602528018c2a44006302e30018c0b940063009f0018c00c4016b044b005ac01cc12210063813380652006300850018c2a44006302e30018c0b940063009f0018c07a400630c130018c00c400c70e270031c1a1400c7018b0031c01b400c706670031c070c00c70bd10031c273400c70a4f0031c341400c707d10031c077c11f900318042800c6152200318171800c605ca0031804f800c6159e00318434800c60436003180f4800c61826003183c7800c600e60031803c800c60d0600318251800c6113a003182ef800c60c920031842f800c60226003180e1800c610b600318624800c603fa00318682800c612e2003184b9800c619ce00318142800c60e8e003180c5830f2004302430010c003c004301e90010c3844004302970010c2a4400430c130010c0b94004302e30010c1e3c004300c10010c0084006300310031c2afc00c706950031c10ec00c706a90031c1aac00c706ad0031c148400c7086b0031c029c00c707070031c21dc00c7070f0031c05cc00c7007f0031c220400c7008b0031c251c00c700910031c023c00c700930031c2e5400c70063005ac2114016b00b50067c12bc019f00e90067c1b8c019f0d5d0067c356c019f0a7f0067c17a4019f067b0067c0a7c019f07930067c1dd4019f01cf046f402d60a4200b583ca802d6037600b58615802d6021e00b5810a802d60f2e00b5832d802d6139e00b58154828aa00c70a910031c304c00c706a90031c21dc00c708810031c251c00c7086f0031c1c1c00c70abf0031c21ac00c702e50031c0b1400c702630031c1e9c00c708390031c224c00c702c70031c007c00c709db0031c348400c7080d0031c12bc00c702a90031c1e5400c701bb05e5400c6013e00318050800c6014600318052800c6159a0031835f800c60d7a003182bb800c60d76003186a3800c60a5200318222800c61186003180b9800c60e1e0031843b800c600fe00318383800c6011600318440800c602d6003184a3800c6172a003180c6800c61b0600318163800c602960031841c800c6100200318518800c605ba00318395800c6107a0031816a8240a00430a910010c0b9400430e110010c0304004302430010c003c004301e90010c0a5c00430c130010c0b8c0043078f0010c008400630abf0018c21ac006308c30018c2d4400630e070018c018c006300a90018c029c00630031005ac21cc016b0d13005ac148c016b043f005ac2ca4016b00b3005ac01fc016b0707005ac2e54016b00b50067c022c019f008f0067c024c019f013f0067c05ac019f08d50067c27d4019f02d30067c0b74019f09ab0067c21cc019f0b290067c21bc019f07070067c2afc019f086b0067c2a44019f0c130067c0b94019f02c50067c098c019f07a70067c20e4019f08930067c0b1c019f001f0067c276c019f0d210067c2034019f04b10067c0aa4019f07950067c06ec179500b58384802d6123600b5833e802d6041e0c2a8018c2a44006302e50018c0b8c006300630018c029c006300a90018c304c006300210018c2afc0063086b0018c230c00630b510018c381c00630e110018c0304006302430018c003c006301e90018c0a5c0063078f0018c1c3c006301110018c074400630031005ac0fec016b0441005ac10f4016b0401005ac2dd4016b0877005ac216c016b085f005ac218c016b087b005ac21b4016b08ff005ac2f84016b0b87005ac24ac016b0b17005ac058c016b016b005ac05bc016b0171005ac022c016b09e9005ac1bdc016b00bd0743400c60f1e0031814b800c61c2200318007800c60486003180f4800c6152200318172800c6018200318010800c600c6003180e8800c6022200318387800c605c600318054800c618260031855f800c610d600318461800c616a200318703800c60e0e00318045800c6012200318047800c6012e0031809f800c602b200318018802d60a4a00b5843a802d60aea00b58594802d611fe00b58436802d610f600b58431802d610be00b5842d802d6016a00cf84228033e007600cf85b78033e0d4200cf8067807d6038201f580dd807d619ce01f586b782f02016b0875005ac2ca4016b086f005ac1c1c016b070f005ac2a44016b02e5005ac0b8c016b00a7005ac304c016b0abf005ac21ac016b08c3005ac2d44016b0e07005ac003c016b0243005ac3844016b02c5005ac098c016b07a7005ac224c016b001f005ac276c016b0d21005ac1bf4016b0701005ac12cc016b0b0b005ac06ec016b09f7005ac02d40bd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4786ae8011e001a004780238033e02aa00cf84fb8033e0dfe0e86805ac19d4016b067d005ac1284016b05dd005ac0444016b00e9005ac1b8c016b0d5d005ac0034016b0047005ac0554016b09f7005ac1bfc1d0d003183c7800c6152200318172800c6052e00318708800c60042003180da800c600c600318007800c60486003180f4800c61812003183c8800c60f0a003183be800c6043600318293800c6156a00318615800c6182600318171800c6013e00318051800c6159a00318461800c616a200318703800c6006200b5805a8033e089200cf867c8033e089600cf82238033e121a00cf82088033e122200cf842d8033e10ee00cf80898033e029a00cf842f8033e10c600cf84338033e110e) (ReplayFast.packedGroup 2 0x33e157e00cf834c8033e0d2e00cf82f28033e110e00cf80a68033e1b4200cf852c8033e10ee00cf80898033e11fe00cf859e8033e170e00cf8505827b2008f00470067c1104019f007304884011e016a004780398011e0d620047834d8011e0966004785ed8011e0bda004780748011e0dc6))))
def a7 : List (Nat × Nat) := [(16,0x7f03f01f20f0070832018209e0490104060020), (24,0xfe07e03e41e00e106403041240710248104060020), (35,0x7f03f01980c805d02b013809804001c409004101f80f0060020), (49,0x4001fc0f907083301900c505c028013e099), (90,0x3f01980c805d02b0138080038812008203c01d00c0040019), (103,0x17e0be05c02580fc07903301900ac04001fc0e204c02400f8076030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x470710404ce010e0133815d804ce152201338172804ce05c601338055804ce0152013385fc804ce016a01338322804ce188201338735804ce0d9a013382fe804ce11b601338005804ce025e0850805ac0444016b0e87005ac057413d10047870d8011e0d8a004786968011e0d72004782fb8011e17b6004786328011e02a608d28018c00840063078f0018c2a44006302e50018c0a5c00630e110018c090c0063000f0018c09d4006302e30018c08bc006302650018c2994006309ab0018c0554006307890018c349400630b110018c0b6c0063078b0018c1e1c00630e610018c08c400630c130018c02f400630df50018c04cc006306430018c01ec0a750021815d800860f1e002185488008605ca0021814b800861c220021812180086001e0021813a8008605c6002181178008604ca00218532800861356002180aa800860f1200218692800861622002183c3800860462002186098008600fa002180398008600f200218010800c6036a00318491800c61cf600318293800c6132a003184c5800c6059200318160800c6048a0031868c800c60fbe003180188011e0fa20047816a8011e008e00b58302802d60c2600b5871a802d603ee00b580d481fea008f0a910023c0b8c008f02e50023c02a4008f007d0023c021c008f078f0023c0a5c008f02750023c08bc008f02650023c2994008f09ab0023c0554008f02db0023c3984008f02bd0023c0ac4008f02df0023c02d4008f004702114008600fe0021803e800860f1e002185488008605ca0021814b800861c220021812180086001e0021813a8008605c6002181178008604ca00218532800861356002180aa800860f1200218692800861cc2002181198008604620021827e8008600420df480aac1e2402ab01e900aac206402ab09b500aac070c02ab01c700aac091402ab0a4300aac1e7c02ab07b70421404ce02660155829e8055600f606448099c327c026700870099c04cc02ab017f00aac03a402ab0d6f00aac05541d0d017f843a805fe1652017f847f805fe10da017f8434805fe10ca017f8430805fe10ba017f824a805fe00f60d0280b8c033c02e3051900b8c01ec0c3101338088804ce193e0133806d804ce152201338171804ce05ca01338054804ce010e0133815d804ce046601338117804ce03760133873d804ce0a4e0133864e804ce182201338164804ce1d0e013380a9804ce02ba013385ae804ce13d201338741833ea019f00710067c01bc0a0100bd815d802f6152200bd8609802f61c2a00bd871c802f60a5e00bd83fc802f61c5200bd803b8199a016b0087005ac0aec016b0275005ac0a5c016b0265005ac2994016b0789005ac3494016b0b11005ac0b6c016b0787005ac1e3c016b09ab005ac3984016b0a91005ac0b94016b02e3005ac08cc016b0231005ac08bc016b02bd005ac0ac4016b0c13005ac0b7c016b007d005ac01cc016b0079005ac0084016b01b5005ac3a5c016b0923005ac39ec016b0527005ac2b04016b0995005ac262c016b0863005ac0b24016b02c1005ac0914016b0867005ac3464016b086b005ac1f7c016b07d1005ac0b54016b0031005ac02ac016b00a9005ac029c016b0047005ac21cc016b0cfd005ac0d3c016b05d1005ac18e4016b0b29005ac02cc016b0115005ac2efc186d004780888011e1d0e004780ae8011e11c6004784f48011e0ffe0047831b8011e0aaa0047808f82302006302bb0018c304c00630e190018c180400630e350018c07dc006301a903fd4008600f20021803f80086010e0021815d800861622002183c1800860f0e0021814b800861522002186098008605ca00218171800860f1e002186718008610b60021842f8008610c6002184338008610d600218010800c60152003180188011e03d2004786388011e1032004786158011e0386004782838011e126e004782878011e08ba0047874c82e72006300790018c01cc0063007f0018c01f4006302bb0018c2c4400630c130018c0c6c00630c3f0018c37dc00630ad50018c1324006304f50018c13cc006303a10018c1f440063085d0018c226c0063027f0018c215c006307a50018c220c0063028f0018c36a4006302050018c069c08b5002180398008605760021870a800861c7200218714838b2001f02430007c3844001f02970007c2a44001f02e50007c1e3c001f000f0010c07a4004300210018c1e740063073d0018c1e5c00630e4d0018c070c1a090021812180086001e002180f4800861c220021814b800861522002181728008605c6002183c7800860042003180da800c6043600318604800c618560031855a800c60a4e0031815c800c60f2200318031800c6006200478023802d60d2a00b5821d802d60d5600b58356802d6095e00b582f4802d60cf600b58383802d602e600b58074802d6022e00b58039802d6011600b580ac82bc2008f009f0023c0284008f00a50023c1afc008f06bd0023c351c008f04450023c17c4008f06810023c12dc008f01730023c1c1c008f00730023c022c008f00910023c023c008f01590023c2a2c008f0d990023c239c008f0d3706c1400c60f1e00318548800c605ca0031814b800c61c2200318010800c6036a00318031800c6001e00318121800c603d200318604800c60f220031815c800c6043600318293800c6185600318609800c605c6003180188011e157e004784358011e1186004785a88011e1c0e00478023802d6016a00bd821b802f6088200bd81f7802f6087e00bd8207802f6122200bd8074802f6022200bd80a6802f615e200bd85ef802f602aa00bd837e83572016b0707005ac02d4017b008b005ec0244017b0097005ec04fc017b0159005ec05ac017b00bd0067c1ac4019f069b0067c12cc019f05ed0067c1b8c1ab900bd855f802f610d600bd8067802f6015200bd8099802f610e600bd8258802f60bd600bd8059802f60dc600bd808a802f6001a00bd84f4802f6017a09d28099c044402670ca50099c2bc4026706ff0099c030c026700e90099c27dc0901) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e30018c082c00630e570018c357c0c1d002183c78008615220021817280086052e00218708800860486002180078008604ea0021817180086045e002181328008614ca002184d58008602aa002183c4800861a4a002185888008605b6002181188008618260021815d80086010e00218041800860042003180188011e036a004784918011e1cf6004782938011e132a004784c58011e0592004781608011e048a0047868c8011e0fbe004783e88011e05aa00478023804ce0c86013381c0804ce0d7e01338368804ce0bf601338365804ce002e0133808b804ce001601338469804ce02a609de8023c020c008f00870023c2c44008f0e610023c2a44008f02e50023c0b8c008f02330023c04cc008f) (ReplayFast.packedGroup 2 0x18c05d4006302970018c099400630a650018c0b6c006307830018c1e24006307870018c1e3c006302750018c26ac00630a910018c0b94006302e30018c08c400630c130018c07b400630ce90018c26d4006307df0018c231c006307d10018c0764006308df0018c2594006307590018c0b5c0063))))
def a8 : List (Nat × Nat) := [(7,0x1fc0fc07c83c01c20c80608104060020), (16,0x3f81f80f9078038418209202080fc060020), (24,0x17e0be05c01f20e106603241820be05702b41520a204901fc0fa071026010407c030), (90,0x10007d03a01c40dc05c0280134082030), (94,0x3f81f20f707203501980c105e028813c09203f013008203f), (103,0x3f815c09e03f010407e03b), (170,0x8003f81f80f707a83a01c20d806a03301920c506082e015e0a9), (184,0x3f81740ae04f01f808203f), (191,0x7f02b813c09c03f010407e01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70700b3c04cc02cf087300b3c2ca402cf016700ccc06d40333092300ccc39ec0333052700ccc2654033302c900ccc0664034f01a700d4c022c0353070900d4c1c2c03530e6f00d4c1784035301a300d4c2d2403530a9500d4c1fec0353074f00d4c1d5c1389019984398066616520199847f80666069e019982e880666155a0199838580666022a019980058066619b2008a80b3c0a5c02cf026500b3c299402cf02db00b3c1c1c02cf013300b3c21cc02cf0b2900b3c2a4402cf02e500b3c0b8c02cf00a700b3c02ac02cf017500b3c1e3c02cf027500b3c26ac02cf018f00b3c1e2402cf0d2500b3c0b7402cf078300b3c1e2c02cf078700b3c08bc02cf0c1300b3c059c0333019900d4c049c035301a700d4c022c0353070900d4c1c2c03530e6f00d4c1784035304ef00d4c2b2c03530d4300d4c0d0c035301bb00d4c2bb40353085f00d4c253c035300db00d4c1e940353086300d4c2d9c035307b700d4c219c0353016100d4c39dc153101a780938069e152201a781728069e05c601a780538069e02ea01a783c48069e1a4a01a781198069e045e01a7804c8069e027e01a780b58069e13ea01a781658069e034e01a980dd806a6045601a984b1806a6103201a984da806a6055e01a98122806a6118e01a98502806a6101201a983f9806a6108601a98150806a6056601a983df806a60f7609b280d3c0b2c034f0e7b00d3c262c034f0bbf00d3c0b04034f086700d3c27a4034f086300d3c0454034f085f05654066609fe0199867e80666069e019982e880666129e0199806d806660e16019980058066613be019980468022a02cf017500b3c349402cf0a9100b3c0b9402cf02e300b3c08c402cf022f00b3c07b402cf0ce900b3c26d402cf0c2b00b3c0abc02cf07df00b3c091402cf08c700b3c1f4402cf01d900b3c237c02cf096500b3c1d6402cf075700b3c1d7402cf02d700b3c1f8402cf07e300b3c082c02cf0e0d00b3c3a8c02cf008b00b3c026402cf013f00b3c238c02cf063900b3c14c402cf037900b3c049c02cf00130502404ce152201338171804ce05ca01338054804ce02ea01338118804ce04ca01338117804ce052e01338609804ce0f1e01338387804ce022201338045804ce027e013380ac804ce02d60133801d804ce11c601338743804ce16e60133872b804ce023e01338164804ce10ee0133872f804ce155a0133812f804ce125a07f28018c05d4006300210018c1e3c006302430018c003c006302750018c0a5c006302650018c2994006309ab0018c2a44006302e50018c3844006302e30018c08bc006301550018c063c006307890018c349400630b110018c0b6c00630e610018c304c00630acf0018c21a4006308650018c21840063085d0018c04cc0063041b0018c11240063070f0018c00c402cf0d0700b3c06d402cf092300b3c149c02cf099500b3c262c02cf041100b3c0b2402cf02c100b3c044c02cf08d300b3c057414cd0031815e800c615220031867c800c610b60031842f800c610c6003185bc800c6071600318567800c610d200318432800c610c20031842e800c608060031844c800c6111e00318441800c6182600318223800c610ee00318387800c6083600318093800c604ea0031814b800c604ca00318532800c60f1200318692800c61a16003180ba800c605ca00318171800c6046600318117800c60026003180188059e0822016780898059e18fe016780b3806661cf6019980dd8066607e2019980038316202cf044300b3c036402cf00f5061b400c6024e003183c7800c604ea0031814b800c604ca00318532800c61356003180c7800c619d200318157800c6140a003180b3800c60276003180ab800c2026701750099c00840267078f0099c090c0267000f0099c09d4026702970099c099402670a650099c26ac02670a910099c0b9402670e110099c0b8c0267022f0099c05540267018f0099c1e2402670d250099c2c44026702dd0099c08cc026702310099c304c026707070099c04cc033301b500ccc248c03330e7b00ccc149c0333099500ccc262c03330e4b00ccc257c0333024500ccc022c03330d1900ccc02340333009900ccc05ac033302af00ccc1f7c0333004700ccc1f440333012700ccc283403330a0500ccc2024033302e100ccc0a84033302b300ccc25e403330c9900ccc1efc033307630457404ce0e0e01338566804ce118601338438804ce02ea013383c7804ce04ea0133814b804ce04ca01338532804ce135601338548804ce05ca01338171804ce045e013380aa804ce031e013383c4804ce1a4a01338588804ce05ba013383c1804ce0f0e01338119804ce04620133815e804ce026601998439806660c5e01998738806660a5a019981b8806661652019980098066611fe019985bc8066610c6019980cc8069e1c9601a780458069e013201a780b58069e13ca01a785068069e056601a785dc8069e05c201a7810381a0a0333062f00ccc1e3c033309ab00ccc2a44033301ed00ccc33a403330a5d00ccc0abc033307df00ccc28fc03330a0500ccc396c0333009900454063e0f12018f81118063e1032018f852e8063e0fbe018f80f9828fa026701750099c1c1c0267070f0099c022c0267016b0099c05640267013f0099c09d4026702970099c099402670a650099c1e2402670d250099c1e3c026709ab0099c0b74026702db0099c1e0c026707870099c2a44026702e50099c0b8c026702330099c08c40267022f0099c304c026700310099c04cc031f02e700c7c097c031f0e7b00c7c24b4031f022b00c7c1fcc031f084300c7c2064031f09b500c7c0b24031f07bb00c7c1f7c031f024100c7c234c031f0a0700c7c095c031f07d100c7c044c031f014d00c7c1fa4031f0c9702ef404ce02ea01338383804ce0e1e01338045804ce02d6013380ac804ce027e01338046804ce152201338171804ce008e01338093804ce1cae013384fa804ce022601338276804ce01ea05ee8023c33d4008f03470023c173c008f06290023c036418c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19981728066605c60199811880666045e019980f68066619d2019984da80666185601998157806660fbe0199812280666118e019983e88066603b20199846f8066612ca019983ac806660eae019983ae806660fc2019983f1806661c1a0199810580666033201a780938069e034e01a9817b806a61b66030080d3c036c034f0b9d00d3c333c07d9019981fc8066607d60199817d80666082e019986d28107202cf003100b3c05d402cf002100b3c1e3c02cf024300b3c003c02cf027500b3c0a5c02cf026500b3c299402cf09ab00b3c2a4402cf02e500b3c384402cf02e300b3c08bc02cf015500b3c063c02cf078900b3c349402cf0b1100b3c0b7402cf02db00b3c1e2c02cf078700b3c304c02cf) (ReplayFast.packedGroup 2 0x30e022200c383878030e01b600c385b68030e016a00c380978030e027200c38061806a613be01a985b1806a6002603f680d3c0fe4034f0d3500d3c0bec034f040d00d3c253c034f00db00d3c002c034f0b6300d3c011413bd019980ba806661a4a0199816e806661522))))
def a9 : List (Nat × Nat) := [(24,0xfe07e03e41e00e106082480fe0710260104060020), (35,0x2200ce06602b815809004201c409804501800b8040019), (97,0xac04f026010007d03a01c40dc04d022810406002f0120080030011), (153,0x7c83841920c105702480fe07d03a01c409a04101f00e0060020), (179,0xfe07e03e41e00e106082480fe07102080c0040019), (199,0xf707a83a01820bf05c02b8152041), (204,0x8003dc1e40e807083241820be05e02e01640ae05682a41480a204f026012407f03e81c409a04101f00c0040018), (211,0x5702b014409e04c02400e206c02680f006002e0120080030004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6450063c33ec018f04250063c0d44018f070f0063c05dc018f0da90063c1c1c018f084f0063c1254018f008d0063c06ec018f0b5d0063c39ec0c7500bf8548802fe05ca00bf8171802fe045e00bf8318802fe0d8a00bf81b9802fe089600bf8387802fe02ee00bf8383802fe109e00bf804c802fe027e00bf80ac802fe017e00c780638033617b600cd84f48033611a600cd81608033601b200cd8164803360d7200cd849681fca018f05270063c33a4018f01b50063c0abc018f052f0063c004c140900bf843a802fe0d8600bf843c802fe159a00bf8094802fe024600bf808e802fe0d7200bf85e4802fe04be00bf8496802fe059207f28018c00840063078f0018c090c0063000f0018c09d4006302970018c099400630a650018c26ac00630a910018c0b9400630e110018c0b8c0063022f0018c05540063018f0018c1e2400630d250018c2c44006302dd0018c0b6c006307830018c1e1c00630e610018c304c00630031005fc2fc4017f086d005fc21a4017f0865005fc2184017f085d005fc030c017f00ab005fc02a4017f00a7005fc031c017f0421005fc1144017f0d8b005fc114c017f0beb005fc2dd4017f0303005fc21dc017f0b33005fc1c3c017f085b005fc2204017f085f005fc251c017f0863005fc219c017f086b005fc230c017f0bf5005fc02fc019b04130066c045c019b00cd0069c27d401a70e770069c0b2c01a70b950069c262c01a701b506834033602d600cd80b280336011600cd837982d8a017f01ed005fc33a4017f09b5005fc30ac017f02af005fc0a6c017f0d01005fc2814017f0c0d005fc03a4017f0157005fc02fc11a500c785488031e05ca00c781718031e001e00c781188031e052e00c787088031e1cc200c781218031e04ca00c785328031e0f0e00c783c18031e0f1e00c7813a8031e135600c7816e8031e0f1200c786928031e162200c781178031e02aa00c780c78031e004200c780188031e018600c780548031e15b600c780538031e015600c781198031e182600c783838031e025600c780b38031e0b0200c7867b8031e07be00c781bf8031e16a200c7873e8031e1cd600c784618031e10d600c784338031e10c600c7842f8031e10b600c7844b8031e10ae00c784418031e003600c782fc8031e0e1600c780058031e009e00c783648031e01a600c785ae8031e18ce00c786ed8031e009a00c780668031e11ce00c785028031e0dba00c68027c216c009f02650027c0a5c009f025f0027c24b4009f0b890027c2e5c009f07f30027c2784009f0ce10027c0b24009f002b0027c1b8c13a5001b82938006e0036004f80da8338a003701ed000dc33a4003709b5000dc297400370c2b000dc0abc0037029b000dc215400370ce1000dc28140037001b0027c1b8c009f004f04ec4059e1522016786098059e052e016787088059e001e016781728059e05c6016781178059e04ca016781218059e04ea016785328059e0f12016786928059e1622016783c78059e1356016780aa8059e0042016780188059e1cc2016783c38059e0f060167816e8059e031e016780618059e0256016783838059e014e016780548059e01560167816d8059e0e1e016780b98059e01160167873c8059e01220167804b8059e0132016780ac8059e02d60167873a8059e1ade016786528059e1616016784658059e141a016784fa8059e10ee016781708059e1102016784a38059e0266016780da8059e1cf6016782938059e177e01678433804e2026702970099c1e3c026702750099c0994026709ab0099c0b74026709f50099c0b2c02670a0d0099c0b8402670a650099c1e0c026707870099c04cc02cf013900b3c219c02cf086b00b3c39dc02cf0b9500b3c2e5c08c901398431804e6158a0139842f804e6040e01398565804e605660139808b8265a026701ed0099c33a402670c2b0099c0abc026704650099c004c1409012b8383804ae17e2012b8436804ae10d2012b8432804ae1582012b8451804ae0c82012b81a6804ae1afe012b8431804ae10b6012b8387804ae02e6012b8433804ae0116012b8048804ae011a012b8744804ae16ba012b812f818d201870bf10061c0b94018702e30061c08cc0187022f0061c0af401870c130061c18ac018706bd0061c351c018704450061c0db401870b790061c1c3c018701730061c1c1c018708630061c022c0187085f0061c023c018700990061c05ac018700c30095c2adc0257012b0099c214c026700170099c32e4026709e50099c0b84026706810099c0acc040d00c383838030e04ca00c3816f8030e04be00c385c48398a006300210018c1e3c006302430018c003c006302750018c0a5c006302650018c2994006309ab0018c2a44006302e50018c3844006302e30018c08bc006301550018c063c006307890018c349400630b110018c0b7400630e610018c304c006301750018c00c4018700ab0061c02a4018700a70061c059c01870b750061c216c0187085f0061c218c018708670061c21ac018700c30099c21cc026704230099c0c1402670b290099c39ac026708ff0099c21b4026708690099c2194026708610099c217402670133009cc2efc02730b95009cc39ec027301b50683404ce01b601338059804ce13ea01338664804ce02de0133846c82cfa018701750061c1e3c018702750061c0a5c018702650061c2994018709ab0061c063c018702db0061c1e0c018707890061c1e1c01870a910061c0b94018702e30061c08bc01870c130061c04cc018706f30061c030c027301b5009cc248c02730e7b009cc262c02730995009cc0b04027302c9009cc02d402730127009cc0494083900c380888030e0e1e00c3856c8030e152200c381718030e05ca00c380548030e015600c380ba8030e1a4a00c380cc8030e034e00c380938030e17ca00c3843b8030e018601398685804e605ee01398174804e605f201398442804e610ba01398029804e610c20139847f804e610ca01398436821a201eb0127007ac2a0401eb00f5009cc05bc13e9) (ReplayFast.packedGroup 3 0xd384f78034e0e520c428066c2a44019b02e30066c0b94019b00ab0066c1e3c019b02750066c0a5c019b02650066c2994019b09ab0066c063c019b07890066c3494019b02db0066c1e2c019b07870066c08cc019b022f0066c304c019b070f0066c05dc019b00cd0069c022c01a706f50069c1c1c01a707030069c0c1c01a7042d0069c34c401a700db0069c09fc01a70b330069c371401a707a50069c0fd401a702690069c06ec01a7052706084033602ee00cd838780336152200cd81718033605ca00cd80548033604ca00cd811780336052e00cd8609803360f1e00cd80ac80336007600cd8743803361d0600cd81648033604be00cd849681fca018f0a910063c0b94018f02e30063c08bc018f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4380548010e15b6004380638010e019a004386898010e07ce004382c28010e08ae004381c18010e1ce2004385a88010e0e0e0043806d8010e1cd6004384618010e10d6004384338010e10c60043842f8010e10b60043844b8010e10ae004384418010e16ce0043800d8010e009a004380978010e0bfa004385028010e13ca0043808a8010e0086) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4385488010e05ca004381718010e045e004380aa8010e031e004383c48010e1a4a004385888010e05b6004387308010e0466004381188010e18260043805f8010e0156) (ReplayFast.packedGroup 0 0x4383c78010e04ea0043814b8010e04ca004385328010e1356))))))
def a10 : List (Nat × Nat) := [(13,0xba055408003a01c20c105f02e015a0a9052028810806e01f00e006002f010006401c004), (24,0x3f81f80f9078038418209203f8104060020), (33,0x3f81f80f907083301920c105482480fc07102080f8060020), (39,0x5f82aa03f01f20f2070835019e0cc064830414409204200f006002000c804401c00c), (97,0x7142000fc07c83c01c20cc06482f81780b2057028813009003f81d80e004c02080f8060020), (122,0x10007f03b01c409e04d01f00bc05a01f), (153,0xe0417e09704b01f80f907803841a80cc06483141820be054827810007f03e81c00dc05402680f8074030017807002200c), (156,0x32e04b01f40be05e02c815807d02680e806000c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc785488031e182600c783168031e10ee00c782a98031e052e00c783c78031e1baa00c787078031e0c5200c7816c8031e1c7600c7806a8031e0c0200c786f38031e0e0600c7809f8022a003f0ac1000fc218c003f0867000fc221c003f0177000fc1c3c003f0a91000fc0b8c003f02e5000fc0294003f00a1000fc33d4003f0297000fc1e3c003f02c5000fc098c003f07a7000fc099c003f0abd000fc106c003f0707000fc022c003f008d000fc023c003f009b000fc34dc003f08e7000fc030c003f0347000fc07c4003f00c5000fc087c003f0219000fc084c003f04f9000fc1804003f060f000fc007c018f018d0063c1c641ac900c580bb80316152200c5817180316190e00c58615803160b9e00c586238122a018700df0061c000401870e050061c1b7c13a100318007800c6048600318708800c6018600318018818ba018702bb0061c0a5c01870a910061c304c018702e50061c0b8c0187078f0061c07a401870c2b0061c013c018708450061c02fc018707a90061c1eac0187023d0061c2d2c018709570061c254c0187027b0061c38c401870e330061c1e44018707f50061c2084018709250061c31c4018707d10061c25b40187028b0061c0774018709130061c080c018709210522402fe152200bf8609802fe05ca00bf8700802fe0e7e07968027c0aec009f02970027c2a44009f0c130027c0b94009f078f0027c098c009f07a70027c099c009f09310027c010c009f01c10027c287c009f04790027c1e44009f01c30027c0714009f0e330027c28d4009f018b04be4010e04ce004385488010e05ca004383d38010e03d2004386098010e05c6004383c78010e1a46004387008010e0fa6004383bc8010e047e004384da8010e14ba09868018c0a5c00630a910018c0b940063078f0018c186c006300310021c010c009f07a90027c2d2c009f09570027c09ec1c39004383c78010e052e004385488010e05ca004384228010e0aa60043815d8010e1826004384988010e1c1e0043860f8010e183a0043871d8010e04ee004381488010e1c3a004383008010e1c7a004383e88010e0356004380368010e0f22004383f48080a00630ac10018c218c006308670018c221c006308ff0018c2a4400630c130018c18b4006308770018c0b8c006302e50018c0294006300a30018c028400630cf50018c154c006300870018c0aec006302970018c1e3c006302630018c1e9c006302670018c2af40063041b0018c006c006302d90018c00c4008703470021c07c4008701c10021c08b4008707910021c38f400870d17071d400c601be00318000800c6171e00318098800c6025e0031869b800c613c6003184e8800c60dbe08e6800dc2a4400370c13000dc0b94003707a7000dc24c400370839000dc0aec00370297000dc383c00370981000dc345c0037028d071e4003e0486000f87088003e052e000f85488003e1826000f81728003e05c6000f83c78003e001e001b813a8006e045e001b81328006e14ca001b84d58006e0f0e001b83c48006e05b6001b86928006e02aa001b800d800c60f42003183d1800c615be003185a8800c61c0e003180188010e077e004381f28010e07d2004381ed8010e05ea004380548010e01b6004387398010e016a004385ce8010e0592004381cf8010e0376082e8018c2a4400630c130018c0b94006302e30018c003c0063022f0018c006c006307a10018c1e8c00630adf0018c2d4400630e070018c1e3c006302430018c09d4006302970018c099400630a650018c26ac00630e110018c05540063018f0018c1e2400630d250018c2c44006302dd0018c0b6c006307830018c1e1c00630e610018c0af4006300210018c00c4008703b90021c030c0087038f0021c250400870ce50021c0f84008702f10021c02a4008700a70021c1c1c008709470021c2fd40087086b0021c1c3c008708670021c022c008708630021c0244008700970021c0264008701590021c05ac00870c5d0021c35bc00870ca50021c2c2c026500318588800c6152200318609800c605ca00318171800c60062004380548010e0082004380938010e0086004f84398013e0752004f81c98013e05e6004f85948013e0e0e004f85bd8013e10d6004f84338013e10c6004f842f8013e10b6004f844b8013e10ae004f8027802fe011600bf8384802fe1d1e03c88027c036c009f01270027c0234009f00990027c04fc009f0b610027c27ac009f09e90027c2984009f00c50027c1ca4009f08510027c2744009f0a1d05514010e1522004381718010e0f1e004383878010e0076004380458010e0e0e004381758010e01b6004386678010e1d1e03868020c207c00830ac10020c34d4008303bd0020c0eec008302ed0020c218c008307070020c21dc008308670020c32540083086b0020c04fc00830b9f05bd400c618a2003181db800c6071a003181ec800c60e12003180a6800c6024e00318383800c60116003180b5828320043007d07334006e0f1e001b81218006e001e001b813a8006e052e001b81328006e14ca001b84d58006e1522001b81728006e1c22001b81718006e045e001b80aa8006e031e001b83c48006e1a4a001b85888006e0f06001b83c38006e1cc2001b81198006e0462001b86098006e0042001b80188006e0086001b83218006e0702001b86888006e0d7e001b822a8006e07c6001b83688006e0b06001b85a88006e0156001b80548006e0e0e001b83878006e1186001b856d8006e10d6001b84338006e10c6001b842f8006e10b6001b844b8006e10ae001b84418006e1666001b80278006e0d96001b85ae8006e18be001b80158006e009a001b800d8010613ca004186b78010615960041815980106007e00418020802fe098200bf8347802fe10fa00bf80d280822009f03e30027c160c009f0d110027c2d44009f08c30027c21ac009f08670027c218c009f085f0027c216c009f08970027c215c009f08830027c1afc009f02650027c0a5c009f0e7b0027c013c017f01bb005fc00240981) (ReplayFast.packedGroup 3 0xf000fc090c003f0e11000fc0a5c003f0a91000fc0b94003f078f000fc186c003f062f000fc1c3c003f0177000fc007c018b08450062c031c018b07a90062c2564018b0b4b0062c255c018b02d30062c09ec018b04f90062c1804018b07030062c022c018b008d0062c04fc018b00cd0062c0d1c018b01c10062c2654018b02950062c07c4018b0dab0062c0314083500cd80bb8033619ea00cd806f803361a9e00cd85be803360ffe00cd82e780336053e00cd816b8256a018f061b0063c2a44018f02e50063c1e3c018f07970063c1ce4018f07770063c1d1c018f00c70066c088c019b02190066c295c019b0a3f04b94031e158200c784318031e10ce00c784438031e11fe00c780bb8031e0e1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd83e9803360ef200cd8420803361a2e00cd811f803361a0a00cd83c880336102e00cd852e80336136a00cd816e80336146a00cd81578033612fa00cd814d8031e018e00cd8383803360e0604288063c022c018f008f0063c026c018f00c50063c2444018f04290063c1ba400b100c5852980316137e00c5823180316003a0498800fc00c4003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcd80f480336185600cd854880336182600cd81728033605c600cd81628033604c600cd83d38033604ce00cd802180336126200cd805f80336038200cd850f803360f96) (ReplayFast.packedGroup 0 0x3360f1e00cd814b80336043a))))))
def a11 : List (Nat × Nat) := [(7,0xfe07e03e41e00e10608104060020), (13,0x1fe0f907703841b20cc06082b81520a2049013008203f), (15,0x1f80f907803841900c105702480e204c02080c005c020), (16,0xfe07e02f81780ae04981fc08203f), (24,0x1f80f907803841900c104901c409804101f80c005c020), (32,0x7e03c815c0a204c024c12007f038813408a04101f00c005c020), (33,0x7f83e41c20d9064030417c0af0548248120041), (39,0xff07c83841b20cc064030415e0a9049013008203f), (95,0x7f83e41c80e106a03301900c105f02bc124041), (97,0x8802000e2058024810407c030010006402200b), (98,0x4601980b604f02700b004c0208080032008), (99,0x1980c805d02d813c09c04c02000ec058026010407c03c0180098040008), (102,0xff07c83841b20cc064030415e0a9049020009804101f00f0060020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4706874045e036a01178668810220187008f0061c0234018700010061c034c018709bf0061c0a84018702a504be40126159e004984348012610ca004986b1801260caa0049821480126126e004982ea80126014a0049838380126192a0049806f80126011a0bfc8008c1e3c00230a910008c304c002302970008c090c0023000f0008c24c4002300890008c099c002302c50008c007c00230e110008c0044009306990024c19940093052d0024c1124009303710024c004c0093001d0024c0004009300d30024c0094137d001183c78004615220011817280046052e001187088004604860011800780046003e0011815a80046019a001184208004605ba001183f7800460ef200118167800461826001184988004601120011841c80046058e0011813380046058a0011801880046159e001184348004610ca001184308004610ba00118171800460e1e001180bb80046022e00118381800460116001180248004613020011816c80046002200c3821b8030e05fe00c386468341a002301770008c1c3c002307030008c022c0023009b0008c023c00230e110008c00440187051b0061c2a340187001d0061c1bbc00ad001180bb800460e1e001183818004601160011809f8004601360011804c80046048600118708800461522001181728004605c60011805080046014a0011863a800460226001180088030e026600c3819f8030e0f2200c380f680cd20023008f0008c1c0c00230b590008c0264002308cf0008c023400230de10008c030c002300010008c004c002300110098c2e0c0263052b04554012602ee00498387801260e06004980458012601360049804780126056a004985678012610d2004984328012610c20049842e801261522004981718012605c2004981468012619be0049809880126086e0049817f801261a0e0049848880126191a004983748012619820049802480162026307030098c2a44026301330098c04c402cb051b00b2c19d402cb001d06b2404ce0642013381aa804ce003a0d648098c2ce4026300010098c0a8c026300c50098c1e540f19011785678045e10d2011784328045e1ac60117832a8045e08520117849b8045e0a0a011780528045e0002011784a78045e01be0e048066c1e3c019b0a910066c304c019b02970066c24c4019b00890066c0b94019b07970066c383c019b07390066c1ddc019b07470066c0334022f097f008bc1f9c022f07d1008bc09cc022f07dd04db4033604ee00cd814280336147e09b68044c09ec01130d170044c38ec13050031815a800c6052e00318548800c605ca003183c7800c605be0031815d800c600ea0031857e800c60036003183d4800c60f4e003185a5800c612ae0031813d83872003702bb000dc0a5c00370a91000dc304c003702e5000dc1e3c00370931000dc006c006308450018c3074006307970018c375400630e0f0018c38ec006302770018c1ce40063073b0018c387400630a3f0018c06d400630479070b4006e1522001b86098006e052e001b815d8006e1262001b860f8006e0f3e001b81728006e0f1e001b81338006e003600318044800c60f2e0031871d800c6006200cd839c803361c3a00cd871e80336038200cd851a80336035607fa8044c2a4401130c130044c0a5c011302bb0044c24c401130c1f0044c0b94011302e30044c1f1c011307c90044c345c0113023f0044c270c01130e1d0044c38f4011309190044c06d4011301ab04bc400c6152200318609800c612620031815d800c6052e00318172800c60f1e003183cb800c61baa0031871d800c60e720031839d800c61c3a0031851a800c6138a003180da825f2003f0e11000fc2b34003f08c3000fc003c003f0243000fc0a5c003f0a91000fc304c003f02e5000fc0b8c003f078f000fc00c4003f001f0044c07a40113021d0044c045c011303d70044c21cc01130b070044c1b04011305790044c1a6401130b290044c21e4011300a30044c0294011308ff0044c1b4c011308870044c219c011308630044c217c0113085b0044c225c011308570044c220c011300890066c1e64019b07a90066c1eac019b07a70066c08ec019b023d0066c2d2c019b07ad0066c255c019b09530066c2494019b08890066c30b4019b0c710066c09ec019b052d0066c31a4019b088d0066c0dc4019b06b70066c25b4019b06650066c04ac019b02a10066c0484019b0c630066c244c019b04490066c0b2c1aa9008983c780226052e0089810e8022603d20089861580226097200898386802261522008981718022605ca0089834c802260142008984398022616520089858380226159a008986098022612620089805f80226183e008983e9802260ef20089842080226108a0089868b802261a0a0089816380226136a0089816e8022604ce00898066802260cca008981578022615660089814d80226089200898044804c6170601318011804c600ba0054808bc0874022f01e9008bc0a5c022f0a91008bc304c022f02e5008bc0b8c022f078f008bc1c3c022f0177008bc0334022f0845008bc23ec022f00bf008bc1e64022f07a9008bc08f4022f0b4b008bc255c022f027b008bc04ac022f01170098c070402630c2d0098c26540263076f0098c1dc40263029304cd404ae037e012b84c2804ae1276012b80be828da022f078f008bc0a5c022f021d008bc2a44022f02e5008bc1c3c022f0177008bc0334022f0845008bc02fc022f0b4b008bc09ec022f07a9008bc255c022f02e3008bc08f4022f01e9008bc30ac022f0c13008bc348c022f0925008bc31c4022f0c69008bc25b4022f02a1008bc244c022f02cb008bc0454022f008b008bc1c1c022f0703021440456159e011584348045610ca011584308045610ba0115804680456022a0117821b8045e0716011782018045e05fe011784868045e11320117806f8045e1bb2011784478220a022b0093008ac0234022b0115008bc034c022f0937008bc355406410115828d804560caa0115800e827c201a700df0069c000413c5) (ReplayFast.packedGroup 3 0x118162800460062001180088030e036a00c382938030e1c9600c3808b8030e01860131825c804c610e60131834c804c60cca01318224804c606e2013182fa804c601be01318000804c6191e01318003804c6004a09d08061c099c01870acf0061c21a4018708650061c21840187085d0061c05dc018700490061c1c0c0187008b0061c0234018700c30098c10dc0263038b0098c100c026302ff0098c1044026308990098c037c0263088f0098c220c1bd500c380ac8030e011e00c383818030e02ee00c381628030e01860131855f804c60bca01318254804c6110e01318089804c60dc6013186a682cda018701770061c2b3c018708690061c2194018708610061c2174018700c30098c0cfc0263))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe110008c0a5c002302e50008c1e3c002300890008c0334002307c70008c1f4c002307790008c0044018701f10061c341401870a5d051f400461522001181728004605c6001187088004604860011800780046003e0011815a80046019a0011811f800460f1e0011860980046052e001184988004601120011841c80046058e001181338004604c6) (ReplayFast.packedGroup 0 0x8c003c00230a910008c304c002309310008c007c002302b50008c090c0023))))
def a12 : List (Nat × Nat) := [(8,0x7e03e41e00e106c83501900c105f02881240710260104060020), (13,0x3fc1f20f007083501980c806082b81520a2049013008203f), (15,0xfc07c83c01c20c806082480e204c02080c005c020), (24,0xff07c83c01c20cc0640304152092026010407e02f), (36,0x3301900c505b02b013009204802100fa071026011408203e01b00c005e020), (68,0x1c508003fc1f20f2070837817c0b805b82a4144092), (102,0x3fc1f20e407083641a80cc064030417c0ae0548288124041), (105,0x8801c4092030010006402200e), (138,0xe285041980c805b028813c09c04c0248120084038817809804101f00c004000e), (139,0xf907903c01c20de06b03501980c806082f81520a204f8274124084), (149,0x1c20d806b03041700b60548278132094), (153,0xe284d81980ba04f02400ec04c02080dc032010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b5008ac2974022b02dd008ac0a6c022b0a35008ac24d4022b0059008ac05dc022b0873008ac148c022b043f008ac17ac022b04b1008ac19f4022b0df9008ac0034022b002d04a44016615a2005984328016610c20059842e80166022a0059868380166148e0059848880166081e00598381801660dd2005986548016601360058808ac1c1c022b0e09008ac023c0115004985488012605ca0049806180126017e00cc8018c021c00630dff0018c3914006301c50018c062c00630a3504be4007e04ce001f81628007e1522001f86098007e0486001f814b8007e001e001f81728007e1c22001f80618007e1262001f860f8007e0f3e001f81638007e0f1e001f80448007e0022001f83f88007e157e001f84358007e1186001f81718007e014e001f80548007e0156001f81588007e05be001f80218007e019a001f83e38007e0fa6001f83bc8007e1082001f811f8007e05ba001f800f800c6006200498094801260092011580da80456022e0115848d80456022a012381e98048e10e6012383578048e19fe0123821f8048e06ce0123832e8048e0bd6012382588048e16520123843c8048e10ae012383838048e01b6012383718048e15660123849c8048e1106012380118048e1bb6012385998048e17020bd8808ac2b44022b0865008ac2184022b085d008ac05dc022b0123008ac1c0c022b008b008ac0244022b011500b2c342c02cb033d00b2c343c02cb06e306ae4048e126e012385238048e0ba60123824b8048e01b6012383838048e0dc60c1a8024c2afc0093086b0024c230c009300490091c0f4c024708730091c1abc024705230091c0d9c0247065d0091c17ac024708790091c004c0247000b0091c24e4024708510091c013419b9004985688012610ca004984308012610ba004983878012602ee004980248048e0e06012380458048e011e0123804d8048e022a01228094c07b402530ce90094c2974147d012386868048e1a16011d800e80476151a011d83778015a022b0111008ac0564022b0b73008ac04fc022b00db008ac2db4022b07ff008ac048c022b011d008ac284c022b08c1008ac2fa40a91004980bb801260e1e004985688012610ca0049845280126126e0049828180126148e004982ad8012607820049842d8012601b600498009801260e0e0049844b8012601160049842b80126011a0049844182d9a00630dfd0018c37fc006301b50018c06ac00630e370018c1fec0063074f04bc4007e1522001f86098007e0486001f814b8007e001e001f81728007e1c22001f80618007e1262001f860f8007e0f3e001f83c78007e0112001f80088007e0fe2001f85688007e10ca001f81718007e0156001f820c8007e068a001f84518007e0a9e001f81da8007e0c4a001f83838007e01b6001f842d8007e112e001f842b8007e1106001f86d48007e0912001f808b8007e1bfa001f827b8007e192a001f84a78007e011a0b668008c003c002302970008c2a44002302e50008c1e3c00230011000fc1ea4003f07a7000fc2d2c003f001f0018c08940063029504ca4007e0f1e001f81218007e1522001f81728007e0022001f83d38007e0f5a001f83cc8007e001e001f814b8007e1696001f813d8007e0f52001f84ab8007e0256001f84ac8007e05a6001f83d58007e12a6001f87088007e003e003180188012618260049808a801260092012983fa804a6044e0d228024c2a44009302e50024c0b8c0093023b0024c01240fa1011584ab80456052e01158548804561826011581728045605c6011583c78045603e2011580e080456190e011585e38045618560115811680456132a0115857a804561c96011583c88045605960115816080456022a0129834c804a60cca01298296804a608920129825c804a61b6e0682808ac05dc022b01150094c146c025306930094c19d4025305e50094c04a402cb001906e94045602ee0115805280456022a016583818059601160165809f805961022016586a7817ba022b0acf008ac21a4022b0865008ac358c022b0505008ac1984022b05d5008ac1924022b092f008ac04a41ba50049816a80126152200498172801260f4e004983d6801260f32004983d48012612ae004980958012605c60049811e80126056a00498024804560596011581368045612da0115857a8045603760115808a805960d3201658332805960a5a016582248059606e20165835b80596014a016583818059602520c88808ac0b94022b02e3008ac1c3c022b0177008ac0594022b0703008ac022c022b013f008ac045402cf016700b7c382c06bd016781728059e05c6016780518059e1022016786bd8059e06d60167809182e8202cb02b500b2c195402cb042900b2c24dc02cb050500b2c198402cb00a300b2c04a41915004985488012605ca004983d3801260f5a004983cc801260f52004984ab8012602560049817180126047a0049811d801260f5600498489801261d02004984ca801260582004984b68012604520049841f801261302004981708012605160049866f801260f1a004983ba801261c9600498024805960d3201658332805960a5a016582248059606e2016582fa80596097201658341805960e060165800e8059600020de48024c0b94009302e30024c05dc0093004900b2c1c0c02cb008b00b2c027402cb013f00b2c353c02cb05df00b2c13b402cb048300b2c00a4154d0011800f80046056a001180078004604860011870880046152200118172800460f1e001180088059604460165810c805960262016583cb805960f8e016583e9805960ef2016586828059614ba0a3e8098c1ce4026307770098c1d1c02630a570098c28fc12e5001185488004605ca00118708800460186001180078004618260011849880046003e0011815a8004604860011814b800460f1e0011804480046002201318422804c6183a013183cb804c61baa0131813b804c60e72013183bb804c60e8e0131851f804c612e601318115804c603e2013184b68262a0187073f0061c1f2c0f2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49803b80126015a0d068018c24dc00630a490018c292c006300db0018c1b8c1b89001f80078007e0486001f87088007e052e001f85488007e1826001f81728007e0f1e001f84988007e0186001f80448007e003e00318422800c6017e003183cb800c61baa00318098800c60456003180f8800c612da098a800fc2a44003f0c13000fc090c003f0297000fc003c003f02e5000fc3844003f00c3000fc24c4003f0c1f000fc1e7c003f078f000fc0224003f02e3000fc0044003f00a7000fc1fc4003f02c5000fc099c003f001f0018c07c4006301c10018c321c006304790018c30ac0063022d0018c0abc0063091b0018c1e14006307910018c00c400930049008ac1f4c022b0841008ac08fc022b) (ReplayFast.packedGroup 2 0x18c2a44006302e50018c1e9c006307ad0018c1e64006307a90018c255c0063012b0018c0b8c0063023d0018c08ec006307f10018c37f4006301e90018c249400630c2b0018c31a4006302a10018c00c4009305230024c01dc0cb9003183f8800c615a200318432800c610c20031842e800c60062))))
def a13 : List (Nat × Nat) := [(8,0x7e03e41e00e106403041240710260104060020), (15,0xfc07c83c01c20d4064030417c0920388104060020), (24,0x2000ff07e03c81c20d506603201820be05c02d81520a204902400e204d02080fc060020), (44,0xe506603201740b6056027813809804001d80e2058024010407c03c0180098040008), (97,0xd4066032018a0a3), (142,0x4d82300b603b016007c03801b808003e019), (148,0xe807303041700b605702b41520a4), (152,0x3141700b605802b8152085)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8548800361826000d814b800361c22000d812180036001e000d801780036001a001b83cc8006e05ca001b83d48006e0f4e001b81718006e047a001b83d68006e0046001b85a58006e04f6001b84ab8006e0256001b808a8006e05ba001b83d58006e12a6001b811d8006e0022001b85f88006e10da001b83e88006e05aa001b800d800960fe2002580558009601520025855f800960d52002581e8800960d56002582b68009610f60025832d80096087600258290800961b020025848d80096095e002584358009610ee002584318009600ee0025800e800961186002584408009610be002584448009610b60025844b8009610ae00258441800960012002581b28009603e2002580e080096185a002585e380096132a00258560800960d3a0025816580096125e0025801c80096117e0ddc8004c1b8c001300e90004c253c001300090012c35a4004b0daf0012c00ac004b00270012c2e0413c1001b816a8006e1522001b81728006e05c6001b85668006e0d2a001b835d8006e0cc6001b82948006e088a001b825b8006e1186001b80518006e10ee001b803b8006e003a001b83718006e1102001b85128006e1206001b802e8006a004707950011c06ec00470c2b0011c3a0400470da70011c149c004701f10011c373c12c1001b83318006e1522001b802a8006e1aca001b802b8006e0072001b83408006e056e001b83158006e0f22001b81458006e03ba02068006c3844001b02430006c003c001b002f0006c0044001b0bf10006c21b4001b02970006c2a44001b0c130006c0b94001b02e30006c1e3c001b09310006c030c001b0c1f0006c0224001b02c70006c1e7c001b00490006c2114001b02c50006c099c001b001b0006c1fc4001b00a70006c2afc001b06a90006c1aac001b087b0006c196c001b043b0006c21ac001b08770006c1c3c001b08630006c2204001b085f0006c251c001b0ab30006c008c001b00250006c07c4001b0c870006c30ac001b0acb0006c12bc001b00e90006c0034005b06e30016c3484005b002d04e9400961522002583f88009607a2002582b68009617e2002584368009610f6002584318009610be0025842d80096112e0025842b800961106002583c78009618260025814b80096005e00258044800960cb60025817280096108a00258133800960876002580118009605c60025805580096058a0025811f800960ef2002583e9800960f8e002580218009619ce0025800f8009615820025809480096166600258113800960456002580128013e095e004f86b78013e005a0d208012c2f14004b0c110012c2704004b02a30012c0b04004b0d570012c009416cd00378047800de0136011c800dc1e3c00370297000dc2a44003702e5000dc012400370845000dc099c003702c5000dc2104003702dd000dc1de4003707d3000dc304c003700c3000dc00bc00370931000dc307c003702c7000dc0224003702e3000dc1a5400370663000dc028400370703000dc360c00370445000dc008c0037001b001bc07c4006f01c1001bc11e4006f0c2b001bc007c006f09b5001bc0abc006f04b7001bc013c006f029b001bc0154006f005d05294006e0f1e001b85488006e1826001b814b8006e1262001b80178006e05ca001b80618006e0112001b83318006e183e001b81638006e05c6001b834a8006e0142001b86c18006e0092001b84228006e04ce001b82228006e0046001b83818006e014a001b86a38006e1082001b816e8006e0ef2001b83e98006e0f8e001b80218006e06da001b800d800de0c5600378094800de0002003782f8800de170600378012800de00ba003786b9800de00aa0037801b8239a0093078f0024c2a4400930c130024c0a5c009309310024c00bc009302e50024c030c009300890024c02fc009307970024c033400930dd50024c04c40093022b0024c07c40093096d04c5400be052e002f8548800be05ca002f83c7800be0446002f8112800be043a002f810c800be0262002f800f800be0f2e002f83d4800be0f4e002f85a5800be052a0994800fc1f1c003f07d3000fc1de4003f0d05000fc2974147d00118548800460022001f83f88007e001e001f81218007e1c22001f814b8007e05ca001f83c78007e05be001f800f800be0f32002f83d4800be0f4e002f84ac800be1696002f83d6800be12ae002f8169800be04f6002f8095800be022a002f8017801260fea0049858380126160200498268801260572004981148012600ee0049857a80126058200308017c007c005f000f0017c1e3c005f02970017c2d2c005f027b0017c090c005f0a910017c0b94005f07a70017c1eb4005f07990017c1ea4005f09570017c04ac005f01150017c2564005f02d30017c0b8c005f023d0017c08ec005f00110017c1fc4005f0c130017c00bc009301f10024c070400930bc70024c30b400930c2b0024c2bd40093022d0024c37f40093091b0024c0b04009307910024c00c4009305230024c10fc0093065d0024c1a7c009304b10024c19f40093002906da400c602ee00318088800c601160031809f81ffa005f001f0017c003c005f078f0017c0a5c005f0b4b0017c09ec005f02430017c2a44005f02e50017c1e9c005f07ad0017c1e64005f07a90017c255c005f012b0017c0454005f02dd0017c2564005f02d30017c0b8c005f023b0017c0044005f00a70017c02ac005f07f10017c3844005f02cd0017c304c005f02df0017c00c4005f00490017c0f4c005f06af0017c33fc005f05230017c10fc005f03670017c1974005f08570017c036c005f08830017c253c005f0b670017c0094005f002f002dc016c015b0d550056c2a5c015b011d0056c1c7c015b071705a7401260e1e004980bb8012602220049804580126009200ad809f802b604da00ac808ac1c1c022b07030524402b60ffe00ad8510802b601b603608024c05dc0093070f0024c244c009302c10024c25b4009307ff0024c20fc0093013f0024c0574009309810024c022c009302e10024c1bdc1411) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b83c78006e04ca001b813a8006e1356001b813c8006e0f4a001b84988006e1d02001b87348006e04f6001b816e8006e1312001b816d8006e0f06001b83c48006e0f0e001b872c8006e1cc2001b81198006e0462001b815e8006e0562001b816f8006e0fa2001b87008006e1baa001b87078006e05aa001b86dc8006e0252001b816c8006e0fd2001b87258006e0022001b800d80096004e0025811580096132a002584c5800960592002583df800960582002581228009604160025868c80096147e002583a88009612f2002580158009602ee00258012800b605fe002d8683800b60822002d81f8800b60862002d80148378a0057062f0015c14b4005703710015c1a0c005705f50015c12e40057001306f7400960e06002581718009602ee0025804580096011a0025804c8009601360025809f8009602b20025802380096004a01328013c2974004f0a3f04b840096119e002584ca80096131600258164800960582002584a18009611a6002586b3800960e460025808980096118200258732817ba00370acf000dc21a400370865000dc0a5c00370a91000dc304c003702e3000dc199400370d63000dc10a400370c21000dc175400370499000dc198400370707000dc325400370007000dc03640037008d05a1400461c3a0011871e800460ff2001180d58080a001b000f0006c090c001b0e110006c2a44001b02e50006c0b8c001b002f0006c0044001b000d000dc15bc0037009f02bb400360f1e) (ReplayFast.packedGroup 1 0x6e159e001b84348006e10ca001b84308006e10ba001b85488006e05ca001b81718006e045e001b86098006e052e))))
def a14 : List (Nat × Nat) := [(4,0x55403e813407c03c01b80c004001f00e8064022004), (6,0x1f80f907803841900c10490104060020), (8,0x7d036c1980c105f02f016c0ae055013008203f), (13,0x7f83f01f20e106603241820be05482881240710260104060020), (15,0x7c839418a0b805b02c015c0a9), (17,0x4001e40e106e03601ac0cc06082f81700a904e8250124084), (19,0x7403981700b605802b81520a4), (24,0x1f40e2068028013408203e01e00e0060020), (27,0x2820b603b016007c03801b808003e019), (36,0x7f83e41e00e407083501980c806082a4124041), (138,0xd505b0260082039)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80158002e0fa2000b86928002e05aa000b84138002e002e000b81658002e0526000b800d8002e056a000b80f48002e106a000b874d8002e14aa000b86158002e136a000b81578002e0566000b80ee8002e0536000b80058004616b6001181cd80046078e001181c78004607aa001181d28004607ba00118014836d2001708230005c20c40017081f0005c1d1400170a910005c0b8c001700110005c00540017001d0005c0094001703930005c0bcc001703c90005c350c001703a70005c0e740017000b0470400961556002583878009602ee002580888009601160025804b800960136002580ac8009600aa0025858580096132e0832800ec0e14003b03c5000ec24dc003b0397000ec036c1b99001b86928006e0f46001b83a08006e0f3a001b85488006e05ca001b80948006e004e001b851f8006e1202001b81158006e136e001b84848006e048a001b84d082bd2002f078f000bc09d4002f0265000bc0a5c002f0989000bc26ac002f002b000bc09ec002f0789000bc3964002f0a91000bc0b94002f02e3000bc08c4002f0c13000bc210c002f0c25000bc0914002f0a3f068c400561556001584a580056159a001581c68005607b20015817780056156e001581d18005607860015800e80056192a0015800a8005e01260017801b8005e196a001785938005e14ee001783888005e0e3e0cf28008c208c002302970008c2a44002302e50008c0b8c0023078f0008c021c00230e950008c3a4c00230e910008c218c002300d10008c02ac002300a90008c029c002308670008c21ac00230b7b0008c2514002309470008c04840023094d0008c02d4002301110008c0b24002300bb0008c0394002300e90008c27a400230cf30008c0504002300b10008c0324002300cb0008c2a74002302cb0008c0e54002301bb04ca40036001e000d8004800361046000d8418800360e86000d83a0800360e7a000d83ce800360e8a000d8121800361c22000d814b800361522000d8172800360f1e000d8485800361052000d83cb800360e1e000d80bb800360fa6000d83bc800360fde000d842080036108a000d868b8003619d6000d8550800361552000d816e80036058a000d83c880036044e000d83ca800361a3e000d868280036136a000d803880036055e000d814d80036018e000d83f8801620013000f0004c090c00130e110004c0a5c00130a910004c304c001302e50004c0b8c0013078f0004c0034001302750004c08bc001302650004c08c400130e610004c2624001309ab0004c24c400130e590004c1e1c001307890004c1e0c001302dd0004c09e40013027b0004c39a400130e810004c1e94001300250004c1f44001302890004c00ac00130e010004c375400130e0f0004c006c001301290004c009c001302d90004c1fa400130c170004c08ac001309950004c262c001307bf0004c0b04001302450004c082c00130d190004c0abc00130a3f0004c0a64001307510004c25e4001300110004c02ac001300170004c00bc001300090021c010c008f04530023c1c3c008d0043800b8010e0086004f81928013e0622004f81bb8013e06b2004f8014836d2008f0bf10023c21b4008f08690023c2194008f08610023c2174008f0d8b0023c3404008f04330023c1134008f04130023c2bac11cd0043801c8010e0a2a004386c68010e08ca004385738239a0073001d001cc004c00730055001cc017c1409000985f88002610da000984348002610ca00098320800260842000981a6800261afe0009827e8002609220009838780022005f0bf10017c21b4005f08690017c2194005f02970017c142c005f05d70017c2b74005f0c210017c126c005f064d0017c004c1bdd0017800b800be00ea002f803b813f2002f0bf1000bc21b4002f0869000bc2194002f050b000bc2b74002f0081032640046096e001181b6800460c5600118359800460be2001180088005e0d020017800b837ba0057021d00c74006e1522001b86098006e0f1e001b814b8006e04ca001b872c8006e05ca001b81718006e0462001b87308006e045e001b84988006e004a001b83e88006e04ea001b84d58006e04f2001b83d28006e1d02001b87348006e04f6001b84c48006e05b6001b83c18006e0f12001b83c38006e1c02001b86ea8006e1c1e001b800d800ae1b72002b8094800ae004e002b816c800ae0fd2002b8055800ae0456002b84ca800ae1316002b8164800ae0f7e002b8160800ae048a002b8105800ae1a32002b8157800ae147e002b83a8800ae12f2002b8015800be005a002f8439800be1652002f847f800be10da002f8434800be10ca002f8430800be10ba002f8017800e600720043856c8010e1a16004382118010e07e6004386838010e086a004381c88010e082a0043826d837ba00730873001cc2ca4007308ff001cc21b400730869001cc219400730861001cc2174007300390021c010c008f0d0f0023c3434008f035b0023c0de4008f002906da4010e1522004381718010e05ca004380558010e1cd6004385028010e009a004385b38010e10a2004380058350a00730873001cc2ca4007308ff001cc2ab4007304ff001cc185c00730493001cc00a41b69002f8439800be1652002f847f800be10da002f8434800be10ca002f8548800be1826002f83c7800be052e002f8132800be1cb2002f8172800be05c6002f8118800be0fa2002f8117800be1c1e002f83f4800be04ea002f84c4800be0f06002f83c3800be1262002f86dc800be1356002f813c800be0f4a002f83c4800be04f6002f8700800be004e002f8115800be132a002f83df800be0416002f84c5800be0582002f816c800be0252002f8740800be1cd2002f856e800be1842002f8328800be0bb2002f824e800be1cd60dee8016c05dc0169002b8043800ae016a002b8648800ae09fe002b80378145a004b02970012c0994004b0e690012c1e3c004b02750012c2624004b07890012c2a44004b02e50012c1dbc004b0d230012c26dc004b022b0012c09141315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1581ae800560b6a001587178178a00230a910008c0b94002302e30008c08e4002302370008c0034002307f90008c1e440023028f0008c1dec002302070008c075c002309b90008c28f40023022d0008c06841029000d80b88003600fa000d803f8003600e604f48005c06dc001707950005c1dac001709330005c09ac001709bd0005c0624137100098548800261826000981728002605c6000983c780026052e000987088002604860009815880026001e000980048002e0e8a000b83ce8002e0e82000b83a18002e0f46000b84188002e1046000b80068002e057a000b813a8002e04ca000b81188002e1cfe000b84c48002e1356000b872c8002e0f0e000b83c48002e05b6000b816e8002e04f6) (ReplayFast.packedGroup 2 0x4b0a910012c0b94004b02e30012c08dc004b02350012c304c004b02270012c079c004b001d0012c1fe41c51001d872180076002a001d800d800760a7a001d80398145a0037007f000dc01c40d210015800a8006e002e001b80398006e063a001b826b8006e1c5e04e8800bc1394002f0329000bc38bc09e10015803f8005600e2))))
def a15 : List (Nat × Nat) := [(4,0x7e03e41e00e10608104060020), (5,0x4001e00db066830417c0ae0540274132090), (6,0x1fc0ba057027808203f), (8,0x4001fc0f407803ac1b60d9066830417c0b805b82b815009e04c824008203f), (10,0xfe07802e81580a804f02400fa071024810407e030), (11,0xfe07802b015009e04801f80fa071024810406001e), (13,0x3f81f80ba03e010407e01f), (14,0xfe07e03c01900ba05602a013c090038810407e030), (18,0xfe07e03e41ee0f006683201820be05b82c415e0a80510278124090038810407e030), (21,0xff07b83d41d00c105f82e0152041), (22,0x7d03a01c40dc05c0280134082030), (28,0x5b01d80dc03e01c00dc06002f013007c032011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9670035c0a7c00d702510035c061400d700510035c28e400d702e104d4401a60e1200698159801a603c6006984d7801a60592006984ff801a6020a00698081801a6120a008a8032c21cc00cb0b290032c18f400cb08950032c1b3c00cb05c90032c004c00cb01270032c2b9400cb00f30032c1c141c05005f82618017e0626005f825e8017e08f6005f80ba8017e1976005f80828211a004b02c50012c2a44004b02e50012c0b8c004b02390012c304c004b078f0012c0b7c004b0025002fc011c00bf005b002fc202c00bf051f002fc0c7c00bf0a8f002fc038400bf0105065b4016e0146005b80528016e00b6005f818b8017e0646005f85478017e01ba005f8082832da00b70177002dc037c00b7005b002fc32dc00bf0105002fc03dc00bf0a8f002fc135400bf04c5002fc361417fd005b806f8016e19c6005b842d8016e10be005b84318016e10ce005b84358016e1186005b827d8016e0a66005b869d8016e112a005b829c8016e10ee005b85ff8016e025e0b8e8023c05dc008f04590023c11a4008f045b0023c2a3c008f01270023c05ac1971002580bb800961372002581138009615220025817280096004a0047802e8011e009a004780148011e00b6004781658011e008e005f81598017e12ce005f814f8017e00a2005f80a68017e0d4e005f83138017e01c2005f8009820da008f00290023c05dc008f07090023c011c00bf00e7002fc187c00bf06a7002fc053400bf0127045d4016e048e005b802b8016a00bb0363002ec0da400bb0ca101854016e02ee005b80268016e00b6005d84b380176053e005d812880176030a005d8028801761472005d8170826a200b702b3002dc078c00b709af002dc0b24008f0047002dc1bac00b706ef002dc325400b7009105364015e048e005781258015e049a005784b38015e0fd6005780ec8015e147209a88026c12b4009b04710026c12cc009b04890026c1c14009b00ef0026c049c009b001307014009602ee002584dc8009604560025811380096048e0025816a80096058e0025854880096127e002581728009605c60025811c8009601420025805180096009a002584b380096053e002581268009604a2002580c280096116a002580128015e0596005783e08015e13620057816c8015e00ae005b802c8016e00a2005b80a68016e06fa005b819c8016e01ba005b865b8016e02860bfa802cc017400b300dd01874015e02ee005783848015e01be0057802b8016600a2005980a68016600b2005b84e88016e16fa005b8001833c200b300f7002cc04bc00b30153002cc2e8416e10057806f8015e02ee0057802c8015e0026005784ef8015e1bc20057807b8015e151e00578501811da004b0a390012c0a7c004b0a910012c0b8c004b02e50012c028c004b01770012c24fc004b09a90012c0b84004b07e70012c013c004b09bb0012c0144004b0025002b401460e120051801480146145e005185168275a009f0a910027c0b94009f02e30027c0b9c16490025806f80096032e002580bb80096004a004f84d28013e0f02004f80ff8013e055e004f85f18013e04b2005e8012c05dc004b029b0012c1d34004b09d10012c0964004b008d0012c0584004b00250027c2a3c009f0e830027c32e408f9004d80518013602ee004d838480136048e004d811c801360566004d83f58013603b2004d83f48013603c6004d83fb801361472004d80cb80136009e004d83c68013603fe004d815180136055e004d85f1801360ea2004d8028801360596004d83dc80136135e004d816080136009a005b86738016e00ba005b842d8016e0052005b842f8016e10c6005b84338016e10d6005b802a8016e0a72005b84048016e0132005b80358016e120a008a802ac0d2c00ab0ca101a84013602ee004d838480136009a005580148015600aa005b80238016e00b600658032801a601ce00698001801a6016e0069809e801a60b3600698742827aa00ab0177002ac1bac00ab06ed002ac325400ab0095002ac041400ab016b002ac365400ab0cb3002ac29a40b95004d802c80136009a005580098015600060055805b8015613ce0055874280156027609ea8028c028c00a309a90028c0b2400a3024b0028c096400a300690028c015400a300570028c3a0c00a308090028c014414d9006980bb801a600be00698023801a614da00698375801a601220c94802fc037c00bf0025002fc3a0c00bf0013002fc354400bf0c0d002fc11dc00bf0b03023a4013e02ee004f83848013e0f02004f815b8013e134a004f814d8013e0e96004f83a68013e009e005f81658017e0f72005f84d78017e0582005f802d8017e00ba005f80148017e00ca005f804e8017e02d2005f80818017e151e005f85348017e196605ca802ec0c5400bb030f002ec05341009005b80bb8016e0e12005b80268016e0052005b80238016e00ca005b80738016e013a005b80b48016e151e005b85348172a009b0bc10026c216c009b085f0026c218c009b08670026c21ac009b00590026c004c009b05390026c278c009b004d04f240166091e0059824a80166029a08048027c05dc009f07090027c26a4009f02c90027c092c009f02590027c013c00b30057002cc00a400b30065002cc01a400b3009d002cc29b400b306f500454015e062a005781878015e194e030c802ac0d2c00ab0351002ac329c0691004f806f8013e008e004f80128013e1d06004f80098013e13c6004f802682792008f07090023c00a4008f00650023c01a4008f009d0023c29b4008f06f5064a40096091e0025824a80096194e048c8008c2a4400230c130008c0b94002302e30008c08dc0023027d0008c1f44002302350008c1ecc002307a50008c0a0c0023078f0008c0044004b00250023c010c008f001d0023c1e4c008f01d30023c22dc008f002f0023c08b4008f09690023c1dfc008f019d0023c22d4008f01c905444010e1522004381728010e05c60043811b8010e046a004386098010e0ff2004383c8838a2005f07930017c074c1731) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25811380096058a002585488009605ca002581718009604720025800480096004a0057802b801ae0a6a006b8271801ae09fe006b8291801ae064e006b86a4801ae08ce006b806e801ae108e006b8052801ae011a0bfe802bc01a400af00570035c1a9400d706b10035c189400d703670035c12c400d700e10035c03bc00d700130035c00a4106d005780348015e0e12005780508015e00be0057802b801ae066e006b81c1801ae06f6006b8423801ae01de006b806e801ae020a0a028034c05e400d3017503674015e01be005780148015e0e12005781638015e00ca0057802b801a6059600698607801a6106e00698082801a60026006984238167200af0029002bc091c00af00570034c01a400d7) (ReplayFast.packedGroup 2 0x1ac037c006b0177001ac2f04006b085b001ac217c006b0863001ac219c006b086b001ac00d400d7047d0035c32ec00d700ef0035c05b414d1005783828015e151e0057804a83652006b0477001ac12fc006b0da3001ac123c006b0b31001ac042c006b0035002bc047c00af0d93002bc02bc14e500258384800961372))))
def a16 : List (Nat × Nat) := [(8,0x2000fe07e03e41ee0f006c83341900c105f02dc1500a204f0264124090038810407e030), (18,0x7f03f01f20f407803b01d60db06c83341900c105f02e816e0b105702a01480a204f027013209204801d80e204101f00ec060020), (23,0x3ac19a0c105802bc15a0a4), (26,0x1fc0e005702a014409c04901f40ec07103501900b405802a012408203b014007c038011), (33,0x3e41ee0cd06082f81760b70578288124041), (35,0x1fc0ae054027813807d03b01c408203e01d808003c01c), (38,0xfe070032015c0a804e02000e204802080f8076030010007c038011), (39,0xee06f034019e0ca06082b81440920480234108041), (40,0x2e810007a02080f8076030010007c03a00c), (42,0x3f81c00ae04801f40ec03b017007c03a010), (43,0x7d038812408203e0148090040011), (44,0x7f038013809004001f40ec07102f016009203e01d8080038010), (45,0xfe079038018a0ae054028813c09004201f40e2058024811408203e018008003c01d), (46,0x3f81c00c804e02400fa07602400ec03e010), (47,0x7f03f01c00a804e02400f807102c012408203e01e008003e01c), (50,0x1fc0fc07002b815008003e01c40c005a02a010407c03b018008003e011), (52,0x3f81f80e004081f00e2041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78d0022c22b4008b01c90022c065c008b093d0022c0adc008b09750022c0a6c008b00450032c019400cf06910033c329c0d0d006580328019e065a006781a98019e067600678603830a200cb01790032c038400cb09d10032c023400cb00f70032c2a3c00cb0a030032c16d400cb00ef026b401160e12004580228019600aa006581c180196194e0378802ac05e400ab00e1002ac274400ab008d002ac03dc00ab0847002ac280c00ab04e3002ac03bc0b990045802a80116008a006581b480196194e03608022c03840089005580bc8015601ba005580228015600aa00658547801961852006580828019606820065847b80c6200ab0339002ac329c0661004583848011602f2004584e880116011a004580228015600ce0055807b80156151e0055864a8015600c2005584ff801560de6005580a68015602a2005584fb8163a004b0a910012c0b94004b02e30012c08d4004b00090012c1ecc004b09a70012c0044004b0c130012c08dc004b027d0012c1f44004b02d50012c1e94004b02c70012c0a0c004b02dd0012c24fc004b02c50012c08e4004b078f0012c0b7c004b000b0012c009400ab0035002ac015400cb0ac50032c219c00cb086b0032c230c00cb08710032c2d4400cb0e070032c023c00cb067d0032c3a8c00cb06170032c1a2400cb05b30032c0d6c00cb05170032c004c00cb0e710032c3784108d005583c880156051e005583bd80156040e005581168015603ae005580d080156147a0814801ac0b14006b02e5001ac0b8c006b0927001ac00d400ab0069002ac015400cb06a50032c1ac400cb06250032c148c00cb03670032c12c400cb00ef0032c004c00cb00e10032c00a4106d005583848015604720055811b8015601420055805180156014a0055856d8015601120055806f8015600aa0065829a8019609c60065827f801961a920065823380196108e0065804682ffa00ab0069002ac1c2400ab0065002ac0154015307050054c211c015300030054c0234015300950054c02e40153013f0054c2d7c0095005582e6801560b3a00558742801561976005580778015602da09f4801ac1c24006b02c5001ac05dc006b0055001ac1bcc006b06fd001ac1b94006b06ed001ac1c94006b06d7001ac022c006b0091001ac0234006b0095001ac0274006b00b9001ac0414006b013f001ac00d4015300570054c029c0153005d018f4029e02ee00a780708029e196e00a7802681182006b0177001ac1c24006b0239001ac00d4014f00a70054c016c008d00a7802c8029e005200a785368029e00c200a780738029e029a037c801ac0284006b0177001ac08e4006b0237001ac012c006b00350053c016c08b10035806f800d602ee0035801a8029e196e006a8025c037c0097010b0025c000c00970cab0025c283c00970b210025c2744009709e30025c1cb4009706db0025c012c014f06df0053c2cb4149900258548800961826002581728009605c60025811b800960fa2002581138009613720025845b80096004a00a783fc8029e051e00a783bd8029e03ae02068012c0b54004b02c70012c0b14004b00090012c2a44004b0c130012c0b94004b02e30012c0094014f0ac50053c219c014f086b0053c230c014f0b510053c381c014f008f0053c19f4014f0ea30053c185c014f06890053c16cc014f035b0053c1a44014f05170053c004c014f01270053c3784108d008f80478029e0cf200a782d58029e06a600a782508029e01c200a7865b8029e020a0a8e8047c08e4011f02370047c0284011f00a30047c0294011f009f0047c023c014f005b022f4027e15a6009f84308027e10ba009f81ab8027e065a009f86878027e01ba009f865b8027e020a0a8e8047c037c011f008f004fc027c014f0cb70053c0414014f016d0053c2a3c014f05b50053c164c014f00ef0053c3a1413e9009f806f8027e0c22009f83458027e00d6009f80098027e024e009f86f082a3a011f04a70047c1294011f046f0047c32ec011f010505474009613720025816a80096058e00258162800961522002581728009605c60025811b800960012002586098009605be002580128023e055a008f802a8023e00d2008f80408023e0d4a008f83588023e0c4a008f82918023e06ce008f82588023e01c2008f80778023e0026008f8014820da010300690040c1c2401030a910040c0b94010302e30040c028c01030adb0040c0224010300df0040c0204011f05350047c138c011f04ff0047c042c011f08470047c39c4011f013f04f5402060e12008180448020600be0081801480202011300690044c0cdc0113034f0044c0dec0113010b0044c211c01130e710044c03740113013f04f5402061522008181718020605ca008180508020600d2008183848020601be00818032802060102008982e6802261a260089832280226021600898423802261cda0089809f827aa010300df0040c32ec010300ef0040c0414010308370040c211c01030013040140156058a0055811c8015602ee0055802a80206008e0081802d8020610160081827b802060a4a0081854780206029a008180938020602d60a0c802ac05dc00ab00550040c01740103004d0040c015c01030ca10040c038401030cb70040c16f40103010505474015e02ee0057830f8015e0b72005783538015e151e005780a68015e024e005780b58283200ab0177002ac08e400ab0237002ac028400ab00a3002ac029400ab0057002ac339c00ab085b002ac217c00ab0863002ac219c00ab086b002ac016400ab00550040c14e4010300810044c037401130ca10044c32dc011303390044c0414151d008183848020606fa00818199802061662008180a68020601e600818382828c200b30315002cc0c3c00b300ef002c4015e02ee0057806f8015e00ae0081801a8020600d60081865080206196e008182cf8020619e20081807b82ffa00d70ac90035c217c00d708630035c219c00d7086b0035c2cc400d705cb0035c32bc00d70d390035c166c00d700f30035c2ccc1991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa987178227a011f00e10047c05e4011f00670047c023c0153008d0054c041401530c010054c32dc01530e2f02424023e02f2008f85478023e192a008f837b8023e08fa008f82c78023e0052008f80738378a00cf00ef0033c05341009006581728019605c60065811b801960fa2006583c98019603ce006580e980196116e0065801780196045a006584b4801960efe006580ce80196116a006580e482a22008b0a910022c0b94008b02e30022c08d4008b0c130022c1e94008b02390022c08dc008b078f0022c06dc008b07950022c1dac008b09330022c09ac008b09bd0022c271c008b0cbd0022c079c008b029f0022c0934008b01830022c0aa4008b0c810022c28f4008b0c930022c1fdc008b) (ReplayFast.packedGroup 2 0x8f83848023e02f2008f81628023e01c2008f8047802ae015200ab8033802ae1a7e00ab8230802ae101600ab8275802ae0dce0bd68054c16f401530d2f0054c12cc015305ed0054c1b9c17ad008f80708023e02f2008f80508023e011e00a98671802a6002e00a980a6802a6100a00a98589802a610da00a98434802a610ca00a98430802a61142))))
def a17 : List (Nat × Nat) := [(18,0x2000fe07e03e41ee0f006c83341900c105f02dc15c0a805102781240900388104060020), (26,0x7141fc0fc07903801b20cd06402b81500a204f027013209204801e00ec071035016808203e01d80d8060020), (34,0x10007f03f01f20f407803981ac0cd064030417c0ba05b82bc1500a204f027413209204801d80e205802080f8060020), (37,0x2e0148094044010007103501900b004902080d80600290110080022004), (42,0x7f03f015009e03e01c40c205802080f80780300100044018008), (43,0x1fc0e006402b815007d03b01c40c004802080f8076020), (44,0x7f038013809004001f40ec07102c012407c03b010007c038010), (50,0x7142000f2073036419a0c105f02e016e0af0568288132092), (51,0x2000fe07d03b01840b005001f00ec04001f), (53,0x7f03901c00ae054028810007103501900c005a02a014007c030014007c022004), (64,0x1fc0fc07203801820b105702b415009e04e02400f807102d016009204101f00ec060020), (68,0x38a83f81f80e005702a012007c038812408203e01e00c0040010), (71,0xfe07803641900c505602a014409e04e026412409003e81e00ec071030811408203e01d80c0040011), (79,0x1c00ba054027012007d038816009204101f00e8040010), (83,0x5801fc0e006402b815009e04e01f40e206102c012008203e01d80c0040011), (84,0x3f81900ac054027012407e03e81c40c204801e00c0040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab8637802ae090a00ab8093811fa011f01bd0047c1e54011f01870047c1dac011f026b04de400d60f26003580f7808b2002307b30008c1ed4002309ad0008c1e0c03f5000385488000e127e000381628000e05ca000381718000e04720003811b8000e046a000380048000e1826000383c78000e05be000380088000e135a000387248000e0f0e000383c58000e0f060003816d8000e055e000380fd8000e054a000383a98000e0f6a000383fb8000e11da000383d28000e033a000381638000e045a0003801a8000e1646000380f28000e0396000380f38000e05aa000386408000e00ca0003800e8000e0172000380478000e0156000387518000e0006035a8047c0074011f02c50047c1c24011f008f005dc1cdc01770877005dc02ec017f0003005fc0cdc017f0367005fc0d0c017f0705005fc042c017f0847005fc1b9c017f009504fe402ee02f200bb805d802fe017e00c781858031e06d200c7818f8031e005200c780738031e029a00c785178031e145a0a6c805fc1c24017f0179005fc0384017f00a9005fc0534017f0cc7005fc039c017f0481005fc11c4017f0a19005fc0564151d00bb8384802ee02f200bb8050802ee014600bb806e802ee017600bf8673802fe10b600bf842f802fe10c600bf8433802fe10d600bf805f8031e067200c781848031e029a00c780738331a017f00dd005fc05e4017f0705005fc2a3c017f0095005fc0414017f013f005fc29e4017f0a03005fc32dc017f0c6f005fc363c017f0d450242402ee01ba00bb8384802ee02f200bb805b802ee159200bb856b802ee10be00bb8431802ee10ce00bb8435802ee017600bf8084802fe0e5600bf84f5802fe025e00bf80a1802fe180200bf865b802fe19760d02805dc037401770df3005dc2cfc01770ab3005dc21d401770b19005dc05340177015b005dc331c01770a19005dc039c1b9500b98135802e6030609bc8032c1fe4192d00358163800d6152200358172800d605c60035811c800d60fee00358157800d6058a00358005800d61482003584dc800d605a200358012800d6001a0035801a80196158a006584338019610d6006584618019616a2006587038019600ca00b9805d802e6014600b9805c802fe10e600bf82d9802fe06b600bf8348802fe01660d50805dc18340177067f005dc0d4c01770513005dc049c01770013005dc03bc1bb900b98562802e610ce00b98435802e6001a00b98050802e6014600b9804f802e6016e00b982da802e60b2600b9826b802e61a8a00b98742802e600260ddc805bc042c016f0a8f005bc0254164100658308801960d16006581ab801960b620065833c80196024e0d50801ac0b14006b0a91001ac0b94006b02e3001ac08dc006b0709001ac0194006b0035005bc0204016f06b1005bc16ec016f0523005bc12c4016f0847005bc024c1b39003580bc800d60e120035805b800d6006a00b981a2802e6065e00b981b4802e6063e00b98093802e60e0a00b980a6802e601de0a30801ac02dc006b0ce7001ac216c006b085f001ac218c006b0867001ac21ac006b0179001ac0b14006b02e5001ac0b8c006b0237001ac0284006b00a3001ac0374006b00ad001ac00d401730bed005cc2cfc01730737005cc21b401730875005cc2c7401730869005cc053401730b93005cc219401730a03005cc228c0173016d0425402de058a00b78172802de05c600b7811b802de01c200b78056802de006a00b7839b802de016200a78053802de01f200b78082802de02b600b78547802de08e200b7826c802de0b7a00b7801482132016300e10058c05e4016307090058c0284016300a30058c029401630bed0058c01740163086d0058c2b2401630b1d0058c21a40163085f0058c2194016308630058c2184016308a30058c219c0163089f0058c21ac01630ce10058c338c01630d290058c00a401630013041b402b602f200ad8384802b6029e00ad853d802b6198e00ad80ac802b602ae00ad8073802b6151e00ad85f7811b200cb0a910032c0b9400cb02e30032c0194015b0081035240196008a00658032802b606c600ad80518235a00cb00650056c187c015b051f0056c16e4015b06a70056c004c015b01270056c2a3c015b00990502401960146006586578019602160065854780196012a0b208022c05dc008b0a7b0022c0564008b01570022c2a3c008b0bef02cd400960ff2002580ea8325a00230a910008c24fc002302c50008c0b94002302e30008c08dc002302350008c002400230c130008c1e3c002302df0008c0b74002302830008c1ecc0023027d0008c269c002307d10008c0b54002300110012c0094008b00430022c011400cb00650056c3204015b008f0056c02ac015b0ea30056c000c06b500ab8055802b6013e03528055c0384015700ab0056c16ac015b04a10056c2a3c015b0105065b402ae0e1e00ab80bc802ae014600ab8052802ae00ba00ab82da802ae0b1200ab826b802ae08de00ab865d802ae022600ab8073802ae01fe00ab80ad802ae1b1200ab837f8234a011f01790047c0b14011f07090047c0164011f00030047c0cdc011f03830047c0d9c011f03270047c211c011f00ef0047c0374011f010505014000e011a000382718000e0a46000382338000e09de000380018023e000e00548046c0384011b01790046c0234011f06b10047c16ec011f00ef0047c393c011f010505014023601c2008d8439802361652008d847f8023610da008d84348023610ca008d84308023602f2008d805180236014a008d802e802360b9a008d81d6802360a8a008d82c680236113e008d865d80236112e008d807b8023610ae008d844182e6a00bb0179002ec1c1400bb0003002ec211c00bb008d002ec025400bb00b9002ec04fc00bb0b5f002540166058a0059804780166176e0059842b8016600b2005d868480176062e005d818c8017601ba005d808580176151e005d809f8353a00b30179002cc017400b300dd002cc0164015700670055c32dc015703390055c0414151d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7350065c1c540197008b0065c21dc019701590065c05ac019708070065c29a401970bbb05c94011e018e004783848011e02f2004780238032e019200cb85478032e011600cb82ca8032e0b1600cb8379837b20193014d0064c05640193016b0064c357c0193012d04034031e0b7a00c783138031e0bda00c785478031e012e0a7c805fc05e4017f00a3005fc0294017f00dd005fc02ac017f00bb005fc0534017f0067005fc1354017f04d3005fc2324189900bb8272802ee0b3e00bb82c7802ee19e200bb8742802ee125e0dd28023c1c24008f01790023c0534008f00670023c331c008f00e70023402ae01ba00ab80bc802ae0e0a00ab8547802ae012a00ab8082802ae027e00ab865b802ae1956) (ReplayFast.packedGroup 2 0x19700dd0065c05e4019700bf0065c138c0197059d0065c03bc019701270065c280c0197016d04fa402fe01ba00bf80bc802fe108e00bf8082802fe027e00bf8501802fe17f600bf873882c52008f09270023c0034008f07090023c05e4008f02e50023c0b8c008f00bf0023c2ddc008f00c70023c0534008f00470065c1bdc0197))))
def a18 : List (Nat × Nat) := [(1,0x10007f03f01f20f0074036419a0c806082f816e0a805102781240900388104060020), (8,0x10007c83a01b20d705f02e016e036), (18,0xdb06082f81780bb05902b4116041), (26,0x4001820be05c02b4140091), (34,0x1c00ae05401f40e8071035818008203e01d80c004c020), (35,0x1c507f03f01e40f006402b81580a804f02700fa07603881840b004c02080ec060020), (44,0xfe07803801b20c806282b01500a204f027013209204801f40f0076038818408a04101f00ec060020), (46,0x1c40d4064030816009204101f00f006c0300148080022004), (50,0x6d830417c0bc05d82c8154041), (70,0x1fc0fc06403141580a805102480f807103501840b004502080f8078036018008003e011), (71,0x1b60cd0608274132091), (83,0x1fc0e006402b815009e04e01f40e206102c012008203e01d80c0040011), (85,0x7f03c015c0ac04e01f40e206102c012408a04101f00c0052020), (86,0x5702a013807d03a01c40d606102c014008203e01d80c004c020), (88,0x1c80c505702a014409e04e01c80e206a03301840b0049022810407c03b01b00c0040011), (91,0xfa071024810407c0300148098040011), (92,0x36c19a0bc050027412808b), (93,0x3f815c0ac054027810007e03e81c40c805001f00ec050004), (95,0x38a83f81f80f0057028813c09203f81f00e206102c015009204101f00f0052020), (99,0xfe06402b81580a803f01f40e204802080f8076020), (100,0x50410007f03e81d80e8071030814407c03b), (101,0x71507f03f01e00ae054028813c09203f81f00ec07103081600a804902080f8078020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd865380336019a05ae8076c21d401db0b290076c23fc01db086d0076c21a401db08650076c218401db0ab90076c139401db05c70076c044c01db00ed040e4039602f200e5854780396027e0bfa8066c0534019b08050066c2c4c175900af80bc802be1c8600af8041802be1d3a00af8085802be17f600af809b8268a010700830057c02bc019b007f0066c16d4019b05e30066c042c184d00af8274802be185204d68041c01cc010700710041c1394010704f10041c042c184d003f8548800fe05ca003f8171800fe046a003f8609800fe0f1e003f849f800fe0022003f83d2800fe0012003f84d3800fe0006003f8047800fe037a003f801a800fe1902003f80bc800fe058a003f811c800fe046e003f8057800fe0f0e003f83c1800fe05b6003f8141800fe03f6003f80fe800fe054a003f83a9800fe1466003f8157800fe0fee003f8520800fe05a2003f83ee800fe0106003f801f803361cde00cd806580336019a00e58358803960b7600e58312803960cfa00e5872780396024e00e5864b80396013200e5815982022019b01790066c0284019b00a30066c0374019b0adb0066c033401cb05cd0072c344c01cb06450072c042c01cb08470072c39b401cb013f04f54033601ba00cd80bc80336017e00cd8271803360b6600cd82ce8033601de00cd864b80336024e00cd850180336056600cd80808202201970e6f0065c05e4019700cb0066c1ac4019b05bb0066c148c019b04b10066c393c019b009306ce4032e02f200cb80508032e014600cb806e8032e15b600cb8065803360b9a00cd8689803360c8a00cd808580336108e00cd873680336027e09ea8065c0374019701790065c02fc019704e30065c11ec019700ef0065c3674019700fb0501400fe0492003f80bc800fe058e003f8172800fe05c6003f811c800fe057e003f8387800fe007e00cb80568032e16ee00cb8065803360b7a00cd843a80336096600cd85478033616ca00cd80738033602b208d28065c2afc0197070f0065c05e4019700cb0066c11c4019b04d90066c162c019b00e70066c03bc019b01130066c32cc019b015b04694032e0e0a00cb85478032e019600cd804a80336020a00cd80a480336150a00cd85358033617da00cd844880336116600cd812e80952015b070f0056c05e4015b00a10056c0374015b00ab0056c03a4015b01ad0056c0814015b02e10056c331c015b00e70056c11b4015b047d0056c1164015b046b0056c049c015b00ef0056c044c1039003f8387800fe015a003f8063800fe029a003f8065800fe0b2a003f8238800fe09b2003f82c5800fe024e003f8014800fe007e08b88065c1c3c019701790065c1c1401970a8f0065c332c019701590065c35e401970a070065c2864019700e706e5402b60e1e00ad80bc802b6014200ad8051802b6014a00ad806e802b6015600ad80568032e017600cb86998032e029a00cb84368032e198e00cb84348032e01ce00cb84328032e178200cb84308227a010701790041c2a44010702e50041c0b8c010700830065c37ec0197000d0065c036c019700a10065c0374019707f90065c06b4019700d10065c08140197017f0065c0b84019700e70663402be152200af8172802be05c600af811a802be182600af83c7802be127e00af8008802be0f4a00af8004802be134e00af8001802be011e00af80de802be006a00af8640802be02f200af811c802be046e00af851e802be058a00af84d6802be05ba00af813e802be0fa200af8066802be01ca00af80578032e1cde00cb8065803e60d6200f982dd803e60c4a00f98291803e61c9e00f98093803e601de00f980b5827d2015f0a910057c0b94015f02e30057c08e4015f02370057c28f4015f02350057c269c015f093f0057c0b14015f070f0057c02bc01f300f3007cc1e4401f3028f007cc1dec01f30c97007cc205401f30205007cc078401f307e9007cc066c01f30a45007cc1fdc01f301ff007cc1d5401f30751007cc03e401ff05bd007fc149401ff0d2f007fc189c01ff05ed007fc30d401ff08e50350403e602f200f98653803e611ca00f9828e803e6095600f982db803e601de00f98547803e6020a0cb28079c05e401e7060d0079c16ac01e7067f0079c144c01e701270079c2a3c01e700ef0079c05ac13e900af816a802be02f200af8548802be05ca00af8171802be047200af811b802be147a00af8163802be127e00af8162802be046a00af8050802be014600af806e802be015600af8564802be10be00af8431802be10ce00af8435802be01d200af83c8802be051e00af83bd802be192e00af840a802be040a00af80f0802be0fd200af80cd802be148a00af83fb802be03fe00af83aa802be0ea200af8157802be01e600af843a802be08fa00af82cf802be165200af859f802be196e00af8742802be156600af8084802be015e0a6e8079c2b2401e7085f0079c218c01e708670079c329c01e708e50079c137401e708910079c166401e700ef0079c2af401e70d330079c049c01e701630079c042401e700af0538403a6159200e9842f803a610c600e98433803a610d600e982c9803a60b6a00e982c4803a609ae00e98093803a61a8a00e980898207201cb0a910072c0b9401cb02e30072c020c01cb0dfb0072c003401cb00a10072c1e4401cb028f0072c1dec01cb08150072c081401cb02a30072c0aa401cb00d9006dc30fc01b7007f006dc01ec0c8900d9806e8036601a200d980bf8036601ce00d9865b8036601f209d48068c037401a301790068c01f401a3007f0068c2c5401a304e70068c135401a30a030068c044c01a3010b0068c050c0ffd00cd80bc8033605ca00cd817180336046e00cd815f80336124e00cd838480336001a00cd802380336019600cd8358803360b7600cd8312803360a4600cd872780336024e00cd80778033602d609f48065c05e4019700a10065c028c019700dd0065c2b6c019700cb0066c1734019b0d130066c1914019b010b0066c211c019b0e6d0066c04fc13d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f8640800fe011e003f801f802be03d600af8591802be102e00af8116802be0f9a00af8661802be0efa00af83c3802be057200af83c8802be058200af8126802be04ba00af84d6802be131a00af816e802be053600af80cf802be02f600af80ff802be145200af8157802be11d600af816c802be015e00cd8066803b601da00ff8358803fe194e069e8076c05e401db00ed007fc173401ff0847007fc04fc17f500ed8439803b6165200ed847f803b602f200ed8653803b6175a00ed82e2803b6140600ed80a182fea019b01790066c033401db00f90076c329c01db00ed033b403e60b7a00f98259803e6151e00f98082832da01db0ca70076c019c0a3900cd80bc80336014200cd80728033601da) (ReplayFast.packedGroup 2 0x1fc2e9c007f048f001fc0d2c007f0d7d001fc320c007f0c73001fc2ab4007f012f05c24000e1522000381728000e05c60003811a8000e0012000383c78000e127e000380088000e134e000386098000e0f4a000381628000e04720003811b8000e0006003f80de800fe006a))))
def a19 : List (Nat × Nat) := [(1,0x8003f81f80f907803a01b20cd064030417c0b7054028813c0920388104060020), (31,0x1e40e006a02f815c0a2050027012409004201fc0fa0710320180092030017008003c018), (65,0x1fc0f005d02b015009e03e81c40a004902080fc060008), (86,0x1fc0f0070036c18a0be05e02c815c0ac054027813808b03e81d00e206102c012408a04101f00e8060020), (101,0x7f03f01e00e4064031415c0ac054028813c09c04901f00e206102c011408203e01d80c0040016), (104,0xae05602a014409e04901fc0fa07103081600a804902080fc060020), (108,0xfe05702b01500a204f027012407d03881840b0054024810407e03c0180080034014), (109,0x3f81f80ae04f01f008203f), (114,0x1e007d03881b80c204902080f8052020), (116,0xfe07002e815c0ac05402780fa07103081600a805002080e8050020), (121,0x3f81900ba05702a013c07d03b01c40c204802080f8074020), (124,0x1fc0c805402700fc07d03881840b0050024010407c020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4781718011e0472004783fb8011e13720047845a8011e008e004d802d8013600c2004d8026801ae06d2006b8053819fa00c3031f0030c029c0a25004d80bb8013601de004d8026801861966006180828018601f6006185478018615e605aa8026c0c2c009b004d02504016e0e1e005b833c8016e0a3e005b82568016e0b72005b83538016e029a005b80148016e151e005b804e80182008f01770023c0b1c008f0a910023c0b94008f02e30023c08e4008f00a10023c028c008f0047002dc037400b7005b0035c21d400d70b290035c23fc00d7086d0035c21a400d708650035c218400d7085d0035c01ac01ab00b1006ac041401ab0143006ac2a3c01ab0d67006ac3a140b3d00b1865b802c6140600b1847a802c601d60b52802dc028400b70239002dc08dc00b700b1002dc2c5400b700ef002dc049c00b7005b006ac039408b100b1806e802c6014600b180bb802c6140600b18082802c602da00b180a1802c6151e00b18577802c61ace00b1808c802c6024e00b18195802c6016200ae8023c2a44008f02e30023c0b94008f00a30023c1c3c008f02390023c2e9c008f086d0023c21a4008f08650023c2184008f085d0023c01ac008f0047006ac1a2c01ab04bf006ac172c01ab0d77006ac00a401ab0a8f006ac053c01ab009d00304011e1522004781718011e05ca004780518011e02ee004781248011e058e0047802380356054200d583af803560ec200d584b38035605ae00d581278035618ee00d584d480356026a00d58165827c200d7005b06814011e1522004781718011e05ca004780528011e0146004780508011e02ee0047811c8011e046e00478023801ae05ce006b8129801ae04aa006b8165801ae0582006b8044801ae0b62006b8199801ae00d600d582cd803561d0a00d580a680356021a09288044c2a3c011301110044c04fc0113012706394011e01aa004783198011e0c22004782478011e1b4a034a801fc0034007f01eb001fc079c0039000385488000e127e000381628000e05ca000381718000e046a0003815f8000e0012000386098000e0f1e000380088000e0f4a000384d38000e0006003f83b6800fe0ee6003f857d800fe1622003f8458800fe161e003f8693800fe1526003f857c800fe011e003f8640800fe0336003f816e800fe0506003f83c6800fe0572003f8113800fe156a003f8006800fe007e004782b98011e0a8e004782c38011e0aae0047806e8011e0216004784238011e024e0047809f827aa007f000d001fc0b8c007f0047001fc03cc007f00ab029f4000e1522000381728000e05c60003811a8000e0012000383c78000e127e000380088000e134e000381538000e1826000383d28000e058a0003811c8000e046e00038001800fe0326003f8155800fe0362003f8081800fe0542003f848f800fe163e003f848c800fe0016003f8084800fe0096003f8073800fe05ba003f813e800fe0fa2003f816a800fe007e00898751802260112011783528045e0d620117865381a7a011300a30044c029401130adb0044c0224022f0d3d008bc045c0237005d008dc173402370ca702e24045e00d20117831e8045e0d8e011783678045e0b92011780938045e1b3e01178097832aa007f003f008bc015c022f0113008bc035c022f0ca7007c4044e06c2011382db8044e09560113869e8044e151e01138082832da00af0057033c4039e135a00e783c1807ea007f0239001fc08d4007f00a1001fc028c007f00a5001fc00fc01cf00e70089c037402270113008bc3a0c022f00e5008bc0ce4022f047d008bc300c022f00f7065b4044e0e1e011381a88044e0b3e0113831d8044e00ba0113808d8039201cf01770073c18fc01cf037d0073c172c01cf0e830073c3784151d003f80bb800fe0e1e003f801f8039e01ba00e780898039e024e00e780728039e159200e7842f8039e022e00e780738047e196e011f85d58047e02da011f80a18047e10ee011f86f38377a022f0ad7008bc2b24022f0d0f008bc11d4022f0c45008bc050c14d50113806e8044e0226011781958045e08da011785fb8045e196e0117807b83762022700dd0089c2a3c022700e50089c0414022701250089c32dc0919003f801f80356022600d5806a8045e01be03748089c2ea4022701770089c044402270ac90089c0ccc02270d390089c11dc022705c30089c31140227012f05ff4044602ee0111854780446027e0caa8025c2a44009702e50025c0b8c009702370025c064c009701090025c08e4009701030025c2c7c009700090025c012c020d0109854880426127e01098609804260ff2010983c88042616aa010983bd8042603560109864b804260fa2010983f580812020f00ed0083c1a44020f006f0322403b600fa00ed80398185a00970a910025c0b94009702e30025c08e4009701030025c2c7c0097091f0025c06c4009702ab0025c24fc00970c130025c1e3c009700ed0025c26e40097004b0083c08b4020f079107204040e0362010380c98040e14a2010383e1825ea009700870025c0a9c00970a910025c0b94009702e30025c002c009709b90025c012c020707910116403b6010e00ed80d8803b6055600ed80c9803b6054e00ed8548803b6127e00ed8609803b605ca00ed8171803b60f1e00ed83c9803b6006a00ed8116803b603ce00ed8005803b6019a00ed87208012e0472004b811a8012e0146004b80528012e01da004b807f8012e01ba004b80258040e0c32010385628040e0b6a010382538040e10ce0103865b8040e10d6010380a18040e0a720bfa8025c03740097006f0025c0d440097059f0025c1254009705590025c039c00970cb70025c03dc009701430025c03f4009701070025c056c00970af70025403fe0d1600ff8037818fa01db007d0076c01cc01db00af001f40336127e00cd81728033605c600cd811b80336046a00cd85aa803361b7a07d08057c0374015f0ac10057c1854015f04870057c2274015f08770057c32dc015f08690057c050c015f086d0057c2e2c11fd) (ReplayFast.packedGroup 3 0x2c50023c0b7c008f00470026c00d4009b01810026c3204009b004d0035c01ac013b00c7033f401ae02ee006b8162801ae00c2006b804b801ae00d6009d827b802760a26009d84058027614fa04ea8035c03bc00b5006180bb801860e1e00618547801860116006182ca801860b56006182c5801860de60061837b837b200b70093002dc041400b709f1002dc280c00b702a1002dc0b04131d004d80bb801360142004d805180136014a004d80558013601ba004d8074801360176004d80a680136009a005b826a8016e09a6005b846483132009b0ac90026c217c009b08630026c219c009b086b0026c0534009b0d450026c280c009b00fb0026c05b4009b0af30026c212c08d9004785488011e05ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x96f0023c1f6c008f01fd0023c1dec008f01f90023c08d4008f00090023c1ed4008f09a70023c064c008f077d0023c0674008f022d0023c00fc008f07810023c304c008f07a50023c1f3c008f02390023c065c008f07f70023c02e4008f019f0023c1f34008f0a3b0023c0a94008f02b70023c1dfc008f07d70023c0b44008f07d90023c0b4c008f) (ReplayFast.packedGroup 1 0x8f0a910023c24fc008f078f0023c000c008f02850023c0b94008f02e30023c08dc008f))))
def a20 : List (Nat × Nat) := [(1,0x2000fe07e03e41e00e806c83341900c105f02dc1500920388104060020), (31,0xfe07e03c01900c105d02c415009e038810407e030), (35,0x4001fc0fc07c83c01b20cd064030417c0b705702a012407d0388104060020), (37,0x2000fe07e03e41e00db06683201820be05b82a014409f04c82480e205802080fc060020), (43,0x1fc0e006402e815c0a803e81d80e2060024010407c020), (45,0x141050024411808804001840bc05801f008003e016), (48,0x5001f80c805d02b81580a803f81f40e204802080f8060020), (68,0x79038015c09003f81f40e2064030014009204101f00c0052020), (87,0x3c81740ae04e01fc0fa07103201840b004901d00c005c020), (88,0xed4160051027010007d03881840b405802a014004001f), (102,0xe283e41e40cd05f02ec16e0ad051027c12c092), (115,0x10007c83d81d00be05c02dc12c036), (118,0x3f01740ae03f81f008203f), (127,0x7f03801740ae03f018008203f), (129,0x36c1820be05b827c13208e), (131,0x3f81f80ba05701f008203f), (132,0x3e41c80db06082f81760b7051027c12c041), (136,0x7d03881b80a004902080f8052020), (137,0x38019c0c8054027012007d03881840b004e024010407c020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e30000c08e4000300090000c1e3c0003057f0000c3214000306a70000c19bc000305cb0000c1e4c000301e70000c01b4000300770000c042c0003022d0000c1a2c000305370000c06c4000301b30000c06bc000301cf0000c2c7c0003044f0000c2f540003037d0000c267400030001001ec2774007b02af001ec00f41345007383c7801ce152200738609801ce001200738001801ce00de00738043801ce058a00738172801ce05c60073811c801ce046e0073811a801ce00fe00738039801e600f2008d803a8023600f6008d803e802360f22008d858780236163e008d8040802360362008d8115802360366008d84d38023612ee008d83d9802360f6a008d83d8802360f5e008d84cf80236101e008d84ba80236039a008d84b7802360fa2008d84d68023603ba008d83c180236040e008d83f3823aa01030b1f0040c0204011b07a50046c269c011b01ab0046c25ec011b09790046c0644011b07c10046c1fdc011b01db0101402060f5e0cc4803ec2b0c00fb0651003ec193c00fb089d003ec191c00fb0877003ec21a400fb00a1003ec028c00fb00dd003ec21b400fb08ff003ec2c4c00fb0b8b003ec050c1405007b8287801ee099a007b8281801ee0a1a007b8671801ee0142007b8051801ee01ba007b843b801ee10b6007b8452801ee10ca007b8434801ee10da007b847f801ee1626007b85c5801ee02860a02803ac2a4400eb02e5003ac0b8c00eb0239003ac002400eb0c13003ac321400eb064b003ac157c00eb0509003ac1e4c00eb01e7003ac073c00eb0b1f003ac2e6400eb09cb003ac267400eb077f003ac370400eb07dd003ac20b400eb07e70103401be010e006f8162801be1522006f8172801be05c6006f811a801be0052006f802a801be00b2006f802d801be161e006f8035801be00be006f8339801be00ea0644802fc21d400bf0b29002fc23fc00bf086d002fc21a400bf0865002fc015400bf0087002fc017c00df00750037c228c00df059f0037c33ec00df05590037c189c00df085b0037c042c00df00dd0037c125400df0cb70037c03dc00df01430037c03f400df0d4f0037c301400df0acb0037c339c00df01b3001a401ae1a2a006b80d7801ae0346006b84d3801ae0f6a006b83d781fea00bf0875002fc2ca400bf08ff002fc21b400bf0869002fc219400bf0a91002fc0b9400bf02e3002fc08e400bf0235002fc197c00bf060b002fc2b0c00bf08a5002fc158c00bf05a9002fc028400bf00a3002fc037400bf0863002fc216c00bf0867002fc225c00bf086b002fc14e400bf0bfb002fc050c00bf0aaf002fc32dc00bf0b05002fc23d400bf0cd103344016e00b6005f803a8017e00da0618802dc182c00b7006f03294016600fa0059803c80166000e005982ff801660c12005983038016610ca005980508016601460059806e8016610ee005984348016610da0059847f801661626005985c58016602860a02802ac011c00ab0055002cc144400b3007502804015600ee0055803d8182a008f007d0023c01fc008f00790279400a6174e00298436800a610d200298432800a6000e00298337800a600ea063e8003c01f4000f0079056e4000e058a000385488000e05ca000381718000e04720003811b8000e046a000380048000e1826000383c78000e05be0003849f8000e0006000781698001e12de000783ec8001e050a000783e78001e0fb6000783eb8001e03fa000780fc8001e0efa000783c08001e0ef6000781528001e0f6a000783d28001e134e000781638001e0326000780cb8001e033a000783fb8001e045a0007814e8001e04920007805c8001e007e000780238001e03d6000780f38001e1902000780148001e1d46000780038015600aa005982e6801660bfa0059834880166070600598423801660dce0059804680166012e0ca2802ac05e400ab00ef002ac016400ab05bb002ac12c400ab067d002ac393c00ab009305794001e1a92000782718001e08ce000781938001e09de000785d28001e000e0054802cc037400b30ea3002cc05e400b3005f002cc03bc00b30a03002cc041400b300fb002cc211c00b30d9d02d9400a6058a00298387800a600520059802c8016e01520368802cc21d400b30179002cc028400b300dd002cc005c00b300b1002cc041400b30143002cc2a3c00b30d4f02c7400a60e1e00298162800a604720029811a800a600b20029802d800a60052006b869f801ae063e006b8230801ae1016006b8275801ae0dce0bd6802dc0b0400b700d7002dc044c00b70813012a40166058a0059806e8016600520059802c8016e09ae005b82748016e1c5e009e802cc338c00b3085b002cc217c00b30863002cc219c00b3086b002cc028c00b300a1002cc1c3c00b30179002cc016400b7014d002dc1cdc00b70877002dc013400b70abb002dc0c5c00b704c5002dc116400b70dbf002dc361417ad004d806e8013602f2004d85478013601ca004d80828013602be004d85c382aba005301790014c03bc00530a030014c0414005300fb0014c050c00530a8f0014c203400530d4f0014c16240053002902354011e15220047849f8011e0f1e004780018011e050a004781728011e05c60047811b8011e12de004783ed8011e03fa004783bd8011e03f20047811a8011e0012004783da8011e134e004780c98011e0efa004780ce8011e045a0047801f8011e0f02004786098011e0f4a004783e78011e0472004780cb8011e0fee0047805c8011e033e004781638011e054a004781628011e008e004d8034801361d46004d80268016e006a005b80c08016e1902005b80658016e0b66005b83488016e0a2e005b84238016e01de005a8026c01a4009b003f0026c26e4009b004d0035c01ac010306b10040c16ec010306250040c148c010303670040c19f4010307050040c049c010300ef0040c004c1c05006b84dc801ae1d46006b8548801ae05ca006b8171801ae0142006b8051801ae0102006b856d801ae0b66006b805f81a42009b06890026c02040d49) (ReplayFast.packedGroup 3 0x1cf06d6400160a4a0005806e8001602160005843a8001616520005847f8001610da000584348001610ca000584308001610ba0005816280016134e000586838001615620005861980016000a007f8071801fe09e2007f84ff801fe039e007f807e801fe1732007f8156827e200f301eb003cc079c002d0071843a801c6165200718548801c605ca00718171801c60cbe00718561801c60b5200718288801c60ce600718050801c601ba00718431801c6021600718433801c610d600718694801c61406007180a1801c617f6007186a7801c61b860071816c801c60bb600718334801c6102609ca801ec00f400e3006d0038c01dc0a31003d8329800f600e205108000c021400030a910000c0b940003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90002c01bc000b00730002c0004000b00850002c021c000b02e50002c0b8c000b02390002c08d4000b003d0002c1fe4000b07910002c2c3c000b00710002c01dc000b053d0002c1394000b05250002c338c000b00a10002c216c000b085f0002c218c000b08670002c21ac000b00790002c08b4000b0005003fc2cbc00ff01bd003fc005c00ff) (ReplayFast.packedGroup 0 0x2c0b14000b00030002c1e3c000b0a910002c304c000b))))
def a21 : List (Nat × Nat) := [(0,0x10007f03f01f20f006683201820be05b02bc15009203f01c40c005802080fc060020), (1,0x10007f03f01f20f006c83341900c105f02dc1500920388104060020), (2,0x2000fe07e03e41e00d906683201820be054027812407102080fc060020), (3,0xc6c0b605701fc08203f), (20,0x3f81c00b6057018008203f), (30,0x3f81740b604f01f808203f), (35,0x16c0ae04f01fc08203f), (38,0x75635783c01a807f03e81dc0e2064030815009204502080f8052020), (42,0x1fc0b6057027808203f), (44,0x7e03c81900c505b02b810007f03881840b004502080fc060020), (45,0x3f81740b605701f808203f), (47,0x8003f81e40f006683201820be05c02d815c0a8051027012407e03e81c40c205802080fc060020), (53,0x1c00d906a03341900c105f02ec13e09d), (55,0x10007f03f01e40f0070036419a0c806082f81700b605702a012407102080fc060020), (56,0x1fc0fc07803201820bb05b02bc1500a204f024810808003f01c40c205802080d8060020), (57,0x2000fe07e03e41e00d906683201820be05402480fe07102080fc060020), (58,0xfe07e03e41e00cd06082f816c0af049018008203a01b00c004001e), (60,0x1fc0f006082c415e0a804f01f80fa071024810406001e), (61,0x7e03c81900c505b027810007f03881840b004501b00c004001e), (62,0x7e03c81900c505d02d810007f03881840b004501d00d8060020), (64,0x3c81c00d906a032017c0bc05d82bc1440a004f824810803a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad10053c2194014f02bf0053c0b8c014f0ac10053c228c014f054f0053c1544014f04f70053c218c014f085b0053c03bc014f0b790053c225c014f0a030053c32cc014f0a010053c23fc014f08f50053c0384014f00e30053c1c4c014f0de90053c339c014f0ae30053c1834014f01b906c84029602ea00a580508029601ba00a5850180296162600a580778029610da00a584348029610ca00a5843080296013e00a580938029601ca00a5846780296098e00a5844f823c2013f00ef004fc132c16290019804b800660e06001980ba80066001200198548800661826001981728006605c6001983c780066190a0019800c8027e0c7a009f829a8027e0d4a009f82e48027e1a96009f80938027e014a009f84978027e17ce009f804c8027e19a6009f837c8022a00330703000cc05d400330a91000cc0b94003302e3000cc08dc003302bf000cc1c3c0033008b000cc025400330099000cc04fc00330159000cc05ac0033009f000cc2ddc0033061f000cc147c003305b9000cc1a8c003303cf000cc230c00330127000cc23e400330033000cc397400330877000cc225400330cad000cc2a14003308d1000cc2f74003300190053c004c014f07330053c27a4014f0a110053c212c014f0a230053c3564014f00f104544027e02ea009f83818027e0e1e009f80458027e02d6009f85488027e05ca009f81718027e0142009f80518027e013a009f826f8027e1592009f82a08027e0756009f82cd8027e10be009f80938027e10c6009f866d8027e10ce009f86a2821aa013b0a91004ec0b8c013b02e5004ec028c013b0175004ec1c0c013b070f004ec022c013b013f004ec0254013b010b004ec3974013b009d004fc00d4013f01bd004fc391c013f041f004fc2314013f010d06b0402760216009d86398027618ee009d86b880276021a08d6804bc05d4012f0009004bc2a44012f0c13004bc0b94012f02e3004bc2b0c012f0863004bc219c012f086b004bc01bc012f0087004bc0244012f0873004bc1824012f065d004bc169c012f0b29004bc049c012f00a1004bc0374012f0b93004bc2fec012f01430501402461586009184318024602ea009185488024605ca009181718024604720091811a80246057e0091838780246012600918568802460ab6009182ff8024616f2009182d0802460aba00918432802460e0a0091854780246114a009186f8802460122009780828025e10b60097832b8025e112e0097848c8025e19a20097847a8025e196e009786598025e01c2009785898025e126e0097868d8025e0366009781548366a012700a10049c01cc01270b130049c21b4012708690049c219401270add0049c2294012701270049c03941591008780ba8021e0012008785488021e05c6008783c78021e190a008783018021e0cb2008783368021e0b4a008780938021e0e1e008780888021e18d60087806f8021e08560087849b8021e036200348037c05d400df0a910037c0b9400df02e30037c001400df007b0037c03bc00df006f0043c01f4010f0b0f0043c0214010f06090043c1974010f05a70043c049c010f00dd0043c2fec010f01430501402161586008584318021602ea0085815f802161522008581728021605c6008583878021600e600858568802160bfe008585bc802160b420085843280216024e0085838280216151e00858452802161462008580828021610b6008580a580216140600858659802161402008580708021619c20085838980216126e008580dc8021615c60d908039c05d400e700a30039c037400e70a030039c041400e7016d0039c050c00e70a8f0039c2bbc00e70ac90039c21dc00e708a50039c2e2c00e708650039c23fc00e7086d0434401be1586006f8431801be10ce006f8435801be1186006f8438801be0e12006f8036801be0cba006f82d3801be0142006f82b0802fa00db07090036c05d400db014d0036c01b400df0a030037c037400df05ff0037c168400df01270037c1c141461006d8082801b602da006d8547801b6109605908002c2b0c000b08630002c219c000b086b0002c230c000b01750002c180c000b06590002c2254000b066d0002c1694000b05090002c19ac000b01270002c0284000b00a30002c1c3c000b07050002c2a3c000b0d450002c21dc000b0a310002c05ac000b01490002c052c000b09f50002c2344000b0145059840006000600018162800061522000181728000605c60001811c80006046e0001811a80006001200018609800060f1e000180428000600de0001803980006000200058002801b6010e006d80368024e0126009783c88025e161e009780408025e163e009780d88025e0456009780d98025e134e009784bb8025e0f66009783da8025e0f62009783d78025e133e009784078025e12ea009780e68025e12de009783e88025e135a009780ee8025e0f06009781038025e0fce08ea8049c0aac012708750049c2ca4012708ff0049c21b4012708690049c2a44012702e50049c0b8c012702390049c08d4012705670049c1a440127089d0049c16d40127067f0049c2c7c0127085f0049c042c0127085b0049c023401270093004bc06cc012f0bb3004bc2ec4012f0b9101ae4024e0cfe0093806e8024e058a0093803b8024e134e009381168024e1266009383c98024e094e009382f18024e196e009380a18353a011b08750046c2ca4011b08ff0046c21b4011b08690046c2274011b02b50046c07ac011b0baf0046c38bc06b9008781558021e10ea008785948021e11fe008784368021e10d2008784328021e1522008781728021e05c60087811c8021e046a0087832f8021e0b52008782b28021e0ce6008784528021e02160087858f8021e10b60087803f8021e010e008d80d9802361766008d85d880236172209368043c197c010f00dd0043c0b14010f00770043c269c010f022d0043c24cc010f07930043c127c010f05db0043c32dc010f014306a7401fe03d6007f80f3801fe126e007f87178176a00ef07b5003bc1ebc12f9) (ReplayFast.packedGroup 3 0x9f005fc218c017f0a03005fc219c017f0143005fc21ac017f00b305fd402ee0e0600bb80ba802ee057e00bb8548802ee05ca00bb8171802ee0e1e00bb8045802ee013200bb8082802ee02b200bb80b5802ee014a00bb8053802ee024e00bb8465802ee10ee00bb804d802ee159200bb826c802ee10be00bb8077802ee10c600bb8500802ee13ea00bb85bc802ee01c600bb8389802ee028e0b16804dc026401370127004dc233c0137016b004dc056401370105004dc026c01770095005dc0b8c01770e5d005dc00cc01770a85005dc2cec017700ab005dc03bc01770aff005dc23c40177085b005dc217c01770863005dc2de4017708ff005dc2c4c01770bdd0543402ae140200ab83898336a014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa3005fc0374017f00bf0065c2b24019704e30065c16740197085f0065c03bc019701270065c218c01970a030065c219c0197016d0065c050c0197086b0065c27cc01970bf30065c31d401970731059f402fe0e0600bf80ba802fe017e00cb80938032e17f600cb809f8032e026e00cb80458032e0df20d6c805fc0374017f0175005fc2b04017f) (ReplayFast.packedGroup 0 0x50c21cc014301750050c02840147))))
def a22 : List (Nat × Nat) := [(0,0x10007f03f01f20f006c83341900c105f02a012407102080fc060020), (2,0x1f80f2070032018a0b605702a013c07f038818008a04101f00d8060020), (12,0x2000fe07e03e41e00cd064030417c0b605702a013c09203f81c40c005802080f8060020), (54,0x6402d815c0a803f81f40e206102f016008203e01d80d8060020), (55,0x1fc0fc07903c01c00cd064030417c0b605702a013c09203f81c40b004101f00d8060020), (57,0xf206282d815007f03e81c40c205e02c012408a04101f00d8060020), (59,0x1b20d705f028013e08e), (63,0x1fc0f006082d81620af03f01f40e204902080d8060029), (66,0x7903341900c105d82d815c0a805101fc0fa07103081780b004101f00d8060020), (67,0x8003f01f20f006683201820be05b02b815009f03f81c40c004101f00d8060020), (70,0x1fc0f006082e81620af03f01f40e204902080e8060029), (72,0xf207803341900c105f02d815c0a804f82480fe07d03881840b004101f00d8060020), (73,0x1e40f006282d815c0a803f81f40e206102c012408a04101f00d8060020), (75,0x10007f03f01f20f006683201820be05b02b815009203f81c40b004101f00d8060020), (77,0xeac1c50a083f816c09e04001fc0fa071030816009804801f00f007003701800bc052020), (78,0x4001e40e4070030417c0b805b02b815a0a803f81f40e206002c012408203e01b80c0052020), (79,0x57027812407f030817c0a802e), (80,0x3f01e00c505702a013c09203f81f00e206102c012408a04101f00dc060020), (82,0x58025c0f006282b815009e04901fc0fa071030816009204502080f8060020), (83,0xe285f82f816007903341900c1057027810007f03e81c40c205802400f805c020), (85,0x17e0b003f810007f03e81b80c806102f016008a03e01b8088040012), (93,0xfe07903c019a0c806082d815c0a804f02480fe07d03881840b004101f00dc060020)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5230009c15cc00270b790009c230c002701270009c21e4002700ef0009c218c0027085f0009c216c002700330009c022c00270ce70009c038400270013004ac280c012b010105f3400ce00660095809380256012a0099804c8028e02d600a3872e8028e150a00a3847c8028e13e600a383998240a0117008b0051c393c0147091b0051c07bc185d) (ReplayFast.packedGroup 0 0x270b770009c16ec002706250009c1abc0027))
def a23 : List (Nat × Nat) := [(9,0x3b51ac038a10007e03c81900c105f02e016c0ae054027810007f03e01c40c2058026012008203e01c00dc060020), (25,0xe806ed0a082d810007f038817807c03801b80c005e029), (69,0x14008003f01900c105f02e0122080038812008203e01c00c0052020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1878 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1878 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1878 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1878 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1878 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1878 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1878 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1878 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1878 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1878 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1878 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1878 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1878 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1878 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1878 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1878 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1878 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1878 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1878 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1878 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1878 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1878 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1878 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1878 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1878 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1878 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1878 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1878 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1878 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1878 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1878 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1878 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1878 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1878 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1878 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1878 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1878 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1878 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1878 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1878 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1878 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1878 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1878 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1878 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1878 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1878 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1878 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1878 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1878 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1878 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1878 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1878 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1878 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1878 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1878 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1878 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1878 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1878 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1878 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1878 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1878 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1878 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1878 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1878 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1878 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1878 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1878 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1878 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1878 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1878 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1878 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1878 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1878 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1878 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1878 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1878 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1878 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1878 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1878 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1878 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1878 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1878 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1878 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1878 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1878 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1878 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1878 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1878 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1878 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1878 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1878 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1878 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1878 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1878 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1878 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1878 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1878 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1878 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1878 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1878 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1878 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1878 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1878 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1878 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1878 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1878 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1878 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1878 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1878 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1878 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1878 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1878 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1878 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1878 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1878 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1878 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1878 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1878 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1878 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1878 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1878 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1878 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1878 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1878 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1878 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1878 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1878 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1878 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1878 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1878 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1878 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1878 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1878 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1878 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1878 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 52, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1878 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8692) : outRef i%2≠0 → outRef i/2<1878 ∧ newAt (outRef i/2)=i := by
  by_cases he0_68 : i<4352
  · by_cases he0_34 : i<2176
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
      · by_cases he17_25 : i<1600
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
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_29 : i<1856
          · by_cases he25_27 : i<1728
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_40 : i<2560
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
        · by_cases he42_46 : i<2944
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
      · by_cases he51_59 : i<3776
        · by_cases he51_55 : i<3520
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
        · by_cases he59_63 : i<4032
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
  · by_cases he68_102 : i<6528
    · by_cases he68_85 : i<5440
      · by_cases he68_76 : i<4864
        · by_cases he68_72 : i<4608
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
      · by_cases he85_93 : i<5952
        · by_cases he85_89 : i<5696
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
        · by_cases he93_97 : i<6208
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
    · by_cases he102_119 : i<7616
      · by_cases he102_110 : i<7040
        · by_cases he102_106 : i<6784
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
        · by_cases he110_114 : i<7296
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
      · by_cases he119_127 : i<8128
        · by_cases he119_123 : i<7872
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
        · by_cases he127_131 : i<8384
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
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
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8692 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8692 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8692 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8692 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8692 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8692 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8692 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8692 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8692 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8692 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8692 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8692 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8692 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8692 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8692 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8692 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8692 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8692 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8692 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8692 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8692 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8692 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8692 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8692 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8692 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8692 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8692 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8692 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8692 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 22, newAt (1856+i.val)<8692 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1878) : newAt i<8692 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
