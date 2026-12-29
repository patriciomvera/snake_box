import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8e19110105ce4c8f763b58e14f980ac02af3e44f908f0638439181853920183391ccf025005732b6859123e4bfd166c9122ad85858ece39e8e0e39d8e089af0a7c9a926a09421e941791e5c796103816a0a183ff0fdc1610a0032f0d143370cc433009cc27208a8222055c1550550153 else (if page < 2 then 0x8e28247091959f565018f57215c704555a904495a0567a3fb8fc23e18f1a3b98e90c63459cc883194cf54734cdf4c911b451f11bb30291244470c1b44b4c0c3040c13448e3fa8e2098726209b426e63f98f7e3c4174c5d217845e03c985c53c945e41728f2e176903b3c5a3ed8f7a3c3 else 0x628906741990735a8506541c96a03d78f5d3d9d63158c162f911243f90c641a8ffa3f48f923bc8e9e38d5ed0c283104c2a5c517d72bd8aff2bd56972bf96952bf57c7257896858a579e589c6045be85fe58786015a3238c0fb1717574842557344285bfe3f20d4c35056902b758f563c)) else (if page < 4 then 0x54f1835636153d5501837636991891b246b91a645f907a4148fe23ce8f023ab8e4646a91a245e911e442907641390063f78f9e3cd8efe3aa8e413eb4fd97cc4fed7cf626a467917643390723f68f9a3cc8efa3a98e3d2ef5e9e45c911644090463ff8fd63e58e3913f44f113e5c95727 else (if page < 5 then 0x7de610f7dae16384221ac84321614e8d3a44a69e6284f1d1373e2090741a0dc81f210582120d4840dc1c6e91ccd7ac1c9a7265f2472b9cad7a31c927d61cbb7a89c957c49ca67d59eef6e6db946e5db957bc5ac76b01e216b0de577961aa96e01aa86ff1b896e1dac66ad983154cd832 else 0x7b462658991d24747a2608a31d237471bf55bb16e25b7d73a5ce57485cd97425cdd7385d19ba96ea22326e9e22f6e9a22e88b62716b59ad588adad488a1ad3888e23e56f55bb7e4951d544150c55c158355c557e561557255fe13a7eb958655cd58084edfaf5609584875dfb37dc6162))) else (if page < 9 then (if page < 7 then 0x63898b662a588e60ed7f35f797d05efd7935a8963352854484cf52024588f68371cd213110b01270896c1ee074b10b4357093a211884a2158c36214885e30f886634087d21f786fa1978baa2e985a61718b7a329851a32a8cda11b846a2b389ba2e28b85f848aa9f377cd9ed38999ed9 else (if page < 8 then 0x2ca0a9e2a60a9329eca7129a0a5928f4a2128409fb23408cb23188c122ec8b1228c899224087e21a885b2114835208c7f91b606d51b406ca1ad46ad1a4868719e865d193453e14ec53714cc52b147c50b14044e013404c112c048a11c04571101523887d591653d940648991f64098fd else 0x57f55e8539d4e153694b54e1d3854e0537a4dc53664d753564d1d27949b1260494923e48c522543ed0f743c90e743710bd42d10a5426108740c102c409d02340750134020fff3fd0fe73f5cfcc3eeceff3becef13ba8ede3b58ecd3af4eb03a88e932f58bb42e98b9b2dbcb612d34b3c)) else (if page < 10 then 0x56b55ac5e98af04174ae92bb93c12bb13bf2558f5125313232554f504b0cf4e4b0474a384c7415118746383933a1d14e0d1d10e0c4848e041cdc6500acc2a0037d925643990763b98cb63218c462fd81f605d81160318065b316c85ab56865a0967e59e967459a1613584160d5825605 else (if page < 11 then 0x80060047ff9a195876008801e0068015eff7c05f008bc22798bba24c8b69e66892a23888de236758e2d88b2a2c6668df30838e0e086a1eca7af61957b260968579ec38575e1578d21dd78b5e2c8649ff77fa9fdb7f69e20768db25693d9e363e98e73e9589661ed5b156c09bd27007b5 else 0x4edcbe72f9982f5db16f32aa48d761c587861757c45f0d7815a2402c635d89358598e4639552287e94bf5bae4a9928a4a1928249e927649c926e49a9266498925e4969255e7b4f242c250889716861f7b6bd227f7589ec031c0c5d1d58bf989702df4660cc275042e732f953b8031e4a)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x65819628349a8385cd1687320ded00ec16f37912fe7fc99561351e957591d616a8540a6d919537e86235828569c9299e2f66a1b8d2fd9aba79bda0c26f9be86585c9f333195c80e5fab4b282f06db19666596124329db3f413d41f92918b730ba1326bd5aeb8b512b744010363c2151f else (if page < 14 then 0x69f1e0d7d11fa98ad1b556d41e7187f9f4568019fd7121a8d6a31b6d7c0db7e864618c86297d17b9a30079d9a7407d1f088a01f096985be66f9e2b584bc31e7e95aa269d9a676cf5a6384c213384c61896545a79879e1e887a9bd06549a8b803a07081aa06b65422828331b6e8065963 else 0x7b793f06575d08728cf5a0741f9f5409c8b0c6de656da5a7e85621a56b9a2ec6b9e1a1683e2c57385d350ba89366f51eab7e3c6e3504c1042bb42eb082931350a54210f1d74a3310cbf0c401ec0c5432a066819c518c39d0f0519e467c3840f4c1b20b141c70711bb80b802e96f06180)) else (if page < 16 then 0x440961800207de39f97fb08ec5463d29957554a00b7ad59305da1e48800976f80611cc4759a89508cb4f8028b002b8580d4b106e0724cca27a3c07a0bbd0cd26521025435d3c0d68f0f4a65e400744e2424150463c68dcc23802c33e0414c16593e1305d063411d2af6a0223483bca32 else (if page < 17 then 0x7f9805a4c9592f5c19f2604c14726a283226d95eb25cb172e64f172f0dfdead7c80ec006e406f0721ffc7d781a07fe5fff79ae0096370d0e6455cd747555544750d034fbcd112b7003469adc8c00c020f4804f3047e91f961bd76a422d85f2aa88d85a2d0383c296f55e0d5214ee52b9 else 0x69a4ae20aa18a11761d3e4f7d77671507023965d6017a458d805c5ef7cd17732b495ea57ad4281e7c5ee070c625066dd480ee93e00b982e503d028e05c4e271b798f331905cf16b5c467d744020ee5ffb51e9f627f9dff10b1172d60b1f8e80018590d3dc447e3144d5c3a12b3c1cbe3))) else (if page < 21 then (if page < 19 then 0x43f54b742fcf045c041317acdc9b644de3f54490d043fd9147fea003017c2ee7569d4925609350af81963264c8e4b3cc231bf0317756dc52377cad50e54c930afcad70e8c3210ec4370325c1b04f881f037b92ee3c6197f4ec982272cd27a1ba9ffd44c16f05cc05ba24c81ad7221185 else (if page < 20 then 0x6f8094b6f7058445cc5b932cdcac2efca86601059315e45c843954271734d3137583054f68550467524779c13f84c207056a1d2e14fa439616f93072be58155a64bcf40b8c382e410a384b0c3347a1cdf70f152e6534f6e1d3cf198ab48eb6539e376a388dc4b7848c1fec9da1f810f9 else 0x2569ce4577411c8b45ff36dac3820e4534c5b65fed59b11805b68e657f816ee0c71bc01c293c3378831d24e94955c20ca0398cca53c41484731548501e5d44745457874d094f31983200e252ff0c4c6e50f402c126381a80d6092e0d7c9591c9103e165c6ec1779cb54495d4532c9e7e)) else (if page < 22 then 0x4438cbc5c6d455307c059018982b188807b4509cd9240094d8b4dc4561105225bf62511e401e91ff82cd38b42cb4f6108c7e6d79606d186d0e846060db01ac046c8e90c20cc31cf149424bcc20896148d325931084051ee80348df01495305bf03015e541b6877d1223eaa19e7319ea4 else (if page < 23 then 0x51f406d55e461c3125577520d578710cfe97109c4145f4d013c54dd8376942b7e2df1f01545bc45f1107188404b45051774c14de73764eb255e94564651a880688f002040c351775fe34ebd30d54bdae16edc7bb179d87051adea9335d3a260a4d100f71e6c7c54d0d0f855e9516910b else 0x92cc98f0c0d56d4cd03230b8ca2321309dd5515fdd7fb0c617fadff570fd3261d8979a3f651b5849830072f5b3a4f09f1445ed17a7295f902fc5fe8737212302a9cd601609310e01c900c2932750f116c5591caf100cbec2439c8d738dbb97374b834cd5c982dc8bf2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x17511fb7b3d19860dd3ae93489f854044db2c505b073c64d20dd033f16b5a011625cf6540883725e64d225e9af5934a0226f15ecd259497b93483839349cb89349ca80b4897c21288e9259183c105c88801f03a12ba24d200fd5c68511e9271364d27d1d58000002e123a192e185c987 else (if page < 2 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d26f964d2934a4d2934a4d26fbe4d29349b8a523deff2e3892f733a4d2934a4d29349e22934a4d20db9c547b3a4d293485ed1ce24d20bb11c26f25f201811ca9934a4d254364d25240c06181dea8934861e93486085400c6c else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d24f524d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2)) else (if page < 4 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d29349c9e93491cc9349f2e714a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else (if page < 5 then 0x934a4d2934a4d229424d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d20c324d2934a4d2934a4d21ea64d2934a4d2934a4d2934a4d2934a4d2934a4d2934956d934a4d2934a4d2934a4d2934a4d2934a4d2))) else (if page < 9 then (if page < 7 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d29349f2d934a4d2934a4d2 else (if page < 8 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d269ae4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2)) else (if page < 10 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d293483e2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else (if page < 11 then 0x934a4d2934a4d2934a4d2934a4d2934a4d247824d2934a4d2934a4d26ea24d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else (if page < 14 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2)) else (if page < 16 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else (if page < 17 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2))) else (if page < 21 then (if page < 19 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else (if page < 20 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d269d24d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2)) else (if page < 22 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d29349a72934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else (if page < 23 then 0x934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2 else 0x9349bc6934a4d29348a3e934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a015934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2934a4d2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12f088c101f80c405ff80bc05600ffc05e02b013cb42532d08ecb4223f80ec05e02bd602f015802fb01780ac017ac05e02d015f602f01680ae5211f948447101780a404f9c052027003e701780a404f780a404e007dc05e029013c08184082021c2041010806708084032011c204101080770808403a0118202100e80670810404201fc202100f80470808403e0198202100f8076100f80740231f08ec7c2331f088c742331d088db01d807c0376c03e01b005db00f8074037d807c03a01bc20590108066b80dc03e017ae01900b801eb807c032017dc03e01900bcf017807c01f3c05e00f003cf017803c0173c05e011007de01f008803e7804401e0079e011007802e100e804401b3405a01d006cd016804401b3403a011006da01d00880366804401a00bb402200d005c9014804401348064022009a4032009003c9008802400f48044012007c8044012007,0xa650a4f0a2109f409c709b1099b09850958092a08fd08cf08a2088c08760849081b07ed07c0079307640736070806da06ac067e0650062205f405c605990583056d05570541052b04fd04cf04a104740446041803ea03bc038f03610333030502d702aa027c024e022101f301c50197016a013c010f00e100b400870059002c0000) else (if page < 2 then (0x292111d20490228026c812408a009d205902481174812408e045ce04f023801f3813c092047ae04f024811f1409a045002e2815409a045c5024811400b8a0650248117140aa049022d0425f41096d042534108fd0423b4108cd0018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f0070030010608204082021c104081040638204101880870410204101ce08104072031c1040810407f8204101f80c7f01b80bc03ffc07e03b017fe03b01b80bff810407e01ffe04101f80be080fc05e01f8203f01b807e080fc07601f8203f01d80be7612f9d8446740ba01f00f0076032015006a740ba03d00f0076032015006bd80ec05601bf603f01d806e6e12f9b84a66e11fe20310148046080c4052011e20310168046080c405a011e203101680a7101680a40230406202d014c101880bc023880bc0520118203101780a7101780b40230406202f016e202f01680a65e12d9784a65e11f,0xb620b4c0b1e0af00ac20a940a660a380a0a09db09ac097d094e091f090908f308dd08c708b1089b083707d3076f070b06dc06ad067e064f062005f105c205950567053a050c04de04b0048204540426041003fa03960332030402d602c002aa029402660238020a01dc01ae01810153012500f800ca009d006f0042002c00160000) else (0x4081f40e206dfa06d02680b7881b409a02dfa07103680b7e81c40da04dda06b02680b7e81b40d602dfa06d0358137c81a4092029e206902480a7c81c40d2029f20710348127c81a40ce049e20690338126c214fb08536c2149b08506c212fb084b6c2129b08476c2119b08446040c205d02cdf02b813c03ffc0c205f00fe102f813c03ffc0c205f027c081f40c205dfa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8077e81740b604dc205d02d8077e81840ba05bf20590248067c81840b2019f206102c8127c81840b2057c205902b81270814409e011e2061028813e8813c092011c205102781268813c09a011c205102781369e111a701b80bc050027812808c00ecf037817c09f9e05f027811f3c09e04b007e7813c096047cf028813c01f9e06f028813e9a12dda04d02280366812c08a00dda04d02581167813409600bd604f026812ed813c09a04b,0xa9f0a700a420a1409e609b8098a095c092e090008d208a408760848081a080407ee07d807c207ac07960780076a0754073e070f06e106b306850657062805fa05cc059e05700542051404e604b8048a045c042e040003d203a403760348031a02ec02be02a80244021501e601b701880159012a011400e600b8008a005c002e0000))) else (if page < 4 then (0x8103e81e40830207d03c8186040fa079038c081fc0f20418103f81f40830207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf8506fe13bbf84b6fe11fbf8476fe119bf8446fa179be85c6fa161be853efa14dbe8506fa13bbe84befa12dbe84a6fa11fbe8476fa119be8447e81ec0b603bfa07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f2149bc8506f212dbc84a6f211fbc8476f2119bc8447f81e40ee037fe07903b815ee2161b8853ee214db884eee212fb884b6e2129b88447f81bc09e02fde06702780bf881bc09e02fe206f033813f881bc0d604f,0x7800751072206f306c4069506660637060805f205dc05c605b0059a0584056e05580542052c0516050004ea04d404be04a80492047c04660450043a0424040e03f803e203b403860358032a02fc02ce02b802a2028c02760260024a0234021e020801f201c401960180016a0154013e0128011200fc00e600b8008a005c002e0000) else (if page < 5 then (0x3fc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec15f820bf05d82def81780bb05902a813403afa05e02ec1640aa04d00eaf81700b7059029812c036f705c82dc12f010788304163e20c10588247c41620a9048f883041620a9f105882b4123e20c105882b7041620ad054f883041620afc105882bc153820b105782b70417e0b1057f782fc15e08fed05e82b411bc20c10508247841820a104cf08284132091c10508264123c20c105082778414209d048e0828413a091c105082741334209d04c8247841820a104ff0828413e091c1050827c1334209f04c82470414209f04ed0827c13a091c105f828413f7e0a104f826f7417a09d046ee827412a08ddd04e826c11b4209d04d8236fc17609f04dec82e4132089d904c8254113b20a104c825764132097044df82dc13e097d705b827c12f4209104682268412208f046c8823c11a089cf04f824411f9a09d0488236b413a091046e482a4132089c904c8244113020790388186040fa061020c081f40e2061,0xc360c070bd80ba90b7a0b4b0b1c0aed0abe0a680a1209bc098d095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3641ae0c904cfc83641ae0c9e106c835c193e20e10688247c41a20c9048f883841a20c9f1070834419be20d106782474419e0c9048f703781a00cf065031811ddc0de068033c1940c60277703781a00cf065023809ddc0de068033c18c08e02777833c11e04fdf067823c09fde0df067813f3c18e08f027f7833c18e04fcf065823c09fa20cf047813f7c1a20cf027f6833418a08ddd066831411bda0dd06683174419a0c5046ee834419a0c5cd065831411bda0cd06583177419a0cb062ed833c19a0cbe90648314113b20c90628227a41b20c9062e8832418a089d9068832418b920c70628227a41920c7062eb833c1920c7d5066831408baa0c90628116000c105f02f01700b00504001820be05e02e016004080030417c0bc05c02800810006082f01700b00500103041620a1020c041820b9020e082e4142041c105c82c40830106082f4083820bd05081070417a0b1020c041820bd058e082f41620a180830417e041c105f8284083820bf0588106020c105f82c70417e0b1050e082fc172041c105f82f40830106082fc17b820bf05e8287fc17e0b704fff82fc1760b7,0xd020cd30ca40c750c460c170be80bb90b8a0b5b0b050aaf0a590a0309d409a509760947091808e908ba088b085c082d07fe07cf07a007710742071306e406b506860657062805f905ca059b056c053d050e04b70460040903b203830353032402f502c5029602670237020801d801a9017a014a011b00ec00bd008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3c40e3de06fed036f481a7840c3be05fdd02eed816f640b3aa055cd026e48126fc07f7a03db901cd880c6bc05f52029a3011d080867c03f3a01d9b00dcc80665c02f2a0158f007c68036240130107883841830107c83841830107c83c41830107c83c41c30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41e3fe0f707782fffc1f60f705fff83ec1b60bb8083e41b20b98083e41ea0d9f907b83d41b3fe0f706b82dffc1f20f705bff83e41ee0d78083c41da0e98083c41de0b18083c41de0e98083c41de0edff077833c15fe20ef06782bffc1e20ef067fc83c41d20c98083841ba0d9e106f83741b3fe0df067827ffc1c20df067f0837419a09ddd06d833413bf20d90648267e41c20d9064fc83641ae099,0x8de08c908b4089f088a08750860084b08360821080c07f707e207cd07b807a3078e07790764074f073a0725071006fb06e606d106bc06a70692067d064d061d05ed05bd058d055d052d04fd04cd049e046f0440041003e003b103820353032402f402c4029402640235020601d701a801780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x2a014609e014007bf814609c03f0073f014609c03e0073e014609c03c00738014609c03000733814609c02700733014609c02600732014609c0240072e814609c01d0072b814609c0170072b014609c0160072a014609c0140073f814609803f0063f014609803e0063e014609803c00628c13007300c78028c13007000c70028c13006000c67028c13004e00c66028c13004c00c64028c13004800c60028c13004000c5d028c13003a00c5b028c13003600c57028c13002e00c56028c13002c00c54028c13002800c51827813001e00c7e028c0f8013f805181e0027e00a3038004f80146060009e4028c090013c005181000275c0a3017004eb014602c009d4028c050013a304e00700274609800c004ff814609003f0043f014609003e0043e014609003c00428c12007300878028c12007000870028c12006000866028c12004c00864028c1200480085d028c12003a00857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010cf062830409e045020f14189c5022404103fe07ffb03dfc81e7dc0efea075,0xd220ce60caa0c6e0c320bf60bba0b7e0b420b060aca0a8e0a520a1609da099e096f093308f708bb087f0843080707cb078f0753071706db069f06700641061205e305b405850556052704f804c9049a045e042203e603b7037b033f030302c7028b024f021301d7019b015f012300f400ab0095007f00690054003f002a00150000) else (0x3801900a30300123301900a30260123e01800a303c01030014607302078030014607002066030014604c0207f02e814607e01d7e02e814607c01d7c02e814607801d7802e814607001d7002e814606001d6702e814604e01d6602e814604c01d6402e814604801d6002e814604001d7e02d814607c01b7802d814607001b7002d814606001b6702d814604e01b6402d814604801b6002d814604001b5d02d814603a01b7f02b814607e0177e02b814607c0177c02b81460780177802b81460700177002b81460600176602b814604c0176402b81460480176002b81460400175d02b814603a0175b02b81460360177f02b014607e0167e02b014607c0167c02b014607801656028c0e602cf0056028c0e002ce0056028c0c002cce056028c09c02ccc056028c09802cc8056028c09002cc0056028c08002cba056028c07402cb6056028c06c02cae056028c05c02cfc054028c0f8028f8054028c0f0028f0054028c0e0028e0054028c0c0028ce054028c09c028cc054028c098028c8054028c090028c0054028c080028ba054028c074028b6054028c06c028ae054028c05c028fe05182780fc01ee005182780c001ece051827809c01ecc051827809801eba051827807401eb6051827806c01eae051827805c01eac051827805801e,0xee60eaa0e6e0e320e030dc70d8b0d4f0d130cd70c9b0c5f0c230be70bab0b6f0b330af70abb0a7f0a430a0709cb098f0953091708db089f0863082707eb07af0773073706fb06bf06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 10 then (0x1740aa045b2055022f302bfd01e8077e80f405be80b403b0407a01dfa03d01dfa03b00ec101e80efc80e4033e4072029e4052019f204101cc101c8066080e4053e4072037e406e0298203901bf500af5012ca015ea03df402be8097a80e7900af2025cc02b98097b01b80ced0148097a01900aec0272c05600bac03600b8a009002ff03f014607e03e7f03e014607e03c7e03e014607c03c7e028c0f8073fe078028c0fc070fc078028c0f8070f8078028c0f0070f005181cc0e1fc0e005181f80c1f80e005181f00c1f00e005181e00c1c00a30398183c01c00a30380183f819c0a303f013bf019c0a303e013b8019c0a3030013bf81980a303f0133f01980a303e0133e01980a303c0133301460730267803301460700267003301460600267f032014607e0247e032014607c0247c032014607802464028c0e6048f0064028c0e0048,0xa1d09fc09db09c709a60985096509440923090308e208c108a00880085f083e081d07fc07dc07bb07a707930780076c075907460732071f070c06f906e606c606a60687067506540634061305d7059b055f053004f404b8047c044d041103d50399036a032e02f202b6027a023e020201c60197015b011f00e300a7006b003c0000) else (if page < 11 then (0x7883841a80d1062828ff01f00f506a028f5418a0bc05c028f981ac0ce063821b8a04d024f9828fac147ce0a3e5051ed832c137be0db04dee836c137f60dd06dee836c197be0dd06dfb835c18fee0df06bec835c12fb20d7063fa835418bba0d5062ec835418be40da06b0350125b60d7db06aeb8357901a80cc0640314109820bd04ee082f415b7a0bb056e082f4177f20b904cdc82a4133f20c105ce082e4133820b9054fc82e416f720b704ce082e416fe80bc05c02c8148094f504afa82f6f412b72095bd05cd9828eac1474e0a3a5051ce826412b46093a3045d1821e8c10bf40f2075ee073da06b015fb03681afb81a40cfb40ca045d2065022db025806ef816c037640ae017,0x84307fa07be078207460723070e06f906e406cf06ad068b066906470625060305e105bf059d057b05590537051504d904c404af049a0451042f040d03eb03c903a7038503630341031f02fd02db02b90270025b02460231021c020701f201dd01c801b30191017c01670152013d011c010800e700c600a500840063004200210000) else (0x32f18d417403aba45a904f007ae8169c13c01ee046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066e58717073019b8b1bb41c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804cb0009204502181080120050018009d58e820f003875639683a80d5a20cba0c802476a3a083c80e5d5c1e4072e28338081c506703038a04e02071418004ee046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b50581b4c57fdc0608274134099bf02000fe07d037017807c03b8801c409a02f010004401c00cbe01fc0fa07a03c81700797c08e01fc0fa06101d808003a01ae606b032018e0868083f01f00df067830013fd40ce066032c1150007e03841bc0da06c03501a00ccff079037c1a80cf0497883841820be05e02c013340060020008203e0180082800c0040010407803801780823c04f01f008003e01a00b58010006102e013c09a02000ff1419a0c9bc03e01d808003e01d00b00500197003c81c40dc06803081400616004001840bc05c0280083c81be0d4067827c1250006102e01600a003c010007402800cb001840bc05c02c0140041f00c105181e0083d00e2e0a3d605b028c130097,0xe860e540e220df00dbe0d720d400d0e0cdc0c900c5e0c2c0bfa0bc80b960b640af10abf0a8d0a5b0a290a0409e109be099b09780960094809300918090008e808d008b808a00888087008580840082807ec0788072406cd065c062005c9058d051c04d3047d042603c2036b030702e40275021101ba017100f4009d0061003c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x15809c0480234114084cc056024011a08a0427e03c01da0ea07202b36018209d04c8222000f9074035418a0b8cbc6350a0030010003e01e00e00610007883841b80d80500246000fa07403580ec06002d0124a00e406a03200dc06002d014804801400800247807c037010007c034011003cb009a03c01800b4054024e282dc06f9e0c105b82c015e0a3afc09204502181096c09001b0042000c105f02c013a099ff07903841be0d40497903841be0d4067824be41d00e1067832418c088e282ec077ea0dc0500274119900a804c022410c084ff07883841bc0dc0668282000e106f03541a00c58003c41dc0ec06802a78a065026f02358f203301900c504af883901a80d10678314109d40da06582b412208db002000c2058027812404001fe406a033018a0a90488226000f807083701a80d00640280131ac09e04c025c10d980ba051827813804c00df702f815e0aa053023b301380900468228109000708378192099048f003781800be04f827013409804b0083401980a004e024411c08a04402133c17c0b005782a814de20e106f03701b00a0fe07d03c813c09a03b01bde01d80dc03e01d00c8032f01600ad0550290119980ac04e023c11a084d006402c01500a004c0244118084f107603a01c20d006082c2c008003081780b804902280832418a0b805802801320940488232e008003881b809e04d01800b6f808003e81d00d805c01e6ec357f4108083c818207e03901c3761b0c0be04f00ffc83c41dc0ec06802c3a81b40cc065822b6817409e04d822bf81f00f7073035b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040,0x12e5129c1253120a11ce1184111110ba10570fbf0f5b0f040ee10e980e590e2a0de00d970d4e0cf80cd50c990c500bfa0bb00b660b430b2b0aef0a990a5009ec0996092508e90893084a080107b7073a06ca0681063805e3058e054504fc048c043603d2036202fe02a7028f023601f701ae0172013600fa00c80096006400320000) else (if page < 14 then (0x5c028013a09904b0223701780a004e8268129fc0c005f82d815c09e8003841bc0dc0680282000e106f03701b00d0dc05e028013a0940465e028013a09a04a0233e01800b905b02a01310107f03f01f00e00607f030017e0ba057027b3815c09e047822810d5c09e048023c114086f005882b81580a80487402e01520a60520223a01600a90530290111d80b005682a814808cfc06002f41740ac04e7603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e2000f907b03a01b00b8be02000fa07a0360173e81bc0dc06d83281350007f83e81ec0ee06f7c03641ac0d40640262e014009904b02501112803400c00520260047e03741b40d40660273f01c00dd06d0350199f80e006e835019809cd0058024411c08c0445f02c015e0aa053023bb81600af055029811d0007883b81d80e80687883b81d80e806802c25806c01800b405400c8003841b80d80680283a01b00d00648318111b00b804c8258128088d0058028012208e0446802c01400910470233401600a004882301110007883b01d00d00584001e20ee07603401610007883b81d00d00584001f20f4074036017190098048022410c084d805c02801320940444001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0a004f826812c08ec805402401120860425c02c01520a60520223a01700b00548298149f00f007483981c80a8f007483981c80c80547c03a41cc0e406402a2a01300900448218109f80f007683a81c80ccfc07683a81c80cc0567602f015a0aa0520233b01780b005682a8149980ac04e0234114084,0x1253120a11c11178112e10e4109b105210090fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce40c9a0c500c060bbd0b730b2a0ae10a970a4e0a0509bc0973092a08e10897084e080407ba0771072806df0696064d060305b9056f052504dc0493044903ff03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xd506282f014009d04d5f00fe07d03c8170077900a804c023c1120848003c41dc0cd05682477019a0c104e82681237803e81e40c2049014c600b004100e806401100070836c19e0cd0504001820bb04f8264081c20c905c026412c0919600ec05e02d0148033c81be0dd06a025fb01780ad05182330413a09904b0223f81ee0e606b02dbf81f80fb07502eae813c09c04d822bf81f80fb075036b6813c09c04d822bf01f60ea06d02eb5816c09e04b821bf01f00f50720353c419e0af0518246000f2070835019e0cd06082641250007d03081780a002000e80500196004001840bc04f0248080033bc0da051828013e09c04b023a000e106f034019a0a30500266000ff07083601a80d005182823004901c008003201600a5f010007d03d015408a03c8e01f40c2045010007400b7c04001f40e805b01d80763807d030808003a0140065200d0058028012408c008bc02000f207603a01600717c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104b007803001680a804800c9400e006002901300900112c03600f006002d01200329806c02e014009a04a0064400a0020008803801800888014006001100700300117e04001fc0f406e02f00fa3c05e01f008003e01a0074b80dc03001780a804c00eb802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c008003201400446007002000c8058028008cf06482c0140099048823a3803c01000740340140064700b803c010007402800ced06683141600a0048823a000f907b03d01920b8,0x144013f713ad1364131a12d11287123d11f311a91160111610da109e106210260fea0fae0f720f360efa0ebe0e820e460dd50d650d010c9e0c3a0bd60b7f0b280ad10a7a0a2309cc0975091e08c70870081907c2076b071406bd0666060f05b80561050a04b3045c040503ae0357030002a9025201fb01a4014e00f700a0004a0000))) else (if page < 16 then (0x18d015c02ed0c0c8024490240114086042004802000a0030012bf827013001c00c5fa05602a0058028e2c0e407001900c17e01500a3048006401360014609000863406782f814604101880a6aa022810c084fc07c0380146081020f03051fc83681b20a304cf4107e028c0f9c08d5e05a02b01536414609e04c025f841b40d9064828f811abc1ae05a02a7e03c01d40e405e02c015a0aa0527e02b81580a303e01040635c0ac0518240082031f806402e01520a30445f010007d03d01e40b803cb8051827811004101880bc03dd00dda0a3fc066028c0c205d00ef0028c13c0900108077f01f00e005181d40c1f00a805180e406fbb0027b00c90608274132091e046af0b0035010007d03081780a80500248114041e80c1051827413360012408a043021009e01f009003c0091c01e008003a01a00c803358033815c04e01771427407a01f00f007603700d4001e20ec068033c1600af80030417c0b00500102000f207083781a80d0064828013a0928f00f806e01f00d006402200e96013407802f01680a80537c0b805b828c12c036e2830416e0b2057829812d1803c818408201d00c80225c04f01f00c005e02a0137d03c818409204500e8066e0080038813c09a02f016cb00fa07101d80bc05a02994012407003001480980491e027810406e01f00d006620049018008002200e0064b40f406e03601ac09402ab0811804c016007002000f6003f81f40c204f00e8046f807f03e81e40e204d01ddf80fe07d038813c07601fbe02000fa074030813405b7003f81f40e205001780b7f81f00be05c02dc146036d806082801320960447f83c41c20d50678316000f107703a01a00adba457f05b027006c01c,0x136d1348132312a61267122811e9119d116b111210e01097107f104310110fd20f960f5a0f1b0eab0e550e0c0dc30d6c0d090ce40c9b0c520c090bcd0bb50b6c0ac50a890a0909b20973090f08b8086e07f0078c073506ec0695063e05e70592053b04e4048d043603df0388033102da0283022c01d5017e012800df0096004c0000) else (if page < 17 then (0xf907882c01520a3dd811e05181780a803e010007c03a0120070013c41460980440104073f80cc064028c0f9c08d5e06102f815009ffc0fc05f02ec14609db000a3015804801a006c8057028c13e09d024010407fe20b8054828c1117e8ba212c05602a00fa04d01e00c0019e20ad0518274119e20c9054828c1335c0a303881bc09fd58e2e0a303881bc09fd041fc0a303f74005181c40de04feac6ed2c004b815c0a303881b807603701800bc02400ee106f037019e0c90500266000e106f033c1920a30500276a014604c02400a2c0044014605002780c00400120088022c0028c09e012008803c009abc2300a302d00e004001900a0023fc1f20be05b828ffc19e0af051827e2004f018008002200c0047b02f81700b7051ff03f017c0bc05d828fd01780b80518270131c4051fc038014608103e81c78014609e04c0104043d041f00a303c7402dc1520a3048d702a014609002080c7f81f80e00518204083580a80518240082031e00518278120041010df010007f03e81b00b803be00518278138041010d182781200410108077f014607c0050018009e20b7054828c122088e106782f813e096048d1827003800a0030012c0028c0320120088028013e00c005702a0146031ac051824006202f014d702b01500a303880c6b81500a304801c4063ab838a065dd805a02b01531b02d815c0360177140720192c08270039604130018d5c0cc0265f805600b2fc02a0051ab819c04ed840d402a65c06001032e02e80758d016c036,0x11501114107a10310ff50fa90f600f140eb10e750df50db90d7d0d410cf50cc30c840bd00b7a0b160ada0a5a0a01098e0952091608bf0883083a07f107db07920749071706db06920649060005b70560051704ce0485043c03f303aa0351030802bf0276022d020801d601970172014d0128010300de00b90094006f004a00250000) else (0x6c02e013a0990488222000fa07a0360134078030016809003be80d803e01d80c005a02400f802ff81980ac03f01f40e206dae04001f40e205002780f807603001780b4023e40e106e835813a092be02000fa07102d8134077c08d0e0ce03f817c0a9f20f207883841bc0a004e82481230007d03d01d00b803b010007c03a014c6c5d105702a006e027f207083741ac0cd0495c0100071037019c092030008c001f40e206e02680c004001d008e682f01600ad0550292e008003f81c40d804f0180046000fc07083781b00d4068033013bc08d5e07f030817c0a9c08d5e16007002000fa071028013c08a02000eeb032e8714098048d5c1c50260122f808003e81cc0d803ce046af0b0038010007d02d015004001d00bdc010007d03881b809a030008c6007002000c804c011e00e406002d01640ac054024004b6014007802d014804401c00c0044001f20f207083701a00cf050024b811abc22208003701840bc054028013c09a045010003af807f03e81b00c204d01dc700c204d01e008003a0140064001840bc05002680f004001d00a00322004f02280c005a02000880162005002780c005a020008802e2004f02480c0040011003cb809e03e01d80c005e02d013702357804f811abc0e74006001fc08203c01c00c004128033812406e0300148046c008003081780ae0490100047f81f80f90518243c419e0c1057828c13f5c0a3027804401fbb02c014e04001b80c205c02a014009e04d022808001dfc0fc06082ec16e0a3ba057028c0fe04101fff03f01820bb051827fe41e20c1054828fc419a0c1056828e000c205e02e01400600200088038019fc0a303881bc09fc00cc064028c0c10007083601a80cf0518283f81f80c105f02ec147abc1fc0a303881bc0c97c04001f40e804d02280f001bf80c00518243e41e20e106783341460a0eac71735785f81fc0a304001fc0fa05402780fb811abc0fe05f02a013ffc1f20f107703401920b0cc06402a0146028cc064028c13c01e,0x16cb168216051596154014a91460140913bd134d12d01284123b11d71167111e10ba10490ffd0f630f240ef20ea80e1b0db70d6d0cfe0c8f0c1e0b6a0b130aaf0a3209ce096a091308af088a0865080107aa0746070a06c1068505d10588053f04f604ba047e040103c50389033202e9029d0239020a01b4011a00ce0078003c0000)))) else (if page < 21 then (if page < 19 then (0xaaa0fe05701f805d5541980c00260102aa833015c04c01755507f02a00fc028a304801c40a204fb000a300d803400df20d505e028c133600a90518264123aa0c105e028c0f1ec0be05b828c12d980c8060028c0815c0a302a80bb5415c0a30177c0354146078d906b82e016e0a3e106a034419e0a39702b80e406e03200f806e03001780b402400e0026c02f00f8076030016808003e01d00b0032000ff07c83c81dc0de06a02ec15e092e283c81e20e106e03601a80d0050024b0010006102f01700a004101f00f0033fc0fa07a03c81840bc05c01e00800334007803001000740340140088038019c00c0052026012008002200e0060022000fa07a03a01840b805802800f00410007903a01a00c205e02c0140070020fe07d03d01e40b804f01f00f006fc00cd05f02e015c09c030010003f0007903a01440920450100064029a007803801800b40540290130032000ff07d03b81a80cf05f02dc125a80cf06082f813e0960490246000fa07903380dc0600290125800fa07103081600a002000ec780ae04f01f008003e0190077f03e81c40c205e02680ec04110038818406001f00880380196004001f40c205e02c008003b1e02f00f807602000f807401d4103e818409a04101800b40192e03700dc06002f014807c01d100278124060029010004401df40e8071030817809a03c0104400a002d010004401c008be02000fe07d03a01340772803c812406002901200225807d03580ec06002d0125e010007f03c81d00d0037dc06c01d80dc05e02d014ec03201700a805002641280900426d82f81780bb05902a80750007c83c81c20cd06082c014009e04e824812206080030417c0b80580274123fe0fc07c830414607c01b4c016009e04101b808003e01a00c8053fc1f20c105b828f1a03fc1f20a302080fc05f0007f83e81f20f207703901bc0d4068033c19a0c802775638b83a81cc071037813ff81f40c204d01d80c005a024008e002000c205e027812408203e01e0080033b80a003e01800bc04c0200088038011c20cd05e0274128091b801c40dc06c034013c092030,0x17f417b51776173716f816bc167d1641160515c9158d1551152214f314c41488144c13a7131e12a0122211a5112910ad10320fb50f380ec90e590de90d7a0d090ca60c430bdf0b7b0b190ab50a5109ed0989092508c1085f080807b1075a070306ac065705e7059104ec0495043f03c20386032d027b022201b3012900ad00640000) else (if page < 20 then (0x3c81b60cf06082f813e09d0474001e40ce05702780bc052019f206a033c17c0a004f826811d840b805802780f803e01a008fd03a01c40dc06102680f00612803881240700290120046c007f03e818409e04d01079035819a0bb05002741235541e40f004f02480e001eba4555078027012407000e55507903c01c009203801825806c01800b404801d008ca006e02f01680a40320119601b009a03c01680a40238d8aaa0f005702480e002ebe01fc0fa07403881ac07928034012406e02f0148046aa83f819009203f01200452802480dc06002f01480923805c01d808003e01d0065f80fe07d037017808203b8e01f409a02000e80500237003e81c40dc06802800c31b15541980b6049013006dfe0f906b02e016e0a304c5f010007f03e81d00d803bbc01e40e807103081240711c03e813405a02000e8053e41ea0a90530280132088bc02000fa07902c015c06f7c04001f40e806102d80ee3c05e02080dc03e0190074001c40dc04901480980237803e81e40e205802480e2f808003e81b00aa01daaa0fc07002480f8060be01f40f40710308136aa83f013c09203e007aaa83f815809203f00b35783800fe05f02a007eaa832013c092024007aaa830015c09202000bbe41e20ee0708324161c08d5e06102f815003f5c0ac054028c082031fc078030415a0a3048f883041520a304c0242f007d03c81d80b0041fc07c03801800a3040cb00fa06501800b40551802c010403a01900b4a00d003701780b4053fe0f107603a01c20cf8c016006e01f00e8067f81f80f8060028c103920c50608274132096f906482a414c0a40444700b804100e80680337803f81f40f204901bdd204f024003c010aaa09e04c007803174813c09c00f0072e9027013001c00c55507e02b80f802e,0x144a13e71384132112bf125d120611af1159110010a7104e0ff70fa00f490ef00e990e420de90d920d3b0ce40c8d0c360bdd0b870b300ad90a820a2c09d5097e092708d1087a083007e4079a074e070206b6066a061e05d50589054004f704ae0464041b03d10387033d02f402aa0261021801cf0185013b00fc00bd007e003f0000) else (0x7903a01a00c205e0280104033c80d406603141820b00548298148091ce0518138098048d5c1c5002eb032e87141ab9e0be05802bc147760b005682a814808cbc05802080f803e01d00c805801d600ae04f02080f804001f00e806401df80f9079038419e0c9062830417c0bb059024808a03a8003fc1f20ee06f033c19a0c805f028c11c04efc078030415e0ad051fe03c01820b605702b414608003e01c40dc04ceac6ed0b8028c100071036018409e0450184001fe0ee06f036c1a00cf05f023809df80f006082b814602e01600a3f01e00c105682a4147dc0e606f03581a00cf065032009d2c03e813407803001680a4019b20c906282c014009104758410007d03a018409a04501e008003a0148003f81f40e806e02f013407c03b9401bc0ce03801800a40492c03600f006002d0148033811abc2c008003e81840a004f01000671a02d815c04101feec030817c0a804fe046af0b0035010007d03081500a004f02481140418d016c0ae054009f811abc2c00d404001fc0fa06102a01400920450104b00fa07101e00c005a02a014ff02d815c09e02080fe000c105f02e015a0a0048ff02e815c09e02080fec0024812002f00f804801e0048003c81c20d806a033c1920a00494001c20de06c0324182091dc04f01f00dc05e02d01480640230007903841a80cf0648304132092c004001840bc04f024810407802f00ce001f40c205e028013408203801800827412c05d01e808203c01d80bc05a00cdc05e01f00c005e026010007c02c00efe07d03c81d80bc05802080f80760388003881b80d805001e00c005a0240064001e40ec07402c00e004001900b0052b815007f03c81c407c03701780a401d2407803001680a80480200088038019e80dc06c03581780b805b02500a80358409e03e018007c02c0110070023e814009a03001000740280110074001e40c205e028012405202000cde02c00f806e02900f806402200ec003c81d00d006102080f8078019ba03e81b807603701780b4052014f006781fc0fa07102780ec05e02d88013c092030014808003e0119e04902080dc03e01a00c80522208003e818409a0300168046000f2070834019a0bb04e8246fc08003f81f40c204f01d80bfe41e20e106a033c1920a00495800fe07d030814009e04d0107c83341780a3050027c13a099,0x1a831a2119a419681943191118d5188c181d17a116f01658160f157814eb146d140a13c1135112ed1297120c119c114510ee106e102f0ff00f490f0a0e630dff0db60d5f0d160cb00c3f0be80b790b080a8b0a0e099009140898081b079e072106a5062905ba054b04db046c03fc038c031c02b8025601f2018e012a00c700630000))) else (if page < 22 then (0x170070028c10007103701b009e030017e5d0b0038014608003e81c409e020e005181fc0be04feac65d0bf03f814608003f81f40c804f01f74107c82b814604101f807f761b0c23c0a302a013c07c02000f807402400e0026c308f03f014607c02a013c07c02000f807401c0048003e41c20d4067828c140060e8012e051813c07c03001780a402560014604f017804801e004e800a3037813c05fd00c1054828c1230007d03c812408a04101f00c003a0198003e81d00c204d02080f807003001680675707141ab0107f03f01e00e0051824357828c0d40660325182400d406603200435707140c2051027eb032e87141980c8c680b605702a010007f03c817809e0169e03b01b80c005e02d014807c01174813c09c04c0240042018dc03e01d80c005e02d01480380193605b01d807c03b01c00dc04d780b803e01e00ec04001f00e80380190007f03e81d80e805e02681040778d01820bf01b00ba000e106f03701920c50506ae0e281562004f02680c005a011007002358197438a0658003f81f40dc05e01f00ec05e02000f807401dac0cba1c5028813c023ac0cba1c50b80440100071037014005e02000e804401d1002800c003a011007002358197438a005d6065d0e2817807c03b01b807c03a0198003081700aa05002280f004001d006702358197438a16004001f40c205e02800825803c01800b405401d00d80571b17e416c0ae02080fec208003e81e40b004902080fc06e02000ce3605b02b808203f00fc001fe0fc07d83841bc0d806a033c1980c9cbc0ba05b02b808203f8003e81e80f206102e014009203c0105e010007d03c81a00b0038f107603a01a00cf05802bf1a02b8158041018e483141700b005482981493c09804001840bc04902280f806e01f00d0066b80e406e032012407c03701800bc05a020009004401c00c0025f010007d03c81b00b8041d6065d0e281840a204f8e017004001d00d003358197438a055f807603701800bc05a0290070023fc1f80fa07c03d81da0e006f030017d0007f03e81e40dc06802f0160076038017e5c05d02b815802b8003fc1f80f907503781ae0be05d7c83c41820be05e02e0140091c105b828c13e099,0x18f9187b180817cc173f16e6163f1598153414c11468142913ed137012e612c1126a122b11e211a3116410e41075101c0fad0f490ecd0e5d0e1e0dc70da20d3e0d0c0c750c290b750b1e0aec0a6c09ef096208fe08b2082707db075007040687063005da059b054504ae03e3038c034002f602c4025601d9014f0110009f003c0000) else (if page < 23 then (0x5b02c014609e048010407f60014601f009004401e0048083f01820bb0518106fc17804001fc0fa07903901b80c805e02a00f807002200965d0be05e02380f406082f81740b7058028c13c08003e81e40780380140082020f106082dc146041ba057028c13c04101fed830417c0bb0518107f01f20b70518243501820b005782b014609e04801f40f204902080b2f81600af0518278121820b705802bc14609e0487e02c414608002080c3f01a80c10518278120041010eaf094028c10007d03c812407803801800bc05a029d5e12805181a809203801800bc052024d5c1c509402d809803001780a4049abc2f80fc070035c14608003d01d00790007f83f01c20d006483041780b80518282000e106a034019e0cd06403041460a004ed80088028c0a004901800b404001200880380092c03e81340780300168090023f80c0058828c1000410187e03401800ac054028c10004101800bec004b825812807f03f014604f01f00f007003001780b4052012b0012e05181b809e03e01800bc05201200500132e828c0de04f017fe03401800ac054028c10004101f80c2820f805182000fa06502080e25807d03580f006002f01680925007903380e006002f0148093f815c0a8051810407e028fc078028c0837e07f03c014608003e81c009e03eb803f01e00a304001f00dc06802780c3c01900b0054828c111fc0e0060028c13809804001f408203e0180080018008fc06602e01600a303e00a2740fe05d02c014609e04e02440fa03e01e00c80500188003e419a0c105182440fe05f02a007f2e85e414608003e81e40e205002400c005a011f8078030415e0a9051fd030417c0bb05180eaf008003e81e40d005701c5f010007d03c81b00b6041cd06082f017409e04e826412208ad0064828c14009c04c824411d7c0b8051827006c01e00e0062e00a304001f40f20710370140090030008e5d05181a80cd9742fc0fe067028c10007d01f7f83841a00cd060828c140099ac05182781380410160087e81820bb0518268075f80e1066830414609d04c8182e815fc13c09802080871a02d815c0ac05401a007603801800bc01dfe0fc07c83501820a3050027c13a098fc06082ec14609f04ef0028c1380980208087a0028c10007f03881b80a004f01f00c005e00ed505181300919742fc0fe05182000fa04f01f5c01c00a304001f40e206e030013c06002f,0x1b331add1a841a3a197b1886183c17f317aa176e16ca1681162b15e2157f14d8145813e5136512da124f11b5115110fb107e0fb00f160ed70e5a0df60d920d2e0cd80ca90c380bba0b710ac00a6a09b8093a08a00857080e07b7076006f0068d062a059f056d050704a4044e040503a2035602c9024c020301ba012000f1008b0000) else (0x1c08d601c507e03801820ae056028c13c04f024810407c03b0168068019f80e005702b014609e027812408203e016006ad81500a304f01b809e03e01e00ec06002f0168068019f80c1051827c083fe0f1060828c082039fc07c03801980ae054028c13809803c81b008203e01e00e0019f80e006602a014608003c81b0082028010007402800cae054028c1380410188072b81500a304c0104062018cb80fe07e03801a80c105d02a014609004001f40d804101f0080039fc0fc060828c120081020c001f80f807883b81a80b005602a01470007e03c41dc0d406602c01580a3e005b02b81580a8051827012008103e810407c03c01c00c00410007f83f01f20f507883b81bc0be05802b0147fe0f105f02c015e0a3f106082f015a0a304e0243f01820a30480104073b60ba051827013008003c81d80e803a01c008002d9741b60a302b7f03801900b6056028c0fa079027810407602cba056028c12004101d00c6000f107703b01920c50584701980a304c01f407802000e8068019fe0f106a033c1820a304f8247c41a80c1058028c13e09104702335785041740a304001fc0fa05e02080f8077fe0fc078835019e0c1058028c13e09dfc05182781000410187e028c13c0800278104061c508003f01f20e106a032418209c048c001fe0f907083501a00a30506af0b004782380e0051827010007d027810407c02000ff6b07f83f01f00f107083781a00cf06682a4147e20cd05802b4146091f907883b01a00c906082c2fc04702300f106a02c014609102680f007002000f8074032004f106482c01520a3048eec361960023c0a302a013c07c02000f806402400e0024601f00f4064030414609d044812408203801000663c03e010007c02600ed406803301600ac0518280138099048df023808003e81b009a03c01000740197e01600a30488104073f80a3048810407bab82500f9078834019a0c1058028c14009804880e0061f80f907083501820b80518264122041f1056828c13a091ae051813c03e012007c001f20f107003501820be058028c13809804882000fa07402d010407c030010007f57997423c118070028c13805a02080f804001f00cc001f00f106a03201600a80518280130091f106a03441460918003f01f00f106a03401780b8058028c1400910477f83e41e20ee06a03401600ad0518246000fc06a033c1820bc05c02c01520a3050027812208003f810403d7441e20c10518104073f20f50648280132091f1057028c13c09104001f408203f00f4781e20d505802bc14609102080f804001f,0x1d311c491bb21b011ac51a7c19b1190018aa18541779172316a51634156914d11488143213e913451313127c122611cf115110ee107e0ff10f740f2b0ed50e570df30d3f0ca50c5c0c060b380aef0a3b0996094c08cf0851080507c907150698065c06130506045f03d4039802f30276019d01510108008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1532 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9395 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000001000000100000002000050084000000000000000000082024800200004001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9396 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9396 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9396 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9396 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9396 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9396 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9396 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9396 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9396 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9396 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9396 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9396 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9396 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9396 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9396 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9396 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9396 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9396 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9396 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9396 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9396 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9396 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9396 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 60, refAt (1472+i.val)<9396 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1532) : refAt i<9396 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9396, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1532) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9396, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1532
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfb054bc0224152f0971054bc2ba4152f03ed054bc18fc152f0983054bc0de4152f0bd9054bc0dcc152f0133054bc2a84152f03fd054bc07640ef904bd81fd812f6167e04bd81a2812f605e604bd844e812f617e204bd844f812f6177204bd8445812f617ea04bd81fe812f607ea04bd80fb82ef2061303450184c0ddc061305150184c15bc061308450184c0e3c0613054b0184c0bcc061305750184c146c061302450184c0c24097b0b13025ec1be4097b063f025ec197c097b08ad025ec09941231040d859f810360a2a040d82b781036108a040d81c78103617e2040d832c810360aee040d85fb810360a96040d844e81036071a040d828c810360a2e040d854c81036097a040d801c8103601a2040d806381036019e040d83f5810361072040d844f810361222040d85ec81036121a040d81c8810360dd6040d83bb8103617fa040d854b810360406040d820682ffe074e0bff821a82ffe08960bff820f82ffe08ba0bff85cb82ffe00160a8c854bc2114152f038d054bc0e3c152f00eb054bc03a4152f0517054bc1464152f0515054bc1fb4152f051b054bc12bc152f07e5054bc0ebc152f09b5054bc10f4152f0981054bc2454152f001f054bc2bac152d0bfd813282ff6171e0bfd810682ff6048206ae83bbc0fec0eef020301fb400e617e200398422800e60cb2003982bb800e617ee003985fc800e6167e0039828a800e60ade003981c7800e60a960039844e800e60fd200398325800e60b96003982e3800e60b86003982df800e60b7600398290800e60a3e003985df800e60342003981b0800e617b200398535800e6171e003983a9800e617f60039843f800e612e200398574800e60d2a003982c2800e606f20039801c81dde130a077781fd81dde07ee077781fa81dde13060777828981dde0246077780a4829fa00730353001cc14540073056f001cc21140073038f001cc152c0073038d001cc039c00730bf1001cc1fa400730575001cc146c00730777001cc0c1c00730553001cc2ff40073040b001cc20240073003903ee42ff60ade0bfd83aa82ff60b0a0bfd85f882ff6177e0bfd806482ff6019a0bfd806282ff6108a0bfd81c782ff6071a0bfd807382ff6100e0bfd828c82ff60a2e0bfd828a82ff60a360bfd833282ff60b660bfd83f482ff6148a0bfd82e082ff60b7a0bfd82dc82ff60b6e0bfd82fd82ff60be20bfd801c82ff602660bfd85d482ff60bce0bfd80a982ff60c8605f885fdc0d8417f7051905fdc145417f70bf505fdc152417f7020d05fdc2c9417f70241031142fd607d60bf5804980fa21593020d0564c09040d590a9985f882a66108a0a99832c82a660aee0a9985fb82a6617f20a99859f82a660a2a0a9982b782a66071e0a9982a582a66113a0a9981c682a6601ce0a9983f482a660c960a99828c82a6617ea0a99848682a6606be0a9985ec82a6610720a9985df82a66018a0a99853582a660ea60a99820582a6607ea0a99824b82a6610120a9982fa82a660a920a99859282a6613520a9982e282a6607b60a9982e082a6615320ac9856482fee08b60bfb83c482fee04820a828535c2cfc14d7056f0535c20dc14d708ad0535c268c14d707550535c1efc14d703970535c026407d5090d828a824360ade090d842282436071e090d85f8824360cb2090d82bb8243617ee090d82a582436167e090d82ba824360a36090d828c824360a2e090d80d0824360716090d83f5824361072090d85c9824360c8e090d818a824360b3e090d8486829ae04ca0a6b8148829ae0dd20a6a85c9c126417270203024b424360a2a090d82b782436108a090d81c7824360a96090d82ba824360ae6090d82b8824360a36090d818a824360b3e090d835482436121a0b93816482e4e0eb20b9382a8829721387084504e1c0e3c1387051904e1c145c138706b104e1c1ab4138706eb04e1c0b5413870315035440696108a01a581c7806960a3201a5828b806960a2a01a5832a806960c4601a583588069605aa01a5837580696062a06a880d0c2fc40343084500d0c196403430b7300d0c15dc03430bf700d0c2fe403430b3f00d0c14540343056f00d0c0e3c0343054b00d0c2274034307e900d0c14840343051f00d0c2efc0343036100d0c0334034300c900d0c1f5c034309a700d0c1f6403430a9d00d0c21fc0343097100d0c2ba40343069500d0c17040343058500d0c1d540343037900d0c17140343051300d0c17240343061700d0c17e40343012f00d0c2a84034301a100d2c0694138701d904e1c270c17270b9305fdc2ea417f703cf05fdc022407990b9382e282e4e0b920b9383f482e4e0c960b9382e582e4e0b8e0b9382e182e4e0b7e0b9382dd82e4e130a0b9385c98260a17f30b3f05fcc145417f3056f05fcc211417f3038f05fcc152c17f3089d05fcc2fc417f302a505fcc14f417f3053b05fcc14e417f302a305fcc0a8417f3028b05fcc1fac17f30b9105fcc2efc17f30b6b03eb42fde108a0bf781c782fde071a0bf7828c82fde0a9e0bf7815982fde0c1a0bf781f982fde0a920bf783bf82fde0546057a85fac211417eb038d05fac0e3c17eb039105fac2fc417eb0b3f05fac15bc17eb051505fac152c17eb089d05fac2fd417ef035f05fbc096417ef0bd905fbc20e417ef0bbf05fbc033417ef0a0d05fbc031417ef0a4502e04283617e20a0d859f828360a320a0d828b828360a2a0a0d828d828360cca0a0d82d9828360ade0a0d8292828360a3e0a0d82de828360b720a0d8406828360b6e0a0d82fd8283601260a0d804c828360b6a0a0d82f98283610160a0d83f8828360a920a0d843f8283612e20a0d829c828360eaa0a0d82f8828360a620a0d81a682836141a0bf7856482fde0f1208008522c2114148b038f0522c0e34148b00e70522c1fa4148b05c50522c1724148b06170522c1f3c148b05f90522c1f94148b08630522c048c148b0b1b0522c07a414890bd9812c82f6604fa0bd885fac211417eb065905fac2fc417eb07e905fac192c17eb0b7305fac2fdc17e9) (ReplayFast.packedGroup 3 0x40d82e5810360b8e040d82e1810360b7e040d82dd81036081a04bd8184812f6130a04bd81da812f6102604bd81fd812f607d604bd8179812f616ca04bd81cb812f616fa04bd804c812f60f3204bd85df812f600e604bd80ff812f617c604bd82c2812f617b204bd844f812f607da04bd83b580fa205e70b3f0179c146405e705170179c145405e7051b0179c199405e70bf10179c211405e706590179c15dc05e70bf70179c0c2405e705f30179c16dc05e70b870179c15bc05e7038f0179c152c05e7089d0179c0fac05e703fb0179c0d1405e702f3025ec1fa4097b064b025ec172c097b05c7025ec170c097b05bf025ec16ec097b0265025ec0934097b04bd054bc1614152f01ff054bc2efc152f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x665025ec0e5c097b0b7d025ec0264097b000d025ec2efc097b0827025ec07fc097b0be3025ec0014097b0585025ec2f64097b089f025ec2444097b03ed025ec0fa4097b0a8d03c041036167e040d828a810360ade040d842281036071e040d85f8810360cb2040d82bb8103617ee040d82a581036113a040d81c68103601d6040d83f4810360c96) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5bf025ec16ec097b0985025ec02d4097b03fb025ec204c097b03b5025ec2114097b038d025ec0e3c097b00eb025ec2cfc097b0519025ec145c097b0515025ec146c097b) (ReplayFast.packedGroup 0 0x97b0bf1025ec1fa4097b064b025ec172c097b05c7025ec170c097b))))))
def a0 : List (Nat × Nat) := [(28,0x3f01c00c8060828c10004902080ec03801b), (208,0x3f01c00c806082b8146080024810407601c), (210,0x2000ff078834019a0c805802b81500a30500278130091), (377,0x1f80e10640304146091024810407601c), (388,0xfc07883841a80c8060828c13c09d), (518,0xfc064030414604902080ec03800c), (606,0x3f01820a304e024009204101d80b403800d), (955,0x3f01c00a304e020408201c), (1158,0x3f01c00c806082b814604e024810407601c), (1249,0x8003fc1e20d006682c015c0a30500278122088), (1286,0x18d01fc0fc06a03041600ac051813c09204101880b803801a), (1314,0x32e83f81f80e006a0338146080027812407c020), (1333,0x1fc0fc06a03041580a3048010406201c), (1380,0x34019a0c10580274122088), (1481,0x3f01c00ce051820409c041), (1516,0xff078830415e0a3), (1530,0x2b01500a304e010406201c), (1531,0x6a83041740a304f013008201c), (1532,0x7e03801a80c806082e4146041), (1534,0x78835019a0c1051827412208e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26502afc09740cf90489859f81226108a048981c681226071e04898158812260b2604898363812260ad20489818781226060a048981608122610f6048982b1812260ace0489844f812260682048981c18122605e6048981b08122616ce0489812c8122604ca0489812e81226052204898063812261072048982068122606be048985b7812260d3a0489818a812260c2e048985c9812260b92048982e2812260b82048982de8122610020489852381226101a0489845c81226014a0ace8187c0c4c061f053d0187c0d04061f05490187c2114061f05930187c1464061f05150187c1b5c061f06a50187c14bc061f06f30187c0bcc061f02650187c09740cf902f3818980bce0a7a02f381a080bce0a9202f3842280bce0b2602f382b980bce0ade02f385d880bce055e02f3835380bce0d0e02f3819980bce173208ac80cdc21140337038d00cdc0e3c0337003900cdc0ac403370b3f00cdc15d40337051b00cdc0d14033702f500cdc0914033707b100cdc0bcc033708f500cdc0c3c0337055f00cdc066c091305850244c14f409130313036b4066e108a019b81c78066e0072019b81c68066e0562019b82ba8066e0a36019b859f8066e05ea019b81228066e068a019b83d88066e05e6019b83b48066e1322019b832f8066e17e2019b80fc8066e177e019b81b08066e0336048985d68268a03370bf100cdc21140337038d00cdc0e3c0337003900cdc0ac40337057500cdc146c03370b3f00cdc0bd40337024500cdc0d14033707b100cdc197c033701f900cdc2efc033700c500cdc0d840337056f00cdc0e140337075500cdc0bcc0337037500cdc15240337059300cdc14940337051f00cdc066c091306fd0244c0b0c0913028b0244c12240ef702290298407e603fe01f980fc812d20dfb0385037ec2cfc0dfb0517037ec14640dfb0515037ec1fb40dfb0bbf037ec15ac0dfb0b99037ec2f840dfb037d037ec18840dfb0513037ec1bf40ef7009303bdc106c0ef70a5504bc41bf6086206fd852a810fa0c43043d0310c024c0849056b85b5820ea09130bf10244c2cfc0913086b0244c0f5c09130a6b0244c2f8c177d03d7813281ab205e705190179c2fc405e708450179c196405e7038d0179c0e3c05e702b10179c15d405e7051b0179c2cfc05e702f50179c091405e703450179c1ec405e7004d0179c197c05e703750179c152405e705930179c148405e7051f0179c256405e706fd0179c0c0c05e702c10179c0afc05e705290179c161405e706e500cdc066c05e701ff0179c07e40969019b859f8066e068a019b85f88066e0ae6019b82b78066e177e019b81b08066e018a019b83108066e0d4e019b81bd8066e0d0e019b81be8066e1732019b80a58066e0f9e019b830b8066e0b92019b82e28066e0b82019b82de8066e0b72019b84058066e0b6e019b804e8066e0b6a07f080a5c1f940297086300a5c144c029709cd00a5c07bc0b5d004d82b58183200730845001cc196400730bf1001cc2cfc0073038f001cc1464007300390026c0fc4009b05490026c01340297030900a5c09140297054f00a5c18340efd004d83fe801360b92004d830b801360a92004d828b801360a32004d828a801360fda004d85f8801360a36004d84d780136016a004d82438013609da004d859f80136108a004d81c6801360fd2004d823f80136081a004d80268052e177e014b81b08052e0192014b80488052e17b2014b82448052e0296019b80db8066e0342019b85cc8066e085e019b80498066e0832019b843f8066e12e2019b82c28066e07ae019b80988066e12aa019b85148066e09fe019b809a8066e033607e280d0c0d84034307e900d0c192c034305cb00d0c176c034305c100d0c16f40343084500d0c0e3c0343056f00d0c1454034303a300d0c2dac0343009900d0c0a2c0343080d00d0c15ec0343089d02a5402460fd200918325802460b96009182ed802460b82009182de802460b72009182db802460b6a0091822380246153a0091804880686173207f0801cc211400730659001cc2fc400730b3f001cc146400730517001cc14540073051b001cc1994007305b3001cc0e3c0073038d001cc15bc00730577001cc2fdc0073054b001cc2274007302f3001cc0c240073003900d0c2f54034301a103bdc031c0ef700cf03bdc1fac0ef7083903bdc227c0ef7091103bdc2f640ef7090d03bdc0d7c0ef7040d03bdc185c0ef705c903bdc17140ef705c103bdc16f40ef705b903bdc12f40ef7002702fd412f60b7a04bd8405812f6101a04bd8400812f6161e04bd807e82a32081b07e90206c1f3c081b05f90206c080c0fc9035f822880d7e0406044a80d0c00e403430b3f00d0c2fc40343084500d0c19640343057700d0c2fdc034302f300d0c0c240343051500d0c15bc0343038f00d0c152c0343089d00d0c2efc034301a101afc2f6414d5003985f8800e6108a0039832c800e60aee003985fb800e6167e00398179800e60612003985fc800e60a920039828a800e60ade003981c7800e60a960039844e800e60a4a0039828f800e60a3200398132800e6171e003985fe800e6159200398592800e60ef600398420800e610fe00398574800e60b0a003983aa800e60fd6003981bc800e60a62003980d0800e60072035f81a680d7e06be040d85ec810360ea6040d825e81036081a040a825ec2fc4097b0bbf025ec0314097b0a0d025ec29140b81040d842281036071e040d81c68103601ce040d83f4810360932040d824b810361012040d81ed810360a26040d84d481036128e0a7e8179c103405e70b3f0179c145405e7056f0179c211405e7038f0179c2fc405e706590179c15dc05e70bf70179c152c05e7089d0179c1fa405e7064b0179c172c05e705c70179c170c05e705bf0179c16ec05e705190179c145c05e7051b0179c199405e709850179c17cc05e703eb0179c02d405e705b70179c16e405e705bd0179c170405e704bd0179c0bcc152f0831054bc1ddc152f01a1054bc2f64152f0753054bc291407e9) (ReplayFast.packedGroup 4 0x179c2cfc05e703130179c227c05e7053d0179c0d0405e705490179c211405e7038d0179c0e3c05e702b10179c164c05e70bf10179c146405e705170179c145405e7051b0179c199405e705b30179c15cc05e7056f0179c2ec405e702af0179c1a9c05e702f30244c1a1c091303670244c1b5c09130b990244c0dbc091303050244c22b409130b6f0244c2f64091303150244c20ec09130bbf0244c10340913035f0244c2e4c091306170244c1f14091305c90244c29e409130ac50244c1714091308070244c1704091305bd0244c2004091305b90244c202c091305b70244c17ec091305b50244c17c4091306130244c28ec09130a1703f840c3e167e030f818980c3e113e030f829e80c3e0682030f82a480c3e108a030f81c680c3e071e030f815880c3e0b26030f85f880c3e0a32030f828b80c3e0a2a030f828d80c3e0cca030f82d980c3e0ae6030f82b780c3e0d8e030f82b480c3e061e048981b781226060a048982448158e0e02056382978158e0de6056382af8158e1762056381578158e0d4e056383438158e06ce056385cc8158e115a056385b78158e17b20563818a8158e1076056385df8158e081a056381af8158e17260563830b8158e0f8a056382e48158e14f2056385628158e0b8a056384038158e0b82056382de8158e1002056382dc8158e1016056382db8158e0bf6056382da8158e0be2056383098158e14760563850b81fc20abf051902afc14540abf))
def a1 : List (Nat × Nat) := [(28,0x3f01900c1051810407601c), (38,0xdf05d027813608a), (72,0x78832015c0a304e8120082031), (165,0x1d041fc0fc05182000f206e036017807c03b), (205,0x7e03841820a304e810407601c), (208,0x3c41900c105e02bc14609e0480120082031), (252,0x1fc0fc05182040f2041), (377,0x3f01f20e006803241820b0051828013a041), (391,0x7e03e41c00dd06803241820a3050027408203b), (431,0x3f01c00ae051820408202e), (491,0x3c41a00c10500244118088), (518,0xdda0fc070028c102041), (606,0x63405b02b81580a8024811407c03b01c00c005e00e), (687,0x1e20cc06082c414608d), (693,0x5f02c01500a304f0240082031), (784,0x3f01580a805181f0082031)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8260800360a36000d828c800360a2e000d828a800360016000d83ce8003612a2000d803380036001a02bb83368178204ef0525013bc148c04ef0519013bc0fbc04ef0543013bc09d404ef0b71013bc1d6c04dd022585f1808960716022585f880896167e0225842280896071e022581c6808960a4a02258291808960a92022580508089604ea0225813780896044a027780ce809de056202778159809de12de027780ff821e2044b03530112c0e2c044b06610112c2cfc044b019b0112c1524044b0be30112c2f64044b00c70112c2fc4044b05190112c145c044b05150112c146c044b06650112c16cc044b08450112c1034044b07eb0112c0d7c044b06170112c1f14044b053d0112c2dbc044b05c90112c29e4044b02af0112c1714044b0225013bc170404ef086b013bc16f404ef0801013bc203404ef05b9013bc202c04ef05b7013bc17ec04ef05b5013bc17c404ef07f1013bc28ec04ef07af013bc019c13cd019d842280676071e019d82ba806760a36019d818480676048a019d82bf806760cbe07b08050c0e2c01430bf10050c2cfc014308450050c0e3c014307e90050c192c014305750050c146c014304710050c200c014302030050c29dc0143046b0050c0c24014302450050c15fc0143065f03d8402760072009d85f880276167e009d81b0802760142009d80cd802761076009d805a802760742009d804e810520337054900cdc21140337038f00cdc268c0337087f00cdc14fc033707bf00cdc15ec0af900b5813982daa014b03610052c1f5c014b0bcd0052c09cc16d500a183f4802860c9600a182e5802860b8e00a182e1802860b7e00a1828c802860a2e00a1828a802860a3600a18332802860be600a181f780286072e00a182db802860a8600a1804c8028617ae0604801cc2fc400730b3f001cc1fa40073064b001cc172c007305c7001cc170c007305bf001cc146400730517001cc14540073051b001cc1994007300a1001cc17cc007305b7001cc029400730397001cc00e4016b0bbf005ac0264016b0605005ac151c17ad00398050800e60a2a0039828c800e6108a0039801c802d60b2600b58052802d60c6e00b581fd802d6071a00b581c7802d6056200b5859f802d60ae600b582b7802d60a4600b5828f802d6071600b583bb802d617c600b580ff802d605ea00b582c2802d6177200b58153802d6053a00b58313802d60d0e0bb08052c0284014b03fb0052c2114014b038d0052c0e3c014b00390052c0ac4014b0bf10052c0294016b0bbf005ac0e2c016b0777005ac07fc016b0bbb02c240296167e00a5813280296007200a585d6802960a3200a5828b802960a2a00a5828d802960cca00a58050802960be600a582db802960b7200a582de802960b8200a582e2802960b9200a585f8802960fd200a58325802960b9600a582e3802960b8600a582df802960b7600a584c280296016a00a581fd80296108a00a581c680296071e00a581588029606d200a5806680296019e00a585f48029617b200a583a98029607ea00a5858d80296033a00a580ef8029603c200a580f4802960a2600a585db802960b0a00a581a282eea014300390050c0da401430bf10050c2cfc0143019b0050c0284014b05850052c1fac014b0bbf0052c0d84014b00c50052c029404ef0b99013bc2eb404ef09a7013bc188404ef0bd9013bc1d4c04ef0513013bc067404ef05c1013bc16f404ef080b013bc024c1019019d83f4806760c96019d8422806760b8a019d846c806761636019d82e48067603de019d830b80676124e019d843181f3a014b0bf10052c066c014b00390052c0284014b07eb0052c2efc014b00cd0052c0314014b03610052c15bc014b08450052c0e34014b038f0052c0ac4014b07550052c1efc014b05850052c1524014b05930052c0da4014b04ed0052c1964014b0b3f0052c1fa4014b064b0052c148c014b051f0052c268c014b083b0052c20dc014b056b0052c2f64014b02770052c1a0c014b028b0052c0dec014b00a500cec144c033b0be500cec1714033b0a8f00cec2364033b05c900cec185c033b07cf00cec17e4033b086300cec04f4033b01b700cec2374033b0acb00cec2554033b019d01e84029606c200a581d780296013a0b348050c21140143038d0050c0e3c014302b10050c196401430bf10050c2cfc014305190050c145c014305150050c146c014306650050c16cc0143056f0050c0d040143053d0050c227c014303130050c0294014306470050c2e3c014302bd0050c0aec014308350050c2f54014308ad0050c2dbc014306790050c1b5c01430bd90050c0e0c01430b730050c20ec01430bbf0050c10340143035f0050c2e4c014306170050c1f14014305c90050c29e401430ac50050c1714014308070050c1704014305bd0050c200401430a470050c16e401430acf0050c16dc014305fb0050c028405e705b50179c17c405e70a3b05d540296167e00a5818980296113e00a581a080296108a00a581c680296071e00a581588029617e200a5828c802960a2e00a5828a802960a3600a58332802960b6600a5805280bce06b202f3815380bce048202f3811f80bce052602f3835380bce115a02f385b580bce16de02f385bf80bce0ad602f381be80bce062a02f385df80bce172602f3820680bce06be02f3830b80bce0f8a02f382e480bce14f202f3856280bce0b8a02f3840380bce0b8202f382de80bce100202f3852380bce0b7202f382db80bce0bf602f382da80bce0be202f3830980bce147602f38014828aa014b0b3f0052c0c4c014b089f0052c14f4014b03410052c2114014b05930052c1964014b05730052c15bc014b030f0052c0bcc014b03610052c2d9c014b02590052c0994014b025d0052c157c014b00cb0052c031c014b08390052c1034014b035f0052c2dbc014b06870052c195c014b06170052c1af4014b07010052c1724014b03150052c0e0c014b05c50052c2e4c014b05c10052c2a1c014b08010052c291c014b07a50052c0294159d) (ReplayFast.packedGroup 3 0x9d812681d1a001b00390006c2fc4001b0b3f0006c1464001b05170006c1454001b051b0006c1994001b05b30006c2114001b038f0006c15d4001b05250006c148c001b0bd50006c0274001b0bbf0006c0e2c001b00d10006c031c001b0be30006c2f64001b02770006c1524001b00a10006c0894001b02750006c0984001b025d0006c0a84001b0b710006c09bc001b057b0006c0d4c001b05530006c0674001b040d0006c1fac001b035f0006c185c001b07c50006c2dbc001b03230006c1724001b0a790006c1714001b05c10006c16f4001b08010006c291c001b05b90006c202c001b080d0006c16dc001b05fb0006c16d4001b07f10006c28ec001b000d015dc1ff405770313015dc0bf40dad))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d82ba802760ae6009d82b7802760a36009d841c8027603f2009d81bb802760b0a009d84b7802761232009d8184802760d0e009c8112c00e4044b0bf10112c0fec044b02770112c07dc07f9009d859f8027605ee009d842280276071a009d81c7802760562009d81c58027604ca009d85d8802760d56009d82c2802760fd6009d815f8027603f2) (ReplayFast.packedGroup 0 0x2760482009d859f802761732009d82a4802760716009d81328027617e2))))
def a2 : List (Nat × Nat) := [(6,0x1f80c1051824008201c), (28,0x1f80c1051810407601c), (78,0x7f03f01820a304e8244102041), (80,0xff07e03041740a304e820408203a), (82,0x6082b014609e0480104074031), (90,0x3041760b0057828c13c090), (205,0x7e03c41820b0054828c13a090), (206,0x2000ff07e03c41c20d4060828c13c09d), (274,0x3f01820a304e020408201c), (315,0x7f830414609e04e010407401c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5190150c1454054307ed0150c144c054302a1015dc0aec057b0093015ec1054057b03ff015ec25e4057b01b7047640aee085602bb85e7810ca055f0b8f0157c0994055f0be10157c0abc0577025105c640a96167e02a585c780a9604ca02a5800680a9606aa02a5842280a96071e02a582b980a960ade02a5829180a960a4202a5828a80a96054a02bb829c80aee054602bb814580aee052a02bb84d380aee0d8202bb82c980aee0c4a02bb834380aee07ae02bb816181aaa0543000d0150c2cfc054308450150c0504054301430150c0894054305390150c0a54054303690150c164c054308590150c024c0861022582b7808960eaa0225859f80896171e0225813280896001a022581aa8089600720225842380896134e0225812380896044a02a1804980a86086a02a181a280a860b3a02a185f080a8604a20b8c814ac0994052b02a5014ac14ec052b0539014ac0a8c1721022582b7808960eaa022585c78089604ca0225801c80896108e0225820f80896048e022581a2808960b3a022585c68089604a20be0804cc003401330355004cc2fc401330b3f004cc21140133038f004cc15bc01330525004cc14840133051f004cc2f5c013308ad004cc2f8c01330585004cc2efc01330361004cc1f5c01330837004cc2dac013309a3004cc14fc01330695004cc2a6c01330293004cc0a540133057b004cc068401330755004cc14c40133034d004cc087c013302a1004cc2db401330225004cc026405770373015dc0504057703a7015dc15fc0d6d02a181d780a860132043c8112c1f5c044b00a50112c0d84044b082f0112c1fa4044b064b0112c172c044b05c70112c170c044b05bf0112c16ec044b05130112c2db4044b00990112c2624044b03b10112c06dc11d9009180068024606aa009185f880246167e009182a180246044a0091813a8024604e60091804880a8617c602a185eb80a860fae0bbe8048c150c012308450048c0e3c01230bf10048c0034012303550048c08940123028b0048c15ec012302730048c09d4012302930048c2dec01230b3f0048c1464012305170048c1454012302650048c00e4012300910150c2e3c054308390150c07e4054303770150c161405430bbb0150c2e6c05430af10150c1954054306eb0358408960a8602258422808960cb202258292808960a460225828c8089616e2022583ad809ba01230bf10048c2efc012300cd0048c2cfc012302650048c150c01230b7b0048c2114012306590048c0034012304f30048c0d540123038f0048c1fa4012305710048c15bc012305230048c147c012305150048c2294012308490048c0a4c0123028b0048c09cc0123057b0048c00e4012309a70048c2274012306830048c189c0123054b0048c0dec012303490048c0da4012300910112c2eec044b03130112c0274044b0be70112c211c044b04bf0112c0e04044b00a10112c0dc4044b05510112c1d8c044b06d70112c0dbc044b01dd0112c06d4044b03870112c2c54044b03530112c1c1c044b003d0112c0554044b01c30112c266c044b09bb0112c1864044b08d30112c050c11ad01dd828b807760a3201dd828a807760fda01dd859a80776011a098080dac1cdc036b01c300dac1cf4036b070500dac050c091500a18422802860cb200a182b9802860a3200a183ad802860eba0b14804ec2e14013b03050352402460a3e00918291802460a860091859f8024604ca009185f880246177e0091813980246001a009181aa8024605160091801c80246134e00918313802460692009183418024606f60091828a802460ade0091842280246071e009182bd80246113a009182a580246171e0091814980246019a009185bd8024609e6009182ba802460a4a0091828d802460a320091828b802460b0a009183aa80246171a00918423802460a620091837580246069a009185198024617d6009180468024608a20091822580246028200918289802460e7a009180e18186200730845001cc0e3c0073057b001cc15bc0073087f001cc25c40073075504234003617e2000d859f80036108a000d81c7800360ade000d801c80036001a0091813280246013a009185df80246014200918048806d607de01b582a1806d6109201b58145806d604e601b582bd806d617d201b5843f806d612e201b583aa8211a012301b50048c2dec012101b5859f806d6001a01b585cc806d617e201b5801c806d6013a01b585df806d6014201b58064806d6019a01b58062806d604ca01b583f4806d60c9601b582e5806d60b8e01b5828c806d60a2e01b5828a806d60a3601b58332806d6108a01b582b7806d60a4201b5828f806d608e201b58401806d60bfe01b58215806d614ee01b582de806d6153a01b58049806d60b7201b583a9806d6082a01b582db806d6163601b5843f806d612e201b585d6806d60a7201b5834a806d60be201b580ee806d60eaa01b585d4811920123000d0048c090401230b3f0048c2e64012305490048c2fc4012300390048c027401230bbf0048c0284012300cd0048c2e7c012302650048c21140123038f0048c0e34012307e90048c192c012305750048c15bc012305210048c147c012305190048c145c012308750048c0a2c012302730048c15ec012309a70048c1f6401230a9d0048c2e3c01230a7d0048c21fc01230bad0048c170401230b8d0048c2824012309f10048c16140123009100dac1714036b0a8f00dac1bac036b05c900dac185c036b07dd00dac1f3c036b05f900dac218c036b013500dac2e24036b09b100dac06d4044b061f0112c07540b5500a18132802860fd200a18325802860b9600a182e380286067600a185ec8028604ee00a185cc80286134e00a1854e802860a7200a182ff8028604ea0916804ec2cfc013b000d004ec0994013b0039004ec2fc4013b0845004ec0e3c013b038d004ec0e2c013b0225004ec1524013b009d0050c0284054302750150c245c054305290150c14f4054305850150c1fac054301ff0150c0674054309030150c0ac410f1) (ReplayFast.packedGroup 3 0x2a183f680a860a3602a1842c80a86082a02a1840580a8607fe02a1830180a86076e02a184bc80a86083a02a1807580a8601ce02a182de80a86006602a182db80a86166202a182e080a860b6a02a1858d80a860f7a02a180f081c72044b0bf10112c2efc044b0b3f0112c0264044b02650112c0034044b03550112c0e14044b02a50112c00e4044b06210112c147c044b056f0112c0e14044b07550112c1494044b00990112c2fc4044b0bbf0112c0a94044b05310112c0d34044b0b3f0112c0034044b03550112c0994044b00390112c269c044b08470112c091c044b02af0112c2dd4044b08450112c2e3c044b0ba50112c164c044b07530112c0894054303770150c0334054300910150c145c0543))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x80d0152c1004054b06050152c0ee4054b042b0152c10bc054b043f0152c10cc054b05bd0152c00cc054b05b70152c03ac054b00e70152c2cc4054b05c10152c16d4054b0b1b0152c1ef4054b01e1038e40a8606d602a183f480a860c9602a182e580a860b8e02a182e180a860b7e02a1842280a86071e02a181c680a860a2e02a1828c80a860a2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64b0150c172c054305c70150c170c054305bf0150c21140543038f0150c0e340543056f0150c146c054305190150c145c054305150150c152c054302a10152c024c054b) (ReplayFast.packedGroup 0 0x150c0334054300c50150c1fa40543))))))
def a3 : List (Nat × Nat) := [(6,0xfc060828c08201c), (28,0xfc07882f01700b0054828c138091), (72,0xfc06082ec146041), (76,0x3f81f80c105e028c120041), (78,0x8003e41d00c905c0280132091), (80,0x7f03f01b40c105d828c13c09c), (218,0xe0066028c10007d03d01d00d803c010007402800c), (238,0xfc06602e01600ae05181f0082031), (274,0x1fc0fc06a03041780ac05182000f2041), (330,0xf807883501900c105c828c122041), (336,0x2000fe07c835019c0c806082e81580a8051827812208003e810406201d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb844f80a82012705150049c15bc012708450049c0e3c0127054b0049c0dac01270b3f0049c2e3c01270bf10049c0034012700910049c0264012705270049c151c0127029b0049c0a24012700670049c2efc012700c70049c1f3c012707e50049c03140127029f0049c0a740127052d0049c15c4012705850049c032c012709710049c1a3401270be10049c1aac0127037d0049c0dec012701cd0049c1704012705bd0049c20340127009304054073610c601cd83f2807360fd201cd832580736108a01cd82e280736151e01cd846c80736163601cd84788073603da01cd80a580736131601cd83c481152019705850065c14540197056f0065c21140197038f0065c152c0197036b0065c031c019707cf0065c218c019700c90065c0334019700c50065c13cc019707e90065c192c019705210065c147c01970b910065c0d7401970ae90065c1a54019703790065c0d1c019700cb00e6c2364039b0b1b00e6c077c039b01ed00e6c07bc039b0b7700e6c2a84039b098b00e6c04cc07a100cb80648032e019a00cb80628032e0a3200cb828b8032e0a2a00cb828d8032e0cca00cb82d98032e0a4600cb82908032e0b8200cb84018032e0b7a00cb854e8032e0b7200cb83608032e0b6e00cb82fd8032e069600cb82f88032e006600cb825f8032e055e00cb838a8032e0082070a8063c0334018f00c50063c1464018f05170063c1454018f051b0063c1994018f05b30063c2114018f05230063c1484018f051f0063c185c018f05c90063c2b14018f0ae30063c1714018f08070063c1704018f08030063c16f4018f0a9d0063c16e4018f080d0063c2dac018f07530063c1b04018f05b70063c17ec018f00930063c2024018f034b0063c202c018f06130063c24cc018f087f0063c25c4018f0bad0063c1a54018f00410063c1614018f05f10063c1ff4018f03470063c04cc0ee50067804c8019e053e0067814e8019e0536006782938019e0122006780068019e06aa006785f88019e167e0067828c8019e0a2e0067828a8019e0a36006783328019e0b66006784228019e071e006782b78019e0196006780688019e018e006780678019e17c60067841c8019e03f2006781bb8019e05f2006782c28019e0386006783e78019e0c2e006783e28019e0b920067853c8019e158a006782e28019e0b82006784018019e0b7a006782dc8019e15c6006784038019e0b6e006782fd8019e15e2006785dd8019e1736006782da8019e0066006784048019e0a96006783098019e0f7a006785ce8019e00ce071c80e1c1f94038701f7043140266001a009981aa8026617e20099859f80266108a009981c7802660ade0099828c802660a2e0099828a80266013201c381328070e038601cd81c580736107201cd80fc8073606ee01cd817c80736049a01cd82c28073612de01cd8578807360a7a01cd844f80736177601cd85cd80736150601cd82a5807360c4601cd832a8073605aa01cd8358807360c2201cd812881baa03870b3f00e1c02640387026500e1c02440387000d00e1c13cc03870bf100e1c21140387038f00e1c1fa40387064b00e1c15bc0387052300e1c14840387051f00e1c145403870bbf00e1c0314038700cd00e1c08940387089d00e1c1a0c0387062700e1c0dec0387034900e1c0a940387054b00e1c29f40387036900e1c0a2c038705c500e1c2364038705c900e1c185c038707cf00e1c1f940387086300e1c050c038702bb00e1c2c6c0387075300e1c0734038701c3015ec20cc057b0415015ec0234088501cd80a18073609e601cd81aa80736152201cd838280736174601cd826380736097e01cd80e680af6166602bd804680af6088602bd80198100a057701df015dc07bc1745028b859f80a2e0132028b813280a2e0a42028b82b780a2e044a028b844e80a2e108a028b81c780a2e0a3e028b85f880a2e001a028b827980a2e0122028b85df80a2e019a028b829180a2e0d06028b81bd80a2e0c4e028b81a480a2e054a028b853e80a2e0a2a028b82a580a2e171e028b806280a2e0ae6028b83b080a2e06aa028b828c80a2e0ebe028b828b80a2e0a36028b833280a2e0b66028b829280a2e0b82028b840180a2e0b7a028b82dc80a2e1016028b82fd80a2e011a028b801980a2e0ffe028b83a980a2e0b46028b814580aee057602bd812380af6164602bd81a580af6057a02f3802180bce0e0e02f381a680bce0a6202f385c2815f2057b0515015ec15bc057b0845015ec0e3c057b054b015ec081c057b0247015ec15d4057b051b015ec1c74057b0715015ec0dd4057b034f015ec1db4057b0787015ec1b14057b02ff015ec1b4c0aa502bb83a980aee006602bb82de80aee0b7202bb82db80aee06d202bb81aa80aee0a3202bb828b80aee0a2a02bb828d80aee0cca02bb842280aee108e02bb82f880aee0afa02bb83dd80aee068202bb85dd80aee008602bb80e180aee055e02bb82cb80aee14f602bb824c80aee092e02bb84628126a055f08450157c1494055f05210157c0d3c055f00290157c1ea41001028b82de80a2e0b72028b82db80a2e09e6028b828c80a2e0a2e028b828a80a2e0a36028b833280a2e0a46028b829080a2e0a66028b829d80a2e051602af840080abe0be202af836080abe0f7602af801480abe069602af802181c52054b08450152c0e3c054b038d0152c1fa4054b064b0152c0ac4054b0a770152c2b8c054b057b0152c25bc054b08810152c21e4054b08030152c185c054b053b0152c00cc054b05130152c1f3c054b0bc90152c218c054b01c304e64089617e2022585df80896108a022581c780896071a022583f4808960c960225811280a96056202a5815980a9614ee02a582bd80a960b8202a5829c80a960b7a02a5844180a960126080c8112c2fc4044b0bbf0112c2cfc044b00990112c0994044b00910112c0034044b08450112c15cc044b056f0112c2e3c044b02250152c1614054b03410152c227c054b09a70152c1884054b07530152c0a84054b05930152c1a1c1761) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x56f0033c145400cf00990033c149c00cf05470033c0a6c00cf02890033c0a7400cf029f0033c019c01270bbf0049c0324012700c70049c1f3c012707e50049c218c012700c50049c024c019707530065c2a74019709a70065c1704019705ff0065c21fc019709710065c2eb401970ae90065c171401970a770065c2a3c019705db0065c16140197054b0065c0de4019705c90065c1794019700cb00e2c0764038b098b00e2c2a84038b078900e2c04cc07a100cb82898032e0e7e00cb83be8032e0bd200cb80a08032e0ee205f88062c2dac0fad0093859f8024e17e2009380068024e01220093804c8024e0a4e009382a38024e0536009381448024e00ce009385df8024e018e009383e78024e10c6009383f28024e019a009380628024e053e0093814e8024e108a009381c78024e071a009383f48024e0c96009380498032e056200cb81598032e0aae00cb82aa8032e14ee00cb84408032e0ce600cb82e08032e100600cb80198032e112e00cb854e8032e170200cb80218032e038a05a88049c02640127029f0049c0a740127029b0049c151c0127000d0049c0d5401270b3f0049c21140127038f0049c15cc0127056f0049c1464012705150049c2e3c012700930065c164c019706870065c1a04019706ab0065c0b0c07ad0093859f8024e17e2009380068024e01220093804c8024e0a4e009382a38024e0536009381448024e00ce009385df8024e018e009383e78024e0fca0093814f8024e0126) (ReplayFast.packedGroup 1 0xcf00910033c003400cf0bf10033c2cfc00cf07e90033c192c00cf05cb0033c171c00cf08450033c0e3c00cf))))
def a4 : List (Nat × Nat) := [(51,0xfe07e0304146041), (99,0x6ec078830417c0ba05c02c01580a304f010406201d), (225,0xe820fe07e028c102041), (343,0x18d01820af051807c032017), (349,0x17f04001f40d804d01e008003a00c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb821e8032e08e200cb85758032e002200cb801982fca01930bf10064c2cfc019300670064c2f64019300990064c227c019309a70064c2efc019309110064c145c019305190064c024c019306eb0064c2fbc0193033b0064c02440193000d0064c13cc019303550064c21140193038f0064c1454019302650064c2e3c019306af0064c2ee4019303490064c1a04019302d50064c1034019306ab0064c185c019303790064c1724019305c50064c170401930a870064c16f401930a470064c2034019309450405402660a2e009985f8802660a320099859f8026600ce009985ec80266012600998375802660676009980068026606aa0099842280266071e009982b7802660a2a0099812e80266113a009982a38026617ae0099804c80326171e00c982a580326019200cb829e8032e110a00cb81898032e019600cf85418033e14b200cf819981b5a0197000d0065c0d5401970bf10065c211401970b3f0065c151c01970bd70065c0264019705150065c15bc0197089d0065c0e3c0197054b0065c019c0197033b0065c032401970bbb0065c20c4019703130065c14f401970b8f0065c147c019705230065c0974019706270065c024c019700910065c2f6401970b730065c1464019705170065c146c019706650065c16cc019705750065c091c019702150065c032c019f036f0067c0bf4019f05530067c0dc4019f01c50067c033c039b0bbf00e6c1034039b035f00e6c185c039b05c900e6c2b14039b05c500e6c2064039b05c100e6c16f4039b05b900e6c16dc039b05fb00e6c17c4039b002705374033e038a00cf82ba8033e0a3600cf804c8033e019200cf828a8033e0ade00cf859f8033e113a00cf84228033e071e00cf82a58033e00ce00cf819d8033e012600cf82a38033e001a00cf81aa8033e17ae00cf85c78033e0a7a00cf81898033e0a3e00cf82918033e04ba00cf83138033e042a00cf80658033e05fa00cf82a98033e06de00cf81238033e108e00cf81c08033e177600cf83628033e17e200cf84188033e122200cf82908033e14fa00cf81a48033e0d0600cf81bd8033e0ae600cf828c8033e0b4600cf80488033e17b200cf85b98033e0ebe00cf82798033e019e01cd85f38073603ba01cd825f80736036a01cd81c3807360da601cd81ba80736039a021383e88100a039b01cd0109c009c0427008d0109c29c4042700290209407360fd201cd8325807360b9601cd82e3807360b8601cd8221807360c52081680e2c15d4038b051b00e2c0264038b00c900e2c1454038b056f00e2c2cfc038b089d00e2c2114038b038f00e2c152c038b006700e2c0cec038b009300e2c151c038b000d00e2c0d54038b0bd700e2c2e3c038b053d00e2c0c4c038b051f00e2c148c038b025d00e2c189c038b021500e2c032c038b02fd00e2c154c038b037100e2c091c038b084700e2c0e04038b029300e2c2fc4038b0bbb00e2c20c4038b052100e2c29f4038b009100e2c2f64038b0b7300e2c1fa4038b064b00e2c102c038b049900e2c1074038b07b900e2c2e4c038b008d05ca4032e0ae200cb828b8032e0d6a00cb836b8032e064605788064c2cfc019305470064c0034019303550064c2f5c019300990064c2e3c0193025d0064c145c01930bf10064c1464019300670064c2f64019300930064c1bac0193033b0064c15bc019307550064c032401970b8d0065c091c108d00c982c280326167e00c9812e803260a4200c982b780326113a00c9842280326071e00c982a380326001a00c981aa8032617ae00c9828f80326013200c9853e803260a2a00c982a580326171e00c98291803260c4e00c981a4803260d0600c981bd803260a2e00c985f8803260a3200c980338032617b200c98049803260dd600c980488032616e600c985f780326067600c98279803260a7600c981518032617da00c9852c81d1a0133051f004cc148c01330547004cc2cfc0133025d004cc189c01330349004cc1a0c0133037b004cc003401330355004cc2f5c0133089d004cc2fc401330091004cc019c01330bd9004cc2dcc01330bef004cc0cec013304f3004cc21140133038f004cc155c01330555004cc15ec0133096f004cc14f40133053b004cc14e4013302a3004cc19cc17d90093859f8024e00ce0093819d8024e001a009381aa8024e108a009381c78024e071a009382b88024e0ade0093818a8024e01260099812e802660a8e009985eb8026605e20099835380266013200c98158803260af600c9829e803260a72068c804cc019c01330b3f004cc0c540133033b004cc024c0133025d004cc151c0133000d004cc0d5401330bd7004cc0bc4013306a7004cc147c01330523004cc189c01330349004cc1a0c0133037b004cc227401330845004cc0e340133038f004cc0e4401330bf1004cc024401330bd9004cc2dcc01330bef004cc13cc01330575004cc15cc0133056f004cc14840133051b004cc145c01330515004cc167c01330b8b004cc152c01330a7d004cc1614013302c3004cc0afc013302b7004cc28dc013302e7004cc0bac01330bed004cc084c01330645004cc14ec01330787004cc28fc01330551004cc09e40ead009380338024e167e0093818a8024e108a009381c68024e071e009381c88024e17b20093819d8024e0122009385f88024e0aea009382b98024e0ade0093828d8024e0a320093828b8024e0a2a00938049802660fae0099837480266177e00998062802660c8e009982cf80266013200c98148803260d3a00c9853181d62018b0b3f0062c2114018b038f0062c2b8c018b07850062c10340c2d0099818a80266108a009981c7802660aea009982b7802660a360099828a802660c8e009982cf8026617be0099835480266059202e88049c0c540127033b0049c21140127038f0049c0e34012705750049c15cc012705710049c15bc0127051b0049c0994012702f10049c1aa4012706870049c164c012702b30049c0b240127059f0049c2974012702eb0049c1544012705610049c1d640da1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa384228028e071e00a381c68028e0fd200a383258028e113e00a384888028e019200a381588028e056600a382aa8028e0ab200a3853b8028e12ce00a3833b8028e110600a3836c8028e0b8200a384018028e06f200a381c18028e0b7a00a385238028e100200a385678028e101a00a380518266201930b3f0064c019c0193033b0064c21140193038f0064c0324019f00cb0067c15fc177100cb85f88032e167e00cb80338032e17b200cb804c8032e113e00cb84d38032e177e00cb80688032e122200cb80498032e012200cb85b98032e17de00cb80068032e09e600cb81aa8032e0a2e00cb828c8032e0a2a00cb83f68032e0a3600cb85ee8032e172600cb81af8032e0fca00cb81d78032e136a) (ReplayFast.packedGroup 2 0x19300990064c2cfc019300670064c2f6401930bf10064c21140193038f0064c0e34019307e90064c192c019302b10064c0acc01930a770064c21e4019305c10064c07fc01930a9d05df4028e013200a385f88028e012200a3859f8028e00ce00a385ec8028e16e600a385f78028e0676))))
def a5 : List (Nat × Nat) := [(73,0xfc0678304146041), (76,0xfc06082b4146041), (81,0x3f01f20c105c028c140041), (98,0x3fc1f80d5067828c102041), (100,0x1f80d5060828c0f2041), (101,0x3f01f20e0060828c120041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cb0014c171c005305c30014c145c005305190014c1454005307ed0014c009c005300290049c0d9c01270aa90049c02e4012700bd0049c214412fd002785cb8009e004e03ba8014c00340053088d0014c2e7c005304e10014c2cfc005308450014c174c005307530014c019c005309a70014c0364005300e50014c038c005300e10014c037c005300db0014c0374005305190014c145c005305150014c146c005306650014c0244005305b90014c16dc005305f10014c17cc005305b50014c0cfc005305cf0014c0e3c005305730014c2e9c005300350014c1704005307ff0014c2d3c005303150014c1e140053030b0014c00a4012708010049c14dc012709cf0049c2144012703250049c1544012702810049c1d640da100358422800d6001a003582e7800d61276003583f4800d60c96003582e2800d614ee0035855b800d6151e003582e4800d6100e003583f1800d615e60035801a8024e0276098c8048c1384012308450048c173c012307e90048c192c012305cb0048c171c012305c30048c16f4012306070048c1704012300b90048c009c012305c50048c2b0401230b4b0048c0364012305c90048c0394012307130048c1ccc0123006b0048c017c15bd008184d380206108a008182e7802060fd200818325802060b96008182e3802060b86008182df80206101a00818200802060c0a008181dc80206079a00818213802060fee008182de802060b6e008185cb8020609c60081805c802060b82008182da8020601b20081855b80206169600818072802060e260081839980206169a0081802f8020600de0b1c8033c098c10fd0029805b800a609b600298006800a6111a0029859f800a6108a002982e9800a60ea6002982e7800a6071a0029828c800a60a2e0029828a800a60a3600298332800a60fd2002982de800a60ffe002982dc800a6101a00298013800a60b6e002982f9800a60be20029825f800a6132a002980148019e0f360067849d8019e13820067827e8019e0e8a006783858019e0a06006784038019e0fc60067846b8019e096e006784e482bca001b0b3f0006c2114001b038f0006c1fa4001b064b0006c15d4001b05730006c146c001b0bf10006c003400cf03550033c024400cf00670040c0cec01030bd90040c2dcc010300930040c0264010300a30040c0d64010302a70040c0a8c010302930040c0a740103057b0040c031c0103089f0040c2444010309a70040c0204019b024d0066c197c019b024b0066c2a14019b08470066c154c019b0bdb0066c0df4019b001f0066c11a4019b04990066c10cc019b041d0066c1ee4019b03db0066c116c019b04bf05094007e0196001f800f80336074200cd821580336082a00cd82218033607a600cd851a81152019705170065c1464019705150065c1fb4019704010065c100c019703ff0065c0e64019704050065c28d4130d001f80658007e072a001f81e78007e0796001f81e68007e003e00cd800882b42019707e90065c192c019708450065c12fc019700c90065c170401970bd10065c05340197002b0065c2ad4019705910065c198c019700110214403260b7a00c983ff80326100200c9840680326101600c983f982b5201030bf10040c2cfc010300670040c2f64010300990040c031c0103089f0040c269c01030bbf0040c2444010300a30040c0a8c010308450040c0e3c0103029d0040c15ec010303590040c024c010300910040c2dcc010305190040c145c010305150040c146c010306650040c16cc01030b930040c10340103035f0040c032c010306170040c1f14010302470040c172401030a790040c2b14010305c50040c201c010305c10040c200c010305bd0040c291c010305b90040c2034010308b90040c16dc010305fb0040c0204019305b50064c17c40193002705d54031e014600c781518031e108a00c781c78031e053a00c782bd8031e013200c7859f8031e00ce00c785ec8031e001a00c781aa8031e17e200c782b78031e0eaa00c784238031e048e00c781258031e0fae00c783f582efa014700990051c024c01470b3f0051c019c01470bd90051c0cec014700910051c003401470bf10051c21140147038f0051c145c014705190051c1454014707ed0051c146c014700a30063c14cc018f053d0063c14ec018f05390063c1614018f09a70063c0324018f0bbf0063c0344018f07eb0063c07fc018f057f0063c1d1c018f09b50063c11c4018f04990063c1184018f03e50063c0dbc018f00330063c12fc122500a380498028e167e00a380338028e067600a380488028e001a00a385f88028e108a00a381c78028e0a2e00a3828c8028e0a2a00a383f68028e0a3600a380518031e0b0a00c780648031e019e00c782c98031e018e00cd8068803360fd600cd80ff803360afe00cd83a380336163200cd84da8033608e200cd824c8033606de00cd83678033612c600cd81f280336006600cd823080336097e09128063c2114018f00cf0063c164c018f00a30063c1614018f00c90063c0264018f05170063c2fc4018f05190063c2cfc018f00670063c2f64018f00930063c1bac018f0bef0063c0cec018f00910063c0034018f03550063c1fa4018f064b0063c172c018f038f0063c2efc018f03610063c0334018f0a9d0063c269c018f07d70063c1f64018f05c10063c25c4018f0ae90063c00e4018f0b8f0063c144c018f05c50063c2a3c018f05db0063c0de4018f02890063c1abc018f05c90063c17d4018f00c700e2c0b4c038b063f00e2c17e4038b087700e2c048c038b012f04a64033e014600cf82c28033e019200cf804c8033e167e00cf80338033e17b200cf85f88033e108a00cf81c78033e0ade00cf82908033e0a3e00cf8067807160fd601c585df8071606c201c584d38071614fa07d68067c1454019f056f0067c028c019f05850067c0324019f08450067c0e3c019f054b0067c0264019f05730067c1a1c019f0b3f0067c019c019f033b0067c15fc019f07470067c2d6c019f02bf0067c0a6c0d55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb9f0014c2cfc005308450014c174c005307530014c019c005300810014c269c00530bbf0014c1fa40053064b0014c172c005305c70014c170c005305bf0014c16ec005305190014c145c005305150014c146c005306650014c16cc005307ed0014c1384005304c10014c00a4013309b5004cc17ec01330985004cc100c01330987004cc07dc013305b9004cc12fc0133040f004cc16f4013305c1004cc1714013305c9004cc024c013300d9004cc0374013300e1004cc038c013309c9004cc2d1401330b61046c4024e0fd2009383258024e0b96009382e38024e0b86009381b38024e10a20aac8014c00340053088d0014c2cfc005308450014c174c005307530014c173c005307e90014c192c0053) (ReplayFast.packedGroup 2 0xa6167e00298006800a6111a00298033800a6108a002982e9800a60ea6002985cf800a60b9e002984d3800a60052009981f4802661016009981ff802660822009981e5802660b7a0099801380266017200998271802660b820099806c8026601ba0099806f800d20053000d0014c22340053))))
def a6 : List (Nat × Nat) := [(6,0x7e0304146041), (15,0x6d82e816c0ae05602a014609e04c02400dc04f01f00c004001d), (19,0xae051813c03e00f), (20,0x1f80f907082b014609e04e0260082020), (26,0x32e84782380fc051810407c02000f807403200e), (51,0xf907882a4146091), (64,0x30015c0ac054028c13c09802080f0058020), (72,0x17e41800ae051810407803001680a404001f), (73,0x17e41fe0f9057028c08203f), (100,0x31a02d815c0ac054028c12004f01d80c003e019), (101,0x5b02b81580a80518278130090037013c07c01e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35828c800d60a2a003583f6800d60ae6003582b8800d60ade003583fa800d613720035824f800d60bae0035801a8028e00ee00a380418028e168a00a382ee8028e0bda00a3802f8028e030e0732801ac1724006b05c5001ac1704006b05bd001ac16e4006b05b7001ac16d4006b04c1001ac2114006b08d7001ac29e4006b0519001ac145c006b0515001ac146c006b0665001ac16cc006b0573001ac15c4006b0b5f001ac1e74006b0851001ac0c94006b005d001ac017c006b0283001ac0a04006b06d1001ac1784006b05ed001ac17ec006b0803001ac0e1c006b05dd001ac05cc11f50029859f800a6001a00298446800a600ce00298422800a60ba6002983a9800a605e2002985cf800a60b9e002982ba800a60ae6002982b8800a60ade002981ac800a600520035801a8028e066a00a3818a8028e014600bb805d8031e081a00c781af8031e0c2e00c783e28031e0b9200c7840d8031e0b8a00c782e08031e0b7a00c784878031e101600c782708031e01b200c780708031e01c600c780728031e15de00c783f28031e040600c783fa8031e093e00c782eb8031e018e00cd81b5803360ef200cd846b80336101a00cd826080336168a00cd83ce803360bba00cd802f817b2018f00350063c2114018f000d0063c174c018f00bb0063c0314018f0b3f0063c0c54018f03350063c2234018f02f10063c0e3c018f05730063c15bc018f05150063c152c018f03130063c1e0c018f0687035e402ee167e00bb8006802ee111a00bb8422802ee0ba600bb8178802ee0ea600bb801a802ee062a00bb8051802ee00ce00bb81c7802ee0ae600bb82b8802ee0ade00bb828c802ee0a2e00bb828a802ee177e00bb85a9802ee041e00bb8186802ee046a00bb8442802ee0c2200bb832a802ee0d8600bb816a802ee0a9600bb82a6802ee0a9e00bb82d3802ee0c1e02ec8051c019c014703610051c269c014708850051c2ecc01470b8b0051c220c0147008d04b3400d60052003581ac800d6167e00358006800d6111a00358033800d6108a003582e9800d60ea6003585cf800d60b9e0035828b800d60a320035828a800d60fda0035841c800d6006a00a381b08028e134e00a385cc8028e176600a385f48028e013200a38051802ee0fca00bb857b802ee016e00bb8270802ee011a00bb806a802ee089600bb84bd802ee02ba00bb80a081652016f080b005bc107c016f041b005bc16f4016f0141005bc1654016f05c1005bc07a416050099801a80266001a0099844680266167e00998422802660ba6009983a980266134e009985cc8026617d2009981b08026617660099841c80266173e009982e7802660a2e0099828c802660a2a009983f680266013200b7803e802de011a00b781ff802de084a00b7820f802de083600b784bc802de046a00b780a0802de028e00b7808f802de12ae0be6804cc00d40133000d004cc223401330b3f004cc2114013305d3004cc1d4c013309a7004cc2e6401330be9004cc20e401330b9f004cc173c013307e9004cc192c01330517004cc146401330515004cc1fb4013307ff004cc100c0133097f004cc11440133044b004cc170401330235004cc2bec01330141004cc2a4c01330be7004cc255c01330367004cc228c013305450424400d61072003581ac800d6001a00358446800d6167e00358422800d60ba6003583a9800d6173e003582e7800d60fd200358325800d60b96003582e3800d60b860035828b800d60a320035828a800d60fda003585df800d616a600358118800d6006a009981f6802660ffe009983038026612fe00998228802660896009982e08026617420099857d802661166009980a0802661526009980ae81632006b000d001ac2234006b0839001ac2efc006b0235001ac08c4006b0b53001ac2cfc006b0845001ac174c006b0753001ac0bc4006b0b9f001ac173c006b0517001ac1464006b0515001ac1fb4006b0b51001ac2ecc006b0035004cc0fa4013303cb004cc107c0133041b004cc2d0401330979004cc1f3401330147004cc047c12ad0035859f800d6107200358006800d616a600358446800d61766003585df800d60462003581ac800d6173e00358422800d60b9e003581c7800d6071a00358270800d60b32003580ae800d6006a009982528026607fa0099843180266092a009983e680266023e009983e78026601da0099852581632006b000d001ac2234006b0b9f001ac0d64006b0839001ac1384006b0599001ac079c006b00e5001ac2efc006b0845001ac173c006b0afb001ac02ec006b0189001ac00d4013303c7004cc1f9415dd0035838f800d6070e00358422800d6001a003582e7800d60a4a00358291800d61606003584eb800d61006003582a2800d6109200358116809b2005303590014c2cfc0053000d0014c2234005300670014c2114005305d30014c1d4c005305170014c1464005305150014c1fb40053051b0014c08e4005302490014c090c00530029001ac0264006b0035005bc103c016f09b5005bc100c016f03ff005bc07dc016f008d05df400d6167e00358006800d6111a00358422800d60ba600358014800d601320035812f800d600ce003583a9800d6173e00358051800d603860035857b800d6177e0035801a802de0b8200b782de802de0ffe00b780468202a014708450051c173c014707cf0051c185c014707c50051c1724014705c50051c1704014705bd0051c1ffc0147080b0051c2e84014700b90051c0234014700d90051c039415dd0099812f8026605e20099842280266071e0099818a802660f0a0b8a801ac0034006b088d001ac2cfc006b0845001ac174c006b0753001ac173c006b0027001ac00a4006b025f001ac2ecc006b0067001ac1fa4006b064b001ac15d4006b056f001ac1714006b0ac1001ac2a3c006b0ad9001ac1724006b09ab001ac185c006b08b5001ac0c54006b07cf001ac17ac006b05d7001ac218c006b07e5001ac070c006b0889001ac2efc006b01df001ac0784006b0be7001ac00d417d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59838181842006b000d001ac2234006b0b3f001ac2114006b05d3001ac1d4c006b0067001ac269c006b0029001ac222c006b0b9f001ac173c006b040d001ac0d7c006b0617001ac1f14006b05c9001ac1714006b05c1001ac16f4006b090f001ac202c006b080d001ac1384006b0035002cc080c00b300590051c1f94014700d90051c039415dd00358422800d6001a003582e7800d614f2003582e4800d60b8a003582e0800d60b7a003582dc800d60b6e003582da800d615da0035859f800d6111a00358033800d6101600358260800d609c200358487800d61036003582ba800d60a36003582e9800d6071e003581c6800d60566003582cf800d6005200358445800d606d6003585cf800d60a2e) (ReplayFast.packedGroup 2 0x6b0029001ac2cfc006b0845001ac0034006b05d3001ac222c006b088d001ac019c006b0753001ac269c006b0059001ac20e4006b038b001a4016600520059842280166001a005982e980166167e005984468016605e2005981c780166177e005985a980166041e))))
def a7 : List (Nat × Nat) := [(20,0xfc07c828c142041), (26,0x3f01f20ee06682b0146041), (76,0x7f03f01c00a8051828408201e), (91,0xfe07003301500a304001f409e03e014008003e01d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa381bb8028e067e00a3832882bc2006b0845001ac0034006b05d3001ac173c006b00bb001ac0b94006b0b3f001ac0c54006b088d001ac028c006b0b99001ac00d401a300290068c019c01a307530068c0bc401a30b9f0068c0e3c01a307e90068c192c01a3056f0068c145401a308390068c034401af0b23006bc150401af054b006bc2b6401af0883006bc21e401af0897006bc15ec01af036d006bc2b8c01af0967006bc138401af0545006bc185c01af0877006bc023401af00cf006bc200c01af07cf006bc035c01c30bc3043140346108a00d18006803460ba600d1859f80346017600d1818a80346107200d184468034605e200d1801480346014600d1812f803460b9e00d18172803460d5e00d181a4803460d6200d181a380346173200d1801a8034600ce00d183a980346173e00d180688038601c200e380628038e06ce00e384248033a01c30b3f0070c003401c3088d0070c028c01c30b990070c2c2401c308450070c174c01c300bb0070c0c5401c308390070c0bc401c300290070c097c01c305cf0070c0b9401c306af0070c0d2401c300350070c2e7c01c304b50070c128c01c304930070c0fec01c303e50070c2bec01c3011f0070c12fc118100d1859f80346001a00d1844680346014600d185cc80346161200d18422803460ba600d1805d80346062a00d1841c8034605e200d180148034604be00d182e78034605ca00d1835780346069200d1835880346068e00d1801a8034600ce00d183a980346173e00d1828b803460a3200d1828a803460fda00d18293803460a8a00d1806780346018a00d181e3803460fca00d184c08034603ba00d182128034615de00d180728166a019f08a30067c114c019f00b3023940316161200c5859b8031617d200c585f38031609c600c5825f8031601aa00c5806e803160e0a00c5839e803160286048a805dc00340177088d005dc2cfc017700a3005dc097c01770029005dc2114017705d3005dc0bc40177038f005dc0e340177051b005dc0314017702b1005dc281401770885005dc02ec019f000d0067c2234019f08450067c174c019f0b3f0067c0bc4019f00290067c028c019f025f0067c0314019f00c70067c2efc019f03130067c1e0c019f06110067c2e64019f00350067c019c019f07530067c2e7c019f05cf0067c0e3c019f08310067c033c01a302df0068c034401c305270070c14ac01c305450070c093c01c301dd0070c28f401c306ed0070c187401c30be70070c138c01c300d50070c079c01c30b030070c170401c305bd0070c1fbc101500d18291803460a3e00d1831380346042200d1835a80346060a00d1819580346065a08468067c2cfc019f000d0067c2234019f00a30067c2e64019f08450067c174c019f02f10067c00a4019f025f0067c0314019f00c70067c20c4019f00670067c1d4c019f00bb0067c2efc019f0be90067c1844019f037b0067c00d4019f0b9f0067c1abc019f07090067c0d24019f024f0067c2f9c019f04e30067c12fc019f00cf0068c212401a303670068c1bec01a300d50068c14dc01a300dd0068c073c01a301dd0068c1cf401a30ba302454033e167e00cf80068033e111a00cf80518033e173200cf80338033e108a00cf82e98033e0ea600cf805d8033e05e200cf80148033e04be00cf80628033e018e00cf85df8033e17d200cf83848033e17ce00cf825f8033e09c600cf83578033e069200cf84188033e0c2200cf81bd8033e006a00cf85cf8033e0a2e00cf828c8033e0a2a00cf83f68033e0a3600cf851e8033e01aa00cf806e8033e039e00cf83dd8033e0e0a00cf831d8033e0f9a00cf85d1826e2019b08450066c1494019b05230066c196404d900c784228031e071a00c781c78031e056200c782ba8031e0ae600c7828d8031e041e00c782c58031e0d6200c783578031e0e1200c7815c8031e05da00c783228031e0ada00c782a88031e13f600c7834c8031e043205808062c02ec018b0b3f0062c2114018b000d0062c174c018b088d0062c0bc4018b00a30062c097c018b06110062c00d4018b00290062c019c018b07530062c0e3c018b056f0062c145c018b05150062c152c018b08830062c259c018b008d0062c2efc018b020f0062c1ac4018b06af0062c1954018b024f04b9402ee014600bb801a802ee005200bb8422802ee001a00bb82e9802ee167e00bb8446802ee05e200bb81c7802ee0aea00bb82b7802ee0a3600bb828a802ee071600bb83c1802ee062600bb82a5802ee0aae00bb8062802ee119208388051c00d4014700290051c2cfc0147000d0051c2234014700670051c2114014705d30051c1d4c014702f10051c0e3c014705750051c15cc0147056f0051c146c014705150051c269c014706870051c028c01770611005dc2d4c0177038b005dc1af401770313005dc152c01770557005dc0314017708c9041c4028e001a00a384468028e167e00a384228028e0ba600a383a98028e00ce00a384d38028e005200a381788028e0b9e00a381c78028e062a00a381708028e014600bb85a9802ee063e00bb841c802ee06ee00bb832882bc2014708450051c0034014705d30051c173c014702e10051c0b9401470b3f0051c0c540147088d0051c1d4c014700670051c269c014700350051c00a4014702f10051c2e7c014707e90051c192c014705cb0051c171c014705c30051c145c014705190051c1454014707ed0051c15d40147051b0051c1abc014703490051c1a04014708ef0051c20e401470b510051c2d24014707ff0051c181c014704510051c112c0147097b0051c109c01470ba10051c24c40ce900358014800d6167e00358006800d6111a00358033800d6108a003582e9800d60ea600358178800d6173e003582e7800d60fd200358325800d60b96003582e3800d60b8600358445800d600b2003584d3800d6006a00a3818a8028e107200a385a88028e169200a385a98028e0ffe00a383038028e08a200a385d08028e0b8200a3833a8028e03ce0b02802cc097c1765) (ReplayFast.packedGroup 4 0x386108a00e18006803860ba600e1859f80386111a00e18178803860b9e00e1817280386005200e1818a80386132600e1805d803860d5e00e18358803860ade00e183aa803860aea00e1828d803860cba00e181c7803860a4a00e1828f803860a2a00e18070803960a9600e58320803960e1200e5852c8039612b200e58071803960aa600e5836480396045600e5811480396044e00e58298803960d3200e5810b81bc201c705750071c154401c705690071c1a6401c709fb0071c08640b0100e1842280386001a00e182e980386167e00e184468038605e200e182e78038605ca00e1801480386062a00e184c980386017600e18357803860d6200e182b7803860eaa00e182ba803860a3600e1832e80386071e00e18292803860a3e00e182c98038600b200e1816980386041a00e183168038601ae00e1836780386044200e1810d80386043e00e1829880386105200e1834c80386044606de806bc154401af055d03a5403460aea00d1828d803460cba00d1842280346071e00d1837c8034605a600a2805dc00340177036105a94028e112a00a382ba8028e0a3600a3832e8028e108a00a381c78028e0ade00a3828c8028e0a2a00a382a58028e10b600a38160818c2006b0845001ac0e3c006b056f001ac1454006b0749001ac18d40a9500298422800a6001a002982e9800a6167e00298446800a605e2002982e7800a6071e00298014800d6017600358170800d6006a))
def a8 : List (Nat × Nat) := [(20,0x7e03e4146041), (26,0x10007083781a80d00518280132091), (44,0xf106682b4146091), (81,0x2000e106a034019e0cc051828012208e), (93,0xfc058828c100041), (98,0x7f03801980c005702a014609c04c02000fa04101f00f0018008), (99,0x1dc0d006783241600ad051828013e091), (102,0xfa05e02ec14609a), (103,0x1fc0ba057028c08203f), (104,0x2000e106a034019e0a3050024411c08d), (107,0x6f03641ae0a3050027c13808e), (112,0x7e03bc1c20d4051828013e041), (113,0x1bc0dd06d835019e0a3050027c13008e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4781ba8011e0b4a004782de8011e0f9e004785df8011e1102004782dc8011e10c60047854e8011e00fa004780138011e0b6e004780c48011e1732004782f98011e0eb60047802380386157e00e18401803860a8a00cc8027c00a4009f08450027c0034009f05d30027c2cfc009f088d0027c0bc4009f038f0027c15d4009f05710027c15bc009f051b0027c1974009f00e10027c013c01cb05930072c03940277038b009dc1be4027702d1009dc193c0277068d035e40396167e00e5800680396111a00e580278039600b200e58422803960b2600e582e98039601ca013b8107804ee01c2013b82ba804ee0a36013b832e804ee0052013b83a9804ee05e2013b85cf804ee0b9e013b83f4804ee0c96013b82e5804ee0b8e013b82e1804ee0b7e013b828c804ee0a2e013b828a804ee0cca013b805d804ee177e013b84d3804ee0fb2013b854e804ee12e2013b82e0804ee0b8a013b82ed804ee0b92013b830b804ee116a013b83e7804ee0bb2013b841f804ee176a013b8272804ee10c6013b809d8051e0d76014781bc8051e017a014785818051e03ce014780f68051e01aa014785508051e1622014780998051e0c0a0147804480f3a017b00bd05c1404ee0b8a013b82e4804ee0c2e013b83e7804ee107e013b83f4804ee0c96013b8422804ee151e013b82c9804ee071e013b81bd804ee05a2013b837c804ee0c5a013b8190804ee0d9e013b841e804ee0fba013b8520804ee164e013b80f782c0a009f08450027c0034009f05cf0027c174c009f00e50027c0b6c009f088d0027c083c009f034b0027c0384009f056f0027c00a4009f07550027c15d4009f051b0027c1974009f0b3f0027c1d4c009f02f10027c2e7c009f038f0027c0e34009f05170027c1464009f05150027c1fb4009f05710027c152c009f01470027c02ec009f0bbf0027c04ec009f0bad0027c269c009f0ac70027c18b4009f085d0027c2e64009f03390027c0dbc009f02c10027c0afc009f02fb0027c1f7c009f07e10027c21ec009f0be70027c2fa4009f060b0027c1ab4009f06bb0027c013c030f04bf00c3c0d24030f037b00c3c093c030f084700c3c1bc4030f096d00c3c0d9c030f00d500c3c0374030f00db00c3c037c030f01cf00c3c1c14030f070700c3c1c34030f04ff00c3c0d4c030f04b700c3c201c030f06d300c3c0e1c030f018700dec2bcc1369018785d18061e0e6e0187828981242028f051500a3c15bc028f084500a3c0e3c028f054b00a3c0384028f002900a3c0034028f05d300a3c2cfc028f088d00a3c0bc4028f057300a3c0e2c028f099300a3c2254028f02bf00a3c265c028f07830343404ee06e6013b828a804ee0ade013b8422804ee071e013b82a5804ee001a013b82e9804ee111a013b8072804ee041e013b8070804ee167e013b83a9804ee05e2013b805d804ee177e013b85d6804ee134e013b85cc804ee0d92013b81b8804ee0276014781888051e057e0782809dc2cfc02770515009dc15bc02770845009dc0e3c0277054b009dc00340277088d009dc02ec02770bad009dc174c027700e5009dc083c02770bbf009dc1d4c027709a7009dc2e6402770be9009dc173c027702df009dc0ddc027702f1009dc2e7c02770523009dc147c02770895009dc0ce40277013b00a3c1ab4028f06b500a3c0d24028f032100a3c1a0c028f052700a3c14ac028f054500a3c1a84028f00cf00a3c2f9c028f087b00a3c013c028f04bf00a3c0354028f00dd0382404ee167e013b8006804ee111a013b805d804ee175a013b8422804ee0ba6013b8107804ee177e013b83a9804ee134e013b85cc804ee17d2013b81b4804ee173e013b8291804ee0a3e013b81a3804ee0422013b8103804ee14e6013b8313804ee0dc2013b85f3804ee019e013b8293804ee06f6013b8271804ee009e013b825f804ee03ba013b806a804ee01b6013b80e7804ee119e013b8386804ee0e16013b84dd804ee11aa013b854a804ee0a0208cc8072c038401cb05750072c211401cb000d0072c174c01cb051b0072c197401cb0b3f0072c223401cb02f10072c0e3c01cb05730072c15bc01cb05190072c145401cb00e5009dc152c027700a3009dc0e2c027700bb009dc1ac402770a59009dc0ae402770959009dc0bb40277056503074039601c200e582ba80396108a00e58006803960ba600e5828d803960cba00e5859f80396111a00e5817880396071e00e58072804ee058e013b8169804ee11d2013b8176804ee0d5e013b82ad804ee0176013b81c58225201cb08450072c164c01cb00e10072c15d401cb000d0072c174c01cb051b0072c197401cb00290072c2cfc01cb088d0072c0bc401cb038f0072c15c401cb05170072c194c01cb062d0072c264c01cb00bb0072c1abc01cb02cb0072c0bb401cb055b02d3403860aea00e1842280386001a00e182e9803860a3600e1832e80386005200e1844680386167e00e183a98038605e200e185cf803860b9e00e183f4803860c9600e182e5803860b8e00e182e180386071e00e1828c803860a2e00e1828a803860cca00e18290803860a3e00e1818a8038605ca00e184c980386017600e1835780386069200e1806880386063a00e1818d8038601c200e585df8039601ca013b82c9804ee00b2013b8169804ee041a013b84d3804ee0fb2013b854e804ee0c5a013b84b8804ee0d26013b841e804ee0b82013b8367804ee0a4e013b81b1804ee0df6013b8520804ee0b8a013b8547804ee1606013b8424804ee0b92013b80f3804ee03c6013b80f2804ee0bfe013b83ee804ee01aa013b80de804ee162e013b8588804ee145a013b8303816e201cb08450072c174c01cb02f10072c1abc01cb03490072c1ac401cb07530072c0e3c01cb05750072c15bc01cb05230072c147c01cb051b0072c145401cb054b0072c190401cb07090072c296401cb09a70072c2f9c01cb09590072c2e6401cb06830072c138c01cb03730072c2fa401cb05450072c013c01cb04bf0072c033c01cb00d50072c03740e09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7530027c2e7c009f05cf0027c0e3c009f038d0027c1fa4009f035b0027c0db4009f02b10027c0acc009f0ae30027c259c009f09650027c1e14009f08790027c185c009f08b50027c22dc009f007d0027c1394009f07cf0027c0354009f08630027c06ac009f01e70027c2d1c009f08870027c062416f1004780148011e001a004784468011e167e004784228011e0ba6004783a98011e0b9e004781c78011e071a004783f48011e0c960047828c8011e0a2e0047828a8011e0a36004783328011e0ae6004780278011e0a9e004781588011e0566004782ab8011e0aaa0047853b8011e15c6004784b38011e12ca004783c28011e0eba0047843c8011e0ce6004783168011e0b820047830b8011e03f2) (ReplayFast.packedGroup 2 0x17b05c5005ec1724017b0617005ec1f3c017b0845005ec174c017b0753005ec173c017b0863005ec02f401c300d50070c079c1605007d82de801f60ffe007d80468202a009f000d0027c2234009f00470027c08e4009f0bbf0027c0d64009f00290027c2cfc009f08450027c174c009f))))
def a9 : List (Nat × Nat) := [(35,0xfc070828c140041), (39,0x1f80e106a828c100041), (62,0x63405702a0082031), (94,0x65d07f03c41800a304f024410007d02080f0070020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29002bc010c00af083f002bc139400af07e5002bc003400af0041002bc267c00af00bb002bc223400af0b3f002bc211400af05d3002bc1d4c00af02f1002bc173c00af07e9002bc192c00af05cb002bc171c00af05c3002bc16fc00af05b9002bc16f400af0607002bc170400af05c5002bc2a3c00af0ad9002bc172400af05e3002bc2eb400af0617002bc180c00af05f9002bc023400af0a93002bc21dc00af0bbf002bc2d4400af0a2f002bc083c00af0b99002bc0d6400af070905844013e0052004f80218013e107e004f82728013e0fca004f80068013e0082004f84cf8013e0176004f84468013e167e004f84228013e0ba6004f83a98013e05e2004f85cf8013e0b9e004f83f48013e0c96004f82e58013e0b8e004f82e18013e0b7e004f828c8013e0a2e004f828a8013e0a36004f83328013e06d6004f802c8013e009e005782e08015e0b8a005785478015e11b2005782e48015e0c2e005782fc8015e1526005780978015e10ee0057802b802260172008982db802260b7200898302802260c0e00898044802f6177e00bd85a8802f6041e00bd84b8802f6008e00bd83fc802f6161200bd849a802f602ba0598805cc00340173088d005cc2e7c01730b3f005cc2114017305d3005cc1d4c01730029005cc01040173099f005cc010c017307e5005cc20fc017307e9005cc192c0173036b005cc013c017305c1005cc2364017305c5005cc172401730617005cc17e4017305cf005cc2a4c01730a8f005cc21dc01730057005cc0164017300bb005cc146401730517005cc14540173051b005cc1994017300b9005ec17c4017b05f3005ec08340179005780978015e0a26005784228015e0b9e005783f48015e0c96005782e58015e0b8e005782e18015e00ae00d98518803660e9a00d984838036614fe00d9850c80366155600d981bc80366082200d9841e8205a017b0029005ec0034017b0041005ec267c017b00bb005ec2234017b0b3f005ec2114017b05d3005ec1d4c017b02f1005ec08f4017b0971005ec1abc017b09a7005ec083c177d00b98097802e60a2600b98272802e6108a00b981c6802e60a3200b9828b802e60a2a00b9828d802e60cca00b98029802e60f4600b9849a802e6129a00b982f8802e602ba00b980b7802e612e200b982cc81042009f0b3f0027c0034009f088d0027c0164009f08450027c164c009f00430027c1f94009f00290027c20fc009f05130027c1394009f00410027c267c009f00bb0027c174c009f07530027c0bc4009f0b9f0027c0e34009f05190027c145c009f05150027c146c009f06650027c1484009f051f0027c16f4009f07ff0027c2a74009f05b90027c2efc009f0b510027c16dc009f020f0027c25c4009f05f10027c011c009f05f30027c2c24009f05990027c036c009f004f005cc0d1c0173082b005cc1b8c01730a4d005cc0de401730ae7005cc285408fd004f825f8013e09ca004f83d38013e0e1a004f8099811fa008f02310023c08340d5d004380148010e001a004380208010e133e0043805d8010e111a0043859f8010e108a004382e98010e0ea6004381788010e173e004382e78010e0a320043828b8010e0a2a0043828d8010e0cca004382b78010e0f9e004382c18010e0c2e004382e48010e1036004385628010e0b8a004383fa8010e0b82004385258010e0b7a004383ff8010e0b72004382db8010e0086004781b58011e00b20047846b8011e153a004785188011e16a2004784b8817c2008707cf0021c185c008705c90021c1714008705c10021c16f4008705b90021c16dc008700290021c0034008700410021c267c008700bb0021c223400870ba10021c2cfc008708450021c174c008707530021c1ffc008705cf0021c160c0087056f0021c206c008707f50021c2b6c00870ac50021c292c00870ae30021c0bc400870b9f0021c0e3c008705190021c145c008705150021c146c008706650021c152c00870bad0021c01f400870b510021c2e64008705f30021c014c008707cd0021c16640087015d02c64010600520041800680106111a0041859f80106108a004182e9801060ea6004185cf801060b9e0041828c801060a2e0041828a801060a3600418332801060b66004181c780106008e004181ac8010604720041812480106048600418027801061326004183c280106017a004183e7801060c2e004183e2801060b920041853c80106158a004182e280106100e004182e0801060b7a004183ff801060b72004182db801060bf6004182f9801060be200418013801060172004183098010609c60041843e8010600860041806f80106008200d9806c8038606c200e1854e80386175e00e185d98203a017b0029005ec1f94017b01ff041f4013e001a004f84468013e008e004f811c8013e06b2004f80148013e167e004f84228013e0ba6004f83a98013e05e2004f85cf8013e0fd2004f82ba8013e0a36004f85df8013e009e00bd832e802f601c200bd802c802f6153a00bd84d3802f60fb200bd82e0802f60b8a00bd82e4802f60c2e00bd845a802f60f9e00bd82ec802f6107e00bd85da802f609ca00bc8070c013c01c3000d0070c223401c300470070c08e401c30bbf0070c02ec01c30b3f0070c211401c305d30070c1d4c01c3038f0070c15bc01c305150070c152c01c30bad0070c01f401c305c10070c171401c305c90070c185c01c307cf0070c1f9401c300290070c003401c3088d0070c2cfc01c308450070c174c01c307530070c011c01c302390070c2efc01c300bb0070c145401c3056f0070c013c01c3038f0070c152c01c30bad0070c01f401c305c10070c171401c305c90070c185c01c307cf0070c20fc01c307e90070c192c01c303690070c236401c302490070c2f9c01c304e30070c090c01c30be90070c15d401c3051b0070c197401c303590070c0bc401c30b9f0070c050c01c300bd0070c0c5401c303390070c2f2c01c306a70070c0dec01c303790070c0afc01c30a950070c168401c301d90070c2ca417a1) (ReplayFast.packedGroup 3 0x8450053c174c014f07530053c0bc4014f038f0053c15bc014f05150053c2e64014f023d0053c269c014f0bbf0053c2d44014f020f0053c259c014f070902a540226009e008980148022600860089841f8022609ca008983f280226001a0089802080226133e0089805d80226111a0089859f80226108a008982e9802260ea6008985cf802260fd200898325802260b96008982e380226071a0089828b802260a320089828a802260fda00898291802260a3e00898029802260f9a008982c68022602aa008980ae8022603aa008980698022601aa008982cc802260fa60089854a8022600fa008984d38022612f6008981bd80226021600898341802261522008982a280226014e05fe802bc013c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb984cf802e6017600b98446802e612e200b98027802e6167e00b98422802e60ba600b983a9802e605e200b982e7802e60fd200b98325802e6024600b98549802e6023e00b982e0802e608fa00b9803e802e6177e00b98107802e6046a0b228053c00a4014f000d0053c0104014f099f0053c02ec014f088d0053c25c4014f004f0053c2cfc014f) (ReplayFast.packedGroup 0 0xb98053802e6005200b98006802e60082))))
def a10 : List (Nat × Nat) := [(32,0x7e0384146041), (33,0x3a003f0146041), (35,0x34019a0b004f827412208e), (39,0x7e0334146041), (43,0x2e883f0146041), (68,0x7e02a014606102f014008201d), (83,0xfc0518274132041), (92,0x1f80a304c81840a2041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8289800f6009e003d802b800f60b6e003d8029800f60be2003d801e8022617320089804480236175a008d84d38023616a2008d85a4802360896008d84bd8023615ca04268044c2cfc0113000d0044c22340113003d0044c2e64011300570044c16dc011305190044c145c011305150044c146c011306650044c014c011305f10044c013c011300430044c1f94011300290044c20fc011305130044c1394011300410044c267c011308450044c174c011307530044c2e7c011305cf0044c0e3c011307e90044c192c0113056f0044c152c01130ad90044c225c0113036d0044c2b8c011309670044c1704011308770044c16f401130a9d0044c28c40113080d0044c2efc011308710044c2b9408f9003d802b800f60b6e003d828c800f60a2e003d828a800f60a36003d8332800f600a6003d82f8800f6009e003d8014800f60086003d841f800f609ca003d83f2800f6001a003d8020800f6133e003d805d800f6111a003d859f800f6108a003d82e9800f60ea6003d85cf800f60b9e003d81c7800f60fd2003d82b7800f60be6003d8584800f6007a008985d6802260a960089844b8022606da008985718022612ce008980988022610ee008982cc8022602ba0934801ec015c007b05b7001ec1464007b0517001ec1454007b051b001ec1994007b0053001ec17c4007b05f3001ec12fc007b0041001ec2c24007b004f001ec010c007b07e5001ec00a4007b083f001ec144c007b000d001ec267c007b088d001ec2cfc007b0845001ec174c007b0753001ec2e7c007b05cf001ec16cc007b038d001ec1fa4007b064b001ec00f401130bbf0044c17ec0113007d0044c1704011305c50044c1724011305e30044c185c011301430044c17e401130a5702ca400f6009e003d8020800f6108a003d8006800f60ba6003d859f800f6111a003d8178800f6071e003d82b9800f60ae2003d82b7800f60a32003d828b800f60a2a003d81ab800f6041e003d8044800f60132003d818a800f6061a003d801e802360a96008d82a6802360a9e008d82d3802360c1e02ec801ec2114007b000d001ec174c007b0b3f001ec0d5c007b0041001ec0224007b0099001ec0c54007b088d001ec083c007b0053001ec2c24007b0519001ec145c007b0515001ec146c007b0665001ec015c007b05b7001ec17cc007b004f001ec010c007b07e5001ec00a4007b083f001ec144c007b04e5001ec267c007b00bb001ec1d4c007b02f1001ec2e7c007b038f001ec0e34007b003d0046c0d24011b06c30046c0d1c011b02c30046c1aec011b037b0046c02340167044b0059c122c016705990059c073c111d008d802b802360b6e008d828c802360a2e008d828a802360a36008d83328023600a6008d82f880236009e008d8014802360086008d841f802360fca008d8006802360082008d84cf802360f9a008d83d38023603820a94801ec2114007b000d001ec174c007b088d001ec083c007b0057001ec16dc007b0519001ec145c007b0515001ec146c007b0665001ec014c007b05f1001ec17cc007b04bf001ec0104007b0b09001ec013c007b0029001ec010c007b083f001ec1394007b07e5001ec267c007b00bb001ec2cfc007b0753001ec0bc4007b0b9f001ec029c007b003d0046c0374011b00d50046c1664011b008d0059c112c016706c30059c0d1c0f4d00a783828029e0e7a00a780a18122a011b05190046c1454011b004f0046c1a04011b056f0046c00a4011b08450046c0e34011b038f0046c0ac4011b07550046c0034011b05d30046c0d5c011b00410046c0224011b00990046c0c34011b0b3f0046c0c54011b088d0046c083c011b00570046c16dc011b05170046c146c011b06650046c014c011b05f10046c17cc011b04bf0046c2c24011b00430046c1f94011b083f0046c144c011b04e50046c267c011b00bb0046c1d4c011b02f10046c1fa4011b064b0046c172c011b05c70046c15cc011b05250046c148c011b05210046c147c011b03670046c0234014f06830053c1aec014f05270053c1514014f02b70053c2a94014f02ed0053c19a4014f084b0053c09ac014f060f0053c0e0c014f034f0053c2f4c014f0a250053c02cc014f01310225402360a32008d828a80236009e008d834080236108a008d8006802360ba6008d81ab802360082008d8044802360132008d81868023600ae008d82db802360a2e008d828d802360cca008d8029802360be2008d82f980236097e008d8584802360086008d83f2802360052008d841f802360a26008d827280236133e008d844680236167e008d83a980236173e008d81bd80236049e008d80da80236108e008d81c3802360de2008d8545802360706008d8134802360c66008d81a9802360f76008d806e802360346008d82cc802361342008d80988112a011308450044c0034011305d30044c22340113020f0044c014c0113004f0044c010c011307e50044c00a4011300410044c267c011300bb0044c2cfc011307530044c0bc401130b9f0044c0e3c011305190044c145c011305150044c1abc011306310044c0d24011306810044c0d1c011306550044c031c011302c30044c0c54011306ef0044c218c011300c50044c1aac011308a30044c0d9c0113024f04244014e009e005380148014e001a005380208014e133e0053805d8014e111a0053859f8014e108a005382e98014e0ea6005381788014e12e2005380538014e00a60089820f8022608960089844b80226011a008985df80226041e0089811a82c8a00a705190029c145c00a705150029c146c00a706650029c015c00a705b70029c029c00a705f30029c00a400a7000d0029c010400a7099f0029c02ec00a7088d0029c25c400a7004f0029c211400a705d30029c2cfc00a702f10029c2e7c00a705cf0029c16cc00a7038f0029c0e3400a707e90029c15bc00a700530044c1f34011300b90044c0224017b0149005ec17ec017b020f005ec08d4017b06af005ec2c8c017b0349005ec152c017b0ab3005ec21dc15c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8450014c0034005305d50014c0bbc0053038d0014c0e3c005302b10014c1744005307e90014c192c005305cb0014c171c005305c30014c1464005305170014c14540053051b0014c1994005307ed0014c26b4005307ff0014c181c005309690014c25ec005304270014c099400530bb10014c1704005305b90014c047c0053013d0014c1d540053044f0014c1714005305b70014c1efc005305130014c1724005305f10014c1e34005308770014c04c4005301d50398400360a32000d828b800360a2a000d828d800360cca000d83f680036108a000d859f80036001a00298446800a60ba600298178800a60ea600298014800f60082003d84cf800f60176003d8021800f60fca003d841f800f609ca) (ReplayFast.packedGroup 2 0x3d80ec800f603aa003d809e800f6023e003d8422800f6071a003d81c7800f601da003d81bf800f60aea003d8275800f60262003d8398800f61542003d839c800f615f6003d8525800f606f2003d8288800f60f9e003d830a81aaa0053056f0014c15cc00530b990014c1a1c0053))))
def a11 : List (Nat × Nat) := [(6,0x3f0146041), (20,0x7e03c41980c9057028c13a09104001f40c202e), (30,0xbe83c41d80e006803041600a304001f40f2074030813c09a019), (83,0x2380e0066028c0fa03c010007402800c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d10015c1464005705170015c14540057051b0015c19940057002b0029c269400a70053002bc172400af05c5002bc170400af05bd002bc16e400af05b7002bc17c400af07c3002bc1efc00af030502be4014e027a0053808f8014e108a005381c68014e071e005380768014e01de005383268014e0fd2005382ba8014e0c2e0053845a8014e116e0053843b8014e0f9e005382eb8014e0bbe005384338014e02ee0053840f8014e0e2e005380c78014e032e005380cc8014e0e62005381b78014e0f86005381e78014e0796005384088014e079a005385768014e09ee005382608014e14860053852d8014e168a005384398014e02120053856f8014e01ea011a8015c04f4005708450015c17440057011f0015c0e340057038f0015c03b4005705d50015c0bbc005702b10015c1fa4005705cd0015c15c40057056f0015c11dc005704450015c2014005708230015c0f54005708670015c05dc005705c50015c081c00570aff0015c1724005701990015c21dc005707310015c0dbc005708ff0015c15040057047b0015c1a440057012d0015c1ad4005702b502fb400a6108a00298006800a60ba2002983f4800a60c96002982e5800a60b8e0029828b800a60a320029828a800a60fda002985cc800a60052002b80158014e06c2005381328014e0c02005384028014e077a005384be8014e082e005382168014e0b7a005382e28014e156e005385608014e151e005385498014e16960053809e8014e09820053827b8014e0b72005382e48014e0b6e0053843b8014e0b6a005385768014e007a005383988014e009e005381b78014e07aa005381038014e11fe005382a08014e0a6a0053823d8014e08ae005382898014e127e005383c68014e163a005380e482d12007b04f7001ec1304007b0845001ec0e34007b0159001ec058c007b07ad001ec2d14007b0a5b001ec21cc007b0adf001ec0424007b00f5008d400ae0052002b82b7800ae0ae6002b85cc800ae0d0e002b8422800ae001a002b82ea800ae05de002b82e8800ae0fd2002b8325800ae0a2e002b828c800ae0a2a002b83f6800ae0aea002b8015800f6100a003d823c800f612fa003d820b800f6085a003d82e2800f61582003d8547800f61526003d82eb800f6027a003d8043800f60b92003d830b800f610ee003d83e7800f6007a005381ea8014e00860053823d8014e0c220053818a8014e10c6005380278014e03d20053857c8014e140e005381b38014e10ea04628027c293c009f003103984010e027a004382898010e0262004383c68010e03aa0730801ec2e64007b042d001ec13dc007b0845001ec1754007b02ef001ec1744007b023d001ec081c007b0709001ec1ab4007b02e5001ec0d24007b0611001ec296c007b047b001ec0724007b051303c6400ae0052002b82b7800ae0ae6002b85cc800ae0d0e002b8422800ae001a002b82ea800ae05de002b81c6800ae071e002b8158800ae0a32002b828b800ae0a2a002b828d800ae0cca002b85d8800ae0eaa002b83df800ae0056003d81ec800f607c6003d82f8800f60796003d81e6800f60a26003d82db800f6010e003d8260800f609d2003d827b800f60f1a003d82dc800f6038e003d80e4800f60b7a003d85a1800f6168a003d858e817020057056f0015c15cc00570b990015c1a1c005708450015c0034005705d50015c0bbc00570bb10015c00a40057038d0015c0e3c005702b10015c0da4005705d10015c1fa40057064b0015c00f40057080f0015c1244005708d90015c106c005704310015c13ac005701310015c021c005704c10015c13dc005700430015c00ac009f01570027c0564009f01af0027c2d0c009f0b450027c2a84009f0507056f4010e108a004382e88010e0baa0043857d8010e02920043824a8010e178e04088015c1704005701310015c2e64005704310015c106c005708450015c0e34005700430015c04d4005704ff0015c106c005704c10015c021c005704eb0015c144c0057080f0015c21140057000d0015c17440057038d0015c1fa4005705e50015c1f8c005705e90015c27f40057002b0027c19c4009f00690027c2b7c009f05070027c2674009f01a90550400ae0b7a002b82dc800ae101e002b830b800ae0f9e002b82a4800ae108a002b8006800ae0ba2002b828c800ae0a2e002b828a800ae0a36002b8332800ae0b66002b8292800ae0a46002b8233800ae1616002b848d800ae0bf6002b813a800ae04e2002b80158013e15ae08628021c203c008706170021c1f3c008700870021c21140087000d0021c1744008705d50021c1cc40087072f0021c04440087010f0021c0124008704090021c083c00870bc70021c228400870bc50021c218c008708030021c0d24008700c10568400f6108a003d81c7800f6071a003d8076800f6023e003d809e800f6007a004382698010e099a0043826b8010e0a26004382118010e08760043841f8010e078a004383e78010e1496004380208010e0e620043801881632008307cf0020c185c008305c90020c1714008305c10020c16f4008305b90020c16dc008305b50020c021c008301570020c05640083015b0020c1eb400830a5b0020c2bbc008300790020c21cc008300070394400f6027a003d808f800f6108a003d81c6800f6071e003d8076800f60c9a003d81bf800f60fd2003d8325800f60b96003d82e3800f60b86003d82df800f60aea003d8020800f6101a003d821c800f60fee003d821d800f60b7a003d8273800f60262003d801e8010e0b82004382e28010e0b920043830b8010e10ee004383e78010e0e62004380d78010e15420043839c8010e06f2004382858010e0d560043856f8010e0c2a004380d98010e02e206d48020c04f40083011f0020c21140083038d0020c0e3c008300ed0020c13dc0083078d0020c0754008301c90020c072c008301d30020c00f4008304230020c20fc008303c50020c021c008307ad0020c1f3c00830aeb0020c2bbc0083007b0020c292c008308a70020c00c40e61) (ReplayFast.packedGroup 4 0x20c04f4008308450020c0034008305d10020c047c0083038d0020c0e3c008300ed0020c1754008305190020c145c008305150020c146c008306650020c16cc008305750020c26940083004f0020c1724008305c50020c1704008305bd0020c1ffc008305b90020c202c0083080d0020c05f400830041002bc00c400af0119002bc2bec00af0149002bc292c00af05fb002bc1f3c00af020f002bc2c2c00af0863002bc200c00af027f002bc247c00af09ff002bc250400af0801002bc085c0aa500318398800c60062058c8020c13040083017d0020c13dc008304e70020c15d4008301990020c0754008307a10020c2354008303c30020c175c008305df00204013e027a004f808f8013e108a004f81c68013e071e004f80768013e0fd2004f82ba8013e0c2e004f845a8013e10ee004f83e78013e0bae004f80278015e0bbe005780cc8015e10ce005780bb8015e103e07168029c211400a7000d0029c174400a707e90029c11d400a7048d0029c112400a7080f0029c106c00a709a50029c049c00a708670029c207c00a704310029c05e400a707170029c063c00a701990029c1e7c00a70a4f0029c119c00a700490029c2c2c0811002b8014800ae108a002b81c6800ae071e002b8158800ae001a002b80158014e08ea005381ec8014e0f86005383df8014e060a057c8015c21140057038d0015c0e3c005702b10015c00340057))
def a12 : List (Nat × Nat) := [(20,0xfc07883801980c905702a014609d04882000fa061), (21,0xfc07003301920ae054028c13a09104001f40c2018), (24,0x58010006102f01700a0019), (30,0x6af2c0058414607d03701900bc050027813406002f01680a402400e), (32,0x3f01e00e006a030415c0a8051827412208003e818409a019), (33,0x8003e81e40c205e028013405a019), (39,0x35783c015c0ac054028c10007d030813c09a019), (41,0xfc078033015c0a8051827412208003e8184098019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783328001e0b66000781c78001e0b92000785718001e0b8a000783fe8001e0b82000782de8001e0b72000782db8001e0be20007829d8001e0f7e0007811f8001e1322000782be8001e069e000784568001e060a0007819b8001e0cf2000781558001e068e000781b38001e04fe0007850e817ea0003088d0000c1524000308450000c0034000305d10000c1464000305170000c14540003051b0000c1994000305b30000c0e3c0003038d0000c0d44000300530000c03b40003011f0000c04f4000300070000c0004001305c90004c2b8c001305c50004c1704001305bd0004c1ffc001305b90004c1fcc001305b70004c16d4001307f10004c0084001300550004c1c44001301510004c00c40013072d0004c27cc001305950004c292c001301310004c17ec001307cf0004c20fc001302330004c2c3410c50007809e8001e108a000782e88001e023e000781c68001e071e000780768001e0fd2000783258001e0b96000782e38001e0b86000782df8001e0a460007828f8001e06c2000780048001e000e002581cd80096076e00258405800960c06002580108009600aa00258045800960b7a002582db800960fee002582e0800960b6a00258341800960c4e002582e2800961696002581bd800960692002582e48009610ee0025852780096118e002580b0800960e460025839280096020a08248003c0d84000f08450003c1744000f011f0003c0e34000f038f0003c03b4000f00ef0003c1754000f07e90003c148c000f051f0003c146c000f05190003c145c000f05150003c023c000f08210003c018c000f07f10003c0e4c000f06830003c189c000f05b50003c008c000f037b0003c0d24000f05b70003c16e4000f05bd0003c1704000f05c50003c1724000f08770003c00c4000f01610003c1c94000f01010003c0414000f01130003c1f8c000f07fb0003c001c004b002d03ca4002606c2000983f4800260c96000982e5800260b8e000982e1800260a460009828f80026073e000983ff800260c0e00098208800260012002584548009600aa002582e080096012a002582e280096101a002582e4800960c4e00258527800960692002580a881c8a000308450000c0034000305d10000c047c0003013d0000c0e340003038f0000c03b4000307e90000c21dc000300310000c0544000300010012c0e7c004b04110012c0024004b08a90012c01540e210001842280006001a000182e880006023e0001809e80006071a000181c78000601da000183f48000610ee000180188000602a20001845b8000601de00018325800060b96000182e3800060b86000182df800060a360001828c800060a2e0001828a80006004600018012800060736000183018000600aa00018388800060e1e000182db80006000200378007800de0b6a05e08012c2114004b000d0012c1744004b011f0012c04f4004b038d0012c0e3c004b00ed0012c1fa4004b08770012c00c4004b01d50012c056c004b08b70012c03bc004b088d0012c146c004b05190012c145c004b05150012c139c004b00370012c0154004b00490012c1fc4004b03990012c16d4004b0b0b0012c16dc004b03a10012c16e4004b04f10012c16f4004b00570012c01c4004b05c10012c001c004b0b4b0012c1fec004b006d038d4008e0a360023828c8008e0a2e0023828a8008e1152002380128008e004607fa801bc0754006f015b001bc1fa4006f08b7001bc2114006f038d001bc0e3c006f00ef001bc0d44006f000d001bc1744006f064b001bc172c006f05c7001bc146c006f0519001bc145c006f0515001bc00dc00df00090037c1fcc00df00070037c16f400df07fb0037c170400df0b4b0037c01bc00f305ff003cc13c400f3006d003cc015c0e35006f83f8801be0b6a006f8446801be0fd2006f8325801be0b96006f82e3801be0b86006f82df801be0b76006f828b801be1616006f82fe801be125e006f8331801be0a66006f8452801be0502006f83d5801be1096006f8193818f2006f04e7001bc055c006f0151001bc054c006f07e9001bc22dc006f0845001bc0e34006f038f001bc03bc006f064d001bc2234006f000d001bc1744006f064b001bc172c006f05c7001bc170c006f05bf001bc16ec006f051b001bc1464006f0517001bc1454006f0711001bc1fc4006f05b5001bc16dc006f05b9001bc16f4006f05c1001bc2d2c006f0071001bc133c006f04d1001bc13c4006f0729001bc214c006f03a1001bc0174006f005f001bc0404006f0b0b001bc1fec006f0add001bc17f4006f00370037c05c400df006f003cc06e4143d00718422801c6001a007182e8801c60fe2007182da801c60b6e007182dc801c60b7a007182e0801c61696007180ea801c602b6007180ab801c6111a0071802b801c60e660071838d801c60e52007181b3801c600e20079826b801e607420079839a801e6070e0b2a802bc211400af064d002bc017c00af005b002bc2b7400af0663002bc05c400af0b6f002bc186400af051301d64014e0fd2005382248014e074a005384078014e0836005380108014e0012005380948014e00aa005380478014e0e22005380a88293a005308450014c0034005305d10014c0e3c005307e90014c192c005305190014c145c005305150014c146c005306650014c15bc005305250014c147c005300290029c25ac00a7054b0029c192400a70ad90029c220c00a705490029c090400a7036d0029c155c00a705590029c2b8c00a709670029c14c400a705c10029c25bc00a706f50029c1efc00a708770029c0d8c00a705bd0029c082c00a705b90029c203400a705b70029c13dc00a700870029c17c400a7002b0029c2c1400a707750029c069c16c5002b808f8010a005308450014c0034005305d10014c0e3c0053038d0014c1fa4005302b10014c00a40057002b0029c014c00af00ed002bc047c00af013d002bc010400af0477002bc201400af0823002bc219c00af0177002bc1c5c00af05c5002bc066400af05c9002bc21dc0061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8770012c22dc004b01290012c231c10ad00218446800860a920021800680086108a002181c7800860a2e0021829d800860f7e0021811f800861322002182be80086115a002181828008612220021819b800860cf2002181558008605860021813f800860dae0021819181d5a0013088d0004c1524001308450004c0034001305d10004c1464001305170004c14540013051b0004c1994001305b30004c0e3c0013056f0004c16dc001305f10004c14ec001307bf0004c08fc0013057b0004c15f40013054b0004c22b4001309910004c0cdc0013034f0004c0aac001303670004c09fc00130a1d02fd4001e111a000782a48001e108a000780068001e0ba20007828c8001e0a2e0007828a8001e0a36) (ReplayFast.packedGroup 2 0x2d8585800b607a6002d8422800b6001a002d82e8800b60b72002d82de800b60b82002d85a5800b60fd2002d8325800b614ee002d82ea800b60b96002d82e3800b60b86002d82df800b603b6002d80c5800b61416002d8503800b611a2002d8302800b607ce002d81ef800b604ba0bc08012c2114004b038d0012c0e3c004b00ed0012c1fa4004b))))
def a13 : List (Nat × Nat) := [(0,0x3f01980ae054028c13a09004001f40c2019), (3,0x1ab81f80a304e82400c2048018006002200e), (4,0x2e803f01980a304e82400c203000c004401c008), (16,0x3f01a80c90518274132090), (17,0x57028c12004f017804801e004), (18,0x6af2c0028c10006e030813c09a030010004401c008), (20,0x3f01c00cc05702a014609d04882000fa061), (21,0x8003e81e40c205e027813405a019), (22,0x2e884441f80c1051827c13a09804001f40c204d01800bc030011), (41,0x33015c0a8051824010007d030813c098019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d82ef80176067a005d84488017602da09d2802ac0e5400ab0845002ac1fa400ab064b002ac146400ab0517002ac145400ab051b002ac199400ab05f1002ac16dc00ab05b9002ac16f400ab05c1002ac236400ab000b002ac223400ab05c5002ac178c00ab0037002ac172400ab0617002ac1f3c00ab0575002ac0f8400ab05d7002ac172c00ab05c7002ac170c00ab0055002ec249400bb0607002ec0f8c00bb08ad002ec244400bb0bd9002ec182400bb05df002ec137413e90037828b800de0a2a00378422800de0b2600378351800de0a320037828d800de0cca003782f8800de0b6e003781ca800de0fd200378325800de0b96003782e3800de0b86003782df800de0a420037828f800de06c20037801b801760a4e005d82a3801760d2a005d830280176012a03ca802bc003400af088d002bc009400af0517002bc145400af0845002bc146400af051b002bc199400af05f1002bc16dc00af05b9002bc16f400af05c1002bc171400af07e9002bc192c00af05e3002bc164c00af06a3002bc236400af05c9002bc185c00af07cf002bc0ecc00af05d1002bc204400af0395002bc2adc00af0855002bc2af400af0575002bc0f8400af05d7002bc0f9400af05cb002bc171c00af05c3002bc16fc00af0521002bc147c00af0057002ec0f2c00bb09a3002ec297c00bb0539002ec2ce400bb05df002ec181400bb06e5002ec1f5400bb0257002ec05e400bb0379002ec22b400bb0911002ec0f3c00bb0901002ec0cdc00bb027f002ec182400bb018b002ec064400bb0b57002ec217c00bb0359002ec0f4c00bb054301554015e001a005784468015e004a005784228015e0fd2005783258015e0a320057828b8015e0a2a0057828d8015e0cca005782f88015e0b6e005782dc8015e0b7a005782e08015e11b2005782e28015e0b920057830b8015e0f9e005781d98015e0ba2005784088015e072a0057855b8015e10aa0057855e8015e0aea005781f08015e0bae005781f28015e0b96005782e38015e0b86005782df8015e0b76005780058015e00ae005d82ef8017602da005d84e9801760316005d80c680176031e005d80c9801761572005d8390801760d96005d84c1801761616005d81e98017609e2005d8030801760c0a005d853480176079e005d802a8017600ba0063802f8018e098a006384398018e12ea0063858e8018e037600aa8030c13c400c304c10030c290c00c309230030c21cc00c30061058e4015e072a005784228015e0fd2005783258015e0a320057828b8015e0a2a0057828d8015e0cca005782f88015e0b6e005782dc8015e0b7a005782e08015e11b2005780058015e001a005784468015e004a005782e28015e0bc6005781d98015e0ba2005784088015e156e0057842a8015e157a005781f28015e0baa005782e58015e0b8e005782e18015e0b7e005782dd8015e11560057844e8015e079e005783028015e09ee005782608015e00aa005780328015e00ee005780418015e1572005785a28015e13060057858e8015e16160057802f8015e07a60057803481c6a00ab0395002ac002c00ab09db002ac249400ab03d1002ac2dbc07c500498422801260fd200498325801260a320049828b801260a2a0049828d801260cca004982f8801260b6e004982dc801260b7a004982e08012611b2004982e2801260bc600498006801260ba200498547801260b920049843b8012614ee004981ca801260252004981f280126111a004982e5801260b8e004982e1801260b7e004981c6801260096004980168012600ca004980a8801260f82004981008012603fa004980fa8012607be004981f18012607ce004984d180126113a004984888012617b2004981e5801260c0a0049830480126079e004982608276a006f0519001bc145c006f0515001bc146c006f0665001bc17c4006f05b7001bc0e54006f07e9001bc192c006f05cb001bc171c006f05c3001bc16fc006f0523001bc147c006f0361001bc238c006f0605001bc026c006f0095001bc0f7c006f09a301e5400b60766002d8422800b6001a002d82e8800b61022002d81ca800b60fd2002d8325800b60a32002d828b800b60a2a002d828d800b60cca002d82f8800b60b6e002d82dc800b60b7a002d82e0800b6156e002d842a800b6111a002d82e5800b60b8e002d82e1800b60b7e002d8507800b616ae002d81e5800b60c0a002d84d18297a004b07e90012c192c004b08450012c1464004b05170012c1454004b051b0012c1994004b05f10012c16dc004b05b90012c16f4004b05c10012c2b04004b056f0012c1714004b05c90012c185c004b05eb0012c15d4004b03e10012c175c004b05d10012c1754004b05cb0012c171c004b05c30012c15cc004b05710012c242c004b0b4b0012c0f7c004b08ab03034003e07ca000f809e8003e1616000f81e98003e09e2000f828c8003e0a2e000f828a8003e0a36000f83328003e0be2000f82db8003e0b72000f82de8003e0b82000f82e28003e0b92000f830b8003e0f9e000f83f48003e0c96000f84228003e156e000f853b8003e001a000f82e88003e0252000f84088003e0766000f82e58003e0b8e000f82e18003e0b7e000f81e58003e0006000f82f08003e020a000f8007800960012002581ef80096004a002d8302800b610da002d80be800b6021a07248012c04f4004b05490012c2114004b000d0012c1754004b05230012c147c004b025d0012c1a0c004b0bc10012c0dec004b08630012c1c94004b01d104624002602ee0009846880026032a07248003c2114000f05770003c001c0013000d0004c1744001301290004c2234001305490004c1fa40013064b0004c172c001305c70004c170c001305bf0004c145c001305190004c1454001307ed0004c15cc0013056f0004c0024004b05b90012c16f4004b05c10012c29dc004b0ad90012c2d2c004b00210012c2044004b00250016c012c005b09870016c00b4006f0721001bc2b0c006f0349001bc1814006f086b001bc1a240ecd) (ReplayFast.packedGroup 4 0x5b08450016c0034005b05d50016c1fa4005b064b0016c1464005b05170016c1454005b051b0016c1994005b05f10016c16dc005b05b90016c16f4005b05c10016c29dc005b05c50016c1724005b06170016c2234005b05e30016c00dc005b00570016c0f24005b00490016c17e4005b09610016c164c005b08d90016c2b04005b056f0016c17ac005b07cf0016c0e54005b05d10016c2af4005b05750016c0f84005b05d70016c0f94005b05cb0016c171c005b05c30016c16fc005b05bb0016c002c005b005d0016c0154005b04cf0016c135c005b04c10016c1814005b089d0016c177c005b0a690016c2194005b016d0016c0f3c005b09d30016c1b2c005b018b0016c075c005b005f0016c00b400c70b1d0031c0d6400c70ad30031c278400c70b590031c0cf407cd005d842280176001a005d82ea801760fd2005d8325801760a32005d828b801760a2a005d828d801760cca005d82f8801760b6e005d82dc801760b7a005d82e08017614ee005d82e2801760b92005d830b80176111a005d82f180176006e005d802b801760792005d8024801760bf2005d84b0801760b26005d846c801760f9e005d81ca801760ba2005d855e801761582005d82ba8017607c2005d82eb8017607ca005d82e5801760b8e005d82e1801760b7e005d82dd8017600ca005d80c680176005a005d81ac8017615a6005d81848017616b2))
def a14 : List (Nat × Nat) := [(3,0x3f01980a304e824010007d030813406002f00c004401c008), (4,0x2000fa07103701700a004d02500c002200c), (7,0x3f01820a8051827c13a09804001b80c204d0180060022009), (18,0x30414609f04c01bc080018), (22,0x3f01460980480130052018), (27,0x3341820a304c0240062018), (43,0x7e028c13e0980480130060018), (48,0x65d2c004b014607d03880ec06002d014809c02400d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x519002bc145c00af0515002bc146c00af0665002bc17c400af05b7002bc16e400af05bd002bc170400af0b4b002bc1fa400af064b002bc29dc00af05d5002bc13dc00af017d002bc279400af04c1002bc01dc00af0b43002bc266400af0b1d002bc0f4400af0103002bc01ac00af0797002bc09e400af038704a1401260ae6004982b7801260d7a004983c181a1a005f05150017c145c005f00370017c1a2c005f03cb0017c2114005f05190017c146c005f06650017c17c4005f05b70017c16e4005f05bd0017c1704005f07e90017c192c005f002d0017c0dac005f0ad90017c2b04005f056f0017c1714005f05c90017c185c005f05eb0017c1f3c005f03950017c0034005f05d10017c2af4005f0a770017c15d4005f03e10017c175c005f03e50017c2234005f05d50017c172c005f05c70017c170c005f05bf0017c15cc005f06890017c177c005f01770017c2194005f00490017c167c005f00550017c0f8c005f053d0017c2444005f03370017c1824005f00570017c274c005f07170017c0de4005f02010017c17e4005f0af10017c2584005f065b0017c0c0c005f03590017c08ec005f02450017c1684005f02dd0017c1a94005f06f70017c2a9c005f03c90017c1fe4005f06370017c2f44005f052d0017c15a4005f069d0017c004c005f07670017c0534005f002f002ec033400bb0367002ec181400bb095d01e94015e0a320057828b8015e0a2a0057828d8015e0cca005782f88015e0b6e005782dc8015e0fd2005783258015e0b96005782e38015e0b86005781f28015e108a005780068015e0ba2005782de8015e0b820057855e8015e0aea005781f08015e0bae005782e28015e0b920057830b8015e0f9e005782ef8015e1582005782b78015e0bd6005784328015e00aa005781f18015e1222005783048015e02ee005781d98015e10220057855b8015e10aa005782df8015e031e005780c88015e03ae0057802b8017609e2005d84f2801760c0a005d85348017610be03ce802bc211400af0519002bc145c00af0515002bc146c00af0665002bc17c400af05b7002bc16e400af05bd002bc170400af07e9002bc192c00af036b002bc2b6400af03e5002bc003400af05d5002bc0e3c00af038d002bc15d400af0525002bc0f4c00af0275002bc29b400af0b2b002bc0f7400af038704db4015602ee0055828c801560a2e0055828a801560a3600558332801560be2005582db801560b72005582de801560b82005582e2801560b92005583f4801560c960055842280156151e005582748015602d6005580fd8015613a6005580d88015603ae00558594801560fc600558479801560272005581e9801560daa0055813a80156070e0b2a8024c00b4009303e50024c05dc009305190024c145c009305150024c146c009306650024c17c4009305b70024c16e4009305bd0024c1704009305c50024c1724009306170024c1f3c009307e90024c192c009308450024c2b04009305750024c0f84009305d70024c0e540093088d0024c0034009305d10024c218c009308ad0024c07cc009308e10024c20fc009301eb0024c075c00930af90024c1e44009303670024c224c07a500378422800de0a320037828b800de0a2a0037828d800de0cca003782f8800de0b6e003782dc800de0b7a003782e0800de0fd200378325800de005a003781b5800de15b2003782bb800de1582003782b7800de0b8a003782e4800de0c2e003782f5800de0f9e003781ca800de001a003782e8800de157a00378547800de0aea003781f0800de0bae003781d9800de07ca00378446800de0baa003782e5800de0b8e003782e1800de0b7e003781c7800de06b600378290800de0a3e003784d1800de14be0037829c800de0bbe00378302800de1536003780bb800de10ca0037827b800de002a0037812b800de079e0037801b8012610c6004984568012603e6004983c58012614220049844380126107e0049851380126165e004980f58012607a6004982648012616f2004981b38224a006f0845001bc0e3c006f0519001bc145c006f0515001bc146c006f0665001bc17c4006f05b7001bc16e4006f05bd001bc1704006f07e9001bc192c006f036b001bc2b64006f0521001bc147c006f0539001bc2a6c006f0257001bc0f3c006f0015001bc0f94006f04f7001bc15d4006f03e1001bc175c006f0ac1001bc15bc006f05c5001bc1724006f0617001bc17ac006f000d001bc1744006f0865001bc1f3c006f03b3001bc2044006f0ab7001bc2154006f0abd001bc29dc006f05d5001bc00dc009307210024c16b4009303470024c0d640093098f0024c1b940093083f0024c0afc009305130024c27dc009305f90024c0cf41471003782ba800de07c2003782eb800de0fd200378325800de108a0037828c800de0a2e0037828a800de0a3600378332800de0be2003782db800de0b72003782de800de0b8200378560800de0ade003782e2800de0b920037830b800de0bd600378006800de0ba200378432800de07ca003780bb800de06d60037856c800de0baa003781c7800de071a00378292800de00e6003780c5800de0d720037830d800de00d200378100800de03f6003781e9800de0bf2003781f1800de04ea0a6c8016c1fa4005b064b0016c2114005b05190016c145c005b05150016c146c005b06650016c17c4005b05b70016c16e4005b05bd0016c1704005b0ac10016c15bc005b05c50016c1724005b06170016c17ac005b07cf0016c0ecc005b000d0016c1744005b08110016c0e54005b0ab70016c2154005b0abd0016c15d4005b03e10016c175c005b03e50016c2234005b05cb0016c171c005b05c30016c16fc005b05210016c147c005b05e30016c164c005b06a30016c00dc005b00570016c0f24005b002d0024c0f2c009309a30024c297c009305390024c1b9400930b390024c177c009306050024c1f54009303790024c095c009308650024c22b4009309110024c274c009303cf0024c1824009301910024c030c12bd) (ReplayFast.packedGroup 4 0x3c2114000f000d0003c1744000f05190003c145c000f05150003c146c000f06650003c17c4000f05b70003c16e4000f05bd0003c1704000f0b4b0003c2234000f05470003c00bc000f0bd70003c21ac000f03490003c0f94000f05c50003c1724000f06170003c1f3c000f00570003c218c000f08ad0003c20fc000f01f10003c1fa4000f064b0003c2a3c000f08870003c00dc000f002d0003c0dac000f03b30003c2044000f03950003c2adc000f08550003c2af4000f013d0003c001c001f089b0007c003c00bb004b01e44015e108a005780068015e0baa005782b78015e0fd2005783258015e0a320057828b8015e0a2a0057828d8015e0cca005782f88015e0b6e005782dc8015e0b7a005782e08015e14ee005781c78015e005e005783238015e006e005781e58015e005a005781b58015e15b2005782e28015e0b920057830b8015e0f9e005781d98015e0ba2005784088015e072a0057855b8015e10aa0057855e8015e151e005781f28015e111a005782e58015e0b8e005782e18015e0b7e005782ba8015e17b2005782cf8015e06760057818a8015e079e005780248015e06f2005781898015e057e0057841f8015e00ae005d8302801760a8e005d85eb8017604ba005d84358017611be005d85e0801760692005d81ee801760792005d843b80176027a005d80fe801760096089a802bc13a400af0845002bc174400af))
def a15 : List (Nat × Nat) := [(3,0xfc056828c13009003080c005e018), (22,0x1f80a304c0240098018), (23,0x3f01e00a304c0240060018), (27,0x3f01520a304c0240060018), (36,0x8003f01e20ee07403401980a3), (42,0xff060828c13007d03c81c40dc05002680c0052018), (43,0x3fc1f80a304c0240060018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd003bc174400ef08a9003bc0e2c00ef0077003cc299c095500778094801de071600778422801de071a007783f4801de00ee00798240801e6090a007981f8801e611ae0079858f801e600a2007980cc8236a00ef0129003bc0e2c00ef07e9003bc192c00ef05cb003bc171c00ef05c3003bc16fc00ef05bb003bc211400ef038f003bc0e3400ef0517003bc146400ef0515003bc1fb400ef0575003bc146c00ef00e7003bc01c400ef0421003bc129c00ef045f003bc27b400ef0615003bc12a400ef07c7003bc014400ef07cf003bc144c00ef016f003bc04bc00ef0a4b04a6401c600de00718209801c607d200718211801c60f8e00718028801c6025e007184de801c6035e093c8037c002c00df016d0037c274c00df018b0037c06c400df0ab90037c1dd407f1006d8422801b6001a006d82e8801b6075e006d81cf801b60736006d81d3801b60746006d81d4801b6075a006d83ba801b60246006d80c2801b602da006d80d88163a00d7088d0035c151c00d7053b0035c003400d703370035c01ac00db02370036c09fc0555006b8422801ae001a006b82ea801ae0aea006b8446801ae0a2a006b82b7801ae0a76006b81c7801ae0a8e006b82bd801ae0a96006b828d801ae066e006b83a8801ae1222006b82cf801ae005a006b812d801ae0a2e006b834b801ae04ba006b82b8801ae0d1e006b801b801ae04aa006b81b0801ae0ba2006b8292801ae0a3e006b828c801ae0dd2006b802b801ae06b2006b8146801ae00ba006b81b7801ae043a006b83f3801ae0a62006b81c0801ae0652006b834f801ae0d36006b81be801ae070e006b8197801ae00d6006d81cb801b6075e006d81d3801b60746006d81d4801b60742006d8278801b60282006d8091801b60402094e8035c211400d7000d0035c174400d7006b0036c109400db041f0036c104400db03ff0036c104c00db03e90036c105400db01410036c030c00db003304fc401ae108a006b82e8801ae1152006b828c801ae0a2e006b828a801ae0a36006b8332801ae0b66006b802f801ae0b6e006b82fd801ae0be6006b84a4801ae0252006b8031801ae0b82006b8401801ae0ffe006b8400801ae017e006b8277801ae0066006b8497801ae016207b68031c1fa400c7064b0031c172c00c705750031c171400c705db0031c2f4400c705c90031c24b400c7000b0031c13ec00c700f10031c185c00c700ff0031c175c00c7073b0031c1f3c00c7016d02ef4017e1152005f83f48017e0c96005f82e58017e0b8e005f82e18017e108a005f82dc8017e0b7a005f83038017e0c12005f82e08017e0bfe005f84758017e157a005f82ed8017e017e005f80058241200bb06a5002ec1b5c00bb052f002ec0c8c00bb075703594015e066e005784888015e0aea0057828d8015e108a005782ea8015e0a76005781c78015e0af6005782cf8015e0a2e0057828a8015e0d2e005782b78015e0a960057828c8015e05560057813a8015e0ebe0057802b80176123a005d829781a9200af0845002bc0e3c00af0571002bc145c00af07e7002bc0c0400af02c5002bc169c00af0757002bc1b3400af052f002bc1b6c00af0331002bc0ccc00af06d3002bc0b3405d900378446800de005a0037812d800de0a7600378422800de071e003782a3800de0af6003782b7800de0a2e0037828a800de0f7e0037811f800de0a3a00378010800de0afa0037848e800de0a960037834b800de115a00378500800de122200378180800de0eae07648016c2234005b053b0016c2114005b038f0016c151c005b057b0016c15cc005b056f0016c148c005b051f0016c1454005b08e30016c1f6c005b054b0016c008417ad000784468001e108a000780068001e0ba2000782ea8001e0fd2000783258001e0b96000782e38001e0b86000782df8001e0a320007828b8001e0a2a0007828d8001e0cca000782b98001e0ade000782918001e0a3e000781f28001e072a000782f88001e0b6e000782dc8001e0b7a000782e08001e0b8a000782e48001e0c2e000783e78001e005a00078003800de06c200378017800de0c0a003782a3800de0fb6003784d1800de079600378047800de0c0e00378455800de016a003785ec800de16d2003781e9800de10c600378456800de0c1200378315820fa005f03950017c026c005f00950017c0f7c005f09a301e54001e005a0007828c8001e0a2e0007828a8001e0a36000783328001e0be2000782db8001e0b72000782de8001e0b82000782e28001e0b920007830b8001e0f9e000783f48001e0c96000784228001e1582000782ba8001e07c2000782eb8001e072a000781f28001e111a000780068001e0ba2000782e58001e0b8e000782e18001e0b7e0007801b8001e07960007802b8001e10c6000784568001e107e000780f88001e0a2600078003800be0c0a002f827b800be02fa002f84f2800be03c6002f80e4800be15f2002f84e6800be06ce002f844980f4a000f002f0003c2114000f05190003c145c000f05150003c146c000f06650003c17c4000f05b70003c16e4000f05bd0003c1704000f07e90003c192c000f002d0003c0dac000f0ad90003c1714000f05c90003c185c000f0a770003c2234000f000d0003c1754000f05750003c151c000f0bd70003c001c00bb05f9002ec197400bb0245002ec0d1410b5000784468001e0a8e000780178001e17ae000784358001e0692000781f28001e0a320007828b8001e0a2a0007828d8001e0cca000782f88001e0b6e000782dc8001e0b7a000782e08001e0b8a000782e48001e0c2e000783e78001e00ae000784318001e115a0007841f8001e03e2000784228001e001a000782e88001e0fd2000783258001e151e000784438001e005a000781d98001e1022000781ca8001e156e0007842a8001e157a000782ea8001e0b96000782e38001e0b86000783f68001e027a00078003801761136005d8303801760096005d84558261a001f08450007c0034001f05d50007c15d4001f051b0007c197411bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x79820f801e607ee007980fd801e6024a00798580801e60016007980c582ae200ef006b003bc0e2400ef0515003bc15bc00ef088d003bc14ec00ef0845003bc0e3c00ef0547003bc15ec00ef054b003bc0dac00ef0037003bc00b400ef0255003bc096c00ef025d003bc0d8400ef000d003bc174400ef0517003bc146400ef07ed003bc15d400ef051b003bc2a0400ef027f003bc0aac00ef038b003bc0cf400ef006d003bc01e400ef0077003dc112c00f7047f003dc27ac00f7041f003dc117400f7005b04df401e60fd200798325801e60b96007982e3801e60b860079828b801e60a320079828a801e60fda007982ba801e60a3600798433801e613c600798253801e60c2a0aea803bc211400ef) (ReplayFast.packedGroup 2 0x1e6108a00798006801e60ba20079828b801e60a320079828a801e60fda007982ba801e60a3600798225801e613d6007980c2801e200f70575003dc146c00f7033d03a8401e6108a00798006801e60ba200798454801e60a2e0079828c801e60a2a007983f6801e60aea0079828d801e60896007984dc801e609420079823f801e613d6))))
def a16 : List (Nat × Nat) := [(3,0xfc0518260120018), (7,0x10007e03841b00d4068033014609d), (22,0x1f80b0056828c132090), (23,0x30414609804800c405a018), (27,0x1f80ad0518274132090), (43,0x3fc1f20e806403041780a8051828013c09c04c824011c040), (46,0x4001fe0f907403601700b604f0264110086), (47,0x5d106402e816c0ae054028c0dc04f01800a4040011), (49,0x65d078036c1900a302c014009e030014808002200e), (53,0x7f83f01f20c8056828c132090), (54,0x3f01f00f0070032015c0a80518240060010), (55,0xf805182700fa07103701840a004901800a402200e), (56,0x1f00b6054028c13807d03881b80c205002480c002200e), (59,0xff07e032015a0a3050027c132090), (60,0x7e03e01e00e006402b81500a304e0180060011), (61,0x7f83841a80cf0668304146099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x458022801e60c32007984f7801e603b200798540801e61242045e8037c211400df05930037c0e3400df038f0037c0ac400df00210037c00dc00df08ad0037c223400df000d0037c174400df05d50037c15d400df051b0037c25dc00df006f003cc0e2c00f30077003cc28cc00f308430251401be108a006f8006801be0ba2006f8433801be1152006f828b801be0a32006f828a801be0fda006f8037801e60fca007984c0801e6096a00798583801e606ce00798060801e6112604708037c211400df000d0037c174400df08670037c1c6400df01d70037c06c400df00710037c144c00df006f003cc125400f303fd003cc23e400d500718248801c607f20071821d801c602ee00718009801c609f200718513801c609ae006a8037c211400df000d0037c174400df05d50037c1fa400df064b0037c172c00df05c70037c170c00df05170037c146400df05150037c1fb400df051b0037c144c00df09210037c01bc00e304310038c274400e308a50038c119c00e30a110224401be0fd2006f8325801be0b96006f82e3801be0b86006f82df801be0b76006f828c801be0a2e006f828a801be0a36006f8332801be02ee006f8493801be00d6006f81f7801be114a07808035c050c00d704f9030c400de115a00378422800de001a003782e8800de072e003781d7800de073e003781d2800de0752003781d6800de0762003781ce800de09ea003780a1800de0312003784bb800de02ee003784e9800de03e200378289800de03ae06188016c001c005b088d0016c2114005b05730016c15bc005b05230016c147c005b05190016c1454005b05470016c00b4006f025d001bc00dc00d7006b0037c164c00df06890037c18dc0d09006b8446801ae000e006b8016801ae04aa006b812d801ae04ba006b81b0801ae0a76006b8422801ae071e006b82a3801ae0af6006b8006801ae0ba2006b82ea801ae0aea006b82b7801ae0a36006b828a801ae0a96006b8035801be115a006f8037801c6075e007181cf801c60736007181d1801c60752007181d6801c600da007181d8801c60312007180b6801c612ee007180f8801c60a26007183a8801c613a600718147801c6036200718490801c60f1206628037c001c00df006b0037c22b400df05150037c15bc00df088d0037c14ec00df08450037c0e3c00df05470037c15ec00df054b0037c0dac00df00370037c00b400df02550037c096c00df025d0037c0d8400df000d0037c174400df05d50037c15d400df051b0037c01bc00e307510038c0e2c00e3028f0038c224c00e30071003cc25dc00f30867003cc01e401070a670041c19a40f1100798433801e6108a007981c6801e60a2e0079828c801e60a2a007983f6801e60fd2007981ad801e60a360079803c8020e090a008382238020e07e20083846b8020e163e008384ee8020e08ca0083827c8020e03d6008380eb8020e036e008380608020e0b5e008383a18221a00f30867003cc22a400f30517003cc146400f30515003cc1fb400f300790041c202c010704110041c108c010709790041c1054010705bd0041c05a4010700c10041c1704010709d30041c07ac160500798005801e602da007984e9801e603d6007980c5801e603620079855c801e607f2007981fe801e607de00798289801e61242007983c782c8200e308450038c003400e305d10038c22a400e307e90038c192c00e305cb0038c171c00e305c30038c16fc00e305bb0038c145c00e305190038c145400e307ed0038c146c00e304ab0038c108400e309e30038c12b400e304810038c27b400e3046d0038c002c00e301250038c030400e30ab90038c076c1679006f8035801be115a006f828a801be0ade006f8446801be0a76006f8422801be071e006f82a3801be0af6006f82a5801be06d6006f801b801be005a006f812a801be04b6006f812e801be06c2006f8006801be0ba2006f83f4801be0c96006f82e5801be0b8e006f82e1801be0a2e006f828c801be0fda006f828d801be15c2006f803c801be00de007183b7801c6046e00718540801c60556007181b3801c600e2008382558020e0842008384f18020e095a008382408020e0952008382368020e03120083857d8020e03ea008382748020e02de0083809782a2200e308450038c003400e305d10038c04a400e308a90038c145c00e305190038c145400e307ed0038c0d6c00e3051b0038c219c00e300770038c299c00e300710041c2164010704850041c111c010709dd0041c288c08b100778100801de040a04b08035c145400d7056f0035c223400d7053b0035c211400d7038f0035c151c00d7057b0035c152c00d7036b0035c00dc00d7002d0035c095400d7025b0035c097400d703610035c003400d705d50035c01ac00ef007b003bc01b400ef006f003bc08dc00ed006f8422801be001a006f82e8801be1152006f803c801be0106006f8044801be00de008d810080236040a04b08037c022400df08450037c003400df05d10037c04a400df038d0037c145c00df05190037c145400df07ed0037c1fa400df051b0037c01bc011b04870046c1214011b09af0046c0fc4011b08d70046c2c7c011b004b0046c066411b5006f8422801be001a006f82e8801be0252006f80378023607fe008d8211802360096008d80b480236025e008d82c780236033206428037c211400df000d0037c174400df01290037c002c00df016d0037c01bc011b0b3b0046c0fec011b018b055c40226108a00898006802260ba200898094802260a2e0089828c802260a2a008983f6802260aea0089828d80226095600898210802260902008984f7802260952008980a4802260096008982898022609d2008980b780226025e008980fe82532010708450041c0034010705d10041c04a4010705d50041c145c010705190041c1454010707ed0041c15d40107051b0041c0464010708670041c12ac010704210041c1204010709ef0041c12a40107004b0041c144c010704e90041c05bc0107012f0041c07f41299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5190022c1454008b07ed0022c146c008b04ab0022c1234008b04210022c12b4008b09ed0022c12a4008b04370022c11b4008b04f90022c07c4008b017d0022c1304008b01b7047e400de115a003781b0800de108a003781c6800de071e00378158800de0042003782c9800de111a0037829d800de001a003782e8800de0fd200378325800de0b96003782e3800de0b86003782df800de0b760037828b800de0a320037828a800de0fda003782ba800de0a420037828f800de0a3600378373800de041200378372800de06f20037801b801161152004580378011609560045824680116095a004584f68011609520045821b801160242004580a18011609f20045850d8011603e2004582898011602fa) (ReplayFast.packedGroup 2 0x1c600e203ac803cc0e9400f3041b003cc0fcc00f30431003cc13e400f304c1003cc004400f301790513401be0a26006f80bb801be0e2e006f80eb801be0f22006f803580fba008b07e90022c192c008b05cb0022c171c008b05c30022c16fc008b05bb0022c145c008b))))
def a17 : List (Nat × Nat) := [(22,0xfc056828c120018), (27,0x3f81f80f006482c415c0ac0518264120014), (34,0x7f03f01f00f006602e81580a805182700e0030), (53,0x5f010007d03a01b009a01d), (55,0x5d028c13808003f81f40f2071037014009a030), (56,0x2f80f806602b014609c04802000fa07803881b80a0030), (59,0x1f80f805182040e2061), (60,0xcc05602a014609c04802000fa0710370140098030), (68,0x1f80f807803201500a304f01c00c2011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1813e8030604f600c181d8803060f9600c1857d824e2013f009f0060c026c0fed00458446801160a86004581b280116108a004581c680116071e00458158801160042004582c9801160a760045800680116017200458055801ba006f0845001bc0e34006f038f001bc0ac4006f0021001bc164c006f088d001bc14ec006f000d001bc1754006f0575001bc146c006f0361001bc0114006f052b001bc14b4006f0365001bc150c006f0299001bc0a5c006f0a33001bc02ec006f0071001bc02e4006f00bd001bc210c006f00ab001bc01bc006f0257001b402f6060a00bd8352802f6058606a0805cc2114017305d1005cc25dc01730593005cc1754017304d5005cc02e4017b0435005ec0e9c017b03f7005ec122c017b0099005ec05f4017b0015005ec2d54017b0143005ec210c017b010d005ec0c14017b0725005ec0454010500b9826c802e609aa00b98422802e60ba200b982ea802e6040200b9805c802f60c9a00bd80bb802f6027a00bd84fb802f60c3200bd844c802f6023200bd8433802f6030600bd80c0802f6039200bd8495802f6109e00bd856e802f616aa00bd80258100201770845005dc0034017705d1005dc1fa40177064b005dc172c017705c7005dc170c017705bf005dc16ec0177038f005dc0e3401770517005dc146401770515005dc1fb401770575005dc146c017704ab005dc1234017703a9005dc0f0c017704a7005dc27b401770437005dc1274017700ef005dc0484017705d7005dc004c01770051005dc177c017707cf005dc185c017705c9005dc1714017705c1005dc16f4017705b9005dc16dc017705b5005dc215401770a1b005dc1c3c017704d5005dc01cc16a9004581b080116108a004581c680116071e00458158801160042004582c980116111a00458006801160ba2004582ea801160fd200458325801160b96004582e3801160b86004582df801160b760045828b801160a320045828a801160fda004582ba801160a3600458022802ee016600bb8046802ee093a00bb8255802ee091a00bb81d4802ee078600bb8253802ee13da00bb821b802ee025200bb8077802ee0bae00bb8009802ee09f200bb8028802ee0bbe00bb83e7802ee0c2e00bb82e4802ee0b8a00bb82e0802ee0b7a00bb82dc802ee0b6e00bb82da802ee10aa00bb850d802ee0e1e00bb826a802ee00e60b548046c2114011b000d0046c1754011b088d0046c02cc011b038d0046c0e3c011b02b10046c0084011b05930046c1744011b008d005dc01c401770099005dc02ac017704d1005dc1354017704d9005dc02e40177064d005dc05dc0177013d005dc27dc01770619005dc046401770867005dc060c01770181005dc07240177092b005dc213c01770add005dc2d540177004b0200402e6074a00b981f9802e6086200b980a0802e6002200b980bc802e60e4e00b980e481862016708450059c0e340167038f0059c0ac4016705750059c146c0167033d0519402ae108a00ab82e8802ae12ee00ab81c6802ae0fd200ab82ba802ae013200ab8055802ce074a00b38407802ce091e00b381f9802ce086200b3830b802ce0bae00b38028802ce02f200b38532802ce033208da8055c2114015705d10055c25dc015705750055c15bc0157064d0055c05dc015700ab0059c0e5c016707f10059c0eac0167039d0059c005c016704f90059c16d4016705d70059c16dc016705b90059c16f4016705c10059c1714016705c90059c185c016705eb0059c219401670a270059c135c13ed00ab8422802ae0ba200ab82ea802ae015600b381f5802ce002600b3827c802ce00a200b38460802ce023208e48055c05dc015708450055c0e340157038f0055c03bc015705d10055c1754015707e90055c192c015705cb0055c171c015705c30055c16fc015705bb0055c13dc015700150055c282c015700ab0059c204c016703b50059c2154016709370059c26140167084f0059c219c01670a270059c135c13ed00ab800a802ae09ee00ab8028802ae118200ab808c8239201330977004cc211401330575004cc15bc0133049f004cc10d4013303a7004cc0fdc0133048b004cc175c013304f7004cc05f401330015004cc1934013307f5004cc21940133061b004cc289c013301d7004cc135c00d5008d842280236001a008d82e88023612ee008d81c680236071e008d8158802360042008d82c980236111a008d829d802360baa008d83f4802360aea008d828d802360716008d85198023600e2008d8421802360402008d8182802360782008d821a80236074e008d81fb802360916008d82fc8023601de008d830b802360b92008d82e2802360b82008d82de802360b72008d82db802360b6a008d842a802360106008d850d8023606b2008d83e58023604fe02aa8041c0054010704f70041c13540107034d0041c2d54010700730041c2b0c0107070f0041c0d1c010703590350401c6108a00718006801c60ba2007184bb801c6071e007181c6801c60a2e0071828c801c60a2a007183f6801c60a36007181e3801c60fca0071821e801c6075e00718249801c607f6007184dc801c60f9e0071800a801c609ea00718077801c602f60071809f801c600a20071830b801c60b92007182e2801c60b82007182de801c60b72007182db801c60b6a0071842a801c60e1e0071801d801c600e600718382801c609aa09e88022c0d84008b08450022c0e34008b038f0022c0ac4008b00210022c164c008b088d0022c14ec008b000d0022c1754008b05750022c15bc008b05250022c147c008b051b0022c22b4008b07550022c14c4008b034d0022c00dc008b0b2d0022c094c008b08930022c011400e3006f0038c0e2c00e300770038c28cc00e308430251401be108a006f8006801be0ba2006f844c801be12ee006f8456801be00de0071821e801c6084a007181d7801c60926007181fd801c6002a00718260801c609ea007180bd8289a00df00790037c05dc00df07170037c075c00df00710037c144c00df006f0041c01ac07f9) (ReplayFast.packedGroup 3 0x99844c8026615c2009984218026600f2009981568026605520099804c802e602ee00b9809e802e6045e00b981ac802e60e2e00b980cc802e6140600b982ca8103a008b08450022c0e3c008b05210022c147c008b088d0022c14ec008b0a9b0022c0e34008b02b10022c0084008b05930022c0034008b052b0022c14b4008b03650022c150c008b00c10022c02e4008b00450062c0e2c018b02010062c05fc018b08430062c10d4018b03a70062c0fdc018b048b0062c107c018b00bd0062c2794018b03590062c01d413a900c18422803060ba200c182ea803060fd200c18325803060b9600c182e3803060b8600c182df80306103a00c1804f80306072e00c181d280306074200c1853a80306074e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88d0022c14ec008b00370022c2a6c008b038d0022c0ac4008b00210022c164c008b000d0022c1754008b00450046c2074011b00c10046c09cc14e90045801b80116008a008d842280236001a008d82e88023612ee008d81c7802360a42008d828f80236111a008d829d802361536008d81c6802360562008d8010802360b26008d804680266115a) (ReplayFast.packedGroup 0 0x8b08450022c0e3c008b05210022c147c008b))))
def a18 : List (Nat × Nat) := [(27,0x7e03c01920b1056028c132090), (34,0x1f80f007003241580a304c82400fa071), (55,0x7f03f01980ba05602a014609c04802000e2030), (56,0x1f80e006602b014609c04801f00e2030), (65,0x6c02e013207d028013c09a030016805402200e), (79,0xbf40ac05401c4062011), (85,0xff07003301580a304e024010007d0388100060014), (89,0x3fc1c20cf0648304146099), (93,0x3f01e00e006602b014609c04801c0078030), (94,0x10007c83d01920c505c0280132094)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b002dc0c5400b70075002dc072400b70049002dc2e8c00b70313002dc07f407590019801b80066111a001980388006604ce0019812c8006606c20019842280066001a001982ea80066008a0019843480066071a001981c780066056200198010800660b26001982e8800660032005b81cb8016e074a005b81ce8016e0736005b81cf8016e09f2005b83e58016e002e005b852d8016e1502005b83b78016e010a005b83318016e0742005b802d8020e017e08b8800cc0d6400330037000cc223400330071000cc099c00330361000cc21140033000d000cc175400330045000cc21a40033056f000cc0e340033038f000cc0ac400330515000cc191c00330021000cc164c0033053b000cc1fa40033064b000cc172c003305c7000cc170c003305bf000cc16ec003300190041c0c54010700490041c0b0c010702bf0041c1a840107052b0041c0aac0107027f0041c1f2c010709850041c012c07ed0019845680066010600198028800660032008782528021e03e204a08041c0fcc010703fd0041c0fac010703f70041c0fe4010703e90041c0054010704f70041c07d4010705130041c296c010701c903c6401c6108a00718006801c60baa00718446801c6006e00718022801c610d2007182b7801c6071a007181c7801c605620071828a801c60c8e007182b9801c60b2600718343801c60042007185d8801c60eaa0071804c801c607160071819d801c600e2008380418021e0032008781f98021e07d6008781fb8021e07f2008781f48021e02fa0087827b8021e0a26008784f28021e0392078c800cc13e400330051000cc0064010f04350043c122c010f041f0043c1f24010f00950043c05f4010f006b0043c072414b5008384468020e108a008380068020e0ba2008381cb8020e074a008381d88020e075a008383e58020e1502008384508020e0cc60083831580e8200e3033b0038c0e2c00e308450038c175400e3056f0038c0e3400e3038f0038c0ac400e305150038c191c00e30bb10038c011400e308690038c164c00e305d10038c01c40107036f0041c0afc01070a9f0041c020c010f039d0043c0e6c010f039f0043c021c012d008384548020e011e00838041802e6086a00b98218802e607d600b98094802e6027a00b98396802e6002600b980a881c3a01070083005cc0044017300b7005cc12540173048b005cc2bec01730129005cc0504113500b78008802de09ee00b78090802de143600b78387802de09aa00b7803982d52010703f30041c0fdc010701210041c005401070a0b0387401c60676007181c5801c60a7600718422801c60ba2007182ea801c60a4a00718291801c60a420071828f801c600e2008384558020e14ea0083818b8020e016a008381b38020e050e0083835f8020e0a62008381a58020e069a0083805c8020e016e0083805d8020e09820083804a8020e010600c181f98030607fa00c181fb80306121203ee805dc10d401770431005dc0fac0177043f005dc10040177042b005dc04f401770013005dc13e401770afb0566402de07d200b7805b80ffa01730397005cc0e94017303b1005cc0e74017303a7005cc005c01730afb005cc047c0e9d0099801b80266111a0099842280266001a009982ea802660ade009981c680266071e00998158802660a2a00998323802660ae6009982c9802660d0e009985d880266008a009984348026600420099829d802660ba2009985f0802660d56009983da80266062a0099816180266057e009980378026606b20071803880266011e009981ce8026607360099804380e7a011f07e90047c192c011f05cb0047c171c011f05c30047c16fc011f00990047c1fdc011f008f02134026601160099804a81042011b03eb0046c022c07d90071804b801c6115200718046801c6013200718038802e607fa00b980f880fe201330495004cc07c40921009781cb8025e074a009781d88025e073a009781d38025e07360097827c8025e002e009784f98025e02fa009780ac82942011b08a90046c020c011b03f30046c0ff4011b03eb0046c0fdc011b01210046c2bec011b00150046c04f41135008380388020e08620083824a8020e0916008380088020e15f6008380948020e0282089a8038c048400e300130038c286c00e3070f0038c020c00e301510038c10d400e30793021f401be0a76006f8154801be0a5606a08022c2114008b038d0022c0e3c008b02b10022c15d4008b051b0022c0d14146500378422800de071a003781c7800de056200378010800de0b2600378446800de0a7600378006800de0baa003783f4800de0c96003782e5800de0b8e003782e1800de0b7e003782dd800de0a2e0037828c800de0a2a003783f6800de0aea00378290800de0a3e0037828d800de006e0045854d80116008a006f8255801be091a006f81d4801be13da006f821b801be0842006f8009801be09f2006f80be801be012a006f852d801be0176006f80e4801be1466006f81c5801be0686006f8035801be0a2604a88022c00dc008b08450022c0e34008b038f0022c0ac4008b00210022c164c008b088d0022c14ec008b000d0022c1744008b05d50022c15d4008b051b0022c25dc008b00450037c1f9400df043d0037c2cd400df03af0037c124c00df03fb0037c218400df00150037c13d400df00970037c130400df017b0037c01c400df0a270037c0e2c14650045842280116071e00458290801160a3e00458446801160a760045801b801161536004581c680116056200458010801160b2600458006801160baa004582ba801160a3600458022801be0cba006f8125801be1466006f842e801be0166006f81c5801be0686006f81b9801be0d92006f82b4801be0ace006f8046801be00de009982a180332011b08450046c1744011b05d50046c1fa4011b064b0046c172c011b05c70046c170c011b05bf0046c2074011b009f0046c29d4011b06670046c09cc011b03970046c0ec4011b06630046c0e84011b03ad0046c0d9c011b04f90046c06dc1295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x793002dc0d4c00b70a87002dc125400b70543002dc09d404dd001384228004e001a001382ea8004e0ade001381c68004e071e001381588004e0a2a001383238004e0b26001382e88004e0a2e0013828c8004e0fda001383f48004e0a36001380768004e0242001380098016e0286005b805b8016e0e1e005b84068016e086a005b80a88016e0b7a005b83c98016e0b82005b84d98016e0b8a005b818a8016e0b92005b80248016e10ee005b81898016e0b1a005b80fe810ea002f0845000bc0034002f05d5000bc15bc002f038d000bc0e3c002f02b1000bc1454002f0647000bc164c002f05d1000bc0e5c002f03a5000bc0e74002f03a7000bc0e6c002f0097000bc13e4002f0017002dc05f400b7) (ReplayFast.packedGroup 2 0x2708450009c0034002705d10009c22a4002705930009c0da4002707e90009c192c002705250009c148c002704f90009c004c00b708d9002dc10c400b7048b002dc106c00b70449002dc004400b70129002dc050400b704c1002dc1c3c00b7003b002dc01cc00b70151002dc2a4400b7072b002dc1dac00b7))))
def a19 : List (Nat × Nat) := [(9,0x4001f80f107003241820ae05602a014607d018008003a011), (11,0x2000fc07883801920ac054028c13809003e80c0040010), (12,0x7e03241580a304c82400fa021), (27,0x3f01e00c9056028c132090), (34,0x3c41c20cf0648304146099), (55,0x8003601820b00500264110040), (56,0x7e03241600ac051826412007d), (70,0x2b81580a304e00c4038011), (71,0x15c0ac054028c062011), (91,0x7d027813406002d010007402200e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f30038c16dc00e302b30038c16e400e305bd0038c170400e305c50038c172400e306170038c292400e308770038c1f3c00e302010038c07d400e301fd0038c051400e309ed0038c218c00e3083f0038c161c00e3089f0038c2f6400e309110038c03e400e303e90038c0fb400e3099903c04016e0022005b80a082a42006f018b001bc00fc006f088d001bc14ec006f0845001bc0034006f05d1001bc1754006f038f001bc145c006f0519001bc1454006f07ed001bc15d4006f0571001bc15bc006f051b001bc1524006f07bf001bc08fc006f057b001bc15f4006f054b001bc22b4006f0a01001bc2444006f0337001bc167c006f02ab001bc0aa4006f0367001bc09d4006f0253001bc1ba4006f0015001bc0d4c006f060d001bc15b4006f0551001bc0c1c006f05a7001bc1d5c006f0657001bc1bfc006f02cf001bc1a5c006f02ed001bc227c006f037d001bc0084006f09ef001bc05e4006f0201038b400860292071c800ac1474002b023f000ac1524002b05b1000ac0b4c0de50005800980016111a0005829d80016108a00058006800160ba2000581c780016071a0005828b800160a320005828a800160fda0005828d80016078e00058257800160fca0005821e80016075e0005843c80016090e000584dc800160f9e000581598001601d20005807580016024a0005830b800160b92000582e2800160b82000582de800160b72000582db800160b6a0005842a80016000a001582a4800560f7e0015811f800560afa001584568005614020015819b80056122a001584da80056055600158154800560096001581b38005604a6001581b0800561302001585ab8005615d60015803f8257a000b03c70002c2114000b000d0002c1744000b038d0002c0e3c000b00130002c121c000b00eb0002c0ebc000b07e50002c1f3c000b06170002c1724000b05c50002c1704000b05bd0002c16e4000b05b70002c16d4000b08550002c21e4000b02b30002c039c000b08070002c0494000b043d0002c2234000b053b0002c1754000b05170002c1464000b05150002c1fb4000b05210002c147c000b051b0002c0fec000b00510002c13d4000b00110002c0054000b04250002c0014004303610010c026c0043008b0010c1a54004304ab0010c1ffc004303470010c22ac00430a750010c24a4004309b50010c0d9c0043003f057a40016087a0005800980016090e000581d78001607f6000580288001609ea0005800880016002a00058212800160a2a0005828c800160cfe000581e380016108a00058006800160ba2000581c680016071e00058075800160fca000583e7800160c2e000582e4800160b8a000582e0800160b7a000582dc800160b6e000582da8001610aa0005843c8001605660005807380016100e0005852580016024a00058446800160a76000582ea800160a2e000583f6800160aea000582b9800160ade0005828d8001616ae0005801d8001601fe000580a880016000a0021826a800860e0a002184a98008606e60021809b8008606a6002182f3800861032002181628008602560021807880086115e0021800c800860cf600218255800860dba0021803b8008605b20021816b80086115a0021836980086065e00218238800860066002184da80086046e0021813f827ea00330521000cc147c0033086f000cc098400330347000cc1a4c00330379039d4001600a20005842280016001a000582e880016024a000581e380016071a000581c78001601d6000583f2800160f9e0005830b800160b92000582e2800160b82000582de800160b72000582db800160b6a0005842a8001616ae000580c580016023a0005807f8001600e60005801d8001600220005827a800160ade0005807480016102a000582b9800160ae2000585108001613d200058287800160bde0005807980016000a0019825580066113e00198437800660962001981a380066025e001980b381cea002f033b000bc0c540d510005842280016001a000582e88001601e60005802880016078e000581c680016071e00058075800160fca000583e7800160c2e000582e4800160b8a000582e0800160b7a000582dc800160b6e000582da8001610aa00058073800161496000580928001610c2000584738001602ca0005808d8001609760005841680016000a0017839d8005e0256001780a78005e10320017828282a42002b03c7000ac2114002b000d000ac1744002b038d000ac0e3c002b00eb000ac0ebc002b07e5000ac1f3c002b0617000ac1724002b05c5000ac1704002b05bd000ac16e4002b05b7000ac16d4002b0855000ac15bc002b00e9000ac2054002b0125000ac2234002b0573000ac15c4002b000b000ac1304002b0095000ac2134002b08cb000ac2884002b0065000ac143c002b0925000ac17bc002b04b1000ac22c4002b091504564004e111a001384228004e001a001382e88004e0baa001381c78004e071a0013828b8004e0a320013828a8004e0fda001382b98004e0ae2001382b78004e0a36001382c98004e0562001380108004e006e001384348004e008a00138009800561372001581e3800560fca0015821e80056075e001582498005607f6001582128005602520015809f800560f9e0015827a80056012a00158008800560c9a001580778005601da001580288005609820015830b8005614960015840a800560b92001582e2800560b82001582de800560b72001582db800560b6a0015842a800560e1e0015801d8005600ca0015803980056023a00158461800561522001584f4800560cd6001582658005602ea00158083800560972001582f780056105a001585298005601ea011a8009c21140027000d0009c17540027088d0009c00dc002700450009c21a40027038d0009c0e3c002702b10009c0084002705930009c1744002700710009c0d84002702590009c099c002700190009c005c002708a90009c004c002b03f3000ac0fac002b03e9000ac0484002b0015002dc13dc00b70a5b002dc01cc0e1d) (ReplayFast.packedGroup 3 0xa90043c01a4010f07350043c07f4089d0085803a80216150e0085823780216163a008580fe80216025e008580b382a820107088d0041c22b4010709110041c020c010b04410042c01a4010b0075022a4020e0fd2008383258020e0b96008382e38020e0b8600838041802160ffe0085830380216089a008582e080216113e0085858e802161162080a8041c276c010700690041c01d4010704150041c227c08d900758292801d60a46007582a1801d604ea026e8038c054400e300650038c211400e3038f0038c0e3400e300e70038c15dc00e307e90038c192c00e305cb0038c171c00e305c30038c16fc00e305bb0038c146400e305170038c145400e3051b0038c199400e307ed0038c17cc00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8380748020e102a008384468020e0ae6008382b88020e01060085804380216010a009784318025e0966009782f78025e03fa009780978025e02ce0aa08043c13dc010f) (ReplayFast.packedGroup 0 0x8381a98020e037e008380cf8020e00ca008382b78020e108a008381c78020e071a))))
def a20 : List (Nat × Nat) := [(2,0x3f01c00ac051826412007c), (9,0x1f80c9056028c132090), (10,0x19a0c50608274134099), (11,0x3fc1e20ec068033c1820b0), (12,0x2900f106082e01520a302c0140092046), (16,0x8f018409e03e010007c03400e), (27,0x2220fc064028c13a09904801f40c205001800b404000e), (45,0x8e01f40c202d0100074034011), (56,0x88830414609c03e81840a004f02480b404001c), (58,0x1fe0c105d828c13403a), (65,0x11107e02b81580a304801f80fa07403801a80c205c02480e006002d0158090036011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5230042c1484010b07f70042c24b4010b03610042c023c010b027d0317400fe0b8a003f82e4800fe0c2e003f83e7800fe108a003f8006800fe0ba2003f82ea800fe0fd2003f8325800fe0ae6003f82b8800fe0a46003f8290800fe06ba003f844f800fe0bbe003f8485800fe1576003f8530800fe04ae003f813e818ba006f0141001bc13e4006f080d001bc16f4006f05c1001bc1714006f05c9001bc2114006f038f001bc0e34006f0577001bc10c4006f02b3001bc039c006f07e9001bc192c006f05cb001bc171c006f05c3001bc16fc006f043b001bc144c006f01fd001bc04bc006f0aa3001bc2924006f015f001bc06bc006f01d5001bc1dd4006f0619001bc1fdc006f050d001bc1f54006f0b1d001bc0d1c006f00f3001bc059c0e7500338446800ce0a7600338422800ce001a003382e8800ce02a20033801b800ce007e00338042800ce011a00338038800ce0282003380198022e0876008b80fe8022e025e072c8019c0d84006701510019c03fc0067088d0019c21140067000d0019c1744006705d50019c148c006705210019c022c0067062f0019c09cc0067027d0019c09ec0065008d829d80236108a008d81c7802360ade008d82a4802360f7e008d82bd81d52010b00510042c012c0109003380a8800ce007600338038800ce0f260033802d800ce081e00338019811ca0117008b0046c0d84011b088d0046c2114011b000d0046c1744011b05d50046c1fa4011b064b0046c023c011b044f0046c02b4011b07ff0046c07f4011b012f0046c066c011b00190046c1704011b008d004cc045c013300510558400fe006e003f81b0800fe007e00998446802660a760099842280266001a009982e8802660fd200998325802660b96009982e3802660b86009982df802660b76009984568026612220099819b8026600fe0099804b8026600e20099805480266046e0099805780266055a009981b38026604ea0099813e80266011e0099845480266113e0099805680262015f03610057c2114015f05d10057c1754015f05430057c0a14015f0a750057c023c015f08a90057c227c015f00ad0057c1004015f04290057c109c015f00c3004c402b60fd200ad8325802b60b9600ad82e3802b60b8600ad828b802b60a3200ad828a802b60fda00ad828d802b6013600ad80458278a015307e90054c192c015305cb0054c171c015305c30054c16fc015305bb0054c0d84015303370054c01fc015308450054c1744015305170054c1464015305150054c1fb40153051b0054c0aa4015307b30054c150c015303670054c09fc0153027d0054c023c015308a90054c227c015300990054c026c0153008b04f1402660802009982158026602920099801981c72012f053b004bc1524012f023f0154401c600e203ea803fc0d6400ff0051003fc012c00ff02a9003fc1ecc00ff0549003fc09fc130900378057800de00fe00378422800de071a003781c7800de01d6003782bb800de002600378446800de001a003782e8800de0baa003783f4800de0c96003782e5800de0b8e003782e1800de0b7e003782dd800de0a320037828b800de0a2a0037828d800de0cca0037801b8025e06b2009780288025e0096009780418025e09ee009780428025e115a009784888025e066e009780438025e1026009782f98025e076a009784c28025e0f020097842a8025e0b6e009784278025e0ede009782dc8025e07da009781f78025e0b7a009780348025e017e009782e08025e169607128043c14ec010f08450043c0e3c010f056f0043c1454010f05490043c15ec010f02ab0043c152c010f03670043c09d4010f027f0043c09f4010f00150043c101c010f04050043c100c010f03530043c130c010f00690056402160a760085842280216071e008582b780216010a008782a48021e0f7e008782bd81d52010b019f0042c03fc010b053b0042c1fa4010b064b0042c172c010b05c70042c170c010b05bf0042c16ec010b08450042c0e34010b05190042c145c010b05150042c146c010b06650042c1fb4010b05f30042c2614010b03f90042c16dc010b0a810042c144c010b01fd0042c1dd4010b012f0042c16e4010b06090042c0fa4010b04df0042c272c010b0aa10042c27b4010b00f7000c4020e108a008381c78020e071a008382b78020e0862008381f58020e0802008381598020e0a92008383df8020e14020754801bc0544006f0065001bc2114006f038f001bc0e34006f00e7001bc15dc006f088d001bc0034006f05d1001bc1fa4006f064b001bc172c006f05c7001bc170c006f05bf001bc15d4006f00370041c2034010704390041c10c4010705bd0041c175c010702b30041c1704010705c50041c1724010706170041c2924010708770041c1f3c010702010041c07d4010701fd0041c0514010708630041c177c0107083f0041c161c0107089f0041c2f64010709110041c03e4010707f70041c109c010709df0214400de002600378446800de0a7600378422800de001a003782e8800de071e003782b7800de010600378038800de0a92003783df800de047e0037801b802160af600858454802160eaa0085845680216066e0085813e80aaa010704f70041c067c010701510041c01cc0107003b0041c2114010705770041c22340107000d0041c1744010705d50041c0e3c0107038d0041c145c010705190041c1454010707ed0041c15d4010705230041c14840107051b0041c0044010701410041c1e4c0107073d0041c016c010704cb0041c1354010704d90041c2abc010709e90041c05e4010701730041c020c010b00850043c22b4010f03370043c09f4010f084f0043c2f64010f03190043c18e4010f048d0043c27bc010f02e30043c0acc010f09d90043c256c08d90085842280216001a008582ea80216010a008784278021e17b20087859680222010b056f0042c2114010b038f0042c0e34010b00e90042c2054010b05730042c15c4010b08630042c12cc010b05ef0042c07f4010b012f0042c059c1541) (ReplayFast.packedGroup 3 0x8ad001fc0cdc007f0085001fc025c007f09c7001fc0d84007f03470388400de108a003781c7800de071a00378074800de0ade00378406800de0b7a003782e0800de0b8a003782e4800de0c2e003782f5800de0f9e003781dc800de001a003782e8800de01d6003783f4800de0c96003782e5800de0b8e003782e1800de0b7e00378302800de0b6e003782da800de10aa003782ba800de0872003782eb800de111a0037801b800fe115a003f8042800fe113e003f82ef800fe0402003f857e800fe0332003e8042c0ee4010b08450042c1744010b038d0042c0e3c010b00eb0042c1fa4010b064b0042c172c010b05c70042c170c010b05bf0042c1814010b05b70042c16d4010b08550042c1754010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x845001bc0034006f05d1001bc0e34006f038f001bc03ac006f07e9001bc192c006f05cb001bc171c006f05c3001bc16fc006f0605001bc16dc006f05b5001bc2154006f0005001bc00cc006f0013001bc2234006f053b001bc1464006f0517001bc1454006f051b001bc1994006f0521001bc00dc007f05f3001fc1efc007f023f001fc0234007f) (ReplayFast.packedGroup 0 0x1bc0ee4006f))))
def a21 : List (Nat × Nat) := [(25,0x4441f80ac051826412007d0308140092011), (27,0x7e03801580a304c82400c205002480b0040011), (56,0x8883041580a304e01f40c2050027812404001c), (63,0xba410007f83041700b00308100042011), (65,0x1f80c1056028c14009902600b003c01c), (67,0x27410007f83201820b6051828013a09902000f005a01e), (70,0x1f80f8060828c13a099), (75,0x2000c10580274132040), (86,0x1e00ae05180c405a011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x2e0fea000b82c18002e0fd2000b82fc8002e0c2e000b82ba8002e093e000b82eb8002e111a000b84928002e107e000b84568002e1222000b822e8002e16be000b826e8002e0896000b84fa8002e17b205de8001c0014000700130001c22340007053b0001c21140007000d0001c1744000707e90001c192c000705cb0001c0e34000705190001c145c000705150001c146c000706650001c002c000705db0001c10bc000707fd0001c0efc000705c10001c13dc000705c90001c16f4000705b90001c16dc000705b50001c000c0023008d0008c1214002305f30008c07f4002300510008c050400230011000ec2acc003b0877000ec1634003b0151000ec00cc003b0069000ec02540831000380098000e0fd2000383258000e0b96000380058000e0bb6000382e08000e0b7a000382dc8000e0b6e000382da8000e000a000382178000e09ee000382418000e077e000384468000e108a000380068000e0ba2000382ea8000e071a0003828c8000e0a2e0003828a8000e0a36000383328000e115a000384888000e08b20003800e8000e0d2e000380428000e0832000380418000e0982000382f98000e00a2000380088000e00660003801d8000e00ca000380398000e0e820003802d8000e0e56000384f48000e0972000382878000e0a12000382f08000e0006066e8019c21140067038d0019c22fc006708550387400761222001d83f4800760c96001d82e5800760bb6001d82e0800760b7a001d82dc800760b6e001d82da800760ffa001d82e4800760c2e001d82ba800760906001d82eb80076077e001d8422800760ba2001d81c6800760a2e001d844f80076007e001d82408007602f2001d804d800760402001d8532800760316001d80cc8007610ae001d846d80076068e001d804180fc2001700050005c004c0017088d0005c14ec001708450005c0034001705d10005c0e3c0017038d0005c145c001700eb0005c00cc001700370005c012c0017001d0005c22b4001709110005c002c010f008b0043c0d84010f02570043c021c013308bd004cc22a401330011004cc22ec01330929004cc209c0133034700414022e0a46008b82908022e0a3e008b834a8022e068e008b84948022e0696008b84548022e04fa06c08043c0d84010f02570043c22a40f31000b84888002e108a000b81c68002e071e000b80758002e0ba2000b82ea8002e0fd2000b83258002e0b96000b82e38002e0b86000b82df8002e0a36000b828c8002e0a2e000b828a8002e0d2e000b80428002e117a000b845d8002e0106000b800d8002e0016008783018021e076e008782db8021e0b6a05e08041c08fc010500858291802160a42008581b080216011e0085813e818ba003b04f7000ec2114003b038d000ec0e3c003b00eb000ec14ec003b000d000ec0234003b0069000ec006c003b000b000ec03ec003b00fd000ec108c003b03e9000ec07f4003b0141000ec0044003b0589000ec1cb4003b04cb000ec06bc1541001b84228006e0ba2001b82ea8006e0fd2001b83258006e0b96001b82e38006e0b86001b82df8006e0a46001b82908006e1252001b81a58006e1152001b800d80076003a00858413802160022008584268021606c20085804f80216012a0085835f80216062e04208034c211400d305d10034c175400d305230034c148400d307d50034c0d1c00d309290034c0d2c00d308a90034c095c00d30b2d0034c0c5c0d7d004b827b8012e108a004b81c78012e071a004b80738012e0aee004b80748012e111a004b829d8012e001a004b82e88012e0fd2004b83258012e0b96004b82e38012e0b86004b82df8012e0b76004b82e68012e0a32004b828b8012e0a2a004b828d8012e0cca004b80288012e00960069803480216011a008582f98021607e6008581fc80216130a008582db802160566008582898021603fa00858097802161502008582dc802160f02008582de8021609be008582e0802160b8a008582e48021610ee0085803f8021607d2008583ea80216068e0085804380216010a008b807b8022e01e6008b80788022e1542008b856f8022e0bee008b83f18022e03b2008b80dc82d72010f01fd0043c057c010f01ad0043c1cc4010f09c50043c04d40fc5008583f4802160c96008582e5802160b8e008582e1802160b7e008582dd802160a2e0085828c802160a2a008583f6802160a360085800c802160e76008580b4827b200ff000b003fc130400ff0095003fc1dd400ff01a70492401a6009600698028801a606b200698422801a6071a006981c7801a601d600698446801a60a7600698006801a60ba2006983f4801a60c96006982e5801a60b8e006982e1801a60b7e006982dd801a60a2e0069828a801a6115a00698488801a6066e0069803f801a606c20069801f801a60d2e00698041801a61026006981da801a610aa00688041c0cdc0107053b0041c1524010706790041c1d94010702ab0041c0c040107027f03ab401a6108a006982ea801a60fd200698325801a60b96006982e3801a60b86006982df801a60b760069828c801a60a2e0069828a801a60a3600698332801a60f02006981f4801a6130a00698005801a6109e006983b7801a607da006981f7801a6017e0a8c801fc1fa4007f064b001fc172c007f05c7001fc170c007f05bf001fc16ec007f053b001fc0cdc007f007f001fc0d84007f0911001fc012c007f0051001fc0d64007f04f7001fc2114007f05d1001fc1464007f0517001fc1454007f051b001fc1994007f07ed001fc227c007f0257001fc22a4007f003f0034c1e0400d309ed0034c0fb400d309850034c080400d3076f0034c0fbc00d300bf047b400fe0a76003f8422800fe0ba2003f828b800fe0a32003f828a800fe0fda003f82ba800fe0a36003f82a4800fe010e003f8155800fe0162003f81b3800fe04ea003f813f800fe080e003f8201800fe13de003f8034800fe030a0712801bc2114006f0577001bc2234006f0037001fc0d64007f0051001fc012c0105
def a22 : List (Nat × Nat) := [(1,0xfc07002b014609904801840a0011), (5,0xe284a01f80e4070028c12006403001300920300148090022008), (13,0x8802b01500a304e014008002d0100044010004), (25,0x16002200a3028013c06002d010004802200c), (52,0x8803e01900c105c02a414605002000b4040011), (63,0x1f40f206102480b4052011), (65,0xff07c830416c09d04c822010c040), (66,0x7f833c1820ac054028c062011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1536 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1536 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1536 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1536 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1536 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1536 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1536 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1536 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1536 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1536 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1536 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1536 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1536 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1536 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1536 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1536 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1536 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1536 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1536 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1536 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1536 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1536 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1536 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1536 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1536 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1536 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1536 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1536 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1536 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1536 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1536 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1536 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1536 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1536 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1536 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1536 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1536 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1536 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1536 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1536 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1536 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1536 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1536 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1536 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1536 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1536 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1536 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1536 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1536 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1536 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1536 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1536 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1536 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1536 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1536 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1536 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1536 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1536 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1536 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1536 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1536 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1536 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1536 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1536 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1536 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1536 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1536 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1536 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1536 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1536 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1536 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1536 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1536 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1536 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1536 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1536 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1536 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1536 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1536 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1536 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1536 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1536 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1536 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1536 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1536 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1536 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1536 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1536 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1536 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1536 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1536 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1536 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1536 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1536 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1536 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1536 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1536 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1536 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1536 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1536 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1536 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1536 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1536 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1536 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1536 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1536 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1536 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1536 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1536 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1536 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1536 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1536 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1536 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1536 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1536 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1536 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1536 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1536 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1536 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1536 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1536 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1536 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1536 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1536 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1536 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1536 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1536 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1536 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1536 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1536 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1536 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1536 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1536 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1536 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1536 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1536 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1536 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1536 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1536 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1536 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1536 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1536 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1536 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1536 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1536 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1536 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1536 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 18, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1536 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9426) : outRef i%2≠0 → outRef i/2<1536 ∧ newAt (outRef i/2)=i := by
  by_cases he0_74 : i<4736
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
      · by_cases he0_9 : i<576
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
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_13 : i<832
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · by_cases he16_17 : i<1088
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_32 : i<2048
          · by_cases he27_29 : i<1856
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
          · by_cases he32_34 : i<2176
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
    · by_cases he37_55 : i<3520
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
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
        · by_cases he46_50 : i<3200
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
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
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
      · by_cases he55_64 : i<4096
        · by_cases he55_59 : i<3776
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
              · by_cases he62_63 : i<4032
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
        · by_cases he64_69 : i<4416
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
            · by_cases he71_72 : i<4608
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
  · by_cases he74_111 : i<7104
    · by_cases he74_92 : i<5888
      · by_cases he74_83 : i<5312
        · by_cases he74_78 : i<4992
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
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
        · by_cases he83_87 : i<5568
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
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
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
      · by_cases he92_101 : i<6464
        · by_cases he92_96 : i<6144
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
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
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
        · by_cases he101_106 : i<6784
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
    · by_cases he111_129 : i<8256
      · by_cases he111_120 : i<7680
        · by_cases he111_115 : i<7360
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
        · by_cases he120_124 : i<7936
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
      · by_cases he129_138 : i<8832
        · by_cases he129_133 : i<8512
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9426 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9426 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9426 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9426 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9426 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9426 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9426 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9426 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9426 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9426 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9426 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9426 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9426 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9426 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9426 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9426 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9426 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9426 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9426 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9426 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9426 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9426 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9426 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9426 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1536) : newAt i<9426 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := newPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
