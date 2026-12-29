import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x16ad05741084b8113480010e086c110c7ee4141049410503b40d10261e8d02507a083206ac83306a882f069c82e40901021e9c1011e840fe1e8036e0dec3b2149503940c5023134102216cc5b2066502105b416c13244cd03d84ca03d41e607841e0060418005f416605a016703980e3 else (if page < 2 then 0x3a68ee032e8e1b3728cdf2d7cb0d2d80b612e4107841dd07541a105e415904740bd07427fcada2d0d07341709a826a4ac82ced06f41a9066418105b415504e411503d40d902c22288902a34a8c2d048172074a6c29a905a411102b1cdc640163502a1af88d61ae88dc1aec8d44161043 else 0xc283090c203060c102fb0be82f90be02f60bcc2f20bc0bb12eacba42e4cb912decb452cf8b2f2c70adf2b48ac92adca9f2a38a6d28ec93c23ec89120e881e1eb07531b7c5bf16704d911b02da07ac172033cff93fd0ef73f28ed73b54e8f3fc4e3b3ebcfe9273cf3525d49793ac0f33)) else (if page < 4 then 0x19a466819706591960652194064e193464919185fa17e45f817c85f017bc5ee17ac5ea17a45e4178c5e2177c5de17745ce17345cc172c5ca17205c717185c517085c1145c51614244f7120c48111f04770d1c3460cf033b0c9c3260c943240c7431c0c6c31a0c5c3100c3c30e0c3430c else (if page < 5 then 0x2524b6f2ce4b3a16f04d6121863522186332774634220c58a15dc98516187891e20787251c9451e1875a1d644aa11e847606400f1428509e2d34a4e29149c726f8968259c9662544950253894c2148851213484b1f4c7ca1f1c75b1a0067f19f867d19cc67219c066f19b866d19b066a else 0x1f989d82c20aa5180c51c2ce0b272c98ab02abca7d2d78b402cfc02c2978b872e3cba92e8909d42650934249091423908d423108b4229089422108500489e80a1071a288c7d6370101e3b9cee63b950173ac90123884ff63738dcd3fa8fdc3f68db036e8db93cd8f323a64cae3184b76))) else (if page < 9 then (if page < 7 then 0x8f423c091028c244491324542a3048011106dc139123c138126c1c63bd0e843920dc13a00fce04e8d0f3e28d5c3330d273d8cadc3fe8e243360e7d331cf963e60fa63ae4fc13468e95072909b0ce85a62c81096181001034540d93460a052c850943fa00061d5875500100092600866 else (if page < 8 then 0x1d9909a0114f5e2c78047122109c165410c39f0f602aa086726049d9297ca7e21a07e827689822980aa61ee8aa32a9c7941dcc78d072c49a071017b05e80e1127c8701d70ccf35d8ac217b0f3b33b8ca33db0dc33270c083f6048c03ac1921df04a4215815926d0ae10a4814c044ca24 else 0x9002aa07bc04413004450dc8141061842720043cd282c912065811f12844943190528266cb9a2d442fe0c484f41754b4e1f8c2b80b001b200748351dd09960d5c2640ae40d609e09d20470b5a0a7ceab057d0971d944892cdc1183a507a91ea034c2c183c2056ca0c1158487052c00a)) else (if page < 11 then (if page < 10 then 0x14544f9257c47425ac11908dc11e18e881b1e304ac127874e2d70f883d6024b16385fe1978a790d3468521845d41478aa2146068918147571d606441e4ccce2fac42324408ff2dd02c428d0809048823b11f87f516402350e644ba046c49107f0205073c0f220ec22b25f87ad2854b22 else 0x2d649010b70b8b425483400f025b00b4093016c24a080421126b01550d6c9e03d288d2060c24807c457423741b83d1c18516a44ab19f07900e1488d0dd4188268cb8e2d2cb4c1a0c68117ec6532974af3012c0371fd80780f3893a3ae88241d3c9f800907e21a108621d1cd30143c678) else (if page < 12 then 0x3b4c5fd2e18b69146847918041bd25d04bc0d7ca3304a4b1d2dcc1db3760b5d08d81080e687630d2ceec08e85be3a043391cd40e0420c350420800d0008dc9351404a0ad81b30d28fa83becd163a58f313ab8b6e2db4fe73b90fd54010edc427c3ef081c23f24c493000549782698b5b else 0x3f06321fc418b0a80f431dc43553d185aa10bc34f18ac52714a8b790f2cf760bf49dc01383ad3dbc3be01a01f23d350844218b5802d051b2d5c2e903481b1096490b3754b712d5809f2e000a0065019c34247461d2c7521d2094226905f319e8a5314409142bdcfa703141733dc4f54)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xca04fc1ee07e017804e30c4431e0d2085f1f7c3ca145030507b42292da894d01fc62d04c85392d8881a097004108948d82a48bf524bc1a431a4ef6122c63931a8d3d284c5240200eeb0f6cbb0020425a3d74a25036c0de16e8de9379060216bc2ac006c01f14802b3082c1dd350c230 else (if page < 15 then 0x40040cb3ea4ab229a4fc22994a822988c5a3f6cdbb3eacfe13f74d533554fd40b3846029908f53cfcffb39cca6837dce313a40fcd36910023640f0f3c40e7a35a8dff3d30e63400cf70407cd513968d83393ce603188d953b50f423db8a813194ec0365cef50cac2ff09a427b09a06b6 else 0x3684f9216786072800bde16805a10ea8fd73d84c6640182fc39a46ce0310fc739d4fb21974db1125c8c7230cfaa3364d233990ec4397464829c810628f41ae03340ce31c4fdf3244b2829c4a951b546d62a1ce8c05c40b235f02d31b5c6d83204fb73a20f8f38e4f2b3ca4e893ca8f6a)) else (if page < 18 then (if page < 17 then 0x35500e1abc6d43b14d3229683890154e40391cda32478383321438f0498444296c67505943960e48a5906f843b28b8aac322c1a037d8aad3580fc304c0d5f3238c8f2888e363250e6231c8b323a7cd4036b024f2a245d33090c272f80fd62628b8821bc87626ac86e31e88fa1b70d8a else 0x2a789182f84c6e26c0919026829e2cd4d1135903ba0edc54a31f4cf90350fd93d400cc4030c823340e7e3f8c7d43f14abf2aece9e342ccd30998b983a6058735f89932b00db2399421408546d33a08e77324cb312cb0fe52a74aba2cc00d33248fe40484f7c3e40452156046a3f98abc) else (if page < 19 then 0x3dd4e7b30b82d73dfc68a3f30c8c2cac0533cbcc2f308469c3cc0d8231e4c5e2cb40d112cc4b502d86d22ab85ae3b44b9b2bc8e152200a9624280a910fc10310904402ccc96010c87be2af8fb13e5022e11a07bd423cf8521d42b430c043c2e8c1363a943840a909e521e899734e8d22 else 0x1ff0d7a243487127a4a4f2d4c920292059f0940dd336508f92d40f9139fc9860a980c01d4060902a89232490e4a0ab8b540d44ab32010ab6118c95517645d138acbdf31d81562bc0b2925dcb972becab9389cc902ea0c7b3d68e0325f4fef0b201602af41143e1c6f531b04f330dcc38))) else (if page < 23 then (if page < 21 then 0x8681f60ff436c0de83950ef0c0e2e9c38e288438728744060f9c4df01d49e30930a502944a5529582790dac519082052638e098424a092b0610293119cfe20a1829702986a1023060c399c03b1d78d3324708811fe490e00440ac1b6cc6d1118ed203404642430aea23e0b0123a8627 else (if page < 22 then 0x39b836009806c50f04e5e37c4c770a848d330fc1ec30f0d6f0b84d730994368084801821ac62a15bc5731b24f3801f801e185422002146a32f5cc802c38bd52f0cbd631ac4571604d8014d454d1d443f5249c9170094926248863b306474c18c0d4d131862f21e438a240c06b091c187 else 0x31d09041fec86a2208e0e0eb090509e87ff09746ae202c87b18c43210ecc87d21d0959084c502239ca302fdcd610cb0d650cd03370cd43002fe08f7398444821e0c1821ccb643dd0f513748d3f23087f71ae02d50d38dd139643d3286c95a0ed029401903b539c0f120864066305c98e)) else (if page < 25 then (if page < 24 then 0xbbc33315e886915fc84615406ac22306b919507fa160c2531ab462c2f500940e889160684390302c8ce1614be830ec5800bb81440df832315f444a2014c3e2fb03792fe85840fd05132ffc8d037f8d2e18a050613785e828bcc2a051cae231c06d02e847f8232825e1124d3b37ec3ab else 0x2c403a61ed83941efc5511004b9c2fa88082fd80033afcbe910204122418b6b31fc363307c3491a207e51740b651570eb82e741fb2a7038c1ff43760ddc5310bb42eb148861d14ac52c0d9498d2f6869e31e0ab5085c3cc1a2c3dd0c805792bf8d6321f02c3111c3780e783a30e7c382) else (if page < 26 then 0x1a408be2ff4d8c25bc08902100a738449003574936018005f2b942c52e0c2450fecf931bdcb090a74402102c2a70ad4453017443e23a48d721942c10b2c2cc10347e40f804510cf42bd0bd42e309f405839b48cf1b0092d2fb407922f032a3018b6314e8dcf3774d662c3cb673008b66 else 0x10a22c68b11246cb0a1cf8b1b1be092e318084702846b21608dd01f7893b19986561b0c6a91b086a834bc8cc201c92500686910a948cb23f06b71a388e619d02bf36388c92314d9f2310302)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3920e480c38cd73920e483920e483920e483920e483920e483920e483920e483920e4839207e93920e480c1c0533920e4839201c43920e483920e483920e483920e4806f0e480bd4e483920e480bb00010bc447202682dc01ec33a0c5059109d4d1d299c7c51e782da1e249af0230db4 else (if page < 2 then 0x3920e4801b8baa3920e4839202923920e483920e483920e483920e483920e483920e483920e483920e480c2441c3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e480c7ce4839203223920e483920e480e1ce483920e483920e480108e483920313 else 0x39205813920e483920e483920e480c90e4807081cc3920e483920e4814b0e483920e483920e483920e483920e4839201cb0bd8e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48083ce4817101d83920e483920e481654e480c20e483920e48)) else (if page < 4 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e4839204643920e483920e483920e483920e483920e483920e483920e483920e483920e48 else (if page < 5 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920a953920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48))) else (if page < 9 then (if page < 7 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e4825e0e483920e483920e483920e483920e483920e483920e483920e483920e4839207373920e483920e483920e483920e483920e48 else (if page < 8 then 0x3920e4829a0e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e48392049d3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48075ce483920e483920e483920e48)) else (if page < 11 then (if page < 10 then 0xc54e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48) else (if page < 12 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else (if page < 15 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48)) else (if page < 18 then (if page < 17 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48) else (if page < 19 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48))) else (if page < 23 then (if page < 21 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else (if page < 22 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48)) else (if page < 25 then (if page < 24 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48) else (if page < 26 then 0x3920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48 else 0xe483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e483920e48)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2740ba03d00f807803b019006a6e12f9b847e6c0b601f00e006e032013005b880c405e011e203101780a7101780a4023c406202f016e202f0168047101780b40532f096cbc2532f08fcbc23b2f08ccbc223880bc056027968447d01680ac01bf80ec05e02bd602f015802f580ec05e02bec05e02b005eb01780b4057780b405600bec05e02d015ca42239c05e027003e701b80bc04fb80bc04e007ce02f014809ef014809c00fb80bc0520278403a019008c201f00c8046100f80740230807c03a0198f84763e1198f8447f00f806c02f1d088db00f8074037d807c03a01bf807403600b8c8446c806402e009e4032017004c201f00c805eb80dc032017dc032017003ee01f00c805fe01900b801e680b403a00d9a01d0088036d00e804401b3403a00d005da01d006802fa011006802e100c804401324032011004d2019008802648064012007c8044012007,0xa6209fe09e809d2096e0940091208e508b7088a085d08470831081b080507ef07d907ac07960769073c070e06e006b306850658062b061505e705b9058c055e0531050404d704aa047d0450043a0424040e03e103cb039d03700344032e030002d302a60278024b021e01f201c401960169013b010e00e200b50087005a002c0000) else (if page < 2 then (0xed05882b414bd60bb05682aedc1520a7043ed82ec13e09bd705b827c12f920a904c8226040fa079038c081fc0e20618103f81e40e30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f09ddfc25f7f096dfc23f7f088df42e3fc0fa07b01dff03e81ec0b7fc0fa07b035de42e379097ff03b819c06ffc0f207701bff03c81dc0affc0f2077033dc42c3710a4dc42777109bdc425f71096dc42537108fdc423b7108cdc4223c40da04d016fd03881b405bf40e206d026f103681ac09bf40e206d035f10348124053e40e2069014f903881a4093c40d2067024d8425f6108fd84223840ba059010fd030817403be40b204900cd3c223fc07e02f00fff01f80dc05ff80dc05e01ffe03f01d80bff01d80bc03ff80ec06e02f9d84be7611f,0x8e808b9088a085b082c07fd07ce079f07700741071206e306cd06b706a1068b0675065f06490633061d05ef05c10593057d05670539050b04dd04af04990483046d04570441042b041503ff03e903d303bd038f03610333030502d702a9027b024d021f020901f301dd01af01810153013d010f00e100b400860059002c00160000) else (0x19809e048013003c010c804f024009001e0085d027812003a00f0042b013c09001600780215009e04800a003c010fe04e02400fc01c0087e027012007c00e0043e013809003c0070021e009c04801c0038010ba04e024007401c00856027012002c00e0042a013809001400700213c09c0480078038010808207fc0fffa07dfb03dfc81e7dc0efda06de9034f28197840c3ba05dd902ceb815f540aba2051cd026e48126fc07f62031af017d680b6ac05752029a7013d080867c03f3601b9900ccb805e440231e00f8d006c480261400bfa0fb07a8377e41ee0f506cf683ac19a0adfd07683ac19bf20e906482a7a41ce0c9054f083741b20a18083841ba0d9e106e833413bf20e106c8327e41c20d906bfd02f81780bb0590268075f60bf05d82cef81700b7059029812c036f605f02e016e0b204b00dbdc16e0b3053fb82fc16e0b3,0xa1509cc0983093a08f108a8085f081607cd0784073b06f206a90660064a06350620060b05f605e105cc05b705a2058d05780563054e05390524050f04fa04e504d004bb04a60491047c04670452043d0428041303fe03e903d403bf03aa039503660337030802d902aa027b024c021c01ed01be018f0139010a00b4005e002f0000))) else (if page < 4 then (0x6402d813c04801b007ae816c09e01d00d803de00ac04f01c005801ec8056027809002c00f5d02b013c03a016007be015009e03c00a003de00a804f01c005001ecc054027809802800f5d02a013c03a014007ab015009e01600a003d6c09e01b008c03dfc0f004e01f80e001cfc07802700f807000e7c03c01380780380073f819809c03f0130039fc0ba04e01f807401cfc05d02700f803a00e7802e813807001d0073f816c09c03f00d8039e00b604e01c006c01cba05b027007403600e7f02b013807e0160073c015809c03800b0039980ac04e013005801cfe05402700fc02800e7802a01380700140072b015009c01600a0039fc09e04e01f803c01cfc04f02700f801e00e7c027813807800f00727813807300f0073c013c09c03800780399809e04e013003c01cc804f027009001e00e5d027813803a00f0072d813c09c01b00780395809e04e00b003c01ca804f027005001e00e7f03f013007e03e0063f01f009803e01e00317409803980e80316c09801b008c031fc0ba03f00e8027e00ac03800b00276c09e01b00780276c09801b0060027fc0f004801f80e0010fc07802400f80700087e02e812007c01d0043c017409003800e8021e00ac04801c0058010cc056024009802c0086402b01200480160042e815809001d00b0021e00a804801c0050010cc05402400980280086402a01200480140042e815009001d00a0021580a804800b0050010fe04f02400fc01e0087e027812007c00f0043e013c09003c00780213c0900398078021e009e04801c003c010,0x11cb1182113910f010a7105e10150fcc0f830f3a0ef10eb50e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090e08c5087c083307ea07a10758070f06c6067d0641060505c9058d0551051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce008500490000) else (if page < 5 then (0x1cc067dc0e7dc0d2067d6067ba05b00dd902b805f9804fe80f403bf407a02df405a01dfa03d01dfa03b00efa03b016f901c806790148067c80e406fc80dc033e80979012e6025f4067d80dc067680a404b5808e7011f4032015d804ee0139802e6007ed4757e8072dfe07e03c00fc07c0387f033019007e0260123801980c80300130091fc0ba03f01cc075e00cc05d01c009803afe07802d80fc07001b7e03c016c07c03800dbe01e00b603c01c006dfc0ba05b01f8074036fc05d02d80f803a01b7802e816c07001d00db301740b602600e806dfc0ba05601f807402cf005d02b00e003a0167f02d815807e01b00b3c016c0ac03800d8059980c80540130090028f005b02a00e00360145d02d815003a01b00a3c0158070016008ff81e009e03f01c003df80f004f01f00e001ef807802780f007000f7802780e607000f7e02e813c07c01d007bc017409e03800e803dfc0b604f01f806c01efc05b02780f803600f7c02d813c07801b007ad813c07301b007bc016c09e03800d803d980b604f013006c01e,0xc2d0c190c050be40bd00baf0b8e0b7a0b590b380b180af70ad70ab70a960a760a550a350a220a0f09fc09e909c909a909960983096409520940092e091c090408ec08a3085a081107d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7038e0352030902c00277023b01f201a90160011700ce009200490000) else (0x2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054b5057f04e0072d415fc130018e58717073019b961c0c1c8064e2c6ed07201936d1ac41a8054db06af06a0153581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1dac1fc07eed60fc03e73e38bf0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004bf02000fe07d037017807c03b9701b807c02f011803ac006102f01700b00500105f80fe07a03b01b80bc03eb401c00d20660320120051bc0be050027c134096fd07c83d7ec1d60abef07582afb41d60abef07683afdc1ce0a7eb073ee836c137f60dd06dfb835c12fb20d704bfb83641afb60d5d706afa02f01700b20520252e412b66095bd059dd82dc1675a0a9052c5821e1c10bf40f2075,0xa660a340a0209d009840952092008ee08bc088a0858082607f407c20790075e071f06ed06ae06890664063f0627060f05f705df05c705af0597057f0567054f0537051f050704c80464041a03c3036c031502cc02aa0288026602440222020001eb01c901a7018501630141012c011700ce00b900a4008f006d004b003600210000)))) else (if page < 9 then (if page < 7 then (0x23c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d2e03700c005e02a013003ae007103701b00d00500185c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e017007802000e80680291c02e00f004001d00a0032000fd07a03ac1760ad8003ec1c20db06c0283f817e0ba05b02b813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08c016004001900b0023701780a004e82501190007e83d01d80dc05e7802c415c0ac0540243a01700a90530290111d80dc068033419408c8003e41ec0f406c02e2f808003e81e80d805c8003fc1f40f6077037bf01ba0da06a0330139d00d8068032418c0888003841bc0d80680283601700a004c82501110007f83d81dc0de05f4001fe0fa077037817df00f007483981c80c8f807803a41cc0e40547e03c01da0ea0720333b01780ad0550290119d80bc05802b41540a48e00ec03e01d00c8033a01c0ed81200360084e817403e01d80e405401ae806ed03501980c9c08d6369813801caa800a0030013701780a004e826811955010a00a0035e02c015a0aa0520232f808003e81d00d805c01e75638181a80cc064dd86affe07c03dc1cc0d6e406a033019004401200500180097703901a80cc0640115a40e406a0330190045c80b405602a008802400a0030012da022009002800c004c6c5f905b00dafd174415802c,0x124a11f3119c114510ee109710400fe90f920f3b0ee40e8d0e360ddf0d880d310cda0c900c460bfd0bb40b6a0b200ad60a8d0a4309fa09b10968091e08d4088a084107f807ae0765071b06d10688063f05f605ad0564051a050204d3047c043d0425040003ce03850353030a02b30274025c022001b10167011d00ae006400320000) else (if page < 8 then (0x1d00dda023e7c6edeac7032aa04b80dc06401f00c005e0290070012000f907b03841aa0b8ed46af03501980c9d58e0655409701b80c803e01800bc05a00e002702357804fb51c0f811abc0f205a02c8067c018008003a01a00a004401c00c0047e83841bc0d80680283f41f20e80708360171ac41ae05a02a5d305600b2fd82d806d8dc17403acbe0c80246890660132fc02b00597e0150028cb80ba01d63405b00db430320091ac41ac0d402b0152fd02b015002c01470235781680ac054e046af06b81680a96c08003f81e80ec06e01f00e006e0320134a00e206701b80c00520249401c40ca03801800a404d1c02e00f003e01d00c80323804d01e008003a01a00a4700b803c00f807402800c8e812805401a00700300171102500a803400e006002e3e046013005801c008003c700b803b010007c03a014b801fc0fa07102800bc05b2c03600f006002d011f382e01600a905202238419a0bc04e82681237603f01e00ee06602b6a82d813803600e7f03e01ee0d605b7502e815c0ab0457302d815c0a70437f03ec1d40da05d6b02d813c09804beb02d81300970436a02701300950427e03e01ea0e406a460092038010006402c0148c00dc04001900a004400f1c02e00f004001d00a002e5807103600ec05e02d0124700f605b01e008003a014b601f00da06a03201300594803401600a00490230022f008003c81d80e805801c5f810007f03d01d80dc05e9701b807c030017809801d2801c00c0052026012002220050018004401c00c0045f810007f03b01b80bc03e,0x11cd11a8119010f610ac106d0fd30fae0f960f4a0ecf0e860e3d0e0b0de60dc10d9c0d770d520d2d0d080ce30cbe0c990c5a0c1b0bdc0b9d0b130abc0a650a0e09b70960090908b2085b080407ad0763071a06d10687064b060f05d30597055b051f04e304a7046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xdc05e01f00c005e026010007c02c00e8003e81c40dc05001f00ec05e02d0077d028013406002000e805002200eaa812e03700f805e02d01480380097105b02000f207602c00f806e0168003e81e80e8071037014005a011aa807d038813406001d00c80465e05801800a404c02000c80223803c00f8074028011005ca00e204901c00a4048011b802000e206702800bc0532c03600c005a02400e8046f807f03e81d00e206b01e5c00fa07103701a00a00308e013407602000e80640171002800b404001100700223807d02680b404001d00a4600b005701b8080032014bb050027c13a08c042c600b003700f80740337803f81f40f204901bf3f07f03f00fc07ce7e0fe07801f80e174813809000e0042e9027812001e00855504f026003c018ba409e04e0078039cfc1f80f003e01c2aa83f815007e0144001f40e807103580f8076030017803a000fe07103381780a003e01800bc01d4007803001000740340140088038019c80d406401b80bc04e0120050012000fe07103581780a003e01800ae000fa07903380dc0600290125f80fe07903881b80bc03e01bc700b604d0100074034014008c780bc03e01d808003e01d0074b80e206b01f00ec06002f007720350198052025009002800d2e03700dc06002f014807c01db60be05e02ec1640aa01d6e02800f806002f013008002200e0046b107801c25c07103700f806e02f014803b1c15c0a8053d540148064014009eae6b1d62023d62013eac70303e81c40da066a0038018008003201600a004401c008f907382dc1600a905263405702a006e027c6c5d105702a006e027afc0900086b10700182000fa071037013406002000e8046aa006402200a004df010007d03981b00797004001f40e206e02680c00235500272801c00c005202300474003901680ac054009002800c004,0x14f8147c13ff1390131d12ac123c11d61172111b10c4106d10160fbf0f680f110eba0e630e0c0dc30d790d2f0cf00cb10c720c330bf40bb50b760b370aba0a3d09c1095208e2087f081b07b7075306ef068d062905d30557053204ce049f046004480430041803cc0350030702c8027c0257023201c20183013900d500bd00730000))) else (if page < 11 then (if page < 10 then (0xba455507802600e0018aaa0a804c00a00318d8aaa0cc05b013006d5f8aaa012d705f02e01640ae054029c12008904200dac014007003001000640280110070022f012406e02f010007c0320140074400a002f014808002200e00458010006102f01600a001de806ed03881a80d2029bf45d105602a004b74813c09c04c007802b1c02680ec04001f00e8052e9027813809804800878183c00e10007e83d01d60dc05e4001fe0fa077037816f1e02f00dc05e02000f806401dc0c2f00fc07c03c00e404900cd5507f02700fc01caaa0ac04f00b003d5541e00cc0380132e802400215541fc09e03f007aaa83f015807c01655504f027003c01cba009800c76a2d381680ac054aaa0fe04c01f803174013c01eba009c00e5d02d3808ae916a4045748b4e09e011007afc04a015009804801e40e20300137c03c01c80c805c02c01520a40447403201700b005682a41300900425d004e0260042011b802000e206e03281400610007903b01c40dc06502800e0061ac40e797025c0ba05702b00dc03e018003b1a02d815c07f01fdc010007903881b80a0030014de01f00e004001f00c805802800e0045e02e00f807602000f807402800e8f017807c02000f804e5807d03580bc05a029b002000c205e02e01400331e01f008003e0130075d204f0270042019008cd816c07601f00dc04c01688014006001d00880380111802c012405202000c80522007102800a403e019008803a2007102800a4040019008803a3805c010007403400c8c016007002000c805000f9701740ae05600ae2007102680bc05a020008803be41ce0be05b82c8152036c680b605702a004fd00d5e17e04001fc0fa06e03201780a803eeac70307303900cc064,0x13b01364132512d912b4122a11ae113f10db108410380ff90fad0f560f0a0ee50e9b0e510ded0d870d480d090cca0ca50c660c270be80bc30b840b450b200afb0ad60ab10a7209ff098f091f08e0088908190801078e074f06eb066f060005b6056c051504cb047f042803d1037a031602b20268021101d2016e011800d9004c0000) else (0x76a35783c00e10007f03d01c40dc06c02f014007c030ba409c04c024002a010ed610007703901bc0d405f01f80f1da8e826afed463505d019805e02be8011e03901780a803e01b808003e01d00700131a02e815806e01f00ec064030017806801d5500bc05c01f00f003e01d00c8038018004e046af2aa04780c205401b80bc04001f00255402800f007003000f80740320110026e02f00dc06002f014808003e0190076e02800f806e02f01480800320110076e02800f807602f016808003a0110077f03e81e40ec06e03400f8076038ed46af09401c40d403801780a40112808c00c0052026010006402c011fe07d03c81b80bc04d01f00ee000ff07e83b81c80de05f02de6c0b603f819c07003701900be800ec06001d00c804401c00bbc05c01f00ec03e01d00c803a800c005a01d00d006402200e8003e81c40dc04901680a4033fc0fa07903701780b803b017fc03c010007c03a01300700335884001fe0ee07203781760b7a003c018007c03a014008802e7407f03580f007602f00d4b006002d0150074036015f004f01c00d4066032007a000f207603280c00520268c015c09201f00c80475783f00e206d03300b63807d02680740320118e00ec03a019008802ef007f03e81e40b0037e7e0fe07c01f80f15541f00f003c01c39f83e01e007803874107c02780f001eaaa0f004f01c003d5541e009c0380072aa82a013c02800f55507f03200fc048d5e0e00398183ab1c0caa812e038819007c03b01800bc01c0049701c80dc06401f00dc06002f016804801c004b8834014009104701b00d003c01c00c005a029eac7032aa04b80dc06401f00bc05201100263409602b815803b018009003a011c680ae05402400639a0bc05802b41540a99d02e80fe07d01f00ec06402aba009e04c0240043dac2f80fc07c01fc0b803bba009801b808802e00a00255507e02a00f8028aaa0fc04f01f003d5541fc0ac03f00b2e80270130061010e802b41520a0048823aaa832013004800c555064027809001e,0x170716d51658160c159915741528148e1401137412e7126711eb116f10f3108410110fa00f3e0eda0e760e140db20d500ced0c8b0c2a0bc40b620b0b0ab40a5e0a0809be0972092808de08940855081607d707980759071a06db069c066a05d0053804a0041303a00361031802b40275021c01c301840145010600c7007e003f0000)) else (if page < 12 then (0x4001f20f407382dc153748aaa0f804e01e0039740aaa0fc07c01f00f1dac1f80f804081c7b51abcba455504c00623004901c0080032013d625d22aa827003974823809c04c024007802000d00400197c0b805b82c815c0a804b023c06d8d8ba213605b02a007c03801900bc02d74023009c04c00e0052016008e3405b02780fe03fba009c04c0140070030016808002c0110046af2e815f8aaa06a0330193ab1abc0e72c03600ec06002f0168033e01ee0d906a0320131da8e7e0f00384780bc02000f804c01d740aaa0079400dc05e0290120064023550047da8aaa0900084001fa0f407803901b80cc05e02b2f017007602f010007c03a0140075d004f02700b601bfd07c83841bc0d00507b02f81760b804b024006c010c680b605702b015009e04e0260120020ba003b016809403a01b0036b12e815563c03e017808003e013008f6a3579740aabda8aaa06a033019004400a0030012400d4066032008802000a0030012000ff07703781a80be04d825f781ba0d906a02f814009f047740376955025c06e03200f80760300178038009da8c6a12e05d01b807c03701800bc01d1001780a40400190088038019ac4ba45550480042000fc07083781b40d40680330193fa0ed07302b7841ac0bb0500274119cc0e406682ec1600ad0525d02d8167d40e405b82a414fd5c0e5da8e82072fd07083741adde0e907202af681ac0d4ea0730393e41d40e9054f6839fcb807c030017808c03e011aa8110038813406002000c804401d1e01f00ec04001f00e805801d8d015c0a803880c71b174415c0a803880c6e9046013c09c04c00e006e02201000780140080027382f81700b7059025806dac42f00f804001d00e206a03200dfb51bb41e0070,0x13cf1385133912ed12ae1262121811d9115910e9106910030fc40f370ede0eb90e620e190de70d9d0d780d210d090cd70c660bf70bb80b6f0b0c0a8c0a330a0e09b70985091208a2083e07db074106c1065d061e05ad057e053504df04bd048104690444041503e603c403a20373035b03040291022d01ee01a200fb00a500320000) else (0x9b02d807c03701900a4032007be01f40f207103080f005a01de206b01f00f006e02f01680a77014007c02f016808002200bfe07903880f806e02f014803bf41f20e106f03401760b79401e40e203701780a40491803c812404001900a0046000ff07703901bc0bb05bce817407f03580ec05e01a9601c409a03c0168090023180148080032013008cb00e204d01680a403b1802480dc03e01d00cc7009a03b00f80740330807f03e81ec0f20779600c005a02300e8047f41f20e106c82eeaa827012001c0086af2e815542740fe07e02e807c03c01deb132f17e4aa812e08003fc1dc0e406f01b80c803e01800bc01c004ba457f097027813803e01800bc0380118003fc1f20ee072037817c0bbba05550960470078030016808003a011ba055404f02600a003c01c00c003a0110025d02aa047007c03b01c008003e01d00c804401dfa0f907083781b00d005bf3e2aaf3e2d3f4135783c00e1e00c004001d00d006402200e002eb12e91554130018ed455507801c2aa82601200180085d02aa8016e8155401774023c09e04c00f806e02000d003b1b17442500b605702b01500490184001f00e106f03581a80d00668320131740aaa073d5e5d02aa83c00e1d58e0655409701b80c803e01800bc05201f00276b07083781a00a003e01e3ab1c0caa812e037019007c03001780b403e0048e00f005602000e80640172c01e00c005a02400d802f401520a00488238119ac4ba455504e02600c2021ba009e04e018404374013c09c04c0086e80278130061010ce817406d03580f807803b0195d008c027813809802c00deaa833013804c00e555066027809801eaaa0cc06401300915541980980260062e007903881b80d805001874107c03800f0060f807b83c01d20e40647603001680a804001f00e8016fc02a0130090004c001fa0ec07083781b80d006482ee000fd07c83601ae0b7,0x1588152414c0145e13fc139a134412ed1296123f11e81191114710fd10b3106910200fd60f9a0f5b0edb0e000d800d1c0c9c0c0f0b750b1f0b070aef0abd0a4f0a1009de099f097a095508e2086f07f107cc078d06f3069a060005a90552050904b00471043203f3038f033602f702b80279023a01e301a4015b00fa00bb004a0000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x5550560240058010aaa0ac04c00b00315541580a801600a2aa83e0150078014555054027005001caaa09c04c007003155413c09000f0042aa82a012002800855507802400e0010aaa0f805601e00595541e00a803800a3700f806002f016808c03a011aaa0f004c01c00317e816209e0140078021e40a00490168080032014008803b8813407603001780b404001100776b07f03e0102071e046d9357839017c0bb05c02dc13c09804582180b405401d00daaa02f816e0b2054821006c01f00c805c0092c038813407603001780b403b7e0aaa0ac04e02400a00300100044011c40c204d01680a403a019e7e0fe07c02040fa071d5e0f803881a80d2029ba03701ac0b603e01d80c005e01a00770235795500dc06102a00dc06002f014808003e00e00271028012406e02f014808002200ed6217e04001fc0dc06402f015006e02feac70331a05c015c0a804001f40e206e0287603301780b0056829013809004263405702400e20319d02e80f403e01d80bc03a00be106b02ec14009d0488216000fd07a038419a0add6255408e04600f204d014808003a01900b0052f808003e81d00e204d00eee02f014009d0488217781a80be05d828013e0990476b10bf01fc0fa07103701900bc05401f6db08003f41f20e106f034017605e01f00f006e02000f807403355025811c08c00c005a029010007c03a0190024001fa0f007203841aa0cc05e02b2e802e813809001d80bc05a02000f8047b583f81f80f8040d5408f80c005a029010007c03a0190025d01e80dc03e01d80c005e02a00d003a000f907403841aa0b8bf021010007f03e81e40dc05e01f55400e804401a006c6812f01d80c005e02d0100074022006be02000fa07402d80f0037c20d405d82dc13a099d6065d07082b415209d04cf6a2e9155413801ccbc5d109d02e816c0ae05600f807801ab603c81b80ce03e01b80c806002f00755402f00f807001f00c805002200a00255408c00a404001f00c8050014004aa811801f80e005201f00e806c033ac425c0f003200ec06e030017803a800c005a023010007402200ecbc5d109602e815c0ac0540033841bc0be05e02dc13e09d0474001c40dc04d016808002200e,0x191318d418951856181717d81799175a171b16dc169d165e15fc15bd1571150214931454138612f91295121511c01174112810ab0ff70f880f080e7b0e0b0dcc0d680d120cc80c2e0bd70b8e0b2b0aab09dd094308d2085208130793071606cc065b061c059c054504fc04a3046403e4036702e702740201018e012c00c600630000) else (if page < 15 then (0x8083e41c32400b9a0c9ba055ca049d5066d5024d5026cd024f203501980c80426c83575412baa0c9f506aee83571c11fa208fef068de011007f1028804788144093c40de02fb905bff83841bf0005f02c0141a40b2049e105082678414209d808384143c20de06e03601a1c20d1048c041fa0e1e105082478417c0bc05c02c2000be05e02e01610005f02f01700a0a104c8246e4133fe0bf05bff82fc13f0107f8387fc17e0bb8083fc1f33e091047df82dc13f4209f048f0828413f7e0bb04fc48216c4152091b9054df82ec16f7a0bbe2051026c68216c415a0a9b10568246f415b7e016202c00876b35819741e00e105002640f207101780b005001f00e804358997c2fe08003f81f40f2071037007401dac0cba10107e03e01c207803880c005e01f0076b032e84041f80e103c81c405e02900f807401ddacd6065d07f03f010007903880c005e01f,0xa540a310a1d0a0809f409e009cb09b709a3098f0953093e0929091408ff08ea08d508c008ab088b086a08490828081307f107c107a0077e075c073906fd06db06b80696065a061d05e005be05a9058705650542052004fd04db04b9049704750453043e041c040703e503d003af039a037803560341030f024e01c10127008d0000) else (0x8002f81780b8048ff83e41c80d405f7f01800bc05402000f806bf81f407602f016808003e01dbb01dc8823c1090007f03b00bc04001f00d4780fe02f010007c0351e03f80f804001f00d0047fc1be0d48003e41ca0d805c68028012208e042ff83bc1c9980c804e02400380108002b41520a0bf01fc0fa07101d807e3803c0100074034005e5066c0017c0bc05b8283941935809e04280b003de80bb05b829012918034812407002000c8052e008003881a00c2030017dc0100071034012406002fcd064fc839c1b00d00648223b015a0a90466f835013fc20be05682a6000e105f02f017009fb104f01c005802800f6b02d812f3811c00f9c092047d604b005d5002e5002ca8217941abca085d2065a204bbe051be05700fdf02d807f6817409b7e0bd050e90248026400b4209d048de01f007e102f807ff817c03f4a085eb066832ef41620a1fd05ede8276020bf058df82e41637e0b1050df82f4163f20b9,0xb000ac30a870a3209d009bb0999094308f908a208800843080707e5079c076c072206d806c306860671063505f905a2054b04f404df049604670445041603cc038303620341032002ff02eb02d702c202ad029802840270025c023b021a01f901d701b601a50183016301420121010c00ea00c800b3009e007b0059003700150000))) else (if page < 18 then (if page < 17 then (0x35700175703965c07101b80bc05201fd6205f02a007e000be05682a7641920b0050024411d97c098048aa8110042014006002d010006402355005e00f0024001c20de06c035813b0007f03841aa0a004f4001c20de06c03241237004001c40dc06501844009203000f8064023700b605802b815208588012406002f01000640234006e03000f80640280110044001f40e203e01d80bc05a011d5c04c0247802780e004c024007aaa014007603000e8064022009d5c55408800c0040019008d54088013406002000c8047581974098048b0030014808003201400880325c07f01b80bc052011bf02000fe07301f6af07001fc0be054ec05e02b4154085dc03e01d80c005e02d0100074017c20de06e0324140099e046af03f817c0a9c20be04f82581230007e83841bc0d8066f101f00bc05402000880235017c09f04b02472410b9a085bf02000fe07d035817807df20e105f02ec13bab810bf20e105f02f013f700a004c825810bab80cbd00ad054829b5017c0a004f826811dc80d606a03201780a004f82741291e02b80f804001f00c803b281373019009e04e0078039a80be050027c13a084d405f027c13a0849f0478213841be0d4fe07d03c8134076037ed610103e01e2e0080038813405e02db802000e206e02680c005b6e037fe07d03880ec05e02dd805c0280132085e8071703780bf761b0c0be01fbe05d82a4140091,0x100e0ff60fde0f940f620f320ee90ec40e510e1f0dd50d8b0d410cf70cad0c640c0d0bab0b480b230ada0a740a1b09c20990092e08e408a70868082c07bd0774073506f906af065a061e060905f4059d05610549050d04d104b9048a044103d1037a0366031d02d4029802760254020c01da01900139012400dc00a0006e003c0000) else (0xcbe071028e5f0b801fc0fa07102800c2b415208f0425d02b815a091042de010007903281600710007903b01c40d806802c00c358955023c08402a00f806e02000f80125c06701f00c005e02900765f035019b841ac09d04a02337419a0b005402801300918f01fc07601f00e8046f013407c03b018007c03a0118003f81e406e02f010007c033780ba050027813a085f907203781a00cd05802b415208e045e5f002ec206a7f83e41c80de06a02de680175819741cb700b0054829810b5a0a90530223fc1c20d80680283b515541ab55415004c02400a3f41f20eb06e03372f81680ad97c0ab920b805802b41520a6d0058028012208ce805682a4111ac423c05602a00f804001f00e803b9f84041c207e03e5602a014bab80fe07d03c80ec06e0198002a413a091fe07d03d01e40b003e01beec02d015bd01640ad0548253841aa09ffa04d01800b404001d008803a2004d018008003a011007702357817c0a801fff07083781aa0a08003fc1780b705065f042e5f032eb004281972f83575819740e2051d6065d02aeb032e819758197400bac0cba085d6065d06ac4009a030016804401c008ff07e83d01b80bbff07c83901c20d405f70307202000fe07203881900bc05001f00bc02374012006e02800f806e02f0148080033ab80a2011d5c0d5d5c055,0xf2c0f070eae0e7f0e430df90d960d160cbf0c9a0c5e0c080bbe0b5c0af90ab00a330a1b0a0309ba09a609810945091608da08b50876083a081507fd07b40778074906d606970675061c05ec059705720536051404b2045b041c03e003a3038b0373034e0336030402df02ba02950270024b01f401b8016f00d50055003000180000)) else (if page < 19 then (0x10007f83901a80bbff07083701a80d00506a02dc14009f04251007ff83f41bc0bbba00ff07e83b81c80d400f7f83841aa0d0bc05d02c015c0ad042e5d0428196d4024005e0120078013d01c80d406603201780b80596a02ec14009f0426a02f814009f04d0213811abc2c008003081700a002000ffe03e01c80d406603201780b80596e83641a80be050027c123ae0b8050026410bc80e106a03441099741980c8032eb0066032000b1802a80e004001900b6af08f03801a805401f00bc03e01a00b440060020008803800babc1fc05f02a007f5881fc0be054ed60fe07e03e010006e01d80dc0350007f03e41aa0b6054f6b08081f80f9e00e006603200e0060fe07e03681760b704d6b00b8033019008003c81c40dc030016f80330190061028dc010007903881b8092030d6255409701b80c803e01b80c005e0049701b806e03001780a80232e03700f806002f014801e5c07101f00bc0460119701b807c03001780a80239741e0070035019bc016c09002880da000e206c01f00c005e026008df805880b0051c08cba05a02b4001fe0fd07c83841930007f83e81dc0d405f44009a030016808002200ecba0f00288046fd174416202c0147163581976000fd07d03541797003c81c40dc04d01800b7e81b80d603b01b80c005e00eee06a034017c0a004f82125c06e03380f805e029008f03056828010207f03ed5404001f40f207103701340520110047c839c17c0b7059029bc817809203e01b807c0320119701fc07c03001780a801d7e04001fc0e205b01f00ef5705c010007903881b80a0030016df80fe079038817807c037e105f027c12c08efd06682b415208c,0x12f912bc12731237122311f4119b116c112310fe10b2104f10130fca0f570ee70e910e550e190de70db50d6b0ceb0ca10c620c300bbd0b730b410af80aaf0a2f09f3099c091c08c5086e082407cd078e075206ef06bd068b064105f705a0056e052f050a04cd0476041403be0367031b029b025201f00199014200cf0078003c0000) else (0xd6217004001c40dc05001680a6c015a0a004e82475885c010007903881b809a030d6065d0b802000f207101780b75819742fc08003f81f40f206e03500f807755410a04c02455507802140e19742e008504001e40e206e0187802140e004c0244780bc03e017808003e01acba5d008f02700bc03e010007c03200ee505e02e016409c04c5d82dc15a0a9048e5d07801bc05f5541fc0f007201f80e1fe0fd07203841a80be8003fc1c20d80680282000fe07d03c816007c03b01be5d2aa04b80dc03e01b80c005e02d00746006e02000f806400b5a091010eaf08f03800a803b017808003e01de806ed2aa04b80dc06401f00ec06002f00265d0b803e01aa08003881b8061ac0cba17007e03e010007103700c2f016e0b0050027f1b17e425c0d405f02ec0dc03e01b00c005e00eaaa0f006a81c2800dc06002900f8064028011e006603200c0055c6813609704a016c0ae05401b807c03801800a72e8330190055f006603200a2011cb80f604b00e806d7401bc0bc05d807803974017608e00f0073781780bb04f82767413208f0427082d813c099042ca00ca03801800a4011c00cc06401940c1e00cc06401c00cb8d8bf20bb053025806ddac1e80dc05d81f80f9fc0e006603200fc060d600e502aff83f41ca0e006a02735410b5541fc0cc06401fa8013a09a042c001fe0f907282dff41c20be04ce362fc835c17c0bb05300dbf41f20ea06c5380dc05e02c812809200eaa806e02f00f806002f010007c01c00d004eb032e81c80d406602d015ae80270130038018008002c0110060022000fd07a03981b80bcba011004f027012004d0180082c0140091042dd005b823803c0188003e41c80e106a0280109fa0e40708350140084,0x13b81352131612b0124a11bd118b115910f310b710600fe00f970f5b0f290edd0e940e4a0de70d670d1d0cfb0c880bfb0b950b220ae60a4c0a1a09b8097c08e208b00874083507e907aa076e073f070306b9067d064105f505a90560053b04f204dd049e046f0432040303aa037b03240297023e01be0174010e00df00a000490000)))) else (if page < 23 then (if page < 21 then (0x440092030014807402200ed6065d03e81e406002000e806402200ed6065d2aa01b807c03701800bc052020008e5d2aa03540fa079018008003a019008e5f2aa044006002000f806402397caa81100180080032011aa811003080c005202000e8047f01c20d406482f81780bb05b828013809904265d08003e41aa0b703f6b132f955007c03b01800bc040019008e5d0bf03f010808003f81e40dc06402f00faaa01c40a003e01780b405402000c8047a01c08d5e17e06a02000fe079032015007dda8cba55404001c40a003001680800231e02b80f806e02000f8046e8023c10801c00c76a357974023c09e04c015007c0200088013b51abc2fc08003f81900a803e01deb108f015007c03b010007c03200ecba0850260123580214098048aaa0d502601232e8354098048c6c5f9097035017606e01f00c005e02900f803aaa04400a00300100074032011ba00fd04e8230110018d6065d2aa044006002000c804401d7403b01b807c03a019fd07083781a80bc04eff83e41c20b701b65d0b803fc1aa0bb04001c4061da8cba17007e03e01e008001847c09a02a00e806801c00b9701c407c030017809801d740aaa0f00288047f41f20d5d006701f00e006002f014809001d974aa812e03700f806002f01680a401d55025c06e01f00bc05a02900276a357997425c03e01800bc05a029011007eaa02f81760b7056821003e01d00d80132e955023c08501f008003e01dff07c83b81c80e104ff02357955023c05401f008003e01900700125c03e01800bc047ba0cd058028012208eeac70332e85c01980c804001f40e20640186af0b803f81980c804001f80e2030016df025808003e81d009a03001680a6e008003e81c40dc04d0186362aa04b815c09e03700f80760300178018009d58e06554097019007c03b01800bc0099741fc05f00fdb02b8152091042eb109701980c803e01d80c005e011d6065d08003f41f20e106f02dc1539741980c8002eb006603200a2011b801e40e206b02680c3c01980c803f81c00bffc0f003780beaa83801980c80307803800de060017c001c40dc04d01800b404801d,0x183717e0176016d3165315ed1594152e1497144b13cb133e12be123111b1115a111b108e101b0fa80f760f440f120ee00e460de00d940d210cd80c8f0c530bed0b870b300ad90a9a0a780a09098909230896081607b0076706da069d065405c7054704d6047f03e50365033302f70284021101df01a00156010d00de009f00630000) else (if page < 22 then (0x1fe0e105b82c0141970bf00f806d82e016c0b104f82140dc03e01780b002c011ed60fe07e02000dc03b017808003e01d00776b0bf03f81f80f804202000dc02f00fd540b881c407c02f0100074023fe0e105e02e013fa80b7050027c1336e0a004f826410b9742f817809703c010007f03e81e40e003e01e00bc05200ed6263707083501740a004201fc0e203801b80bffc1f20e406a03341600ad05482135819741c209e04c81c405e02c014807402000eff07c83841a80b005702b4152084e105682641237e01c202c00c0043f41c20de04c8247811abc23c11c03e80f807602000f807401dc08cba55408e04601fc0f802800fc076030017808003a019008f101f00ec05e02d010007402200eaa806e02800f806002f010005c02200e00500132e85c01f008003881900a004901800bc05babc1f0080038813405a02900ee8024411c08003c81c40d805001680a40420198003881b809203001680a40330007f03c81d00dc06801f00dc03f0007f03e41920c705b70232e95501c80d405f02ec16e0ad04f027010805401d00d803e01900b8012aa01b807c03001780a404001f00c8050014004ba055408f027813007102a00f806e02f014808003bc08cba55408881b80bc05001f008003e01100776a35795500e406402a00ec06002f010007c032004c680ae05401c4092037012007fe41dc0e406f03341780b005682a411c084dc05e027c13a085eac70332e98d02e00ae0540214100071030e5f07c83b81c80de06802dc1600ad054823810997c1f20e406f03401760b605802b815a0a904c024011c084ee07383781a00c905e02c015a0a904702138413e091042eb12e8044013809802800c0023ac4cbe0fc07c03c006e03000cf203841a80b004e82472e847c1aa08003e81e40e202000e80672f955023c05e01f008003e019ba40ad04f0270130021e060e404001fc0e407103201780a002f00f804758997c2e00ff07203841a809e04001c4061d58e0617007f83901c20d405f01c40dc05001855409401a006002f014805c014004d6265f2fd17442e00e407083781a00ad04001fc0e2030d6265f0b802000f207103700c3589974ba016006a02601000610280077841a80be04f82641097482000e4070835013c09c0480210043d58e066db32f97e8ba210007e83e41c80e106f034017607103700c005a01dcbe10007e83e41c80e106f034016e08eb881fc0ce05e02c015c092016d626890be03841ba08003f81f40e206e03600c005a01deac72d34485c01fa0f907083780e206e034014006002daa811002800c005a02000c80475899741c20dc06a033014009904001fc0f207103201780a803e0185540b081840bc05001f00dc06002000f8044009ac410007d03d01e407c03b010007c03a0190076e01f00ec06002f00e806402200b,0x1ff51fb91ef81e6b1deb1d851d491d0d1cd11c101b761b061a6c19fc19cd198e195218c517f7178816ee166115fb1564150114911447135212b81211117710d0106a0fe00fa40f170e7d0dbc0d320d030c9d0c370bee0b6e0b080abc0a22099508fb088807d4076e06ee06a50625053004b0044c039802e4027e01a30109006f0000) else (0x708274132085ed66b032e83f81f80f804001c40bc03e01876b07e03e01a00a004882380e203001680a7589974aa80fe07e03e01e00e403880f806002f016f6a38119742f817809603f81f80e106f034013207e03880c005bfc0f90708267811974aa80fe07e03e01a80b804e02000e203e01800bc038011ed670232e83f81f808003c81c40dc03e0186b032e97e425c0f007082c415c09d04c82400dc03001780a403e00ecba55407f02000fe07903880f806e03001780a7581974bf212e070834013209103700c005e02c00f807001dd58e0665d07f03f01f00f007202100e203001780a403fdac2e00fe07c01c40dc05001800a75805c01f80f80660320100071037014006002dd6265f07083781a00a004001fc0fa07903880c005a01dbf00b10140042fc17008f02000fe07101f00c005a02200f8074023ac42e00fe07c01c40a0030016eb132e83f81f80f804001c40bc03e01800b6fc838417c0bb04f80e806dcfce586b032e83f817c0b705902a410207d03881b80a003601800b404001d008803bfc1c209e04e026007e02f00c65e05d02d80fe03f017ff03c016c0ae04281c007fc20b1056027c13809b04c025c122084ff07203841a80be04e0260123e00e1058027813203f01e00c005e02d0087c03901c20be05d82dc15c0ac0540270132091fe04f024007e0370178043f817409e04800fc05e010ba04f02400fe03f01780432e83c01c80e106a02c413c099048821007e03001780b403a010e407082c013e09c04c0244109e00e503780bfe41c20bb04fcb81a80bb05c02dc0dc03e01800bc023abc2e00fc04001c40dc06602800c005bc80e106a02c413e09904265d09783f81f80f8078039010006e02800f806002dcbe0e105002040e3fe0e40708350177fe0e4070835016fc80e106a02ec16e0a40500270131a80bb04f826411d9741fc0f807803501580a804f021407c030017f3f08083f81f00e1050024411c07e03880f006002d014e5d09783f81f80f80780210100030017807eaa035413c02f007ff83901c209e04c8043901c20d405802b815a0a904f8270131fe0e1058027f2f95501fc0e106a01c40dc03e01b80bc03a011d6217e07f03e01a8071032015007d978bf20e105f02f013e03a01b55403881b80a003e01d80c005e01f00e8046fc0220100071037014007c03001780b005000eaa807f03701780a0030017807c03a01100265c09704781780b703f80c005e01f00e8047fc1780b80580283f41f20be05c02c3581974aa8110018008003a01100775638195500dc06402800f806002f014808003a0110026b032e83c01c20b005682a413e09904276b35819741fc0fc07c01b8076037,0x1e6f1e401db31d261c7f1bb11b821ab41a27194c18b217f1173d16ca1630157c154a14a5143f13b21359124a11e7119b114510c810650fdb0f440eee0e980e420d740d110ce20cb30c350bb50b5f0ab80a790a3d0a010991095508bb0807077a073b06f20675064605ac053904d3044603ac031f02920256021a01a700f300730000))) else (if page < 25 then (if page < 24 then (0xaa80fe07e03e01e00e105d02d81580a004f824010007101800bc032010fe07e03e01e00d504f02401000300178043f81f80cc064027010007e03c81c40dc03001680672e95501fc0fc07802000e003e01800bc05b5501fc0fc07c03c01c20ba05b02b01500a004f824411c08003880bc033740b605601fc07e02f0167f03f01f00f005802b013c09104202000e002f016007c033974aa80fe07e03e01e008404001c006002f014807ef808003e81e40e205c016e5d0be83f81f80f80780210100030017807eaa03f81f80f807803401920ac050027812208404001e40e203801800bc05201ed0050024411c07d03c81c406002d014fd03c81c40dc04901800672e84041e00e407082100e204c01800bc05201f00c803b5899741fc0fc07c03c01c808403880c005e02900fc001f40f2071037014009a02900efe83781a00c905b82c015a0a9047021357955023c0e003f81800a802f010007c0095502e20ad05481b80a003001780640237005682a413009004202000e206e02800c23805b026808003a00baa817105682a40dc05001800bc040019008ff03e01e00e105802b815a0a9050027c130084d625d107f03c01c20d405d02b81500a004200e006e031017d5407f03f01f00f007082b815a0a004f021010003100cff03f01f00f007083501600ae05682a413c0980480213a01bc0d006482d81600ae05682a4109ac4bf20fe07e03e01e00e106f03401740b604000f806e03000ce3507f03f01f00f007203841780b0054027812008404001c406002f00c80435883f81f80f804f02000e206e02800e006002900f00232e83f81f80f8078039010808003880c005e02900f80640239741fc0fc07c03c01c80b104f024010807102880c005e02c0085f82aa03f81f80f807803901c20d405702a014009f048021010003001780675883f81f80f8078039010808001f00c005e011cba12f07f03f01f00f007202000dc05001f00c0053f80f006f03401920b705802b4152084f807803781a80d006402c015a0a904c0240109ac0cba55407f01b807c030017808003e019008ff03c01c20d405702b41400980488212fc15501fc0fc07c03c01c20d505702b412008404000c0033ac41fc0fc07c03c01c808404000c005e01f008d540300063901a80d00580264122084bf00ac04800c405f0007082f0160099e406a0340160099048823b5815501740b605401b807c03b01b80c005e02d0148076aa03840c003000c7803841320700188070031e00e104c81c406201ccbc5f907083781a00ba05b02000fe07d03c80fa000e4070835013a084c680b605702a00dc03e01800b403e008d6065d07c03c01c20ae056827413207f03e81e40dc05efc070035014009d04a02172e035015c09e04e826407e01fed60ff072035017c07ced60fe07e03e010007103700fc06002d014e5c07203841a80ac054827413206e01800bfb599701fc0fc07c0238108080038814007c02f016807001dac41fc0fc07c039010808003880f806002f008f2038417e0ae056827413208ee106a82b41339701e00e105f02b813208e03700b0038011,0x2344225c21d2212e20a11fb91f631ea51dfe1da71d1a1c181b9b1b461a9219eb197b18fe187117f11766171c168f15f81537148313d213551287119210de101d0f4f0e5a0dc00d190c9c0c050b6b0aee0a2d0993096e091808d9089c08460792075306fd06b4061a05d00550049c044603e003940307027a01b9011f00bc008d0000) else (0x1cfc1fc0fc04081c40c3dacc6a5f82aa03fc1f00f0070835410207100c8046fc03fc1e80e104a00b005197caa808003e81c406002000c8046fc0394058028ba010007203841a80ba01d80dc03e019eac70332f955010007102f00a4040011ed60ff07203501a00b005702b415209c04802100f9fc0fc07c03c01c20d405802b815a0a904c0240109ac4cbe08003f81f40f20710370140060029d6065d08003f81f00f007203841600ae05682a4120084d5e17809403841bc0d004202000fe07d03c81c80e206e03200c00520110050018009ca0b805802b41530007f03e01e00e407083501600ae05682a41300900426b132e95502000e407082e010808003c01c40dc0300168080023dacbf055407f03e015009804802100e206e0180080023ac4cbe0fe07c035010007103700f80617e0aaa0f0066032015009e04c02400e3c20ba04f027410b9701580a804001f40f207101800600230007203841a80990425550480214021da8ba455504f007bb517e8aaa0a80145d007e038010a01e00e6ed07f03e01c0081038e5d04282000fe07103080c005202000cc001f20f006a82a3b583e41c80d406482380f9ac42000f907a03c01c80e106a03200e203e014807c03201100765d04281c40a3ac4aa808003c81c405a02000c8047e81e40e205801680a6fd155013c09c048021010007103700c00580280100078032011d6055404f027012005001d80dc06001e00c80472f84e826c11805d02d80fe03e01d80dc04001d00ce5e05d02d813809000f8064021740a804e024006e02800f806402155025811c08c00fc06002d014808003e01d00ceb10b0038010006102f014004001daaa0f005d02d80e001f00e80672f17e41740b600f8074033c08d6065d02f00f807603000f8074032011ed66b032e83f81c209d04201b80760378003f41f20e4070835015a08e04270235785800fa079030814004001ff8070027c132085d6008502ad5408803c010a070018008003a0110074b006002d015009003a011f007281f40f2070030817805a029010007eaa03c01ca07d03c81c00c205e02800c005a02000f8046fc03901a80a001400435719701a00ae054028012208e04001e40e206e01800bc05a019aa8101078038415c0840307f03f01e80e407083501a00c905d82dc15c0ac0520280130091cba17007f03f01f008003881b80a0030016e5d2aa03f81f80f807803841bc0d405d02d815808404001c006002f00765c097035016e0ac03700f806002f008eb02aa035410807f03700bc05a02000f80640235501fc0f005602780e003001780b0032011bf255407f03f01f00f006a028013e08404001c405e019008d5407f03f01f00f004f021010007903880bc05a019008e5d2aa03f81f80f80780210100071017807c032011,0x1fa91f5d1eb61e5d1dea1db81d381cb81c111b6d1ae01a2c191d18e1182f176116ad162d15ad157114f114a71475143613f713ab135f12df12a21249117b114910d6108e0fc00f260e7f0e190da90d0f0c9c0c360bdd0b500ad00a5f09ec09b0098b090b08b4082a0776072a065c0603053804ab03c3034302a9021c015b00a70000)) else (if page < 26 then (0xbb05b82000fe06e02f00c005e02000fe5f2aa02000fe07102f014007c030017f203501760b705702a01320910427203501520a0048f203501a00c805f02ec16e0ae054021006dd00dda55404201b80c806101d80c005e01f00c8013a01c08d5e55403f81b80c805401800bc05a02000f8064009970ba00d405d02b0122084037013406002f0148012f01760b7055026b2e95501fc0f004001c0076030f00720380121e00e40480214063970aa80f4052027812806e02f014006002f00c80440095500fe06e02f014006002f00f8064022004fe04281840bfac4cbc5f909703c01740b603200c001ddac1aa07c03c5b01c407c03801b80c806002f013005801d7e015a0980480210100071037014007c03001780a0040011ff07e83901a80bed620ff072035017c08003881b80c203001073f07e03e01e00810380186000f207102800f806e03001780a401dac0cba17007c02000e205001d80bc05a020008c001e00ba05b02780e005e02800e8060020008eb032e82000f207103700f807603001780b401dac0ba20fc07c02a010007103700f806e030017803b2e83901aa08003f81c40bc05001f00bc0235500dc05e02800f806002f00f80640220049601c409a03001680a802397017409e01f80bf2f02e813c03f01b80befd17441920a905300b32f82000fe07103701780a003e01800bc01d9009e04800bc02000fcc04f024005e010007e5d2e803c013c09803801b807c0300100046fc03c01c80de06a032016c0ad04c024011c08401455408801b80bc05001f00c005e02000f8047761740aaa08003f81c407c03b01b80bc02355417409001d0043ab1c0c10007f03881b80c805e02800f806002f0077f035014009c048021007e02f00e0043f81a80a004f824010803f0178060021bb0d865d009704781fa0e405f02ec16e09e04e01b80bc03a01b00c005e0200076362e882d816207203701900a003e01800bc04001d00c8048022004bb05b82c01418d02000a004800c405f970c6810005000fc05e01fc685f82aa03c017c0900420180063ac0cba0f907803901bc0d005802b41520980480212fc02b012007f03701780a002f00f8074024004f00175f808003fc1ca0ae05000b0021fe0e40708244109cfc1fc0e4070835014008404081c758197410007103700b405201d00ce5c05d02d813c09c04c7f83e41ca0e004c7f83941c009d04c8247b583fc1c80d40660320102071030eb107f0380102071d405d827c122084dda0fe07e0380102071,0x1c701bf31b731b031ac71a3d199618d5182e17f2178c175d1721166d15e015b1153114ff147513b4137812eb12921215117b10e310490fa20f150e880e310df20da60d5a0ccd0c840c3b0bae0b070a7a09ed09ae0907088a080d070b0630060105b5055c04e9044203a80393032d02f1027e020b01bf0183013a00c70088004c0000) else (0x15501fc0f007203801a80a80520278128091046022010a07103701840bc05001800bc01d5501fe0f0072038013c061ba217007f83c01c80e003881875883fc1c80e005b827813808503881b80c2030aa80f007203800e0061ba00e004f02140c2021f00720380152061aa80fe07802b013c09804281c0060020f007203800c2031f007203801090007f83c01aa0bf05e02a413c09c04c00c4059ab8cb810107203501620ac054024410807f03881b805e01f00263405d82a010007f03881b809a03001780b403fdace8210107f83800e206e0300124060019cb810007f83901a809e04e0263c01740b6054027813809803800a2e883c01aa0ac018ff02e816c09e01f80bc03dfc0ba056027807e02f016007b1a83f817403f017807ff81740a801f80bc05001fbf20fe05b00fc05e01ffe05b02a007e02f014007ffc13e09a048823b2e04b81740b605602a006002fd5e17007c033019008003881b80d205001800a6fd17441a00ac054028012208e03e81e40e2030ed412e03901c40c803e01d80dc06002f0070028009740aaa171037017806002f010007eaa04b81740ac03700f806e03001780b401dda8ba255409704b01740ac05401c406002fba20fc07c034016c0ac054028012208e03880d80618dcaa812e05d01c406002f00feaf2e8155410007f03881900bc05402800c005e02000fd5505d02780fe03f017d5505d027807401ed6208003f81c40c805e02800f806002f00772035015a0a0048e5d2fd17442e00ac05402000e206101800bf1b955017408003f81c40bc05001800be000bb05b82472e98d8ba255407f02d81580a804001fc0e205e02800c005f974ba217008082a013c08003f81c40a0030017808403c010,0x13b11295123c11d6113c10f010a410680fe80fac0f7d0ee50e170d7d0cf00c8a0c1a0bdb0b850b220ad60a800a3409de09a2093c08a20808076106ee066105d4052d04c7041303c7038802fb02bf023201b2018200c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1707 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4258 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001001100100000000001104012112000024002400100000001800000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4259 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4259 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4259 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4259 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4259 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4259 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4259 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4259 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4259 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4259 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4259 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4259 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4259 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4259 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4259 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4259 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4259 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4259 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4259 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4259 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4259 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4259 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4259 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<4259 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<4259 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<4259 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 43, refAt (1664+i.val)<4259 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1707) : refAt i<4259 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4259, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1707) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4259, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1707
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5864b80316027e00c5838d80316142a00c5838e8031611b604b8804ec0b0c013b013f004ec01c4013b058b004ec0f6c013b0a15004ec279c11f1009786a18025e13420097841b8025e106a009786758025e02560097864b8025e1282009786a28025e1a920097804b8027613e6009d83aa80276013a00c5867180316133e00c5807880316018a023d8099808f60e4a023d8394808f6130e023d8685808f6047a0393816380e4e05860393815f80e4e07b20393838580e4e04a60393818a80e4e13ea0393805780e4e14020393840780e4e13720393805d80e4e072603d6811ec2684047b0725011ec342c047b00f1011ec1d54047b08a3011ec0b24047b02c5011ec0b04047b07b3011ec20dc047b0835011ec224c047b096f011ec2704047b05c3011ec0afc047b02ff011ec3424047b00e5011ec1b24047b0303011ec2bc4047b0727011ec1904047b0839011ec312c047b00f7011ec188401f3078b04114031601e200c5841780316014a00c5816380316058600c5815f803160b8600c58262803161a9600c5844f8031618420d128052c228c014b02c90052c0b14014b02c10052c224c014b096f0052c1074014b041f0052c13e4014b02bd0052c12f4014b07990052c023c1a19009d864b802761a86009d804b8027613e6009d83aa802761a92009d86a280276106e009d841a802761282009d84d080276105e009d8675802760256009d83f380276013a00a5844980296058e00a5816180296057e00a581ec802960b7e00a580528031601b200c58062803e6026600f98392803e60e6200f984ba803e6130e00f983fe803e6171e00f98627803e60e1600f9816d803e604de067c8062c1314018b0d4b0062c1e5c1a3900a5841a80296106e00a584d080296105e00a5815f802960b7e00a58643802960eaa00a5809f802960fa200a581b9802961a4600a58052803160e5600c584fa8031612fe00c580578031611f203da804ec325c013b0d43004ec025c013b09f3004ec1d54013b0d49004ec3514013b08a3004ec0b24013b02c5004ec0b04013b07b3004ec2684013b0837004ec20d4013b0ceb004ec0c84013b041d004ec170c013b03f1004ec13e4013b02bf004ec0bfc013b0d51004ec321c013b02bd004ec02f4013b009d0062c1c94018b07310062c1ff4018b0cd90062c335c018b0c230062c2e4c0c41009d820f802760eaa009d8451802760592009d8162802760582009d83d9802761342009d825e802760f32009d8217802760606009d8399802761a9e009d866c802760f360b92804bc3524012f0d45004bc350c012f0837004bc20d4012f0941004bc20bc012f0311004bc1c4c012f071f004bc1ecc012f0793004bc2684012f0123004bc33ac012f012b004bc325c012f086f004bc3534012f0755004bc354c012f0725004bc1ca4012f0987004bc342c012f0097004ec338c013b033b004ec03e4013b02c7004ec0b0c013b02bf004ec0f64013b070b004ec08f4013b078b004ec1adc013b0b93004ec116c013b0a4d004ec0544013b03d7004ec127c013b00c5004ec027408f30a21023cc022408f100f983c9803e60f6600f98417803e6062200f9819d803e619c600f984d0803e60e4a00f98685803e6024600f98437803e60e2600f9841b803e6114600f98449803e612de00f9807c813be064204ef83c5813be08b604ef81f8813be104604ef816c813be1a1a04ef80a1813be16a604ef807b820e2067703fd019dc059406770c7f019dc31340677078d019dc1e04067702ad019dc0a44067707ff019dc1c9c0677072102d2408f6058e023d8161808f607b2023d8129808f6057e023d8261808f619c6023d84d0808f60f8e023d83aa808f60246023d8437808f6106e023d841a808f61402023d818a808f614ae023d811e80cee13fe033b805e80cee018a033b823c80cee1862033b80a180cee0112033b828380cee0d6a03d6818ac0b1c062b02c3018ac0f64062b02bf018ac04cc062b0755018ac2b44062b00a5018ac1f3c062b04cb018ac2614062b00bd018ac2ca41a4900f98671803e60e5200f98392803e60eaa00f98091803e610de00f9838f803e60f6600f984d0803e6027e00f98449803e612de00f98190803e6190a00f981f8803e605b200f98686803e6028600f98044803e6107200f98412803e601f20315826180c56062a033b806280cee1532033b827780cee0e6a033b80a780cea062b0893018ac0c84062b03f1018ac1084062b096f018ac20dc062b0835018ac228c062b09f1018ac2aec062b0a23018ac0b6c062b02fd018ac2044062b0781018ac1c5c0ffd00f98449803e6064200f981f8803e605b200f98091803e610de00f984b7803e61a1a00f98044803e6114600f98164803e6134200f9815f803e61a0600f98161803e601ee00f9817e803e601f20598804bc33ac012f0d53004bc1c94012f0d43004bc1ca4012f07e9004bc1d74012f0987004bc2684012f07c7004bc325c012f0d4d004bc1d54012f0d49004bc3514012f07b3004bc04ac012f0731004bc349c012f07fd004bc3364012f0839004bc308c012f0b93004bc16e4012f0165004bc025c062b0893018ac0b1c062b02c3018ac0afc062b03d9018ac1c2c062b04c3018ac132c062b0ad1018ac1b5414ad009786758025e1aa6009783948025e1a4e009786a18025e1342009783928025e0fd2009783ae8025e0e62009783e38025e1072009782dc8025e02ca009783d98025e19b2009785c98025e0ffa009786118025e02c6009786858025e192e009786a68025e0eaa009786a48025e1a8a009784518025e0592009781628025e06420097866b8025e07e2009782838025e12920097816d8025e05fe009786a88025e0602009780568025e04de009781408025e187e0097806c8025e012e031486a9c325c1aa70d4d06a9c1d541aa70d4306a9c048c1aa7086f06a9c35241aa70d4506a9c20dc1aa7083506a9c25041aa7071306a9c1c7c1aa707b306a9c1e4c1aa709a106a9c33ac1aa70d5306aac338c1aa9) (ReplayFast.packedGroup 3 0xc58062803c607b200f1807880e4e02660393839280e4e0e62039384ba80e4e130e039383fe80e4e171e0393862780e4e0bf20393838580e4e0aa20393856a808ea01e308350078c20dc01e30a050078c2eb401e3012f0078c20bc01e303110078c0bec01e303f10078c0ca401e3040f0078c224c01e309a10078c08f401e30d390078c059401e30d3b0078c03c407270715011d408f61342023d83f6808f60f66023d83c5808f60f36023d85c9808f612ee08e28078c058c01e302c70078c0b0c01e302bf0078c281401e30bad0078c04bc01e304c30078c34e401e3072b0078c252401e30d3b0078c182c01e30be1011d403161a8600c584d0803160fda00c5838f803160f2600c5841b8031619d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x82f0078c1c6c01e3071d0078c235401e30cf90078c04dc01e301350078c28f401e3006705ee40316192e00c58675803161a8600c5841b80316106a00c5804b80316128e00c5820780316112600c5816380316013a00c5816180316057e00c5841780316062200c5817d8031607e200c5850280316175a00c5850180316134200c58095803160fce) (ReplayFast.packedGroup 1 0x1e3008f0078c103c01e308930078c0b1c01e3009d0078c048c01e308350078c20dc01e30a050078c21bc01e309c50078c268401e3))))
def a0 : List (Nat × Nat) := [(75,0x7803901c0061), (78,0xc6809104281c406202f), (82,0x1974aaa09e04282000fe07102f014006002f), (98,0x7f83c01c80e0), (120,0x1c80e0054824410a07f038818005e01f), (124,0x7203581a80c8050027c13a094), (286,0x1fe0e004f0274122085), (394,0x32e03501580a804f823810007102480c005e02d), (413,0xdda0fe070029013e09404882040e2061)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23b8362808ee0b56039a8062c324c018b0b2d0062c0c9c018b0b2f0062c1cbc018b0b990062c054c018b0b1b0062c2c7c018b00f10062c30dc018b0c350062c0b34018b02d10062c0c84018b03f10062c0bec018b016b0062c29240329009d80a98027601e2009d804e8031201e3063d05d640316163600c580bb80316018a0178804ec30d4013b00c5004ec05ac013b0a4900ca401e6012e00798649801e60ea200798397801e60fce007980a9801e6192e00798271801e608520079803c80276013a00f180a5803c6110600f183b3803c60eea00f18457803c612e600f18448803c6139200f18188803c60c8a00f184ac803c6135a00f180a4803c6058e00f185d6803c605de00f18161803c6100a00f1815f803c609a600f18262803c6115200f18663803c6198600f18045803c60cde03d4804ec01e4013b0429004ec0b44013b02cd004ec0b24013b02c5004ec0b04013b04e3004ec025c013b0c93004ec1cbc013b07e7004ec054c013b0c97004ec2e64013b0b2f004ec2cb4013b095d004ec315c013b00f1004ec0fec013b0a95004ec3234013b009d011dc0b2c047709e5011dc225404770897011dc22640477023b01ffc1f3407ff02cf01ffc0ba407ff02bf01ffc191407ff02c301ffc0c0c07ff02fd01ffc330407ff03ff0207c14ac081f0c2f029640ffe07e603ff818880ffe07fe040f825f8103e12da040f84e98103e00ce040f80308103e1452040f84298113a07f7072301fdc1cc4122d009d804b8027602a6009d83978027618ae009d807880276165a009d8597802761732009d803c802760852009d816880276059a009d816480276058a009d81608027609c6009d864980276192e009d854a80276191a009d81658027613ca009d844a80276112e009d844c8027605be009d8167802760c8a009d811d80276057e009d804e80fee0a5603fb8617814b2047702cb011dc0b3c04770429011dc226404770c97011dc2794047704e3011dc134c047704c5011dc248c04770cb7011dc22a40477008706674027607e6009d816480276058a009d8160802760622009d81ff80276097e009d84b6802760586009d81818027605fa009d86608027613a6009d80338027600c2009d85148027610c2044e803cc10a400f302d1003cc0b3400f30097003cc324c00f3072f003cc054c00f30c97003cc050400f30b1b003cc08ec00f30b99003cc2cbc00f30b2d003cc315c00f300f1003cc01e4013b0d37004ec01cc013b0c3700c0401e608520079804b801e602820079858d801e6192e00798649801e6047600798597801e60e5e0079862b801e6173200798596801e6191a0079844a801e609c600798165801e6059e007981f9801e605a200798166801e6059200798162801e6058200798188801e60c8a007981ff801e6097e007984b6801e60afe0079844c801e602a600798078801e6013a0079854a801e6027e0079817d801e6175200798161801e606060079817e801e6072600798180801e600f203fb803781bba07270c750262401e6175200798161801e605fa00798164801e606060079812a801e6198200798162801e605820079803c80e4e0602039380378113a05f7072f017dc2e6405f70c57017dc0e7405f70b2d017dc2cbc05f705a5017dc257405f70c93017dc2b9c05f70c71017dc22c405f7016101cd401e604be00798164801e6058a0079861b801e614520079800c801e600de0079803d801e600f202fb809b832fa0477013f011dc1da404770765011dc2244047702c7011dc0b0c04770519011dc2ea404770139011dc04f418f5009d804b802760282009d858d802760852009d816880276059a009d8649802760e5e009d80a980276192e009d85cc80276165e009d85968027618ae009d807880276013a023b869b808ee00e6023b861b80602013b0097004ec054c013b072f004ec315c013b00f1004ec10a4013b02d1004ec0504013b0b1b004ec2cbc013b0b99004ec2cb4013b0c8d004ec0b7c013b095d004ec324c013b00c5004e403c6085200f18168803c6059a00f18164803c6058a00f18160803c609fe0bac804ec10a4013b02d1004ec0b34013b0097004ec2cbc013b0c93004ec325c013b0ba9004ec0b0c013b02fd004ec0b24013b0b2d004ec0c0c013b0141004ec2c6c013b072f004ec315c013b0b99004ec3234013b091f004ec0b54013b02cb004ec0b3c013b0899004ec027401e30c750262402760852009d816880276059a009d816480276192e009d85d4802760606009d80a0802761636009d8162802760582009d804e803c6060200f180378113a018b07510062c325c018b013f0062c2b9c176d009d864b802760852009d816880276059a009d80a0802761636009d8660802760592009d81628027609c6009d809f80276186e009d84548027600de009d8486802760602009d8573814c2012f0c97004bc33ac012f012b004bc350c012f0123004bc20bc012f0835004bc20dc012f09a1004bc1e4c012f07b3004bc0c44012f0097004ec103c013b0a03004ec1494013b0947004ec2814013b09c5004ec0bec013b0893004ec1684013b086f004ec0b1c013b02c3004ec0274018b00c50078c269c01e308490078c03c404770133011dc1c9404770729011dc1f1c04770987011dc305c047707e9011dc1c2c04770149011dc08ec0727016501c9c320407270c4d01c9c1e340727078101c9c0ab4072707ff01c9c0a440727072701c9c1c840b49023b8129808ee058e023b8161808ee057e023b8502808ee175a023b84d7808ee195a023b8568808ee0112023b811d80e4e07ae0393850080e4e0e2e09ba8078c103c01e308930078c0b1c01e3009d0078c0b0c01e302bf0078c20d401e308370078c281401e30bad0078c04bc01e301230078c21bc01e3082f0078c149401e305a10078c0c4401e302fb0078c271401e309af0078c268401e304c50078c023c01e300f101c9c0f64072703fb01c9c019c07270bdd01c9c04d40727061d01c9c007c0727099d01c9c04c412a9) (ReplayFast.packedGroup 3 0xc58045803160eaa00c5849e8031600ce00c5805e80316155200c5855180316026a0b30804ec01e4013b0097004ec324c013b0751004ec1cbc013b0c97004ec04fc013b0141004ec01c4013b0077004ec2c6c013b04d3004ec2c7c013b009d0062c0a4c018b089d0062c1dac018b0d350062c0b24018b086d0062c1c34018b05890062c35040f89009d804b802760282009d858d80276192e009d803c8027600ee009d858f8027600e2009d803a802761926009d83a8802760e5e009d83f380276027e009d85cc80276165e009d85968027612ba009d81ce802760b4a009d819380276013a00c583e680316018a023b80bb808ee02f2023b8386808ee15ce023b8143808ee1162023b847d808ee156a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c701ffc237c07ff0a7701ffc0b4407ff00b101ffc0c8407ff042101ffc21e407ff0aa101ffc050c198d023b81ea808ee0eaa023b8164808ee05fa023b8181808ee010e023b815f808ee162604c28062c2cb4018b0b2f0062c0c9c018b0c370062c03140477065b011dc2924195d00c5846380316059a00c581688031610f200c5846f803161142) (ReplayFast.packedGroup 0 0x1ffc00ec07ff075501ffc0b3407ff))))
def a1 : List (Nat × Nat) := [(60,0xff0780390108070), (75,0x3c01c80e0), (78,0xff0780390108031), (98,0xff07203841a809e04e02400e2030017807c032010), (120,0x980480180030010), (285,0x32f15501740b604e01c40a003601800bc03e011), (381,0xed60ff07203841a80b005702b4152084), (457,0xba010007203841a80ba04f00ec06e019), (509,0x3fc1dc0e106a034013e084), (511,0x65f2aa03fc1c80e106a01c40a0030017807c032011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92900a3c1e8c028f060d010340156003a00558003801560f9a0055804b801560fce005584ae8015607f60055859680156165e005583978015617320055804e80156192e0055803c801560eaa0055864980156027e0055819380156089e005580bd801560306005580b3801561972005580bf80156010a005581608015604aa005582d080156103e0055846c801560e2a00558162801560592005581668015605a200558190801560d12005581f88015600ca0055805e8015600d60055803e80156154600558550801560db200558598801560f0a005580bc80156026a0055817d8015608c6005580bb801560cfe031c800ec001c003b07cd000ec025c003b072f000ec2e64003b07e7000ec2574003b03fb000ec315c003b0d39000ec2cb4003b0b2f000ec1694003b039d000ec0274003b0079000ec324c003b0751000ec325c003b013f000ec0314003b0923000ec13bc003b03ff000ec1c34003b0711000ec23ec003b08b1000ec0a1c003b0ae7000ec2ad4003b039b000ec16ac0d890007804b8001e0fce000784ae8001e07f6000783978001e18ae000780a98001e00aa0007800380076089a0bac8003c0154000f076d0003c051c000f00970003c1f9c000f095d0003c0fec000f0b2d0003c2cbc000f072f0003c2e64000f009d0003c325c000f00790003c1d54000f0c930003c0074000f0d0f0003c1404000f06f30003c1334000f077d0003c1ddc000f07570003c001c034f075b00d3c00f4034f024d00d3c155c034f049700d3c0094034f006100d3c02c4034f017d00d3c097c034f008500d3c0e5c034f05f500d3c1f4c034f0adb00d3c24dc034f043300d3c0c14034f046500d3c0e3c06ed017d81f1805f6034e017d80f5805f60582017d827c805f6097a02bc800ec0154003b0097000ec1f9c003b095d000ec0fec003b072f000ec2e64003b009d000ec325c003b0079000ec1d54003b0c93000ec006c003b001d00bec04d402fb003d00bec260c02fb098100bec06f402fb01c500bec2f9c038d001d804b800760e5e001d85cc800760fce001d84ae8007607f6001d862b800761a72001d86498007600f2001d804e8007600aa001d800d800761246001d80d680076192e001d83aa80076003a017d8166805f61142017d846f805f614ea017d8168805f600c2017d8058805f60642017d8210805f6127a017d80a182a82003b0097000ec1cbc003b0b99000ec1f9c003b095d000ec0fec003b0c57000ec34e4003b0c93000ec01e4003b009d000ec0154003b001b000ec248c003b0c97000ec1d6c003b01ad000ec1314003b0b2f000ec1d54003b02c9000ec3304003b02c5000ec159c003b040f000ec0bfc003b049f01804006e035a001b812f8006e012e001b85978006e192e001b865d8006e089e001b80be8006e02f6001b80b38006e0582001b83be8006e0eee001b80428006e04d2001b81268006e058a001b81648006e059a001b81688006e0d12001b80328006e00c6001b805e8006e0106001b85518006e1662001b809a8006e0732001b800e8006e003601af8464806be063a01af81c881b02035b04c500d6c0afc035b009700d6c2cb4035b0b2f00d6c325c035b093100d6c0c9c035b01ff00d6c06e4035b01fd00d6c0c0c035b003d00d6c293c035b024d00d6c0b24035b002500d6c19c4035b02cd00d6c081c035b02d100d6c222c035b0143053640156012e005583f38015612ba005581fd801560e5e0055862b80156165a005585978015617320055804e80156192e0055803c801560eaa005586498015602a6005583cc8015600aa01ad85aa806b6175a01ad837a806b60a0601ad8078806b60efa01ad83bb806b60eae01ad801c806b6034a01ad8365806b609fa01ad824f806b60dfa01ad8008806b604da01ad82b2806b606d601ad82a6806b6035e01ad803081482034b03e300d2c0694035b01ad0218c0b04086304f90218c12fc05e90055864b801560f32005583b680156028e0055804b801560e5e005585cc801560fce005584ae8015607f60055862b801561a720055804e8015600f2005583aa801561926005580628015612460055801d801560a0e0055824f8015607fe0055802a810c60116043182b3810c60dee04318466810c6049a043180038217a00ab003b002ac1e6400ab0b2d002ac2cbc00ab0755002ac0f8c00ab02c1002ac0154086302cd0218c231c086308730218c0b44086308650218c0c84086304210218c17cc086300250218c00c4086300b10218c14fc08630aa10218c050c117d005581ea801560076005583cc801560eaa005581648015605fa0055818180156010e0055815f8015607b200558302801560b8600558318801560bb20055831c80156092200558131801561076005582158015610a2005580128015600960055802a810c6008604318334810c60862046c81ffc00ec07ff079901ffc2cb407ff0b2f01ffc1d5407ff03ff0292c0b240a4b023b0292c33040a4b02c50292c159c0a4b02ff0292c0f640a4b0c2d02614141e018a0507801d8141e0f32050785968141e165e050782778141e0a0e05258045814960aa205258292816e6059a05b98463816e610e605b98168816e610f205b98432816e6006204dc8292c149408f10551815f815460dae055182e181546000e08508292c0b240a4b02c50292c0b040a4b003b0292c0b0c0a4b0c2d0292c0bf40a4b05f30292c01340a4b08510292c001c1075050783cc8141e07c6050781608141e09fe050781668141e10e6050781688141e10ca050782e18141e0be6050780128141e0602050782a98141e0a7e050780158232209ff03d5027fc00ec09ff02c9027fc11e409ff02fd027fc0c0c09ff02bf0355413be007604ef83cc813be165a04ef8597813be0eaa04ef81ff813be047604ef823c813be1982040e824fc1db4093f0097024fc1cbc093f0c57024fc2574093f0c93024fc1d44093f0711024fc2bac176d04798164811e6058a047981ed811e60602047986168130a081f0a890207c018413b5) (ReplayFast.packedGroup 3 0xcf02c14069e0eb601a783978069e173201a783f38069e12ba01a781fd8069e18ae01a7869c8069e027e01a782b38069e081e01a780d3806be059a01af8450806be11be01af853a806be05a201af8030824f2034f07e700d3c2574034f03fb00d3c1314034f02bf00d3c0b0c034f0b2f00d3c1cbc034f0b9900d3c324c034f02c900d3c0bf4034f02c500d3c30ec034f02ff00d3c2484034f030100d3c0c84034f02fb01f8405fe012e017f8597805fe192e017f80a1805fe1982017f83fe805fe13c2017f8166805fe155e02d080a3c1f34028f072f00a3c06e4028f01fd00a3c0804028f003d00a3c293c028f024d00a3c11cc028f001300a3c09a4028f002d00a3c02c4028f020900a3c0d84028f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x95d000ec0fec003b0c57000ec34e4003b0b2d000ec2cbc003b009d000ec325c003b0079000ec1d54003b0c93000ec007400ab00550067c1d6c019f09230067c051c019f017f0067c069c019f01350067c00f4019f09830067c2604019f01bf0067c06ec019f01c50067c071c019f081f0067c30ec019f06890067c0a04019f09190067c03cc019f) (ReplayFast.packedGroup 0 0x3b0007000ec1f34003b0097000ec1cbc003b0b99000ec1f9c003b))))
def a2 : List (Nat × Nat) := [(3,0x1fe0f00720350190084), (13,0xaa80ff07803901a80c804f02701200710180078032010), (14,0x15501fe0f00720350108019), (190,0x55505b027806c01e), (191,0xff07803901a809e01f80dc060019), (210,0x55505b026006c018), (214,0x55407f83c01c80d4064027813809001b00c003c019), (511,0x15501fe0e4070835015009e04e01c40a0030017807c032011), (519,0x65d2aa01b80a003e01b80c005e02d010006402200e), (572,0x32f02e816c0ac04e00b003e019), (631,0x32e95501fe0e4070835015809e04e01c40a0030017807c032011), (639,0x19781740b60560270120036017807c032011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55832b8015602860055802a8045e1982011784468045e148601178329817e200ab02c3002ac0b1c00ab0891002ac0c8400ab03f1002ac227400ab02c9002ac1d4400ab072f002ac1f9c00ab0303002ac291400ab055b002ac17e413a10007804b8001e0ea2000780008001e114e000783a58001e026a000784b98001e0292000781498001e0e5e000783b58001e10da000784578001e0eca000783b48001e0ec60007804e8001e192e0007803c8001e0eaa000786498001e0fce000780b18001e0f320007800380156119e0055800e8015600aa011784058045e0116011782b38045e019e011781638045e191a011781618045e0e5a011784468045e13520117863d8045e0ca60117819b8045e0bf20117816d8045e02be01178140811d2019f00190067c097c019f07990067c2274019f02c90067c0b14019f02c10067c052c019f08910067c21e4019f05f30067c1374019f024d0067c00cc019f00310067c0e64019f08ab052940156003a0055804b801560ea200558453801560e960055809a80156052600558397801560ed60055843680156115e005583b2801560eea005583b3801560ed2005583f380156192e0055802a8033e058e00cf81618033e07aa00cf815f8033e18ba00cf83378033e027200cf81eb8033e0d560c7a802ac233c00ab0799002ac227400ab02c9002ac0b1400ab02c1002ac1d4400ab08a7002ac04d400ab0293002ac1cbc00ab076b002ac21b400ab014b002ac1f9c00ab0891002ac170c00ab05f3002ac0afc00ab02c3002ac0c0c00ab0a45002ac1ccc00ab066f002ac156c00ab02db002ac0bf400ab02d7002ac17e400ab0087002ac2aac14b5001d844e800760592001d8162800760582001d8269800760b5e001d815f800761122001d816380b0a000f0c970003c1e64000f00970003c1d44000f00010003c229c000f074b0003c04d4000f09730003c0524000f02930003c1cbc000f076b0003c21b4000f07650003c1da4000f009d0003c01e4000f07550003c001c003b001d002ac097c00ab008b002ac006400ab0567002ac0154019f02c70067c0b0c019f02bf0067c31ec019f06790067c102c0bcd001d804b800760ea2001d845380076026a001d84b9800760292001d8149800760e5e001d83b58007610da001d844e800760592001d83f380076192e001d800e8033e075600cf81818033e047600cf81ea8033e149e00cf83968033e058e00cf80588033e0ca600cf84488033e148600cf81908033e18fa03f0800ec1d44003b08a7000ec04d4003b0973000ec0524003b0293000ec1cbc003b076b000ec21b4003b08af000ec1d54003b07e7000ec2914003b0733000ec19bc003b055b000ec0074019f00550067c0b1c019f03d70067c0b0c019f0b130067c0afc0985005583ba801560ece005580a5801561122005585078015610f20cc6800ec2274003b0cc3000ec021c003b0891000ec0bf4003b0321000ec0b0c003b03f1000ec0afc003b02db000ec0b5c003b0a7902614001e0f32000783a88001e114e0007809a8001e0526000783978001e0ed6000784368001e0eea000783b38001e113a000780a58001e0eaa000786498001e0fce000782698001e0fca0007815f8001e0586000781638001e1122000785078001e12b600078003800760116001d84798007600ce06568003c0c84000f03f10003c134c000f02bf0003c0b0c000f07990003c1d44000f072f0003c1f9c000f03270003c2914000f07330003c152c000f04df0003c156c000f02db0003c0bf4000f015f0003c0b5c000f05f90003c021c15050001804e80006012e00018649800060e5e000183f38000602a60001864b800061732000185968000612ba0001862b8000607f60001869c80006000e000183e6800060002001d85aa80076175a001d837a8007601e2001d8226800760c1e001d80d2800760026001d83ad800761246001d801c800760ee2001d81b5800760062001d8030800760b82001d8531800760b22001d827c80076117e001d817a8007605a2001d825f80076059a001d816080076059202c48000c001c000307cd0000c025c000307e70000c2574000303fb0000c1cbc00030c570000c2cb400030b2f0000c2e640003009d0000c325c000300790000c1d5400030c930000c04fc0003001d0000c000400ab04c5002ac184c00ab0d0f002ac1bcc00ab04cd002ac05f400ab02bf002ac1c5400ab0085002ac1d6c00ab003d002ac093400ab08ab002ac11ec00ab02c3002ac159c00ab06e1002ac018400ab0529002ac135c00ab05b3002ac1c4418e1000183e680006028a0001804b800060e5e0001869c80006165a0001859780006192e000183aa800060f32000180628000612460001801d8000600aa00018045800060032000182b380006000200cf81668033e114200cf84638033e10e600cf81688033e064200cf82108033e10f200cf826e8033e08fe00cf80188033e026e00cf80238033e115600cf84928033e090200cf82f98033e0dee00cf81f28033e022e08268000c1e64000307550000c00ec0003008b0000c159c000300190000c097c000307cd0000c0514000302c90000c0b14000300010067c130c019f06150067c1bdc019f02bf0067c0b0c019f02fd0067c0954019f06e10067c3374019f0137065f4000601160001801d800060f320001812680006185a0001842f80006057e000183ce80006000200cf82e18033e0c6200cf831c8033e113200cf84288033e115600cf80188033e00c200cf82e08033e0c6e00cf84108033e0b2200cf82e680c1a00ab003b002ac2cb400ab0b2f002ac0f8c00ab02c1002ac0154019f00cf00a3c0b34028f08c700a3c21cc028f02d100a3c170c028f05f300a3c21e4028f02bf00a3c239c028f03e101814033e07aa00cf81648033e05fa00cf81818033e09f600cf815f8033e131200cf82618033e005a0662802ac00ec00ab0799002ac2cb400ab0b2f002ac050c00ab0087002ac278400ab0229002ac075c00ab022d002ac093408f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7808e8001e0236000780cd8001e0ff201a08000c025c000301530000c1d44000300010003c1d9c000f07750003c229c000f074b0003c001c00ab0bad002ac183c00ab076f02814001e00020007844e8001e0592000781628001e05820007804b8001e0ea2000784538001e026a000784b98001e0292000781498001e0e5e000783b58001e10da000784578001e0eca000783ba8001e0ece000783b18001e013a0007864b8001e00f2000783aa8001e1926000783f38001e000e0055826280156103a0055822780156057e005583ad80156058600558163801561122005585078015612b60055819080156083a0055820f8015607e20055825e80156057a0055827c80156149e00558030801560162) (ReplayFast.packedGroup 2 0x3c04bc000f00970003c2054000f0007002ac1cfc00ab0cf9002ac23ac06ad0007864b8001e011e000782148001e05a2000781668001e0592000781628001e0582000783cc8001e025e000780b78001e0af6000780ce8001e0052000782528001e0656000783368001e02a2000780938001e05c6000783c88001e0692))))
def a3 : List (Nat × Nat) := [(0,0x7f83c01c8084), (3,0x3a01c5c27411c08003c01c80d406803341740b004e01fc0e005e010007c032010), (14,0x2aa8354120010), (103,0x1974aaa0d504e00dc06002f010007c032011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b81908046e0842011b81f88046e05b2011b80b68046e0f32011b81f08046e05fa011b81628046e1142011b846f8046e11fe011b865e8046e1552011b80768046e0dbe011b80338046e033e011b85488046e0c5a011b847d80bfa022f024d008bc0004022f0321008bc0fc4022f02d9008bc0afc022f02c3008bc0b1c022f0a17008bc325c022f0799008bc025c022f0153008bc04fc022f0c13008bc281c022f0269008bc00a4022f0435008bc1fec022f0035008bc019c022f0053008bc1f7c022f0d15008bc2b24022f02c5008bc2484022f011b008b405b60f32016d80c6805b608a2016d80b5805b602da0191816080646009a019181628064606e2019181648064600ce0aa880c6c134c031b02bf00c6c0b0c031b079900c6c06340323030100c8c0654032302c500c8c10d403230067068a4063602be018d817e806361142018d846f806361552018d8033818a202bf002900afc01340ff50149826980526057e0149816180526058e014983cc8052602660149809f8052605a20149844a80526059a014981648052605fa0149816280526058201498228805260aaa0149821a8052602a20149801a805260066014980338052606aa01498195805261436014980a78052613220149800b80d4a028f0c9700a3c1e64028f009700a3c054c028f013f00a3c304c028f0b9900a3c2574028f081500a3c0004028f0a0700a3c1cfc028f0d0b00a3c0d5c028f015100a3c051c029302c700a4c0b0c029303d500a4c327c029302bf00a4c3414029304c300a4c12b4029303d700a4c09340293006501db4051e012e0147839f8051e1302014780a98051e192e0147809f8051e1826014784c18051e1a160147867c8051e0fea014785cc8051e12ba014780008051e140e014781658051e059e014781888051e07fa014786488051e028e014986828052607c60149868b805260292015f85f18057e1a52015f85bc80f3a029304c300a4c285c0293079900a4c0b44029309cf00a4c0b34029300b700a4c0b24029309eb00a4c0c0c02930d2900a4c323c07b50147864b8051e0002014785918051e140e0147868a8051e058a014780a38052617c6014986968052616f203ce80a3c0b2c028f02cf00a3c1e64028f089500a3c225c028f089900a3c273c028f00b500a3c02cc028f00b700a3c0394028f00bb00a3c2be4028f024300a3c0fc4028f0d1900a3c178c028f0a2900a3c130c028f0ac300a3c023c028f0d2d00a3c30cc044d011d804b80476192e011d809f804760282011d802a80476064e011d836180476058e011d803c804760002011d809980476192e011d804b804760282011d802a80476168a011d809f804760d86011d82698047600e2011d803a804761732011d80978047612ba011d840a80476142e011d804e80476022e011d808e8051e0236014780ca8051e031a0147847d8051e17be0bb8808ec05a4023b016b008ec23ec023b0bdf05dc4046e0f9a011b804b8046e00aa011b864b8046e0f32011b80978046e12ba011b840a8046e0002011b809f8046e086a011b82aa8046e006a011b80a88046e0cc6011b81aa8046e0332011b80c88046e021e0c64808bc0004022f0133008bc325c022f0097008bc0154022f0b45008bc1d4c022f0b99008bc04bc022f095d008bc2054022f013f008bc1db4022f011b008bc045c023b02fd008ec0654023b018d008ec1c34023b08fb008ec145c023b0c65008ec12dc023b059b055c4046e0eda011b804b8046e12ba011b840a8046e192e011b809f8046e02d2011b80b58046e176e011b83868046e11f6011b828b8046e11c2011b855f8046e055203a6808bc0c84022f03f1008bc0b64022f0799008bc09a4022f0029008bc10d4022f0555008bc00d4022f0081008bc0374022f0151008bc1de4022f032b008bc151c022f07e1008bc049c022f02d7008bc045c02370777008dc063c0237090100cb4045e0842011781908045e05e20117858b8045e119602e4804ec025c013b0141004ec0154013b0c97004ec01c4013b095d004ec2054013b0001004ec04fc013b02d1004ec0b34013b02c9004ec0b14013b0589004ec0c04013b0c9b06354015612ba0055840a801560e7e005583fa8015600aa009d81ab80276144a076c8003c04cc000f00970003c054c000f0c970003c04fc000f0c130003c2e64000f012f0003c2574000f08150003c0004000f0a070003c10a4000f02d10003c0b34000f02c90003c0b14000f02c10003c001c013b0135004ec2a9c013b04e5004ec00dc013b0cf9004ec260c013b0981004ec0d5c013b08bb004ec07a4013b01d9004ec0794013b01e7004ec0544013b0b2b004ec1e54013b054f00ee4001e012e000780a98001e192e0007809f8001e1826000785cc8001e0002000785038001e000e009d8163802760586009d81ea80276057e009d8269802760986009d839f802761a0a009d8126802761a16009d864f80276182e009d81eb8027607b6009d82458027600da009d8422802760c0e0ac88003c10a4000f02d10003c0b34000f02c90003c138c000f0c970003c1e64000f00970003c054c000f013f0003c304c000f00010003c281c000f02cb0003c285c000f091f0003c2254000f08970003c2264000f02cf0003c0b54000f03110003c1914000f04530003c023c000f0a290003c00d4000f00670003c0204000f009d0003c33cc000f05b50003c001c022f0117008dc134c02370327008dc0afc0237071904e54045e012e0117839f8045e1a0a0117868580882000f0007008bc0674022f070f0112402760852009d816880276059a009d816480276012e009d864b802760282009d80038027600f2009d8193802760606009d839f80276182e009d86858027600da0220803cc1c5c00f30753003cc1c640e79000780008001e05aa000782298001e059e000783228001e08520007804b8001e1732000784ae8001e102a00078003801e60eda00798174801e600aa007980b7801e60cc6019c802ac1cfc00ab07f5002ac21d410d1) (ReplayFast.packedGroup 4 0x381678000e00020003850b8000e0f32000380998000e1732000380978000e12ba0003840a8000e05b2000380ba8000e07e2000381268000e0642000381688000e112a0003844c8000e059a000381758000e0592000381628000e023600038001800360602000d8490800361596000d83888003604c6000d81be8003619ee000d801a800360066000d80a2800360d1a000d81b38003610a2000d800780036029e000d82478003602a207448001c0b44000702cd0001c0b24000702c50001c0b04000704d30001c0afc000702c30001c0b1c000708950001c0934000703270001c325c000707990001c054c0007013f0001c304c0007012f0001c04f40007026d0001c0d34000706db0001c0df4000700350001c00cc000703630001c17c4000703c10001c05440007000d0001c2144000703550001c0c740007014f0001c000c06a5011b838c8046e0fee011b83a98046e0266011b80158046e004e011b81708046e050a06dc808bc0004022f04d3008bc0afc022f02c3008bc0b1c022f0a17008bc04cc022f0097008bc054c022f0c97008bc04fc022f0c13008bc2e64022f095d008bc2054022f0a07008bc2d14022f0149008bc0c84022f0421008bc0fc4022f02d9008bc05b4022f013d008bc046c022f011700c6c1144031b02c100c6c0b14031b02c900c6c3454031b006705544046e1732011b82698046e057e011b81618046e058e011b850b8046e0266011b85a28046e102a011b84ae8046e0292))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3864b8000e027e000386098000e023a000380a38000e064e0003808b8000e0e32000381448000e00f2000383fb8000e09a60003815f8000e0586000381638000e0596) (ReplayFast.packedGroup 0 0xe000e0003804b8000e02a6))))
def a4 : List (Nat × Nat) := [(1,0x15501e00e406a02100fc036010007c032010), (3,0xaa80f0072035010807001b007c032010), (42,0x4001c80e106a02c0122084), (60,0x7082ec16e0b0), (78,0x1ac0cba5d108003c01c80d404c02100e2031), (139,0xaa80f007203501740b704802100e2030010007c032010), (141,0x1c08db26af2aa03901760b704c02100a803600f8074036004), (142,0x8003c01c80d404201c406c031010007c032010), (163,0x2aa03c01c80d404882100e2036018008003e019), (175,0x3f80ec06002f016808003e01d), (182,0xeac7032aa02e815809c04801fc0e206e02f00f806002f010007c032010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f0007c0504001f02d10007c0b34001f02c90007c0b14001f012b0007c2ea4001f02210007c0c04001f02c30007c01e4001f02fd0007c1934001f05390007c09a4001f00290007c151c001f03250007c102c001f031d0007c24cc001f005f0007c005c001f07bd01dc4000e02660003804b8000e02a60003864b8000e027e000386098000e1732000380978000e12ba0003840a8000e0002000380018003e0116000f800780116026a0045830e80116006e0045819e801161306004584c080116057e004580a78011605860045816380116142e004580228051e02de014780ba8051e02e2014780b98051e120a01478073814da008b02bf0022c0b0c008b02c70022c025c008b01530022c325c008b013f0022c304c008b0b990022c0c7c008b06470022c04d4008b09810022c260c008b008b0022c1e64008b00010022c281c008b09d70022c0154008b0cf90022c0504008b004500a3c3244028f0ccb00a3c2f8c028f0b7900e540116192e004580f480116039a004580f28011603ce0045807582fc2001f00030007c0064001f0c970007c022c001f080b0007c1e64001f00970007c054c001f013f0007c304c001f0b990007c0004001f0a070007c003c008b01470022c134c008b02bf0022c0b0c008b02c70022c285c008b04dd0022c00cc008b00670022c2764008b04270022c0524008b047f0022c276c008b03710022c04dc008b00470022c011402d3013b00b4c0c7402d3005700b4c23bc02d302c900b4c30dc02d302c500b4c104c02d3071700b4c0c0402d3092100b4c1c6c02d308c500b4c145c0ed90149864b80526000201498503805260116014983cc8052609a60149815f8052605860149816380526142e0149826e8052600ce014982138052601ba0149803d8052600660149800c8052610160149809980526012e014985cc80526025e014984ae80526102a0149809f8052602820149803880526013a01498190805260842014981f88052605b2014984828052605b60149806680526029201698228805a602d6016980b48062e0582018b83e28062e11f6018b81628062e06b6018b855b80b220293078100a4c0504029304d300a4c0afc029302c300a4c0b1c02930a1700a4c00640293025f00a4c202c0293013300a4c25740293024d00a4c11640293066500a4c129c0293014f00a4c04940293014900c5c1c340317073d00c5c0d6c0317018b00c6c1624031b018f00c6c0b24031b07cb00c6c2284090100cd840580336008e00cd8066812620317078100c5c0a1c031708c100c5c0ec40317011900c5c169c0ed9014980c580526032e0149808c80526159a033e80a3c022c028f080b00a3c1e64028f013300a3c2e64028f012f00a3c2574028f081500a3c04fc028f073f00a3c0154028f0cf900a3c342c028f033d00a3c0504028f014f00a3c051c029302c700a4c0b0c0293048500a4c0afc02930a3d00a4c018c0c2d014780458051e0f320147850b8051e09ba014782b48051e0066014780338051e08b2014784ed8072a001f0c970007c000c001f008b0007c1e64001f00970007c054c001f013f0007c304c001f00010007c281c001f04290007c0b44001f02cd0007c0b24001f02c50007c003c028f014100a3c051c029301a300a4c134c0293079500a4c0afc029304dd00a4c15a4029302c300a4c019c0293092100a4c276c058d0147864b8051e0116014784058051e0f32014780998051e012e014785cc8051e025e014784ae8051e102a014780008051e140e0147809f8051e0e7e0147867c8051e067a014784c18051e1302014780a78051e028e014981638052605860149824280526057e014981c38052600c6061680a3c325c028f079900a3c281c028f02cb00a3c285c028f02cf00a3c1374028f057f00a3c0374022f06a9057c4003e0852000f81688003e059a000f81648003e058a000f81608003e0006000f800c8003e192e000f80458003e04be000f84058003e0f32000f804b8003e02a6000f809f8003e1826000f85cc8003e025e000f84ae8003e102a000f80008003e00aa000f80d18003e09a6000f80b78003e0af6000f83ca8003e057e000f82798003e094e000f826e8003e0586000f83ce8003e006a000f80198003e00f6000f81638003e06ce000f84288003e029e000f83a28003e02a2000f80038003e0602000f80068003e0326000f82f68003e0d1a000f812b80e52001b00970006c0154001b095d0006c2054001b00010006c325c001b013f0006c326c18d5000781368001e002a03c28001c04cc000700970001c054c00070c970001c04fc00070c130001c2e640007012f0001c2574000700010001c281c000700070001c000c001b01350006c1874001b00370006c260c001b09810006c0afc001b031f0006c0b0c001b06470006c0b1c001b0c910006c285c001b000d0007c2c8c001f000f008bc1394022f0175008bc32ac022f0171008bc05cc022f02c1008bc1a84022f02c5008bc0394022f02c9008bc2a6c139d000f815f8003e0586000f81638003e026a000f83cc8003e0fea000f84eb8003e19f2000f868b8003e1a0a000f86978003e1a2a000f81628003e05fe000f851a80c02001b00970006c0004001b01530006c325c001b013f0006c304c001b0b990006c0c7c001b06470006c3244001b09810006c260c001b01410006c01c4001b0bcf0006c015402d5000380038000e012e000380a98000e192e0003809f8000e1826000385cc8000e12ba0003840a8000e0002000385038000e023a000380a38000e09a6000381938000e057e000381618000e058e0003850b8000e022e0003803c8000e0006000d80478003619fe000d807680036001a000f81908003e07e2000f836f8003e0cea02d68006c0c9c001b07190006c0a24001b04d30006c0afc001b02c30006c0b1c001b0c970006c1e64001b013f0006c0b44001b08950006c0b34001b02c90006c0b14001b09cb0006c0b04001b00670006c1144001b037b0006c27b4001b06db0006c28bc0699) (ReplayFast.packedGroup 3 0xc9b06354003e0596000f81678003e09c6000f80018003e0076000f82148003e112a000f864b8003e0f32000f844c8003e0002000f848f8003e05aa000f82298003e011e000f85148003e0102000f801a8003e00e6000f80a08003e05a2000f81668003e0592000f81628003e0256000f804b8003e02a6000f809f8003e1826000f80978003e001e00458006801160a320045810e8011605fe0045803c8011605fa00458326801160a7200458134801160052004582a380116064a0045820580116063a004584998011600be0045800b801160f7a03b88007c0b2c001f02cf0007c138c001f003b0007c10a4001f08950007c325c001f07990007c2264001f008f0007c28a4001f00810007c00d4001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45828c8011607b6004583a9801160f420045847d8011618ca00458613801161772004583b680116096e0045828b801160b360abe8007c325c001f00030007c01cc001f006f0007c0504001f04290007c04ac001f00970007c054c001f013f0007c304c001f0b990007c04bc001f095d0007c2054001f00010007c003c008b01cd0022c074c008b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf80a98003e192e000f809f8003e1826000f80978003e12ba000f840a8003e0002000f80a08003e00de000f800780116058e004581618011607aa0045864e801161942) (ReplayFast.packedGroup 0 0x3e0006000f80958003e012e))))))
def a5 : List (Nat × Nat) := [(1,0x2aa03c01c80d4042007c032010), (3,0x4700b804d016807c03a019), (6,0x1ac0cba10007803901a80b005682a4130084), (7,0xaa80f0072035010807001b00c403e019), (102,0x4d80fe06701f00dc05e016), (139,0x76b0bf03f81f80f804201b805e01f), (164,0x10007803901a809004201c406e031010007c032010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ba808dc0b2c023702cf008dc0c8402370899008dc0bac02370895008dc04cc0237012f008dc2b2c0237011b01be4046600020119816c8046607e20119864b804660f320119809780466027e0119811380466069a011981448046602360119836d80df20103003b0040c293c010300310040c285c010307990040c2ed401030cc70040c2084010307b7045f40116192e0045800180116001e0045803b801160076004583ac80116149e0045802580116004a004581268011600660045816580116059e00458095801160f320045804b8011602a60045809f80116182600458097801160002004580a180116011e004580438011605b2004581f88011606420045844a80116008a00818695802060446008180068020600be008183028020604c600818345802060d1a008182b08020600160081802b802060f7203ba8022c1d4c008b00790022c1cf4008b070d0113400ce059600338167800ce0622003381fe800ce00020033850b800ce192e00338001800ce001e0033803b800ce0eb20033801d800ce0256003383cc800ce012e003380a9800ce027e00338609800ce173200338503800ce027a00338438800ce005a00338012800ce00ba00338022800ce028600338047800ce010e003380198020605b2008181a68020607e2008185328020606420081864880206112a008183c7802060102011980ed8046617320119826180466057e011980f08046605b2011981f88046606420119816880466059a01198164804660076011983ac8046610e20119802e804660062011980978046612ba0119840a8046605120119836d8046606fa011980988046619de011980858046602760119815580466198a011982cb804660b46011980f180466090e011984cb804660f9a06328040c0c84010308990040c2254010302cb0040c0b3c010307590040c09b4010305530040c00ac0103056b0040c0f340103025b0040c14fc0103066b0428401160162004580308011601b60045801880116142e0045803b801160eb20045801d801160f32004585da80116158a004586638011614d2004585548011613d6004584108011606f60045851e8011616ba004581f8801160f6a004583db80116009a0045816480116057e004581e880116025a0045809b8011605b20045835980116117e0045818180116021a0045830080116135601de8019c01dc006707590019c00ec006701430019c023c006702d90019c0fc4006703210019c0b44006702cd0019c00cc008b023b0022c076c008b07170022c30cc008b073b0022c1c6c1a5100338165800ce059e00338047800ce05b2003382bb800ce0482003381f8800ce06420033801d800ce0eb20033803b800ce14ca00338043800ce028600338188800ce07fa003383cc800ce0ea60033803c800ce0e7a003380f0800ce0516003383c6800ce18660033822a800ce16ae0d2c8007c000c001f012b0007c04cc001f00970007c054c001f0c970007c04fc001f0c130007c2e64001f012f0007c0004001f0a070007c003c0067080b0019c097c006700190019c00cc008b00450040c0b1c010302c30040c0afc010300270040c301c0103007b0040c24b400bd007b8045801ee0076007b83cc801ee0ace007b83d4815a200bf0097002fc257400bf0815002fc000400bf0c97002fc04fc00bf03d9002fc23ec00bf0c65002fc32d400bf011905e54009e0986002781268009e0076002783cc8009e0266002780978009e0022002781368009e131a002783ce8009e0816002783278009e08de002780278009e004e005f83d580ef20067000f0019c202c006700030019c04ac006700970019c054c00670c970019c04fc00670c130019c04bc0067095d0019c2054006700010019c0504006700730019c00cc00bf02c7002fc0b0c00bf0519002fc2ea400bf08fb002fc319400bf0cb5002fc046417950033864b800ce000600338039800ce00de003380a0800ce001e0033800c800ce011600338214800ce007600338095800ce0f320033804b800ce02a60033809f800ce1826003385cc800ce025e003384ae800ce102a00338000800ce142e0033848f800ce09ba0033816a800ce00f600338229800ce019a00338499800ce0066005f80e68017e03a6005f864d831aa006707990019c00ec006704dd0019c00cc00bf0895002fc022c00bf025f002fc093400bf0665002fc1a3c00bf0851002fc015c00bf0027051f4003e0006000f801d8003e192e000f83cc8003e012e000f80a98003e027e000f86098003e1732000f846e8003e0002000f85038003e001e005f80228017e058e005f81618017e07aa005f815f8017e0986005f81268017e00be00818040805a6028e01698496805a604c6016980b4805ae12a6016b82d8805ae00160ac880b4c1d4c02d302c700b4c0b0c02d302bf00b4c00ec02d3079900b4c00b402d3006100b4c193402d30b3901eb4051e049a0147801d8051e0f320147809e8051e0022014781368051e1816014780328051e00c2014782378051e0816036c8040c0114010302c70040c0b0c010302bf0040c130c0103024d0040c00ec0103012b0040c325c010307990040c04cc01030a070040c01e4010303d70040c1aac01030a810040c09a4010300290040c301c0103040b0040c190c010303ed0040c1c340103031d0040c2b24010301270040c005c010303d90040c1634010302870040c019c010303170040c04ec1269005f80228017e058e005f81618017e057e005f82618017e07aa005f801d8017e192e005f83cc8017e0266005f85038017e012e005f80a18017e1986005f80478017e010e005f803c8017e05b2005f82bf8017e0b02005f843f8017e110a005f842a8017e1006005f80168017e004a005f80188017e00c2005f86538017e047e005f81388017e0a76005f82b58017e10b6005f81318017e0a7e005f84968017e1166005f82e68154a008b04290022c325c008b0a070022c0b2c008b0a170022c248c008b08950022c0b3c008b0ce50022c0b640afd) (ReplayFast.packedGroup 3 0x8182af8020604f20081850580206026e0081817980206121e05348022c00cc008b02cb0022c0b3c008b00010022c285c008b0c970022c000c008b000f0022c01dc008b07590022c00ec008b012b0022c1e64008b00970022c054c008b013f0022c304c008b0b990022c281c008b0a4f0022c00c4008b00810022c050c008b008f0022c021c008b0045008cc0b64023303f1008cc0c84023302d1008cc225402330899008cc0b34023302eb008cc0b240233000b008cc24b4023302c3008cc0c0c02330d2f008cc046c0231000b803b8002e0076000b83ac8002e149e000b80258002e004a000b81268002e0f32000b80028002e04c6000b83458002e0d1a000b82b08002e00160169802b805a60f72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81801d802060f320081809980206027e008180a180206011e00818043802061a56008186978020605b2008180ea802060512008181f8802060aee0081843b802060642008181208020619ee008180e78020614960081848f80206112a0081844c80206028a008180028020604c6008180128020600960081805880206159600818428802060ac2) (ReplayFast.packedGroup 0 0x81826180206057e0081816180206059600818167802060622008181fe8020600ee))))
def a6 : List (Nat × Nat) := [(5,0x3b51abcaa807101f80bc05201f00e8064022004), (7,0x2aa03c01c80d404201c003e019), (19,0x1740aa809c01c00c005e02d00f806402c011), (25,0xcba55407803901a808401b00b403e019), (34,0xcba55407803901a808401b007c03a019), (47,0x2fc04001e00e406a02d81600ad04c0240108028), (61,0x3700dc06002f014807c032011), (64,0xcba55408003f81c80d4068027010807101f80d805e02c00f8070032011), (141,0x3811974aa811e072035017c0bb05b82b413808402f00e806c02000f807403200e), (163,0x65c2aa035016e06e01f00c005e02d00f8074032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb000ac053c002b0093000ac1d14002b0873000ac0544002b001501b0403ee0ea600fb81b3803ee091a00fb8096803ee057600fb807d8041a02e3000f00b8c113c02e302c100b8c0b1402e302c900b8c0b3402e302d100b8c0c8402e303f100b8c237c02e3086f00b8c062402e308c700b8c253c02e308ff00b8c228402e30b9900b8c059c02e3024d00b8c060c02e305a100b8c046402e304c500b8c0afc02e302c300b8c0b1c02e302cb00b8c0b3c02e3031100b8c0ff402e3095d00b8c205402e3017b00b8c2d1402e30d0700b8c148c02e30c9100b8c03b402e306df00b8c018c02e3013500b8c1e3c02e3018700b8c192c02e302ad00b8c053c02e3011500b8c043c02e3098b00b8c0f7c02e305ff00b8c125402ed016f8001805be012e016f8007805be098a016f815f805be0586016f8163805be0596016f8167805be0622016f81fe805be02a6016f864b805be027e016f8609805be12ba016f840a805be0002016f8503805be0e7e016f867c805be1a16016f8682805be1306016f84c0805be06ae016f8648805be02a2016f80b5805be0642016f8194805be07e2016f8297805be05ae016f8132805be17ce016f80b7805c603f2017185f5807b202df032100b7c0fc402df02d900b7c131402df02bf00b7c0b0c02df02c700b7c325c02df0a0700b7c2de402df0b8d00b7c022403dd016b815f805ae0586016b8163805ae05a2016b84e7805ae059a016b805d805ae017a016b806c805ae05fa016b868c805ae0a2202d8808cc003c023304c5008cc0afc023302c3008cc0b1c023302cb008cc0b3c02330311008cc0ff402330b99008cc257402330815008cc015402330079008cc113c02330189008cc060c02330167008cc2d0c0233017b008cc0b04023305a1008cc0934023302c5008cc0b24023302cd008cc2284023308c7008cc237c023308ff008cc0b440233094f008cc21bc02330321008cc343402330523008cc0fc402330c91008cc03b402330063008cc1b7c02330135008cc061c0233078d008cc192c023302ad008cc053c02330115008cc043c0233098b008cc0f7c023305ff008cc125402ed009d804b8027602a6009d864b80276027e009d8609802760002009d82148027605a2009d8166802760592009d804e80466064e011981ea8046606060119810180466046a0119839f8046600aa01198163804661906011985a9804661306011984c0804660e16011985fc80466046201198075808ca013b0429004ec0b44013b02cd004ec025c013b0153004ec325c013b013f004ec304c013b0001004ec003c013b04c5004ec0604013b0217004ec0afc013b073f004ec3414013b02c3004ec260c013b0981004ec0bf4013b02c7004ec084c013b0215004ec03ac19d900338001800ce012e003380a9800ce192e0033809f800ce1826003382ea800ce025e00338000800ce02820033802a800ce09a60033815f800ce058600338163800ce0066009d81938027604be009d80438027600ea009d803880276013a011981908046607e20119816c804660232016b80b4805ae02d6016f8391825a202d7009700b5c015402d7041100b5c0af402d7095d00b5c205402d7000100b5c325c02d7013f00b5c12f402d7017700b5c0b0402d708fb00b5c319402d702c500b5c2adc05910169864b805a6012e016980a0805a600aa01698193805a6010e01698038805a609a60169815f805a6058601698163805a6013a01698000805a60642016981f8805a605b20169808c805a600ea016985cc805a6027e016980b4805ae0e46016b858e82f4202d3017700b4c0d6c10ed011982698046602f201198180804660e46011984b48046615da02c48043c134c010f02bf0043c0b0c010f02c70043c1044010f02bd0043c191c010f0c970043c0004010f0a070043c025c010f04290043c0604010f05dd0043c1c8c010f09690043c260c010f09810043c2c0403390033804b800ce02820033802a800ce08220033815e800ce12ba0033840a800ce00020033864b800ce027e00338007800ce097a003380c0800ce05820033803a800ce00e200338162800ce02ee003380bc800ce059200338386800ce050e0033847d800ce18ca0033855c800ce082e003382cb800ce054a0033815480cb2001f072304bd4000e012e000380a98000e192e0003809f8000e1826000385cc8000e025e000380008000e140e000383cc8000e0006000f80958003e0076000f8007800ce0eb20033803b800ce0066008784058021e04be008780458021e0032008782b38021e01020087850b8021e058e008781618021e057e008780138021e07b6008784968017a0103008b0040c00ec010307990040c1374010300310659400ce192e00338001800ce001e0033803b800ce0eb20033801d800ce012e003380a9800ce027e00338609800ce1732003384ae800ce102a00338000800ce140e0033801980206058e008181618020607aa0081815f802060ea60081826180206149e0081803080206002e0081858980206167203d6800bc00ec002f02c7000bc0b0c002f02bf000bc130c002f0a4f000bc0094002f002d000bc0934002f0799000bc04cc002f012f000bc330c002f0079000bc0114002f092d000bc0014002f0263000bc1a2c002f05eb000bc13d4002f00170040c053c0103069f0040c1d140103015102474011600760045852780116004a0045801680116049a004580088011604da004582a9801160a92004581b080116005e004582058011602a2004581a980116029e03548019c325c006700030019c003c006700770019c1d640067003b0019c1e64006700970019c054c0067013f0019c304c00670b990019c2574006708150019c000400670a070019c285c006700330022c0114010304c30040c0afc010302c30040c0204010f0cb30043c2ed4010f0ac50043c331c010f00310043c036c010f03f10043c237c010f07b50043c1edc010f02d90043c0b24010f06b30043c296c010f0b170043c0c0c010f02d70043c19d405f9) (ReplayFast.packedGroup 3 0x15822780056058200158162800560592001581668005605a2001581908005603120015846380056129e0015847f8005611be00158450800561732001580b380056049a001580c1800560b420015808c8005612ba0015840a80056140e0015809e80056069a0015800a800860cea0021824380086030e002182408008601da002180568008611fa0021805a800860166002180618008601b20021822f80086151a002184398008606aa0021804f800860f76002180a780086021a002181c68008601f6002181e88008600420a8e800ac09b4002b044f000ac0b04002b02c5000ac0b24002b02cd000ac0b44002b08ff000ac237c002b024d000ac0614002b0b5d000ac0994002b00b5000ac02cc002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7530010c061400430b670010c028c004300b50010c02cc004300b90010c1aec0043012d0010c2a7c004305c90010c161400430bd70010c0f9c061d0015864b80056012e001580008005602a60015809f800561826001580018005600660015804e8005602de001580b8800560e2e001583a9800560e320015839c80056026a0015814480056001e) (ReplayFast.packedGroup 1 0x4307190010c0a240043044f0010c0b04004302c50010c0b24004302cd0010c0b44004303210010c0fc4004308ff0010c237c004308c70010c09340043))))
def a7 : List (Nat × Nat) := [(1,0x15501e00e406a021003e019), (7,0xe106a02dc13e084), (10,0xaa80f0072035016e08401b00b4032010), (11,0x1970aa810007083781a00b704e014007e030017807c032011), (16,0x15501fc0f805d82dc13c09003881b809a03601800bc05202000f0074032010), (25,0x2aa03c01c80d404200c4032010), (34,0xaa810007083781a005001f80c005a01f00e806402200e), (64,0xaa806e02f014006e030017807c032011), (67,0x2000f0072035012008403800dc03c010), (78,0xaa80f0072035010807001b00c003c010), (125,0xaa811805f02dc1640a904201600700360100064028004), (140,0x15502000fe07203841a80b705802100e20300178078032010), (180,0x8003c01c80d405d02d813008401c00c403c010), (181,0x1ac0ba255407f03f01f00ba05602a0100071037017006002f), (183,0xaa80f0072035016e09104201c4060019), (184,0x2aa04001fc0e407083501740b704802100e20300178078032010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f0049c025c012701530049c325c0127013f0049c304c012700030049c0054012700330049c1d6c0127012b0049c2e640127095d0049c2054012700010049c281c012704c50049c080c012702170049c0704012702110049c126c012704e90049c0afc012707530049c1684012702c30049c0b9c012702c70049c0b2c012709230049c2254012708970049c226401270b070049c0b3c0127002d0049c00940127005d0049c0184012703110049c15fc012700870049c0834012700790049c0a24012707190049c024c013b013d004ec1c44013b07c1004ec33dc013b0005004ec098c013b0145004ec1064013b04f5004ec2164013b012d004ec053c013b0275004ec14ec013b05ef004ec26ac013b0585004ec0be4013b0c47004ec1094013b04f7004ec0ccc067d0093838c8024e05120093803c8024e0e2e0093864b8024e0eb6009380958024e02a60093809f8024e1826009386038024e069a009380088024e04da009382a98024e06c2009380988024e02a2009386778024e06aa0093809d8024e029e0093860e8024e04b600fa8043c02240b6900338095800ce192e00338000800ce140e0033804b800ce02820033803b800ce00de00338039800ce085200338168800ce059a00338010800ce0e4600338007800ce1306003384c0800ce1942003384b4800ce0066008781638021e05fa008781658021e1602008782bf80b3a006707230019c325c0067013f0019c088400670bd3010e400860852002182628008603e6002180fd80086057e0021800680086058e02c2800ac000c002b012f000ac025c002b0153000ac325c002b013f000ac304c002b0b99000ac0e74002b0001000ac281c002b0033000ac0054004300210043c021c01270093004ec0274013f072304b440276102a009d85a380276089e009d80c4802760306009d8160802760b42009d8162802760592009d8166802761142009d84638027611be009d847f8027605a2009d84a780276127a009d81908027619fa009d807080276017a009d81788027601da009d858b80276030e009d83c0802760cba009d815680276132a009d81f48027606be009d80ab80276151601788049c021c012704d30049c0afc012702c30049c0b1c012704110049c0af4012706470049c04bc012700970049c054c01270c970049c04fc01270c130049c2e640127039d0049c000c012700330049c0054012700210049c202c0127095d0049c2054012700010049c281c012705a50049c024c013b0723004ec205c013b033d004ec260c013b0981004ec0d5c013b0c91004ec0e6c013b05b7004ec2ffc013b08b1004ec050c013b0bc9004ec2254013b086f06654024e04be009384058024e1a66009382278024e0312009380b38024e02f6009381608024e058a009381648024e059a009384508024e11be009381688024e127a009385768024e00c60093803e8024e01060093809a830e2010f012f0043c025c010f01530043c325c010f013f0043c304c010f0b990043c0e74010f00030043c00cc010f00150043c0084010f095d0043c0004010f0a070043c1cfc010f07f50043c0154010f0cf90043c342c010f09830043c2604010f00870049c320c012704c50049c0afc012702c30049c0b1c012702cb0049c0b3c012703110049c0ff401270c910049c024c013b0321004ec2abc013b0329004ec0fc4013b02c9004ec14bc013b02d7004ec0b141a41009382628024e057e009381618024e058e009384058024e027e009381688024e112a009384e78024e059a009384378024e01720093805d8024e0592009386658024e0c6a009381628024e011a009384288024e0dca009381808024e0cce01c88043c025c010f01530043c325c010f013f0043c304c010f073f0043c260c010f09810043c0e6c010f0d0b0043c33e4010f08bb0043c2574010f08150043c0d5c010f033d0043c0154010f00150043c202c010f012f0043c2e64010f039d0043c1694010f00870049c2584012707870049c1e0c05210087804b8021e02a60087864b8021e027e008786098021e12ba0087840a8021e0e7e008781ab8021e02a2008784c08021e1306008786858021e19f2008780978021e1732008781ce8021e0006008780198021e002a008780108021e1016008780008021e140e008782628021e1a66008786468021e057e008781658021e059e008781888021e07fa008786488021e1792016a8010c025c004301530010c325c0043013f0010c304c00430b990010c2574004308150010c0004004304290010c021c004302d10010c1cfc004300550010c33e400430d0b0010c0b340043033d0010c260c004309810010c0d5c004302c90010c053c0043039b0010c0b14004300210049c320c012704c50049c085c012706e50049c084c012702150049c13ac012704130049c0234012700cb0049c22d4012700eb0049c10ec012705410049c034c0a850021845d800861016002182d2800860042009384b08024e0f0e009383c180a42004304290010c0b44004302cd0010c0b24004302c50010c202c00430c970010c281c00430d330010c0704004306e50010c07ec00430ba301064005600660015800180056012e001580a980056192e0015809f800561826001584ae8005600020015804e80056002a002181938008607aa0021839f800860fea0021867c800861a1600218163800861306002184c08008605960021868b80086059e00218262800860622002186418008617ee0021864880ff2002b0003000ac00cc002b009d000ac025c002b0153000ac325c002b013f000ac304c002b0b99000ac2574002b0815000ac0004002b0a07000ac1d4c002b000f000ac0464002b016f000ac113c002b0167000ac0b04002b02c5000ac0b24002b0171000ac1fdc002b0717000ac0a24002b0719000ac1ce4002b0135000ac0054004301790010c1c44004301770010c33dc004301450010c1f34004308730010c0084012706750049c043c012705ad0049c1d140127029f0049c0a740215) (ReplayFast.packedGroup 3 0xc970010c04fc00430c130010c000c004300150010c00cc0043075b0010c2e64004304050010c000400430a070010c1314004302170010c0704004302110010c126c004302bf0010c0234004302c30010c0b1c004309230010c2254004308970010c29ec0043040f0010c32940041009380978024e012e009380a98024e192e0093809f8024e1826009380018024e002a009380198024e0eb6009380958024e1732009384ae8024e102a00938049802760e46009d800780276067a009d84c18027612d2009d84988027603b2009d811580276029e009d811880276007a009d81268027610ae009d8132813d2012704290049c0b44012702cd0049c0b24012702c50049c0b04012704e30049c0b4c0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ad004fc0f5c013f048b004fc0b0c013f0063004fc01ac013f0255004fc0afc013f03db004fc15c4013f04c3004fc12d4013f069d004fc15140919009d840a80276192e009d816580276181a009d8167802760d52057e8010c024c0043080b0010c10a4004302d10010c0b34004302c90010c0b14004302c10010c04bc004300970010c054c0043) (ReplayFast.packedGroup 1 0x4ec097c013b080b004ec325c013b075b004ec04bc013b0a07004ec04fc013b009d004fc0b1c013f))))
def a8 : List (Nat × Nat) := [(10,0x15501e00e406a0210032010), (16,0x2aa03c01c80d404f02100e0019), (25,0x10007803901a809804200c403c011), (67,0x3a01bb4aa812e03f81b80c803b01800bc01c004), (73,0x2aa03c01c80d404201c006c019), (78,0xaa80fe07e03e01e00e106a02e815809c04201c00b003e01b80c0032011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7590075c06ec01d701ef0075c03ac021b024d0086c0014021b02630086c03b4021b04f50086c083c021b014f03254041e098a0107815f8041e0586010781638041e0eb6010781688041e112a010785258041e013a010781668041e005a010780308041e05920107817e8041e058a010780448041e00b20107817f8041e0392010781bc8041e0a720107802080c72018701350061c027c018700930061c1c34018707530061c000c018704c50061c00840187012f0061c025c018701530061c325c0187013f0061c304c018700150061c00cc0187095d0061c2054018700010061c281c0187073b0061c050c018700c30083c0c84020f04210083c0fc4020f02d90083c041c021b00430086c2284021b08df0086c29d4021b0a6d0086c0184021b051d00f74010e057e004381618010e0eb2004383ad8010e05920043817e8010e058a0043817f8010e000a004381318010e0922004382158010e0096004380308010e0086010d84d88284a020f070d0083c1d64020f012b0083c04bc020f0bdb0083c02cc020f0bd90083c03b405ad00c380018030e098a00c3815f8030e058600c381638030e025e00c3804b8030e02a600c3864b8030e027e00c386098030e002a00c380198030e000200c385038030e001a009c804fc024c013f0003004fc1314013f0015004fc0084013f0759004fc04bc013f0097004fc054c013f0c97004fc04fc013f0c13004fc00cc013f0b99004fc0004013f0a07004fc027c018707110061c030c020f03210083c0fc4020f02d90083c1b7c020f00eb0083c0224020f0c5f0083c0b24020f02c50083c0b04020f02ff0083c112c020f0af705b3403ae084200eb8190803ae098a00eb815f803ae058600eb817e803ae03de00eb8463803ae129e0c728061c1314018702bf0061c0b0c018702c70061c1d6c018702d10061c292c0187009d0061c0b340187002d0061c0094018702fd0061c0224018702d90061c0724018703f1056e4027e0126009f83868027e027a009f83a98027e0006009f82628027e002a009f80108027e0eb2009f80978027e012e009f80a98027e192e009f809f8027e1826009f80198027e0256009f85cc8027e0002009f85038027e0e76009f86328027e0286009f804e8027e0642009f81f88027e0dbe009f862f8027e0592009f81628027e0582009f861e8027e0896009f857b82d9a013b02bf004ec0b0c013b02c7004ec1d6c013b013f004ec0b44013b0895004ec292c013b02cd004ec0184013b02c9004ec0bf4013b0a1b004ec0b14013b0939017f4024e0ea6009380018024e098a0093815f8024e0586009381638024e0042009380978024e012e009380a98024e192e0093809f8024e18260093800a8024e0066009380958024e1732009384ae8024e102a009380008024e140e009380518024e0126009d804f8027602ba009d84c180276013a00c383c78030e069a00c381908030e07e200c3816c8030e016600c3816b8030e01da00c3863c8030e18c600c381648030e058a03008059c192c016702ad0059c0454016705ff04c54028e000600a382628028e057e00a381618028e058e00a381658028e059e00a381888028e07fa00a380108028e002a00a3804b8028e02a600a3864b8028e027e00a386098028e173200a380008028e026a00a3801e8028e130600a384c08028e192200a380e28028e180601b6804fc1d4c013f04c5004fc0afc013f02c3004fc2e64013f0815004fc024c013f009d004fc0c84013f0421004fc027c014700a30059c0c04016701f70059c0b1401670a6d01644028e0eb200a383ad8028e10e200a385348028e00c200a380268028e05fa00a384508028e11be03f4804fc0c84013f03f1004fc0b64013f015d004fc1314013f02bf004fc0b0c013f02c7004fc050c013f0d31004fc0224013f0b09004fc318c013f00ed010740276098a009d815f802760586009d8163802760596009d8167802760622009d81fe802760eb2009d83ad80276027e009d8168802761496009d81668027600ba009d81648027605fa009d8162802760582009d8180802760896009d8008802760aca009d8342802760bc2009d8044802761422009d805681152012704c50049c024c013b0321004ec0ca4013b03f1004ec14bc013b06df004ec3104013b0301004ec34c4013b02c5004ec317c0591009382628024e057e009381618024e058e009383ac8024e0eb6009381688024e1496009381668024e005a009380128024e0162009381648024e05fa009381628024e0582009381808024e0896009382b28024e19a20093856e8024e0dbe03f08010c04bc004300970010c054c00430c970010c04fc00430c130010c000c004300150010c00cc0043075b0010c04ac00430b990010c2574004308150010c000400430a070010c024c00430021004ec1c8c013b0817004ec0cf4013b0983004ec2604013b0357004ec25a4013b014f004ec16dc013b0143004ec0274013f00a3004fc1c44013f009f0059c0b1c016702c30059c1054016702bf0059c0f64016706050059c0e1c016704b502384028e012e00a380008028e02a600a3864b8028e027e00a386098028e173200a3800a8028e025e00a380018028e006600a380498028e004200a383918028e130600a384c08028e12d200a384ae8028e102a00a3819e8028e029e00a3840b8028e06ae00a382db8028e028600a3804e8028e101600a383ad8028e025600a385038028e163a00a3804f8028e058e00a381618028e082a00a3815f8028e00be00a383028028e070e00a3825a811c2013f0097004fc2054013f0021004fc054c013f0c97004fc04fc013f0c13004fc2574013f0723004fc0cf4013f0817004fc0d5c013f05b7004fc050c013f0969004fc2604013f0983004fc024c013f080b004fc10a4013f02d1004fc0b34013f012f004fc000c013f0015004fc00cc013f012b004fc0004013f02cb004fc247c013f02cf004fc0b54013f057f004fc114c013f0531004fc1124013f06a9004fc2e6c177d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3fd0021c0054008700210021c1d640087012f0021c025c008701530021c325c0087013f0021c304c008700330021c2e64008700010021c281c008707530021c024c0087070d0021c010c013f0983004fc2604013f0c91004fc1f8c013f07db004fc027c018701430061c00f401870b870061c070c018701b50061c2dcc018708950061c225c018705a10061c2eec0a39004380498010e0006004382628010e0042004380978010e012e004380a98010e192e0043809f8010e18260043800a8010e0066004383ad8010e1732004384ae8010e102a004380008010e140e0043809a8010e013e004380618010e0e22004380838010e0642004381f88010e05b2004380758010e0112004385368010a01d7) (ReplayFast.packedGroup 2 0x10e0006004382628010e057e004380978010e012e004380a98010e192e0043809f8010e18260043800a8010e0066004385cc8010e0002004380218024e0606009380dc8024e1a66009380fe8024e05920093801e8024e059a0093853680b42008700030021c1314008702bf0021c0b0c008702c70021c0b2c008702cf0021c0c440087))))
def a9 : List (Nat × Nat) := [(16,0x15501e00e406a02100e0019), (33,0x55407803901a80ba04f021006c019), (78,0x6b02e895501740a804f01b807c0300178080032011), (81,0x55407803901a80ac04f0210042019), (89,0x2000fd07c83841bc0d005e02dc1520a1), (131,0xd6055407f02e815009e04e01b806002f0100078032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11583f18045602320115818180456022a014586308051607e20320808cc0b24023302c5008cc1d6c0233025f008cc159c023302ff008cc0f64023304c3008cc0b0c0233024d008cc0bf402330857027a40456012e01158021804560e46011580a980456192e0115809f8045618260115800080456140e011585cc80456002a0115809780456000601158019804560042011583ac80456001e011584b48045612ba0115840a80456067a011580a780456102e011581ab804560b6e011580a180456130601158085804560186011583f1804560592011584c0804560256011581ea8045606060115816380456177e0115848f80456192202d48085c0b34021708a10085c231c02170a750085c0b44021700db058b4030e0eb600c381648030e058a00c380498030e04be00c380518030e098600c381268030e149e00c3827a8030e00c200c3842b8030e1a3600c3817e8030e058603da8051c1d6c014702bf0051c0c04014702c30051c103c058d009381648024e0eb6009381ea8024e06060093817e8024e057e009381ed8024e0aca04c28021c00840087012f0021c025c008701530021c325c0087013f0021c304c008700030021c0054008700330021c2e64008700010021c1314008702bf0021c0b0c008702c70021c0b2c008702cf0021c0c44008703fd0021c010c012700930051c028c018701350061c00f4018709830061c3244018707e30061c0724018701c50061c06d40187008d05b64028e008600a380978028e012e00a380a98028e192e00a3809f8028e182600a380018028e002a00a380198028e000200a385038028e014600c381908030e07e200c3816c8030e011a00c380618042e058a010b81648042e1142010b846f8042e14ea010b8030824f2018700150061c010c01870c970061c000401870a070061c0084018707590061c1d6c018700a30061c0c84018703f10061c0b640187008d0061c159c018700930061c04f4018700030061c13140187012f0061c025c018701530061c04fc01870c130061c00cc0187012b0061c2e64018702ff0061c248401870c3d0061c23ec01870c650061c03b401870c27016b4028e012600a3809e8028e008600a380018028e098a00a3815f8028e058600a381638028e025e00a3804b8028e02a600a3864b8028e027e00a386098028e002a00a380198028e0eb600a385cc8028e000200a385038028e05a200a3844a8028e149600a381668028e005a00a380128028e009600a380308028e059200a3849d8028e058a00a381608028e089600a382748028e072e00a3818e8028e0c4e00a3812e8028e0bae00a3817f8028e1242000c8049c010c012700030049c1314012702bf0049c0b0c012702c70049c0054012700210049c1d640127012f0049c025c012701530049c325c0127013f0049c304c012700330049c1d6c01270b990049c000401270a070049c028c0127004f0049c0c84012703f10049c0b640127008d0049c103c012703010049c06dc012702c50049c2c640591004f812f8013e098a004f815f8013e0586004f81638013e0eb6004f82ea8013e025e004f81688013e112a004f85258013e059a004f80128013e00c2004f81648013e1276004f81628013e0582004f81808013e009e009382058161a008700030021c1314008702bf0021c0054008700210021c1d640087012f0021c025c008701530021c325c0087013f0021c304c008700330021c2e640087095d0021c2054008700010021c281c008700430049c024c018703e30061c0c0c0187020b0061c06e4018702050061c0b240187003d0061c293c018705a10061c0b34018708c70061c02c4018702d10061c0bb4018708fd0061c0c84018702090061c0fc4018700c30085c0c0402170a9d0085c1b7c0217065d0085c0ab40217035f04ca4030e059a00c381688030e064200c3854982d72012700430049c1c5c012707f70049c0054012700210049c1d640127012f0049c025c012701530049c325c0127013f0049c304c012700030049c00cc0127075b0049c2e640127095d0049c2054012700010049c281c012700790049c0a24012707190049c1f6c012701350049c024c0187013d0061c1f1401870cf70061c0514018707cd0061c030c0217010d0085c19d40217010f0085c16b4021707450085c0a7c0217029d0085404360642010d81f8804360652010d83ac804360a5e010d836f8043601d6010d80da8043603e2010d852780436016209fa8075c1d6401d704910075c02c416cd00c382628030e057e00c381618030e058e00c380978030e05a200c385258030e10a200c381668030e005a00c380128030e009600c381648030e058a00c381608030e124200c382258030e09d200c380028030e04c600c380098030e06d200c3820c8030e029e00c380968030e0e8a00c384d58030e02a200c3809b8030e06c200c3812e80e12012700430049c1c5c012700970049c054c01270c970049c04fc01270c130049c1c64012707db0049c04d4012700790049c1d4c012700030049c1314012702bf0049c0b0c012702c70049c0054012700210049c1d640127012f0049c00cc0127075b0049c04ac01270b990049c2574012708150049c000401270a070049c0d34012701390049c024c018703210061c0fc4018702d90061c027c0187015d0061c19d4018702d70061c03b401870c790061c318c01870c3d0061c0b240589009f81908027e07e2009f81948027e0eb2009f80958027e0a5e009f836f8027e1882009f861e8027e036e009f81628027e149e009f81648027e01620a9a8049c04e4012707170049c1c64012707db0049c04d4012702890049c01e4012704c50049c0afc012702c30049c0b1c0127012f0049c0b44012708950049c292c012702cd0049c00b4012700250049c0174012702c90049c0b14012702c10049c24840127044b0049c13a4012700110049c154c0127026d0049c0d84012701310049c054401270cef0049c0d540127013b0049c053c01270c1d0049c096c01f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x158377800560a5a0015839f8005600aa0015867c800561a16001584c08005602ca001583bf800560dd60015803682fca0007012f0001c0004000700970001c054c00070c970001c04fc00070c130001c2e64000700150001c0084000700430001c1c8c000709830001c2604000700030061c00f4018704b50061c0c7c018702bf0061c191c01870c9106024000e012e0003840a8000e0086000380a98000e192e0003809f8000e1826000384ae8000e0e460003819e8000e102e000381ab8000e0b6e000380a18000e029e000384b48000e1306000380078000e002a000380108000e0eb2000380978000e000600c380198030e025600c385cc8030e000200c385038030e021600c381648030e0186) (ReplayFast.packedGroup 2 0x18700030061c04bc018700010061c025c01870c970061c0504018700150061c01d4018700710061c0084018700430061c0154018706f30061c052402390043864b8010e027e004383a08010e0efe004383a38010e17660043863781bc2004306ff0010c1bec0043073f067c400560282001580018005600020015804b80056192e))))
def a10 : List (Nat × Nat) := [(1,0xaa80f00720350108019), (10,0xf0072035013c08403800c4032010), (16,0x2aa83901c20d405600b0050010), (33,0x2aa84041fc0f007083501600ad04c0210050010), (39,0x6b02aa02b013c09c03700dc06002f0100078032011), (73,0x32f02e816c0ac04e01b80a003e01b00bc040011), (79,0x35895501fc0f8056027813808403881b80600280100078032011), (81,0x5fa2e8955015806e02800f806e0300178080032011), (97,0xf0072035013c0840188080032010), (117,0x1dac1fc0f803881b8060029010006402200e), (134,0x35895501fc0f806602a013c09c03881b806002000f006402200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30003c1924000f0c970003c0004000f0a070003c025c000f01190003c2e64000f000700a2c1bcc028b04d700a2c1334028b073f00a2c33e4028b0c9100a2c14a4028b025300a2c2b44028b0a0100a2c1404028b077b03094001e012e0007808c8001e17320007808a8001e0186000780018001e12ba0007840a8001e192e000780008001e140e000783cc8001e028a000784c18001e0e7e000782e98001e0dfe0007832d8001e05b2000780af8001e04da000783ca8001e011e000786578001e000e01498190805260842014982d7805260582014981628052605920149845080526118e0149847f80526195a014981768052601da0149816b805260cea0149835880c9a000f04d30003c0afc000f02c30003c0b1c000f02cb0003c1e54000f024d0003c1e64000f01490003c03b4000f02d70003c19d4000f065d0003c0c9c000f07450003c20f4000f04dd0003c0544000f02e90003c00d4000d0149826980526057e0149816180526058e014983ca805260f320149867f80526064e0149826e8052609e60149805b80526101a085080a2c025c028b011900a2c2e64028b011500a2c030c028b000300a2c325c028b000100a2c281c028b014500a4c0c84029305c300a4c0fc4029302bf00a4c0b64029302db00a4c1b7c029302c300a4c1e540293008f00a4c239402930c5f00a4c0b24029302c500a4c0c0c029302c100a4c0c0402930cff00a4c17cc0293015f017e40516012e0145808c8051617320145808a8051601860145800180516192e0145800080516140e0145816880516059a0145816480516058a014580a480516028a016781ed8059e0602016782848059e0dfe016783768059e0586016783ca8059e0e7e016780778059e058e0167868e8059e13020167838082902028b02d100a2c0b34028b02c900a2c0b14028b02c100a2c1924028b095d00a2c051402cf025300b3c1cfc02cf07f500b3c260402cf0c9100b3c2dec02cf0ad100b3c1a5402cf0c8f00b3c280402cf02c700b3c216c02cf02c300b3c0afc0b7d0149816880526059a01498164805260c920149801080526028a0149839f8052613020149864880472028b04d300a2c174c028b065b00a2c0afc028b02d900a2c0b6c028b06df00a2c057c028b079500a2c2394028b0caf00a2c33fc06050119808a8046601860119800180466012e011984ae80466192e011980b2804660e82011983bf804660e8e0119808c805160de6014582628051609ae01458285805160fea0145867c80516057e0145813780516015a01458294805160586014581318051616f6014581638051605960145852080516059e0145805d805160a3e0145825081b4202330097008cc1dfc02330741008cc059402330115008cc030c02330003008cc000402330c97008cc0464028b032100a2c1084028b05c300a2c0fc4028b02bf00a2c0b64028b02c300a2c1e54028b008f00a2c0b1c028b0b5b00a2c2da400410119804b804660e8e011983bf804660e82011980b280466022a011980618046600060119864b804660002011985038046605a2011981668046602320145808e80516028a014983c58052602d6014980a48059e0a12016782678059e0dda016783ca8059e011e0167808581a820293016500a4c1d040293077f00a4c1d1c0293011d00a4c04640293095d00a4c2b440293016700a4405ae012e016b83bf805ae0e82016b80b2805ae0002016b864b805ae027e016b8269805ae069a016b85e3805ae058602be80b3c059402cf0ad100b3c1d1c02cf077f00b3c1d0402cf064900b3c257402cf013f00b3c1fd402cf0b7b00b3c2ab402cf016700b5c0b1c02d702c300b5c0afc02d7063b00b5c16fc02d70c1500b5c34fc0a690167845d8059e05a2016783cc8059e0e82016783bf8059e0736016783a38059e02ca016780978059e027e0167850b8059e139e0167816f8059e0ad20167868e8059e18220d1680a4c1d1c0293077f00a4c1d040293014900b3c0b0c02cf02bf00b3c134c02cf063b00b3c1fd402cf0b7b00b3c16fc02cf02cf00b3c216c02cf02cb06784052605a201498166805260f32014983bf805260e82014980b280526058e014986978052605fa0149866681c12028b0c9700a2c0004028b000300a2c030c028b011500a2c0594028b009700a2c1d04028b077f00a2c1d1c028b011d00a2c0b44028b02cd00a2c0b24028b02c500a2c1e64028b014500a4c0f6c0293030100a4c1bb4029302c300a4c130c02930703016340516192e014580008051600060145806180516022a014580b280516012e014583a0805160efe014583a380516023a0145808c805161176014580978051612ba0145850380516027e014580a2805260e2e01498595805260292016781a68059e178e05c680a4c0b44029302cd00a4c0b24029302c500a4c0b040293079900a4c1d1c0293077f00a4c1d040293016500a4c1924029307f500a4c2dec0293069500a4c09b402930c8f00a4c2c94029302c700a4c1e540293056901ea405160f32014583a08051602ca014580a2805260ba60149832d8052615f60cae80a2c0b44028b02cd00a2c0b24028b02c500a2c0b04028b074700a2c1dfc028b074100a2c0594028b064900a2c1fd4028b0b7b00a2c1a54028b026d00a2c323c028b0b2500a2c057c07ad011d808c8047605a2011d8166804760592011d816280476182e011d8628804760df2011d8161804760e0202c6808cc04e402330cf9008cc305c023305d3008cc0b0c023302db008cc1c04058d011580618045600060115809780456192e0115800080456140e0115804b80456027e011582148045613c60115831f804560dde011582968045605a2011583ca80456011e0115839f8045619f201158166804561302011585d9804560dd60115808580456022e011583bf8260a021702c90085c0b14021707990085c0374021700e10085c128c02170a270085c0dc4021704f90085c0af4021704c10085c0afc021703010085c0b0c02170a510085c013405f9) (ReplayFast.packedGroup 4 0x1ac025c006b0007001ac030c006b0115001ac0464006b0055001ac134c006b02bf001ac0b0c006b02c7001ac325c006b0001001ac000c006b05d3001ac0b64006b008f001ac1e54006b0b99001ac196c006b0799001ac04bc006b0a07001ac0b44006b0895001ac225c006b089b001ac0b34006b0443001ac0514006b0569001ac0c9c006b0cff001ac0bf4006b0029001ac10d4006b0269001ac1fec006b003500a4c019c0293025100a4c10f40293062700a4c24e40b750145816880516059a0145816480516058a0145815f8051605860145816380516027a0145817f805161242000c8064c174c019302d90064c023c019306df0064c0324028b05af00a2c317c028b02c100a2c0b2405890055838780152019302d10064c0b34019307990064c134c019305d30064c196c019302bf0064c0b64019302db0064c0b0c019307950064c023c019308e50064c0b1c019303270064c226c01930cff0064c110c019302fd0064c00a4019304350064c1fec019307f30064c03740193043d0064c09f4019300c900a2c2424131d0119864b804660f320119809e804660006011980978046600020119850380466012e0119809f8046602ca011983a0804660efe011983a380466176601198269804660ba60119815f8046605b20119808b804660586011983ca80466011e0119807280466058e011985be8046610ce011985f1804661a1a011985e08010a000f01150003c030c000f))
def a11 : List (Nat × Nat) := [(3,0xf0072035015809e0420080032010), (26,0x1ac01e00e406a0278108080010007c032010), (42,0x4001c80e106a02b4122084), (100,0xaaa0fe07c035013809003881b806002f010007c032010), (133,0x65e2aa85fc1a80ac037017807c03001780a404001f), (138,0xf0072035013c0840380080032010), (140,0x8083c01c80d40568278108071018007c032010), (142,0x1ac0aaa0fe07e03e01c80d405002000e203001780a003e010), (162,0xd605d108003c01c80d40568260108028)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16780188059e00c20167859c8059e09ba030280a4c0454029302bf00a4c0b0c029302c700a4c0b64029304d900a4c0fc40293024d00a4c00440293026d00a4c154c0293002b00a4c0dac0293092b00a4c00b40293002500a4c0efc0293053f00a4c0544029302df00a4c043c06a901158261804560d0e011582a98045609820115812580456057a04f88011c01dc004707590011c1d6c00470a170011c04540047008f0011c0524004703210011c2d74004703f10011c02dc004700b10011c0344004702db0011c1b7c0047037b0011c1184004702650011c343400470023047b405260eb60149803b80526022a01498047805260eb20149816880526059a0149816480526058a014981608052602920167836f8059e07e20167834a8059e0022016782a98059e06d6016780158059e006201678410824aa0293089700a4c01dc0293075900a4c1d6c0293068100a4c21440293086500a4c02c415ad011583ac804560c920115816c804560a6a0115826c8045607e20115812680456002201158190804560dc6011581b58045610a2011580588246a01870c970061c01dc018700010061c281c018700970061c0594018707410061c1dfc01870baf0061c0b44018702cd0061c0b24018702c50061c030c022b0509008ac0f6c022b0301008ac1e54022b02c3008ac3474022b09cf01634030e00ee00c383ac8030e0eb600c383248030e0b2600c383408030e0186011581638045605860115815f80456022a014983ca80526011e01498221805261a3a014981da80526166e0149848380b72022b0649008ac0b64022b0535008ac1154022b05bf008ac2f9c10b500c383ac8030e181e00c384288030e016208648006c001c001b00030006c04bc001b0c970006c0004001b0a070006c025c001b09e30006c14b4001b07950006c023c001b00c30006c010c001b000d008ac045402930b9900a4c14ac0293014900b3c0b1c02cf02c300b3c0afc02cf0a3b00b3c18bc02cf005f00b3c059c02d303d700b4c23a402d308e700b4c00c402d30865042d4017e0586005f80958017e025e005f864b8017e0002005f85038017e07aa005f803d8017e125a005e80b3c1d6c02cf012b00b3c1d4c02cf007900b3c2ce402cf071100b3c24b402cf006100b3c181409e10149800180526012e0149800080526000e014984f1805260a5a014980618052600860149800680526022a014985cc805260a56014981268052608520149816880526059a0149816480526192e01498047805260f2a01498271805260eb60149809780526140e0149849180526196e0149861580526057e014980a28052605860149800280526138e014982788052605fa014981818052600c20149838c8272a022b0429008ac0b44022b02cd008ac0b24022b0c97008ac023c022b0795008ac18fc022b075b008ac1924022b0a07008ac0594022b0741008ac1dfc022b0449008ac14cc022b0117008ac2394022b00dd008ac036c022b00e1008ac1704022b037b008ac2194022b0591008ac0e1c022b04f9008ac04b4022b0137008ac0af4022b04c1008ac0afc022b02c3008ac26ac022b02c7008ac0bf4022b055d0428400360e1a000d8214800360256000d800180036025e000d804b8003612ba000d840a800360002000d864b80036027e000d80a08003600e6000d8375800360e36000d847d800360192000d80068045618ca0115816380456184e011581618045600be011585dc804560eda0115825b804560a2e011582cd82afa01930c970064c04fc019307410064c1dfc179900c3864b8030e000600c380008030e13c600c380478030e09c600c380038030e0eb600c385038030e012e00c380378030e018600c985cc803260a5600c980088032604da00c98374803260a9a00c9827c80326057a00c9826080326057e00c9816180326058e00c984918032606d600c982a980326006200c98015803261042092a8061c325c0187006f0061c023c018707950061c18fc018704290061c138c0187075b0061c192401870a070061c0594018707410061c1dfc018704490061c14cc018701170061c09bc018702650061c2394018702810061c0374018700db0061c0384018700e70061c03a40187037b0061c1fbc018708650061c2494018709350061c04b40187069b0061c21440187085b0061c0134018709bd0061c0fbc0187015b01c54010e0852004381688010e059a004381648010e058a004380d48010e0432004381808010e09f20043826080af2000f00030003c1924000f012f0003c025c000f095d0003c2054000f00010003c325c000f00070021c04cc008707230021c003c008709810021c25a4008700350021c134c008706ef0021c174c008703270021c32bc008702bf0021c3244008702d90021c0b5c0087025f0021c2024008706ff0021c010c018700550061c1dfc13050055816180156058e0055816c80156192e0055804680156140e005585e482c02008700030021c04bc008700010021c025c00870c970021c0504008701690021c01d4008500358391800d612d200358007800d60b4a003584c0800d619f200358685800d611760035801a8015600aa00c383c48030e0f0e00c383c18030e173200c384c18030e073a00c381cd80a4200ab0723002ac20fc00ab0967002ac2064169d0035855682cfa000f00030003c025c000f0007001ac00d400ab06f3002ac1cfc1a1500358003800d6022a00358061800d600060035804b800d612ba0035840a800d6192e00358000800d6140e003583cc800d60232003585cc800d600aa003582e9800d605b2003583ca800d601920035801a8052601da0149816b80526184e014981568052611f60149835e805260de2014983b6805260ad201498087805260c960326801ac325c006b0001001ac000c006b0097001ac001c006b00c3001ac0454006b0119001ac0154006b05d3001ac0b64006b008f001ac1e54006b0799001ac281c006b003500a4c16bc029302c100a4c0b14029302c900a4c23fc1979) (ReplayFast.packedGroup 3 0x82100b7c137402df07ef00b7c24d402df03b500b7c04c402df013b00b7c013402df02d700b7c1e3402df016f00b8c17cc02e302c100b8c0b1402e303e300b8c33bc07c1016f8015805be1192016680b5c219402d7092500b5c0dac02d7087300b5c004402d702c900b5c17cc02d702c50160405260eb6014983ac8052600ee0149808a80526057e0149816180526058e01498011805260f020149850b80526102a0149816880526059a0149816480526058a01498160805260292016b8047805ae02ce016b80b4805ae0062016b8030805ae0bb6016b832a813e202d3086500b4c249410a1016781648059e05860167803b8059e0eb2016783ad8059e0022016782a98059e0052016781b58059e05fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x149816180526058e0149816880526059a0149816480526058a01498180805260986014984f58052600620149843280526115608508011c01dc004707590011c1d6c004701150011c0afc004702c30011c0b1c00470a170011c008c0293078100a4c052402d7032100b5c0fc402d702d900b5c023c02d7016b00b7c00c402df006100b7c02c402df) (ReplayFast.packedGroup 0 0x52607b6))))
def a12 : List (Nat × Nat) := [(3,0x3c01c80d40420080032010), (6,0x7803901a809e04201c0040019), (17,0x2aa84001fc0e106a034013c09c03881b805e02d010007c032011), (26,0x3901c20d404f8260122084), (33,0x55507802b00e002c), (42,0x3b597e41fc0fc07c03c01c20de06802e816c08001d80dc060019), (47,0x63408003c01c80d405b02b4108030016007c032011), (97,0x15542020f007202b0108071010007c032011), (100,0x8083f81e00e106a02c015a0a904f0260120084), (138,0xba055504e014006002d010006402200e), (164,0x35802b013805e01f00c005802000f806402200e), (179,0x1978bf20d405c01c40dc05e01f00bc05a02000f8074032011), (180,0xd6065d08800c005a02000f806402200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3002fc001c00bf000d002fc001400bf0c97002fc281c00bf0013002fc135c00bf0023002fc131400bf0077002fc1d6c00bf012f002fc0b4400bf0145002fc0b3400bf00eb002fc0b2400bf0c53002fc0b140581002f83ad800be10c2002f8455800be0a02002f83bd8184a004704c50011c0afc004702c30011c0b1c00470c970011c01dc004707590011c1d6c0047012b0011c04bc00470a070011c0594004707410011c1dfc004700c30011c14a4004704910011c03ac004700b105204004e09a20013803b8004e0eb2001383ad8004e12ba0013840a8004e0026002385cc8008e099a002381268008e0022002381368008e0d0e002382a98008e06d6002381258008e005a002380128008e01620023827c8008e06c2002381da8008e057a002380a88008e04ee002382858008e097a002381ab8008e06aa002383c68008e0582002380a78008e058a002384278008e0592002382948008e059a002384648008e05a20023822e8008e16ba00238059805f2002704c50009c0afc002702c30009c0b1c002700770009c1d640027075b0009c0594002707410009c1dfc002706810009c303c002706130009c02c4002707cd0009c21840a010005864b80016000e000580068001600ee000583ad8001600060005800080016140e0005804b8001600460005809e800160e1a00058064800161732000580028004e058e001381618004e00be0013815f8004e0ea600138009800be02de002f8012800be0062002f8030800be0056002f8260800be057a002f827c800be0b82002f8334800be0286002f849681cf20057024f0015c094406f10013804b8004e0192001385cc8004e000a001381638004e05860013815f8004e0986001381268004e00060013831d8004e0c72001382ec8004e0c62001380038004e00460013809e8004e192e001380068004e00ee0013802f8004e0e1a001383ac8004e0c92001384ae8004e102a001380008004e140e001380158004e005a001380128004e0062001380308004e0162001385868004e05b20013829a8004e0b7e001382cf8004e0ce2001383068004e11020013842d8004e0a4e001380ac8004e0026002f8055800be0f46002f8273800be091e002f822a800be07ae002f8125800be0b9a002f8301800be0802002f80a681672005700050015c0b1c005702c30015c0afc005700970015c032400570b990015c008c0057013d0015c325c005700070015c0034005700770015c1d640057075b0015c04ac005700030015c04bc005700010015c04fc005708650015c124c005709890015c23340057092d063240016012e000580648001617320005801180016192e0005800380016001a0005803b800160eb6000580018001600020005850380016142e00058002800ae0642002b8257800ae0b86002b81f8800ae057e002b816c800ae011e002b8017800ae0f02002b80b7800ae0062002b8030800ae09ba002b83f7800ae1042002b81bd800ae147a002b8096800ae026e002b8015805c60be601718160805c6058a017181f1805c605920171859c805c6118e0171852d80f82005702c30015c23a40057002b00b8c232402e302c900b8c26ac05f9016f83ac805be10ca016f8249805be06d6016f81b7805be024e016f8092805be0122016f8466805be115606f68048c1c34012302870048c1c44012307c90048c2304012303170048c0a9c0b29002f8000800be07e2002f816c800be192e002f8003800be00ee002f83ac800be0eb6002f8095800be0006002f8097800be140e002f804b800be027e002f8075800be0dbe002f8552800be103e002f83bb800be119a002f838883192000b00010002c285c000b00970002c0324000b0b990002c008c000b0c970002c001c000b000d0002c01dc000b07590002c1d6c000b00030002c1924000b012f0002c2574000b08150002c281c000b02d10002c0b34000b02c90002c0b14000b02c10002c05bc000b002d0002c0094000b00310002c012c000b00610002c0244000b05db0002c1374000b04f90002c0af4000b01730002c0afc000b01450002c0b0c000b03030002c0014005f02630017c05c4005f07530017c100c005f04bf0017c0bdc005f024d0017c13d4005f03650017c053c005f07450017c192c005f01510017c173c005f02fd0017c2ce4005f008f0017c00bc02eb045500bac09c406c501738165805ce059e0173850b805ce13d6017382df805ce011e02d880b8c0b4402e302cd00b8c0b2402e302c500b8c0b0402e3089900b8c0b2c02e302cf00b8c285c02e3007700b8c1d6402e3075b00b8c001402e3026300b8c03ac02e3056100b8c1a5402e3024d00b8c13d402e3036500b8c09d402e304c900b8c00ac02e3043700b8c1efc02e309930428405be012e016f8064805be1732016f8011805be192e016f8003805be001a016f803b805be0eb2016f83ad805be0256016f8097805be10ca016f8249805be10a2016f80a282622019300230064c325c019300070064c0034019300770064c1d640193075b0064c04ac019300030064c1924019305930064c04bc019300010064c281c019300970064c0594019307410064c1dfc019300c30064c032402df02c700b7c0b0c02df02bf00b7c0f6402df060500b7c18c402df05d900b7c18e402df063b00b7c098c02df049100b7c009402df004b00b7c02c402df066900b7c100c02df09b100b7c12a402df037300b7c11ac02df030d00b7c029c05b900c9804b803260efe00c9864b8032600ee00c980008032602ca00c983a080326175e00c9816880326059a00c9816480326058a00c983ad803260e0a00c985e1803260e020c508061c1c4401910023864b8008e000e002380068008e00ee002383ad8008e00060023804b8008e12ba002380008008e140e002380618008e173200238011805be0a12016f81f2805be0f2a016f8047805be0292016f82e1805be0be6016f8180805be058a016f8164805be118e016f80b5805be0062016f8410822fa02d7086500b5c22ac10e5) (ReplayFast.packedGroup 3 0xb383b6802ce109a00b38087802ce0c96017c8055c325c015700010055c281c015700070055c1d6c0157000d0055c01dc015700030055c0014015700970055c004c015704d70055c008c01570b990055c13340157002f0055c01840157002b0055c0094015704c50055c04bc015702d10055c0514015702cd0055c19a4015702c90055c13e4015702c50055c0af4015702c1025e4017e192e005f80018017e000e005f80068017e00ee005f80028017e012e005f80008017e140e005f80098017e09ae005f80118017e1732005f82668017e005e005f80588017e0eb2005f83ad8017e0256005f80978017e00be00ab8190802ae07e200ab8075802ae0dbe00ab85ec814a200bf0097002fc000400bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5800080016140e00058006800160eb20005803b80016000a001382688004e00260023826b8008e0046005f85cc8017e099a005f80178017e00c2005f80588017e0056005f802f802ae015600b3820e802ce09f200b3815e802ce097a00b38160802ce058a00b38164802ce11fa00b38285802ce184e00b38156802ce11f600b3835e802ce0a52) (ReplayFast.packedGroup 0 0x16192e00058003800160eb60005800180016012e000584ae80016102a))))
def a13 : List (Nat × Nat) := [(2,0x3c01c80d404f0210040019), (21,0x25c06e01800bc04600e), (23,0xaaa11004f00c005e02000f0074032011), (72,0xf905682a4118088), (97,0x4041fc0f0070835015a0a904f0260120084), (181,0x65f08800c004001f00e806402200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x238011800ce13ae00338379800ce006e0033808c800ce1732065a8011c0034004700050011c04d4004700970011c0004004700030011c1924004700070011c3244004700730011c26040047012f0011c257400470c970011c281c004700230019c2e640067061d0019c0afc006702c30019c0b1c006700150019c00cc016703210059c2f8c016703f10059c1bcc016704d70059c1fd416f500338097800ce17320033830e800ce057e00338161800ce058e0033809a800ce00e6003384c0800ce12ba00338168800ce059a00338164800ce058a00338160800ce06020033854a800ce191e003383fa800ce16f60694800ac00cc0029002380068008e000a0023809a8008e012e002380008008e0006002383248008e000e002386488008e00e6002384c08008e12ba0023864b8008e140e002380598008e05960023801180326059e00c980948032612f200c983cc8032609a200c9837980326098a00c982858032609ae00c9867c803261a0200c9813780326015a00c9829480326017600c9813180326094200c983688147a016701350059c192401670c910059c01cc016709810059c04bc0167095d0059c04fc016702c70059c0b0c016702bf0059c305c016703db0059c134c016704c50059c18740167063b0059c04e4016707f50059c2ab401670b7b0059c16fc01670c150059c34fc0a69002380068008e000a0023809a8008e012e002380008008e0006002383248008e000e002386488008e00e6002384c08008e12ba0023864b8008e004600b38190802ce07e200b3816b802ce05b600b38019802ce17c600b38379802ce09ae00b383fa82fa2006700210019c00cc016706f30059c33e40a5100338190800ce07e20033816c800ce142e0033804782d6a0047000d0011c0014004701350011c025c004700010011c000c004706490011c001c00470c910011c01cc004709810011c257400470c970011c0b44004702cd0011c0b24004702c50011c0b04004700150011c008c006706f30019c135c00670c530019c1fd416f5002381688008e059a002381648008e058a0023864b8008e0002002385038008e139e002380728008e1136002381658008e059e0023804b8008e022e002383828008e17ca002382e98008e0b7e002383fa8008e06020023805782b4a002b011d000ac1bcc002b0cf9029440036000e000d804b80036000a000d809a8003600e6000d84c0800360006000d8097800360002000d864b80036027e000d80a08003600ea000d8038800360042000d84eb8003618de06f08003c025c000f00050003c04d4000f09810003c000c000f06490003c2574000f08150003c0004000f09e30003c1124000f00070006c00ec001b003d0006c14b4001b052b0006c003c001b09690006c008c1731000780018001e0c920007804b8001e000a0007809a8001e1302000782248001e00e6000782998001e0502000780008001e0c7e000783548001e13c6000780978001e192e000785038001e0dde0007867c8001e1a160007801a8001e0dd6000780218001e0a5a0007800a8001e0f320007801b8001e003e000783ca8001e011e0007808b8001e0a560007806e8001e01be000780748001e0f16000781bf8001e143e000780988001e075e04d48002c000c000b06490002c04bc000b0c970002c0004000b0a070002c025c000b00070002c1d6c000b00050006c1c8c001b000f0006c2604001b09690006c1694001b000d0019c1d64006700770019c3244006700730019c0e6c006700330059c03240167016f0059c02cc02e309cf00b8c2e6402e300b100b8c218402e3049100b8c214402e308ab0055405be00ee016f83ac805be0256016f8097805be058e016f81eb805be0586016f81ea805be057e016f8042805be110e0cda8064c01dc0193075b0064c0c8401930b870064c0fc4019301430064c0b64019300eb0064c1f140193008d0064c0224043500b3864b802ce00ee00b383ac802ce0e4600b384b4802ce001e00b382d2802ce0eb600b38095802ce025e00b38503802ce027e00b38168802ce139e00b38166802ce016200b38164802ce10c200b38248802ce058a00b38428802ce115600b38055802ce103600b380a1802ce0f1200b3866d802ce18de00b38161802ce060600b38628802ce185202fc8055c0e74015708b1037b401ce0efe09828019c1c8c006706490019c3244006700770019c1d64006709690019c26040067000f0019c2574006708150019c04fc0067005f0019c00cc00e702c70039c122c00e703d70039c0b0c00e703d50039c0afc00e703db0039c24ec00e700850039c217400e702670039c02f400e700830039c17ec00e7065904834017e00ee005f83918017e12d2005f84c08017e001e005f84ae8017e102a005f81908017e170e005f81f88017e0286005f816c8017e05ae005f816d8017e1032005f85fa8017e16a6005f80468017e0112005f85b18075a006700770019c1d6c006702d10019c273c006702cd0019c02c4006708610019c2144006704890019c1424006703db0019c133c006706ed0019c2fd41735000d800280036012e000d83918003612d2000d84c080036001e000d864b80036000e000d83ad800360006000d83248003612ba000d840a800360002000d82148003613c6000d831f800360892000d816880036059a000d85a980036001a00338011800ce17320033819e800ce130600338295800ce029e00338299800ce0d520033853e800ce058e003381eb800ce13ba03d48011c325c004704290011c0b44004702cd0011c2d4c004701650011c1dfc004705330011c2e6c004702bf0011c18bc004702cf0011c0b2c004702c70011c0f5c004708b901ea4004e058e001382568004e0916001381eb8004e07aa001380418004e04aa05148006c025c001b00050006c1c8c001b09810006c04cc001b00070006c04ac001b00030006c04bc001b00010006c325c001b013f0006c0504001b006f0006c01cc001b00330006c010c001b06eb0006c1dfc18dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd0011c01dc004707590011c0014004700090011c00f40047003b0011c04ac004701350011c025c004700010011c000c004706490011c3244004700730011c26040047012f0011c2574004708150011c281c004705130011c13440047050b0011c1334004702bf0011c2e64004702c30011c0b1c004702cb0011c0b3c004700230019c135c006700c30019c14a4006702630019c2f14006702d10019c273c006708950019c225c006702cd0019c02e4006700d10019c0b24006704030019c0b14006702c10019c12f400670c530019c0af4006702db0019c13e4006702450019c091c0067027306344008e0596002381678008e0f16002382858008e09a20023864b8008e00ee002383ac8008e0eb6002385038008e181e002384048008e04de002380568008e01ca002380588008e01a20023806c8008e1a1e002382048008e0706002384478008e024e002383098008e0b52002383e68008e0222002382808008e0e8a002381a88008e0ee6002383bb8008e17ce0023826d8008e05320023814b8008e051e002381468008e1082002382978008e0906002380a18008e011a00238082805f2001b00050006c04d4001b00970006c0004001b00030006c1924001b00070006c3244001b00730006c2604001b012f0006c2574001b08150006c0034004700230019c003c006700350019c25a4006703270019c134c006705d30019c32bc00670055015f4008e001a002380038008e000a002380018008e012e) (ReplayFast.packedGroup 0 0x470c970011c001c0047))))
def a14 : List (Nat × Nat) := [(2,0x1e00e406a0210040019), (3,0x1e00e406a02100e0019), (6,0x1e00e406a0210032010), (9,0x19701740b605702b00fe07d03700f806000e), (10,0x65d2aa83f81f80f807203841a80ac050027810007101800bc050010), (17,0x1e00e406a0278108019), (47,0x6b107f03e01c80e106a02b013e08404001c405e011), (57,0x1f20e40708350140084), (85,0xaaa0f406a02c815a09c04c021005001c), (183,0x32e02e816c0ad04202000e206e0178080032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21865480086064e0021865780086057e0021816c8008605b60021816b8008604c200218409800860196002185cd800860ac600218050821ca002b0817000ac2574002b0035000ac2cd41749000d800280036012e000d80008003602a6000d800180036175a000d832480036000e000d86488003600e6000d84c080036192e000d850380036001a0015809e800561a1600158571800560ba60015831e800560de60015801f8005605860015816c8005605b60015816b8005601ca0015816380056002a002184e7800861536002182d78008605920021816280b02002b0c97000ac1e64002b05d3000ac01d4002b0b9d000ac1c24002b0707000ac16bc002b02c9000ac0b140581000d804b800360006000d80038003600e6000d84c080036000a000d80a980036175a000d83248003612ba000d864b800360002000d850380036001a0015800a80086058e0021816180086057e0021857180086182e0021826980086098a00218265800860c760021809c800860fea0021862b800861756002185bd800860b7e0021869f800860a6a002185f4822f2002b0c97000ac025c002b0153000ac000c002b0bad000ac0014002b000d000ac0004002b0649000ac001c002b0c91000ac01cc002b0981000ac2574002b00150010c0084004703210011c2f8c004703290011c1bcc0047050b0011c135c0047052f0011c1fd417d10021864b80086012e002180008008602a60021800180086175a002180038008613020021803980086000a002183248008619220021800680086002a002184ae80086102a002185038008605a2002184e780086059a002180728008601760021805e8008601a20021806c800860592002181628008605820021801f800860fea002180118008600420033837e800ce07b60033826b800ce0f320b6a8010c0b2c004302cf0010c054c00430bad0010c2dec004300210019c0fc400670c530019c17dc0067008f05bb4008e192e002380008008e140e0023804b8008e02a6002380018008e175a002380038008e1302002380398008e000a002383248008e1922002380068008e139e002380728008e007e0023800a8008e00660022801fc174c007f01170379400ce04da00338168800ce059a00338164800ce058a00338160800ce012e00338001800ce000e003384c0800ce00e600338002800ce0002003380a9800ce175a00338324800ce19220033864b800ce140e003384e7800ce017a00338165800ce059e003384ae800ce0fea003385bd800ce0042003382fb800ce16820b4a8011c054c00470bad0011c1bf4004704d70011c1e6415d100218513800860596002181678008616f6002185188314a001b00750006c01c40041000780a98001e175a0007839f8001e0e96063c8002c025c000b01530002c000c000b0bad0002c1924000b095d0002c2054000b0c970002c0004000b0a070002c04fc000b09e30002c18fc000b06e70002c1bbc000b07370002c2b94000b0b750002c2eac000b0ae10002c33e4000b00430002c14cc000b06a90002c0504000b0b350002c1124000b06eb0002c14b4000b026f0002c1e64000b01170002c023c000b00e10002c039c000b00e90002c10bc000b03710002c2bbc000b02c70002c122c000b0cfb01ea4000e012e000384ae8000e102a0003864b8000e0002000385038000e025e00038001800160c92000580028001e026a000784c08001e00e6000781cd8001e000e000d864880036001a002380958008e0eb60023801e8008e00120023803b8008e004600338007800ce12d200338019800fe0156003f8168800fe0166003f8166800fe058e003f81eb800fe00be003f8161800fe07aa003f812a800fe1732003f815f800fe04be003f8042800fe00b6003f831c800fe0c76003f8213800fe007e00c380348030e19ba00c382018143a015705a50055c01dc015707590055c0e6c015703210055c2e1c015703f10055c050c015702d90055c0b5c015702db0055c206401570b530055c31b4015500b38019802ce000a00b3809a802ce004600b384b4802ce012e00b38007802ce001a00b3801e802ce025600b38000802ce000600b38324802ce000e00b38648802ce130200b38039802ce073600b38097802ce12ba00b3840a802ce192e00b38503802ce05a200b38166802ce00be00b3840d802ce028600b380598030e00b60b988059c01dc0167075b0059c273c016700bd0059c0dc4016700bf0059c02e4016700e50059c0b44016702cd0059c04fc016701390059c098c016709150059c270c016705750059c0bf4016702d90059c0b5c016702db0059c10cc13ed005f81648017e058a005f81608017e096a005f82fe8017e0d2a005f826c8017e057e005f816b8017e16a60b9a802dc25a400b7000f002dc169400b70815002dc325c00b7013f002dc02ac00b7081b002dc050c00b70789002dc31bc00b706f9002dc111c00b7050d002dc2e6c07b100338002800ce026a00338011800ce12d20033804b800ce001e0033840b800ce192e00338003800ce001a0033803b800ce0eb200338004800ce007a003383ad800ce000200338001800ce0c9200338648800ce00e6003384c0800ce12ba0033840a800ce140e0033809f800ce00be00338168800ce059a0033802a800ce0066005b81638016e0916005b81eb8016e0586005b81ea8016e057e005b80428016e1276005b85c48016e08fa005b805e8016e0b7e005b8483817ea00ab03db002ac133c00ab0509002ac1bb400ab0bf505cd400ce192e0033803b800ce0eb6003383ac800ce140e003384e7800ce0162003381c1800ce024e00338068800ce01820033805e800ce059600338167800ce05a200338166800ce059200338162800ce0582003384b4800ce001e0033809f800ce111e00338174800ce10a200338019801560f160055840d801560222005580a1801560636005581b88015602620055802d801560d2600558318801560b7e0055826d8015616e202da8019c17f4006706950019c2f9c05ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7864b8001e011e000783ad8001e056e000781408001e027e000780218001e00de000784858001e070e000780288001e009a0007800380036058e000d8605800360586000d82428003607aa000d815f800360272000d85678003608ae000d8023800360c62000d83d680036061202b08003c325c000f075b0003c0e1c000f04290003c0b44000f02cd0003c0b24000f02cb0003c24cc000f02cf0003c011c000f062f0003c0afc000f02c30003c0c0c000f0b39017e40016012e000580a9800160006000585d6800160c92000584ae80016102a0005864b8001600020005850380016000a00078003800361302000d8039800361922000d800680056001e001584b480056002a00218269800860ba6) (ReplayFast.packedGroup 2 0x6c10a4001b02d10006c0b34001b02c90006c1e54001b0c970006c023c001b01530006c2eb4001b06e70006c138c001b01410006c2e7c001b08e90006c09c4001b00390006c1fc4001b04a30006c1a6c001b04f90006c0af4001b04c10006c0afc001b02c30006c0b1c001b02fd0006c24ac001b00790006c298c0605))))
def a15 : List (Nat × Nat) := [(1,0xf00720350108019), (2,0xf00720350108010), (3,0x15542f012e07803501700ac04001fc0fa07903801b803e011), (6,0x2f811e078038410007f03e81d00e0031011007c030011), (42,0xcbc55507f03f01f00e106f03401740b6056020005e02c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4382de8010e0f3e00438127810aa005701170015c0b5c005700dd0015c0384005700a70015c12740057002b0186400fe0c76003f831c800fe0bb2003f8318800fe00ee003f83ad800fe0c92003f816c800fe0a6a003f845e800fe0b7e003f8440800fe0066003f805b800fe017a003f868e800fe093a003f8015800fe0f4a003f83d380c1a006b0003001ac0b1c006b02c3001ac0afc006b04cb001ac04f4006b0005001ac325c006b0001001ac281c006b0097001ac04fc006b0a61001ac130c006b0b8505c0400ce127e003382038216a0047074b0011c0b1c004702c30011c0afc004704c50011c1c340047095d0011c04fc004701430011c330c0047008b0011c2e44004707c50011c0f5400470a71067b4008602a6002185d6800860c92002180b2800860da60021862b80086036200218077806ca002b02cb000ac0b3c002b000d000ac325c002b0005000ac001c002b0077000ac1d6c002b0097000ac054c002b0003000ac2eb4002b095d000ac2054002b0001000ac281c002b00150010c0084004704d10011c142c004700230019c2ef4006702d10019c2254006708970019c273c006702cd0019c0394006700b90019c02f4006700d10019c0b240067084b0019c28f4006703710019c0b14006705a10019c04dc0067013b0019c0b0400670033001ac314c006b0939001ac23c4006b02db001ac2dc4006b0313001ac015c18d100338262800ce0e1a0033809e800ce0a5200338490800ce197e0033828b81db20047074b0011c1c340047095d0011c04fc004701430011c023400470d110011c1f140047017d0011c1a6400470a71067b40086012e0021862b8008605960021816780086192e002180028008600ee002183ad8008602a60021800180086175a002183248008600020021850380086142e002185d7800861646002183828008605a20021844a80086112e0021844c80086139e0021838080086059a0021805a80086016e00218072800860486002181f8800860b7e002182bb800860bc60021815f8008600420023851e8008e026e002380198008e14ce0023826c8008e004608bc8019c0b44006702cd0019c0b24006702c50019c0afc006707350019c1c3400670c970019c1d6c0067012b0019c000400670a070019c025c0067013f0019c26d4006706970019c2e14006702ff0019c2dbc0e79002381618008e05920023801c8008e15be002382b98008e06f60023817e8008e025a09aa8010c0b0c0043074b0010c1c340043095d0010c04fc004301430010c022c00430d2b0010c34bc004307c50010c33dc0043069905384005605960015816780056192e0015800280056000e0015803b800560eb2001583ad80056012e001580a9800560006001585d68005600020015850380056098e0015822680056011e001583ca80056175e001585918005616fa0015822180056112e001581b880056087a03f68006c325c001b00050006c001c001b00770006c1d64001b075b0006c025c001b01530006c000c001b0bad0006c1924001b00010006c281c001b000d000ac3244002b00150010c0b1c004302c30010c0afc004303db0010c1764004306390010c1314004304cb0010c18ec00430c570010c0084004705bf0011c20a4004700230019c023c006707950019c110c00670033001ac17ec006b0907001ac0394006b00bd001ac10e4006b0c0b01ea400ce076a00338137800ce015a00338072800ce0176003381d9800ce106605bc8011c0b1c004702c30011c0afc004704cb0011c0f6c004700770011c1d64004701530011c2eb4004706490011c14d4004708bd0011c241c0047026f0011c3164004700b50011c02ec00470b8b0011c130c0047003903284008605b20021808b8008605ae0021807280ed2002b0007000ac025c002b0001000ac054c002b0003000ac2eb4002b0649000ac325c002b0005000ac0034002b0c91000ac01dc002b0759000ac2574002b0815000ac281c002b00150010c0084004704d10011c142c004704d70011c0ed4004700d90011c008c0067052f0019c0b6c006703290019c314c006703210019c0b04006702d10019c0b14006702cd01644008e015a002383ac8008e0502002385f78008e08ea002380a88008e0cc2002384218008e0e8a002382808008e029e00238050823d2004300970010c315c004302cb0010c0b3c00430c970010c0014004300770010c1d6c004301530010c000c00430bad0010c2574004308150010c000400430a070010c285c00430baf0010c2fb4004307050010c0b44004308970010c273c004307010010c0b34004300e50010c02ec004300d10010c0fc4004305bf0010c0b24004302c50010c0c0400430b770010c023c14d50015816580056059e0015800380056012e001580008005602a60015800180056175a0015832480056192e0015800280056001a001586488005600ee001583ac800560eb60015850380056098e00158226800560dfa00158047800560f2a0015822180056175e0015859180056112e001585be8005606e20015802880fda001b00770006c1d64001b075b0006c054c001b0bad0006c04d4001b074b0006c1d24001b04c70006c1134001b06fd0006c1bd4001b008f0006c1a1c001b00110006c0dac001b00310006c036c001b00b10006c2d7c001b03b50006c03bc03610007864b8001e000a000783ad8001e012e000780a98001e0006000785d68001e0c92000780008001e140e000784f18001e0c7e000783738001e0a5a000780478001e0f2a0007839a8001e0e96000785ba8001e1302000782998001e0d520007808b8001e08920007806e8001e01b6000780708001e01ce000780748001e05020007815b8001e000e000d800680056002a002181638008605860021815f8008609820021815e8008609f200218124800860496037e800ac325c002b075b000ac0e1c002b0137000ac14cc002b0429000ac04fc002b0923000ac2e54002b052b000ac09c4002b0497000ac2bbc002b0125000ac234c0dd5) (ReplayFast.packedGroup 3 0xb670010c0694004300b70010c33fc004308e9017e4005600ee001583ac800560eb6001584fc8005600220015805880daa001b0c970006c0014001b00070006c01dc001b07590006c1d6c001b00970006c054c001b00030006c2eb4001b00010006c281c001b000d000ac04f4002b0021000ac0054004702c70011c0b0c004702bf0011c18c4004705d90011c18e4004704c50011c132c0047063b0011c315c004700230015c00d4005700390015c00fc005707950015c110c00570d1d0015c12cc005703730015c0dd40057002b0021c16fc008702cf0021c010c00af05fb002bc24fc00af04a9002bc0f4c00af03d9002bc03d416210043803b8010e0eb2004383ad8010e081a004380538010e10b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3000ac025c002b0c57000ac132c002b02bf000ac0b0c002b02c7000ac0b2c002b02cf000ac054c002b0bad000ac0004002b04c7000ac1e54002b0c97000ac023c002b0005000ac01dc002b0759000ac1d6c002b0a07000ac32f4002b02c9000ac0b14002b02c1000ac1904002b05f7000ac0b6c002b00150010c1bf4004301450010c19dc0043) (ReplayFast.packedGroup 0 0x2b))))
def a16 : List (Nat × Nat) := [(3,0x1e00e406a0278108070), (6,0x3f01f00f0072035013c084), (10,0x4001f00f00720350108080038808003e01d), (25,0x6ae0b802000fa07903881b8060011), (26,0x19701e00e406a02b410801c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8910002c2564000b0bad0002c304c000b0b210002c0b1c000b086b0002c0b0c000b01350002c1cfc000b07490002c0afc000b04d30002c1314000b04c30002c2834000b0b0f0002c023c000b0a290002c3264000b05190002c3274000b00dd0002c1c6c000b08b10002c045c000b03470002c040412950003864b8000e0002000385038000e012e000380a98000e102a000384ae8000e0006000585d6800160c92000580028001e0eb600078003800360e46000d80078003612d2000d84c08003600e6000d8006800560eb20015803b8005619220015800a800ae166a002b854b800ae0286002b85de800ae005600338019800d6027a0035801f800d6058e0035801a8010e07ae004381618010e07aa004381348010e057e0043812a8010e0c620043831c8010e0c76004386588010e0086004782cf8011e0b7e004784148011e1a3e004780308011e017a004780418011e092e004781b98011e06ea004780928011e0c320047827682c42008702550021c0b6c008702d70021c2534008702810021c0984008700cb0021c035c008704450021c092c008703c90021c12c4087d003f8168800fe059a003f864b800fe027e003f8165800fe112e003f844c800fe139e003f8581800fe059e003f8072800fe017a003f851e800fe090a003f817e800fe0866003f852e800fe05b6003f84fb80b5a006702d10019c0b34006706490019c164c00670c970019c281c006700970019c04fc006700550019c00cc007f02c7001fc0f5c007f0013001fc12b4007f03d5001fc0954007f02dd001fc02f4007f0691001fc2cdc120d00338168800ce059a0033864b800ce140e00338165800ce112a0033844b800ce139e00338599800ce059e00338072800ce147a003381b8800ce109600338028800ce009a003382d0800ce05fa003381ea800ce0a4200338023800ce062603f28015c025c005700070015c1c8c005709810015c01cc005700050015c000400570c970015c0034005700770015c054c005700030015c2eb4005706490015c3244005700150015c2a5c005701430015c2ef4005702d10015c0b34005702c90015c0b14005702c10015c2cd400570c570015c25a40057000f0015c205c0057075b0015c281c0057013f0015c0b64005705350015c22f4005702810015c00ac006705090019c2e14006706950019c00fc006702c70019c0f5c006702c30019c0f54006702bf0019c18c4006706390019c18ec006705bf0019c20a4006700330021c02f41a3d003f8168800fe059a003f8164800fe058a003f864b800fe00ee003f83ad800fe139e003f8581800fe0162003f806c800fe18a2003f853f800fe0d7208508015c325c005700770015c1d640057075b0015c281c0057085d0015c0f5c005701ab0015c08e40057022f0015c2254005708970015c2ccc0a410015804b80056000e00158391800560002001580a9800560006001585d6800560c92001580068005619220015864b80056000a0015803b8005600e6001584c08005612d2001580078005612ba0015840a80056099600158263800560042001580d280056057e0015816d8005605ae00158046800561736001585de8005605a202cc8006c025c001b00070006c1c8c001b00730006c2604001b09690006c003c001b01530006c000c001b0bad0006c1924001b095d0006c2054001b0c970006c0004001b0a070006c10a4001b09e30006c18fc001b06e70006c1124001b05330006c0b44001b06a90006c2a5c001b02cd0006c050c001b0b9b0006c0afc001b062f0006c0b3c001b02cb0006c0b1c001b03d70006c0f54001b02610006c204c001b09dd0006c032c001b085b0006c1d340ac5000780028001e012e000780a98001e0006000785d68001e12ba0007840a8001e192e000780008001e140e00078003800360eb2000d803b80036001a001583bf8005616ea001580398005617320015826380056089a0015809a800560dea00158047800560f2a0015800a800ae055a002b8015800fe059a003f8450800fe11be003f8168800fe083a003f8257800fe0c82003f8160800fe058a003f801f8010e0dfa0043835e8010e0eda004381ee8010e021e004384738010e132a004381af80f82007f008f001fc1d6c007f0153001fc2eb4007f0011001fc057c007f036b001fc0f84007f0061001fc19d4007f052100d2400ae055a002b8265800ae057e002b8161800ae058e002b8165800ae02a6002b85d6800ae0efe002b85cc800ae0dea002b8039800ae026a002b8164800ae058a002b8160800ae0c82002b8011800ae0dfa002b835e800ae0eda002b8174800ae021e002b8473800ae132a002b81af80bf20047075b0011c00440047026d0011c1ba40047054d0011c12fc004702f5027c4005600060015804b8005602a6001585d6800560002001580068005616ea0015801080056098e0015800380056002a0023807680b5a004304cb0010c0afc004302c30010c0b1c004302cb0010c0b3c004303f10010c17dc004303210010c0b04004302d10010c0b14004302cd01644005600060015800080056012e001580068005616ea0015826580056057e0015816180056058e0015816580056059e001580a980056175a0015822680056098e001583ca80056192e00158047800560efe001585cc800560dea0015803980056026a0015800280056000e0015803b800560eb2001583ad80056140e0015822180056197a0015816480056058a00158160800560c82001582fb8005605ae0015857d80056081a0015817e8005610a20015867f8005606060015836580056028a0015837e8005600220015859b800560162036a8006c001c001b00970006c054c001b00030006c2eb4001b08150006c0004001b000d000ac1e34002b0741000ac291c002b0981000ac315c002b06f5000ac04d4002b04cb000ac1134002b02bf000ac0b0c002b02c7000ac0b2c002b02cf000ac0054004306df0010c0fc4004305f70010c0c84004302c10010c0b44004302c50010c0b340591) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7670006c0504001b00770006c01d4001b04d30006c34d4001b02ff0006c1c34001b071b0006c0a1c001b04b70006c1b14001b03350006c0a840661000784578001e02a60007864b8001e027e000786098001e10d6000783a48001e0e7e000785d68001e000a000784418001e0622000781fe8001e0eea000783b38001e140e0007816c8001e0a6a0007822a8001e07e2000780798001e0642000784488001e058e000781618001e0d86000785fd8001e176203da8002c220c000b03110002c0ff4000b08af0002c1d94000b07750002c1d9c000b07690002c1dac000b014b0002c325c000b0a070002c054c000b013f0002c138c000b04290002c1774000b04530002c2724000b0a090002c0fcc000b) (ReplayFast.packedGroup 2 0x56192e00158590800560eea001585038005611220015860080056021a0015809c8027a001b00970006c000c001b00010006c22bc001b01530006c325c001b013f0006c304c001b086b0006c1d24001b073f0006c2eb4001b012f0006c0014001b089d0006c0b24001b02c50006c1dd4001b))))
def a17 : List (Nat × Nat) := [(1,0x7803901a8084), (2,0x3f81f80f00708354108070), (3,0x55407f03f01f00f0070835410807e), (6,0x15501f80f80780390108031), (10,0x65d2aa03f81f80f8078035415809e04e02101000710180080032011), (16,0x3b51554130018), (17,0x5d22aa82600dc03e01800bc05a02000f8074030011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b80308006e098a001b867080afa000f00010003c2684000f00970003c2cb4000f0b2f0003c228c000f02c90003c0b14000f02c10003c20dc000f08350003c006c000f0c5b0003c26cc000f00070014c3234005300150014c224c005305c30014c1904005305f30014c30b4057d001b80008006e1342001b804b8006e165a001b83978006e0fce001b840a8006e0e3e001b83c98006e106e001b81418006e192e001b809f8006e1566001b858d8006e0e62001b85158006e069a001b819c8006e0e36001b83048006e0696001b815180e92000f00970003c054c000f0bad0003c04bc000f0c970003c000c000f07550003c0004000f09a10003c2cb4000f0b2f0003c0014000f08a30003c0b24000f02c50003c0b04000f07130003c20dc000f08350003c316c000f0c8d0003c310c000f0007000dc0034003704e5000dc13bc003704c5000dc06b40037017f0051400360002000d84d080036012e000d85978003618b6000d80a980036175a000d800280036106e000d864b80036018a001a8003c2cbc000f0b2d0003c1694000f072f0003c1f9c000f08150003c1cfc000f07430003c2d34000f08c30003c2344000f097d0003c1e0c000f07870003c0d04000f09630003c25ac000f029d0003c047c06850005800080016012e000580a08001619d20005839f8261a000700010001c2684000700970001c2cb400070b2f0001c1cbc000707e70001c058c0007082f0001c0c44000703fd0001c2054000708370001c20d4000701230001c054c00070c970001c10a4000709f30001c1774000704490001c1914000709ad0001c224c00070bad0001c21bc000702ef0001c0b1c000703d70001c2014000702c30001c0f54000700850001c0afc000703930001c095400070ab30001c1cc400070ce90001c15e4000709190001c1a4406450001804b8000602a60001864b800060002000380018001605260005814a80016029600058441800160ec6000583b4800160ece000583ba800160eca0005845780016000a000783c68001e0e820007851c8001e0d5a0007848e8001e069e000782708001e10d6000785c18001e02b2000781d18001e026a0007839f8001e0e92000783fb8001e000e000d8006800a60056002981d0800a60052003f862e800fe119e003f84cf800fe002a003f800e800fe0586003f8695800fe0dbe003f84a8800fe137e003f866480b1a005302930014c0ea400530c970014c2274005302c90014c00a4007f02c5001fc220c007f0311001fc0ff4007f0775001fc1d9c007f014b001fc281c007f0bad001fc2c84007f0033001fc26fc007f0035001fc02c4007f060d001fc14d4007f02db001fc0fc4007f0321001fc2104007f0891001fc2564007f02c7001fc26f4007f0ce5001fc17a4007f056700fa400d60b1e00358430800d60922021e8019c0b040067044f0019c134c006703270019c254400670569017f400ae0faa002b807f801e20053013f0014c01dc005305890269400360f8a000d8084822c2000f08830003c0c44000f03fd0003c1d94000f07750003c1d9c000f07690003c325c000f0a070003c04fc000f04290003c114c000f09c90003c2824000f08910003c2564000f02c70003c0b0c000f02bf0003c134c000f04c50003c130c000f09bf0003c2c3c000f05190003c3274000f0109045840016012e0005800180016115e000583ba800160ece000584418001602960005864b800160002000585038001602a6000580028001e000e000d83c0800360efe000d81fc800360d46000d8624800361296000d84358003602b6000d80ab80036026a000d839f800360e92000d8006800a6005600298014800ce119e003384cf800ce002a0033800e800ce05ae00338047800ce12a2003384df800ce01da00338232800ce01ca03808014c00ac00530c490014c252c005307750014c1d9c005302950014c325c00530bad0014c2c84005300330014c00d4005302c70014c0b0c005302bf0014c0f6c005304d30014c1314005304c30014c26fc0053024d0014c00440053026d0014c1104005301310014c00a4007f094501eb400d602ba00358448800d614de00358190800d601da0035866f80fc200670c970019c2c840067002b0019c31240067094b0019c1dd4006707670019c281c00670033001ac26fc006b0375001ac02c4006b058f001ac293c006b087100e8400ce113a00338164800ce058a00338160800ce1106003380a5800ce089e00338269800ce12a20033815f800ce058600338163800ce112200338537800ce064200338210800ce011e0033867f805b200570c970015c01dc00570d350269400360eca000d83b4800360f8a000d8080822c2000f00970003c0004000f00030003c0014000f08af0003c1dd4000f07670003c325c000f0a070003c001c001b08cf0006c17e4001b02d70006c0b6c001b000d0015c0054005701170015c039400570a1d0015c24fc14a900158280800560ede06128006c2274001b02c90006c325c001b013f0006c01dc001b00710006c0074001b073f0006c1d0c001b07f50006c0034002b0505000ac1624002b058b000ac170c002b08910163400361a6a000d81ed800360b86000d816180036112202c68003c025c000f00010003c000c000f00050003c220c000f03110003c0ff4000f05930003c001c001b000d000ac1b4c002b00ef016e40036001a0015804b8005600060015800080056115e001580a980056192e0015809f80056182600158435800560e920015839f80056026a0015859080056175a00158002800560eea001583b380056140e001585fe80056137e0015800a800ae1762002b8161800ae058e002b8448800ae1802002b84e8800ae17aa010c800ac000c002b0001000ac325c002b0097000ac22bc002b0153000ac04fc002b0c13000ac21ac002b073f000ac0034002b0bfd000ac001c002b0749000ac04d4002b0bad000ac0014002b0a07000ac0054005702c70015c0b0c005702bf0015c0f6c005704c50015c2ebc1811) (ReplayFast.packedGroup 3 0x29800a800a6191a0029862e800a6112600298161800a6060600298320800a60be60029852480bf200370097000dc1cbc003707e7000dc0004003709a1000dc205400370837000dc054c00370bad000dc04bc0037001b0014c1c8c005307310014c28ac005309270014c0ce4005305df0014c277c0053035d0014c1d7c005305990014c0a6c1205001b804b8006e02a6001b85d68006e025e001b864b8006e0002001b80918006e10de001b84d08006e165e001b809f8006e0e1a001b84b88006e0e22001b847c8006e165a001b80028006e1146001b81648006e058a001b81608006e106e001b841a8006e18b6001b80068006e154e001b86468006e137e001b801a8006e1126001b84b78006e07fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb2d0001c000c000f00070015c1c34005708f90015c25c4005707110015c006c005700290015c1c8c005707310015c28ac00570af50015c249c005703390015c1cd4005705df0015c277c0057035d0015c1d7c005705990015c0a6c120500298000800a6114600298164800a6058a00298160800a6106e0029841a800a6012e0029862d800a61366) (ReplayFast.packedGroup 1 0x700970001c0004000709a10001c2054000708370001c325c0007013f0001c1f9c0007072f0001c2cbc0007))))
def a18 : List (Nat × Nat) := [(0,0x3c01c8084), (1,0x7f83f01e00e4), (2,0x3c01c8031), (6,0x2aa03fc1e00e404f02400e2010), (10,0x555066032013c01e), (13,0xaa80ff078039015a071), (20,0x55507803901740b60540278120071), (25,0x1abcbf40fe05b02a013c090037015006002f010006402000e), (26,0x55408803301900a8038814006002f010006402200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94f0004c03b400130a230004c3434001300b10004c0344001301430004c0234001300890004c0154001302bf0004c0f6c001304d30004c2a2400130ab10004c002400af078b002bc223c00af082d002bc136c14b1005581618015616b202fc8028c134c00a303270028c0afc00a30b2b0028c0bf405850047804b8011e006a004783918011e192e004780008011e0246004784378011e0006004785038011e000a004784178011e0622004781fe8011e0e260047809f8011e0852004782298011e0892004784498011e058e004781618011e07b6004780238014608b6005184ce8014607ae00518245801460262005180448014601ae06a48023c0004008f08370023c20d4008f00970023c2acc008f04290023c224c008f02c70023c0b0c008f02bf0023c134c008f09bf0023c1754008f04c10023c26b4008f082f0023c1914008f01530023c2eb4008f012f0023c325c008f01230023c21bc008f00050023c0c44008f03fd0023c12d4008f031f0023c2a24008f08ad0023c0934008f00250023c0184008f09ef0023c021c008f06710023c0f5c008f0b3b0298400d6012e003580a9800d6175a00358097800d6192e00358000800d6024600358437800d6000600358503800d6000a00358451800d6059200358162800d60582003583d9800d60f26003584d0800d6106e0035841a800d6000e00358023800d6003e00358028800d6098a00358227800d6057e003584df800d6058600358163800d61126003584b7800d6138200358190800d60842003581f8800d605b20035816b800d6129e00358076800d6144600358686800d60162003585ed800d6011a00358044800d6006a005581818015605fa005580218139200a300970028c000400a309a10028c011c00a3001f0028c04f400a300030028c001c00a301530028c2eb400a3012f0028c325c00a301230028c21bc00a305d50028c281c00a300050028c1ecc00a307930028c20dc00a308350028c20bc00a3003f0028c0b1c00a302c30028c0afc00a304c10028c134c00a305130028c26fc00a3004d0028c0b6400a302430028c0fc400a305e30028c0c8400a3089f0028c308400a309510028c2b0c00a30ce70028c020400a30cc70028c0f5c00a3039b0028c0f5400a301430028c01e400a308310028c24b400a3000b018f401360f2a0ce48023c000c008f00070023c025c008f01530023c2eb4008f012f0023c325c008f00010023c048c008f086f0023c281c008f00050023c228c008f02c90023c0b14008f02c10023c1ecc008f07930023c2684008f08370023c20d4008f00470026c013400a304c50028c1f5c00a3044f0028c0afc00a309bf0028c0b0c00a302c70028c224c00a3096f0028c270400a303210028c0fc400a302d90028c0b5c00a3094f0028c03b400a303b50028c202400a30d0d0028c02c400a302fd0028c023400a30a890028c0c0c00a30043027240136192e004d804b801360002004d8002801360006004d850380136000e004d80238013602a6004d85d680136025e004d80918013610de004d83d9801360f26004d84d080136106e004d841a80136007e004d8163801360586004d815f8013607b6004d8269801360a26004d84df801361512004d8016801360062004d802e80136009a00518261801460e920051862d80146133a00518021801460262005181ea80146011606368026c0b1c009b02c30026c0afc009b012f0026c0044009b026d0026c193c009b05530026c0cac009b025b0026c097c009b01310026c0f5c009b0c1d0026c0f54009b09450026c1c5c009b013b0026c1c64009b028902164011e02a6004785d68011e025e004784518011e0592004783d98011e0f26004784d08011e106e0047841a8011e0e7e0047867c8011e008e004d8262801360fae004d815f801360586004d8163801361126004d8621801361382004d81908013607e2004d816c8013605ae004d84a78013601da004d8404801361a06004d817e8013600860b2a8023c1cfc008f09a10023c33e4008f012b0023c048c008f086f0023c054c008f0bad0023c1754008f07b30023c1e4c008f013f0023c00fc008f02c70023c0b0c008f03db0023c305c008f02630023c094c008f003b0023c316c008f099d0023c1afc008f01310023c0534008f00430023c0f54008f04850023c022c008f00190023c21ec008f0cdd0023c019c008f00690023c01f4008f02570023c09fc008f037f0023c19cc008f03c70023c0f14008f04990023c19ec008f07950023c0c2c07590043838c8010e0faa0043841880e6a00770153001dc2eb40077073f001dc04ac007702c7001dc0b0c00770c17001dc098c007703db001dc0afc0077012f001dc00ec00870b2b0021c0f540087061d0021c130c0087087b0021c1a9c0087008b0021c006400870ac70021c018c12ad003f8449800fe1886003f84b7800fe142e003f8190800fe07e2003f816c800fe05ae003f8047800fe01da0d0c801dc04bc0077086f001dc04fc007702c7001dc330c007702c3001dc12b4007702bf001dc0f6c00770c17001dc019400770063001dc01ac0077061d001dc1abc0985002b8002800ae0002002b84d0800ae192e002b8449800ae164e002b8190800ae011e002b816c80fc2000f00970003c054c000f0bad0003c325c000f0a070003c0014000f00010003c20bc000f03110003c0ff4000f09a10003c20dc000f08350003c048c000f04290003c114c000f0a090003c224c000f02c70003c0b0c000f02bf0003c1314000f00070015c007c005704d30015c26fc19c9001f839f8342a000f00010003c20bc000f03110003c0ff4000f04530003c325c000f04290003c224c000f02c70003c0b0c000f02bf0003c1314000f008f0003c20d4000f08370003c2824000f00970003c054c000f0bad0003c04bc000f01230003c21bc000f0a070003c0014000f09a10003c351c000f03db0003c04d4000f001f0003c00ec000f061d0003c305c000f099d0003c28cc000f01310003c019c06fd) (ReplayFast.packedGroup 3 0x1530024c2eb40093012f0024c2054009304b50024c130c00930a890024c154c0093005d0024c0184009300b10024c04c400930049002bc2cec00af0721002bc2cac00af0b5d002bc209400af02af002bc2d9400af075f002bc0e7c00af0299002bc0594067900498163801260586004981ed8012600220049815f80126027e004981eb8012609160049828d801260bc2004981bc801260b8a00498024814f2001300470004c0004001300970004c00d400130ab30004c054c00130bad0004c04bc00130c970004c048c0013086f0004c000c001300050004c20dc001308350004c228c001308930004c310c0013096f0004c2704001303210004c1084001304af0004c0fc4001302d90004c0b5c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5783c58015e157a005783918015e1566005784d08015e102a0057838f8015e0f260057841b8015e106a0057864b8015e027e005783a98015e0e4e005784e68015e0fb60057807b8015e105a005783418015e069a005780898015e12c6005783b08015e06b2005780818015e0c12034a8024c0b1c009302c30024c0f6c009302bf0024c1c8c0093) (ReplayFast.packedGroup 0 0x15e0002005783898015e0f660057804b8015e11da))))
def a19 : List (Nat × Nat) := [(3,0xaa80fe078039013c070), (4,0xcba55407e03c01c80ac), (15,0xe4070835015a091), (21,0x65d07f03e01e00e405602a013c01f), (26,0x55407e03c01c809e), (29,0x32e15501c80e106a02b014809e04e02440e206e01800bc03e004), (31,0x65d07f03f010a07101800bc03e00e), (33,0xfc07203841a80bb05b829013a094), (35,0xaa80fc0780390158070), (36,0xd5e65c2aa03f81f80e407083501980c8056029013e09c04301c40dc05001800bc02200e), (38,0xaa807f037014006002f00f8064022004), (40,0x32f03901c20d4052028013809804800e806c010), (42,0x1978bf20e105f027c074036), (43,0x3f01e00e405b82b013e09d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c70020c0b0c008302bf0020c0f6c008305c30020c16fc0083089f0020c0b5c008300ad0020c09bc008308090020c0ed4008303d70020c02d4008300bb0020c02fc008300d90020c1c5c008309b70020c2cec008309bb0020c19440083065f0020c12d4008302db0020c11a4008304c10020c2bcc008302810020c096c008302590020c0af4008303d50020c119c0083055902f2400fe1146003f8164800fe058a003f841b800fe106a003f8449800fe12de003f84e0800fe0642003f82e1800fe129e003f81f8800fe057e003f8180800fe05ae003f8161800fe1012003f81da800fe01da003f817e800fe01ca003f8364800fe0e420b58801ac0004006b0835001ac000c006b0837001ac0024006b099f001ac27cc006b0005001ac2684006b082f001ac025c006b0c97001ac0054006b0799001ac00fc006b0795001ac0b1c006b02c3001ac0afc006b05c3001ac16fc006b089f001ac3084006b02d7001ac03b4006b00350020c007c00830c550020c26fc00830d130020c00e4008305130020c2dfc098500358000800d6106a00358001800d6106e00358004800d6133e003584f9800d6105e0035864b800d6000a003583cc800d6007e00358163800d605860035815f800d60b7e0035816b800d601da003582e1800d6113e0035831c800d60bb200358318800d6011e003583ca800d6140e003583d9800d60f26003584d0800d602460035804b800d607b600358056800d61012003581eb800d6006a004184df80106111200418497801060afa004182218010607e6004181278010601a6030c801ac0b0c006b03db001ac0afc006b099f001ac04fc006b04d3001ac1cfc006b0cf9001ac305c006b0d3d001ac094c006b0611001ac2b04006b0ad1001ac0f54006b04cb001ac010c006b0719001ac2dd416910009864b8002600060009850380026000a00098000800260e26000983d980026106e0009841a8002602460009804b8002602a60009809f80026175a0009843780026025e0009801a800261566000983918002600120041809e801060e1a004180238010600920041815f8010609a6004184df8010600960041855e8010608b6004184ce8010611da004180a88010612e200418098801060e2200418496801060c0a004181318010600ae004181eb8010600b6004180208014e05ae005381f88014e0642005384178014e0aee005381f88014e0112005380918014e10de005381888014e113e005386108014e0796005380438014e0d9e0053803481582008300890020c1c34008301230020c21bc008300ed0020c035c008306a50020c04ec008300530020c211c008303190020c05640083004104974016e02a6005b85d68016e04c6005b80918016e10de005b84178016e0622005b81fe8016e05b2005b822a8016e07e2005b82bb8016e0642005b844f8016e1842005b81e58016e00b6005d8416801760286005d82da801760d9e005d80348158200b702d9002dc0fc400b70321002dc20bc00b70311002dc0ff400b70535002dc1b4c00b70be7002dc244414ad005785598015e0246005784378015e00920057815f8015e09a6005783868015e0e460057841b8015e106a005784498015e12de005784e08015e00ae005b81908016e0842005b81f38016e01ca005b805e8016e01b2005b81f88016e0a3a005b816c8016e05ae005b80a18016e129e005b84898016e01aa005b84168016e068a005b81c48016e05b6005b80638106a00970ab30025c048c0097086f0025c0124009702bf0025c134c009707230025c054c00970bad0025c04bc0097082f0025c0c44009703fd0025c1e4c009709a10025c04fc009704b50025c130c00970a4f0025c012c00b70061002dc02c400b70057002dc0b1c00b70059002dc2cec00b70721002dc2cac00b707c5002dc0f5400b70485002dc0f6400b7084d002dc12ec0a690059815f8016609860059809780166096a005985278016600c200598012801660e1a0059809e8016602460059843780166027e005984b88016607ae00598496801660aae00598131801660bd60059818c8016615b2005980208016600b20378802bc20dc00af0835002bc224c00af096f002bc0c8400af0421002bc0fc400af02d9002bc0b5c00af09130511401260e1a0049839180126106e0049841a8012611460049816180126058e00498449801261886004984b7801261382004981908012607e20049816c8012605ae004984a780126122600498686801260286004980468012601120b148023c0024008f070d0023c04f4008f00970023c00d4008f07230023c325c008f00010023c048c008f086f0023c054c008f0bad0023c000c008f0a070023c0014008f082f0023c0c44008f03fd0023c1c4c008f07b30023c20dc008f08350023c04fc008f04e30023c10a4008f04530023c1124008f06450023c2824008f09ad0023c224c008f0c210023c0b1c008f02c30023c011c0093045b0024c2674009308ed0024c25c4009303d70024c04c4009303cb0024c24b4009300870024c0224009300d70024c09ac009306cf0024c098c009300e10024c020c009302b30024c01fc009303230024c09640093027b051b4011e00020047841b8011e106a0047804b8011e1566004782148011e1126004781638011e05860047815f8011e09a6004784df8011e135a004784178011e0c8a004780a98011e175a004780978011e192e004780918011e10de004780028011e0622004781fe8011e096a004782618011e183e004781268011e004a004780308011e08f6004780438011e13de0047811b8011e0ce20047859d814c2001300970004c00d4001307230004c000400130ab30004c325c001301230004c21bc001300030004c281c001300050004c1c4c001307930004c2684001308370004c20d40013082f0004c0a0c001300470004c0024009302c70024c0b0c009302bf0024c134c009309bf0024c012400af045b002bc267400af03d7002bc04c400af0057002dc0f5400b70255002dc02140ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3584f9800d6133e0035801a800fe1566003f862a800fe0eb6003f84df800fe007e0041802480106057e004182e1801060b7e004184498010605ae00418163801060086004181eb8010604d600408021c0b5c008700ed0021c04fc00870b3b0021c1c840087039b0021c0b6c008707c50021c1f54008703d90021c0f54008704ab066940106106a0041841b80106133e00418417801060b7e0041816b8010601da004182e180106112600418163801060c62004182d08010618420041838680106027e004184b88010607ae004183888010601120041832c8010601c6004180608010605720041836382102007f0ab3001fc3154007f0723001fc04cc007f09a1001fc2054007f082f001fc00fc0083) (ReplayFast.packedGroup 2 0x3c025c000f01530003c2eb4000f012f0003c000c000f078d0003c0004000f09a10003c2054000f0a470003c1d04000f04290003c001c00130893069c4000e000a000380008000e0f66000383c98000e13420003841b8000e106a000384178000e012e0003864b8000e000600098503800260012))))
def a20 : List (Nat × Nat) := [(1,0x3f01e00e4), (3,0x554078039013c070), (44,0x65c2fc15501740ad04e02140dc05001800bc032011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x390008c344c002306df0008c2dd4002304cb0008c3174002301150008c024407b5000b84178002e057e000b82df8002e0b86000b841b8002e106a000b800a8002e133e000b83ca8002e0eaa000b83c68002e1342000b840a8002e148e000b80b08002e0e26000b862a8002e0e7e000b83a18002e15c2000b84618002e001600118315800460c3a00118385800460dbe0011868e8250a001b00010006c20dc001b08350006c001c001b00150006c325c001b00090006c267c001b008f0006c1e54001b07990006c27cc001b07550006c000c001b078d0006c2684001b00970006c2054001b0a470006c1d04001b00050006c228c001b02c90006c0b14001b02c10006c1c4c001b071f0006c224c001b0c430006c0294001b03210006c170c001b05f30006c03bc001b03f10006c0afc001b02db0006c1e04001b0b750006c0ab4001b06410006c00dc001b000b0006c3154001b0c450006c059c001b02ff0006c02440601000b839f8002e0e8605ca8004c325c001300010004c001c001309f30004c1d54001300030004c1e34001309a10004c025c001308150004c291c001307410004c0014001308a30004c0b24001302c50004c0b04001307130004c20dc001308350004c048c0013013f0004c2cbc00130b2d0004c2784001309b30004c050c00130d390004c0024001708930005c310c0017096f0005c3154001704e50005c00a40017041d0005c12bc001705c30005c17cc001706410005c32940017071b04314001e0006000783c68001e0002000784d08001e012e0007840a8001e148e000780028001e1146000781648001e058a000781608001e106e0007841a8001e105e000780918001e02a60007864b8001e175a000780978001e000e000b83aa8002e001a000b800d8002e137e000b824d8002e0022000b80158002e058e000b81618002e057e000b82628002e0986000b80268002e149e000b816c8002e0062000b81f88002e0642000b86108002e14be000b80a18002e0016002d83e280f62005701530015c2eb40057078d0015c2684005708150015c291c005708a30015c0b24005702c50015c0b040057049b0015c1d54005701230015c21bc005707130015c1c7c005707b30015c1e4c005708370015c20d4005708930015c25bc005709c10015c0c84005704210015c0fc4005702d90015c0134005704c50015c112c005702bf0015c293c005702c30015c036c005700610015c007c005702fd0015c00ac005b0b050016c2c5c005b0091017f400ae098a002b815f800ae0642002b81f8800ae05b2002b80a9800ae175a002b8162800ae0582002b824d800ae0eaa002b80a1800ae011a002b83e2800ae0606002b8086800ae055a07d4800fc022414310011800080046106e0011841a800460036001184df80046001a0011864b80046000e001183aa80046012e001180a980046175a00118097800460006001183c68004613420011840a80046148e0011800280046105e001181888004607fa001183d9800460f2600118091800460022001f84498007e1842001f81638007e0586001f815f8007e07b6001f82628007e0986001f80268007e12a2001f81368007e0c9e001f86738007e04ca001f8156814d2002300970008c054c00230bad0008c000c0023078d0008c0004002309a10008c205400230a470008c228c002302c90008c0b14002302c10008c006c0023049b0008c20dc002308350008c26fc0023000d0008c325c002300070008c1d540023012f0008c1d04002300050008c048c002303210008c0fc4002302d90008c01340023044b0008c13a4002307d70008c0044003f026d000fc293c003f002d000fc02c4003f0361000fc2d74003f0151000fc0ab40ba1001b80068006e192e001b80038006e0eaa001b804b8006e02a6001b85d68006e025e001b80008006e0246001b84378006e0006001b83c68006e1342001b840a8006e148e001b80028006e1146001b81648006e058a001b81608006e0e26001b838f8006e106e001b841a8006e0036001f800f800ae154e002b8269800ae089e002b83f2800ae057e002b8161800ae058e002b8449800ae1886002b84b7800ae142e002b8190800ae0842002b81f8800ae05b2002b8047800ae1a1a002b8516800ae0dbe002b8033800ae0122002b831680bfa00370c97000dc001c00370755000dc000c0037078d000dc0004003709a1000dc025c00370815000dc291c00370005000dc1e4c00370123000dc006c005702c70015c0b0c005702bf0015c13140057003b02694006e001a001b864b8006e000e001b83aa8006e012e001b80a98006e175a001b80978006e0002001b80918006e10de001b80018006e0f1a001b84d08006e102a001b85238006e000a001b84518006e0592001b81628006e0582001b841b8006e106a001b84498006e12de001b81908006e0842001b81f88006e05b2001b800d800ae09a6002b8272800ae089e002b83f2800ae0602002b8047800ae07ea002b8033828b200370001000dc20d400370837000dc270400370893000dc003400370321000dc0fc4003702d9000dc253c00370007000dc310c00370097000dc000c00370741000dc1e3400370005000dc268400370815000dc228c003702c9000dc325c0037073f000dc1d0c00370cf9000dc172c0037002b000dc2c9c003706df000dc131400370143000dc1f6c1a05000d864b80036000e000d83aa80036012e000d80a980036175a000d8097800360006000d83c6800360002000d84d080036102a000d8523800360e82000d8002800361146000d816480036058a000d8160800360e26000d841b80036106a000d859780036165a000d84f0800361a72000d800d800360286000d8621800360012000d8006800d609ca00358049800d609de003580518131200130b2f0004c2cb4001305a50004c2784001307e70004c1d040013078d0004c20540013073f0004c1d0c001308c30004c172c001303eb0004c25f4001307870004c177c0013096b0004c04840685) (ReplayFast.packedGroup 3 0x2c70008c0b0c002302bf0008c130c002304d30008c26fc0023003d0008c293c002300610008c021c002303d70008c1c8400230b2b0008c1f0c00230b510008c0f540023071b0008c1054070d000d83c6800360f02000d859d80036105a000d8156800360e4e000d82d2825aa001701430005c023400170089058a400260e6209e08003c000c000f078d0003c0004000f09a10003c025c000f08150003c291c000f00050003c1c4c000f071f0003c20dc000f08350003c20bc000f0c970003c001c001309f30004c0054001307990004c00240017099f0005c1e540017000d0005c0b1c001702c30005c0afc001705c30005c16fc001704c30005c227c00170c210005c002c0023012b0008c26fc0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x970008c054c00230bad0008c04bc00230c970008c0004002301230008c21bc002309a10008c000c002300070008c002400230a070008c1c8c00230ab30008c1e34002308150008c291c002307410008c00140023082f0008c0c44002303fd0008c1e4c002308370008c20d40023013f0008c10a4002306450008c26b4002304530008c224c0023) (ReplayFast.packedGroup 0 0x23))))
def a21 : List (Nat × Nat) := [(3,0x3c01c809e), (4,0x1fe0fd07203841a809f), (5,0x32f17e41c20bc04f81fc07e02f), (6,0x7e83e41c80e106a033019009f), (8,0x2aa03c01c8070), (15,0xeac7032aa04b80fe06401d80c005e004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x982718002600020009843e800260852000984d28002611ae000981638002605860009815f80026098a0009845480026192e000983ee800260fb2000984ac8002610de000983d8800260fda000981888002607fa0009859e80026027e00098269800260012001980a9800660e5e0019839f800660e86001985d080066193e0019864a8006612fa001980a8800660036001983c580066148e0019845b80066114a001982248006607b2001981ea80066172e0019813780066146600198129800660032002582118009600ce00258035800960c4a037e800dc04bc00370c97000dc0b1c003702c3000dc0afc003704c5000dc327c00370001000dc1ebc003707f5000dc21bc00370b3d000dc04fc003704c3000dc18740037026d000dc15bc00370555000dc049c00370991000dc0f5c00370623000dc3414172d000980008002608520009846b80026058e0009816180026057e0009826980026001a000982718002610fa000984d280026098a0009845480026192e000983ee800260fb2000984ac8002610de00098322800260f62000983f6800260622000981fe80026167a000983d78002602aa000984a3800260012001b83cd8006e1912001b86458006e0996001b830d8006e0a62001b867a8006e07ae001b83968006e12ee001b84008006e0892001b81ec8006e0d9a001b860d8006e07aa001b83858328a001300010004c1f64001307dd0004c251c001304290004c235c001302c70004c0b0c001302bf0004c134c0013000d0004c138c0013087d0004c2694001304c50004c22a400130c970004c25640013086f0004c0c44001303fd0004c2cf4001307b10004c268c00130009000dc187c00370449000dc2d840037070b000dc1b3400370c1b000dc0f54003705310008c1cac1335000d8000800360852000d846b80036058e000d816180036192e000d809f800360282000d8006800460a32001185d4800460e360c668006c0504001b00010006c10a4001b08d70006c0b1c001b02c30006c325c001b00070006c0024001b01530006c1cbc001b073f0006c2eb4001b074f0006c2bfc001b012f0006c1cb4191900098000800260f62000984d180012000f01410003c1e2c000f079b0003c27f4000f0b0b0003c0f6c000f071b0003c01b407b1000580008001610fa000581888001607fa00058224800160fb2000583ee80016128e000584a08001609c60005821480016134a0005846b80016058e0005816180016057e00058262800161152000584ac8001609860005830f80016012a00058001800160136000584b280016056a000580b28001619aa000580a7800160f0207ea8001c0b1c000702c30001c0afc000704c30001c00040007087d0001c325c0007056d0001c2754000703d50001c0f5c000707530001c0a24000707170001c328c0007073704f440006192e0001804b800060002000384178000e106a0003841b8000e13420003840a8000e000a000380018001e0f1a000783a08001e148e0007800380026156600098391800260012000d850380036001a001180088006e133e001b84f98006e18aa001b83ad8006e137e001b800d80096058e0025816180096057e002582e1800960b7e0025816d800960dbe00258012800a60e6a00298415800a612be002985d3800a6133200298579800a6100e00298096800a60b32002980a1800a607aa002980a7800a615fa00298065800a608ee09428012c0afc004b04cb0012c12d4004b01150012c03ac004b03db0012c1f8c07b1001b841a8006e106e001b84d08006e001a001b80048006e0e46001b83c68006e102a001b85238006e1126001b84b78006e1382001b800d800960642002584a7800960e6a002584af800961332002581f8800960b3a002580a18009605b60025836f82a1a002300970008c0004002308350008c20dc002309a10008c000c002300070008c003400230c970008c002400230a070008c1c8c00230ab30008c1e34002308150008c291c002307410008c0014002301230008c054c00230bad0008c21bc0023012f0008c0044004b001b0012c0b1c004b02c30012c0afc004b04c30012c134c004b09bf0012c00f4004b0a4f0012c02c4004b00250014c0c8400530b5d0014c0fc4005303db0014c03ac005307e301ec40096000a0025800080096106e0025841a80096012e002580038009615660025864b800960006002583c68009613420025840a80096148e0025800480096140e00258006800960246002584378009602a6002585d680096025e00258008800960036002581638009605860025815f8009609a6002584df8009609860025801e80096149e00258030800960e46002583a080096105e00258188800960f260025809f80096113e0025817780096004a00298014800ae0aee002b8043800ae07ae002b8390800ae1656002b83e1800ae0956002b81ea800ae0e36002b820a828f2005300050014c0004005308370014c20d4005300970014c001c00530ab30014c325c005300030014c1e34005309a10014c205400530a470014c002400530a070014c0034005301230014c21bc005301530014c2eb40053012f0014c00440053001b0014c0b1c005302c30014c0afc005304d30014c26fc005304c30014c00f400530a4f0014c02c40053071f0014c1e4c005302db0014c1b7c005300eb0014c250c005303d90014c24b40053071b025c40096058e0025816180096057e0025826180096007a0025852780096016200258012800a6049a00298417800a60622002981fe800a60e26002983c9800a605b20029829a800a60aee00298338800a60c1a0029852b800a602b200298057800a60152002981ed800a605c60029802c800a601fa032e800dc1c8c00370ab3000dc1e4c003709a1000dc20dc00370835000dc228c00370893000dc25bc003709c1000dc310c00370321000dc0fc4003702d9000dc0b6c003706df000dc253c00370d0d000dc27c40037008d000dc02240037000b000dc02c400370051000dc0afc1561) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d9000cc1f74003309bf000cc138c0033087d000cc10a4003309a5000cc22a4003308d7000cc0b1c003302c3000cc306400330c25000cc31dc00330099053940026001a) (ReplayFast.packedGroup 0 0x96029e0025804580096150a02b4800cc00040033))))
def a22 : List (Nat × Nat) := [(0,0x1e00e4), (1,0xe0465c2aa04781e00e0058027012206102a008003e004), (2,0x55407e03c01c00b004f0270122070), (3,0xbf00ff04e824406202f), (4,0xaa80ff07802780e0010), (6,0xaa80ff07802780e0031), (8,0x7f83e41ca0b7), (12,0x15501e007d03c81c00c2030010007c03a011), (13,0x1970aa8100078034014009e04e02440bc05c01800b4032004), (18,0x55406c81840bc05c02800dc06002f010007c022004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1707 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1707 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1707 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1707 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1707 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1707 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1707 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1707 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1707 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1707 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1707 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1707 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1707 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1707 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1707 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1707 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1707 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1707 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1707 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1707 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1707 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1707 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1707 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1707 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1707 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1707 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1707 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1707 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1707 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1707 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1707 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1707 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1707 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1707 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1707 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1707 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1707 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1707 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1707 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1707 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1707 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1707 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1707 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1707 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1707 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1707 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1707 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1707 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1707 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1707 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1707 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1707 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1707 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1707 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1707 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1707 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1707 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 8, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1707 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3656) : outRef i%2≠0 → outRef i/2<1707 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
  · by_cases he0_14 : i<896
    · by_cases he0_7 : i<448
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := routePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := routePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := routePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_10 : i<640
        · by_cases he7_8 : i<512
          · have h := routePg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_25 : i<1600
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
  · by_cases he29_43 : i<2752
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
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
    · by_cases he43_50 : i<3200
      · by_cases he43_46 : i<2944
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
      · by_cases he50_54 : i<3456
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
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3656 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3656 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3656 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3656 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3656 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3656 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3656 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3656 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3656 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3656 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3656 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3656 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3656 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3656 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3656 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3656 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3656 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3656 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3656 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3656 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3656 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3656 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3656 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3656 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3656 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3656 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 43, newAt (1664+i.val)<3656 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1707) : newAt i<3656 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
