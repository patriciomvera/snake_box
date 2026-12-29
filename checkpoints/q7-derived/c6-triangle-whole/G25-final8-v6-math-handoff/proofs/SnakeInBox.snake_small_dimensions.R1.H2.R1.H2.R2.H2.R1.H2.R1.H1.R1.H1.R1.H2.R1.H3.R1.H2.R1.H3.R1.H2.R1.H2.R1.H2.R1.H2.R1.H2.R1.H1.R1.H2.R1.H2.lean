import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2fa8be42f605be16fcbe92f8cbd71858155055015318546142f88bd617000c617040c503105bd030c5bc03085bb0b3c2ec0ff03082fa0be12f5423a0eb8be02f504a90520147115c1462f4c3aa04803b00eac3a90ea00bc0604182060013104bc12e047811b048411d04700b102bc0ae else (if page < 2 then 0x1c1c7eb212c64d19306073030c0b3024c062ffcbfa2fdcbf22facbe52f707f320004b81ed44b71ec87f410e844110e479c10f443c1f9cbfe2f6c50d145c68714245191a2c50a1bc05151a14bfd2fc4bda1cf460f116c45a2ff0bf62fc0bd91bf039b0e843b10cf834617dcbf92fd4bef else 0x2be4adf2e10b832f18b7f1ca4a511b7c6e326b899725509532810a502638a1025cca01284894e253494c261898525d097020a882c20b4875304cc123040c0d3028c083014c022fecbf82fd0bec2f9cbdf3044c0f301cc0430048011d147fc1d2c7fd2144c0e300cc002f98bdd1c4c867)) else (if page < 4 then 0xf1428509d826a09a426809982650990263097025a0964254093824d092c24a223488121e087621a0853214884d20087fe1fd47ec1eec7a71e8077f1de86be1ad46a5194061c18285c616b458814a04ba11804470edc3950d841860560125032409d2d68b5b2eccb3e2ebcb1f2f2caf6 else (if page < 5 then 0x1c647181c5c6d51b506d119c467019bc66e19b066b19a8669199466419886611974656195465318ec63918e063518d063318c863118b862d18ac62a1890623188861f17b45ea17a45e817905e3177c5de17745dc17505cb17285c813844de136c4d9130c469119c3d40f283c90f1c3c6 else 0x2854bae27f8b242abca02261c955253c94a251c948244090e218c85d186c7a6186884a1e9477e12bc64912b473312b864610e060310b46ed10d45ff0e503930e487120e446bb1ae86b916a438f052c14a04c00be02c0c3630ccc2d21a885e206c818205c7ab1ea07921c8071f1c7871a))) else (if page < 9 then (if page < 7 then 0x1c446ae1fbc5ba20186e919dc64017c08551cb838e21888291f2c7e60fa8236212483b1fe07f71f547d41eb484f21380231e5087121d08842200c3530c8c2e30a0c273098c233088c213080c1f3078c1d306cc173058c15305000c1ce8b5f156c544155c7652f48ae92e34aea2e30b8a else (if page < 8 then 0x15607bc16645a0041410405f00d2034c7661da41ce0754211084020f037c15f03d016b25a496329d40f52da0b4b1ffcb6a2deca1904247ee26ecb9705ec96e256cb162c50b472724aef269489605c064f30c00b8167c27e1d6444f182444e30ac9be002c4121d44c2900083671ef8757 else 0x1f287f007e0746196065919045f11ba86781cbc7951eb864217c87f91cc06eb19e43c1173c7f6287ca691f247cd17d06111b6c0b716600881c305b911584552d280b41af0091254860605e4acf299893d25fc94025ec93a2318b9e14f416e0ecc0b3050016f044071020147561d48215)) else (if page < 11 then (if page < 10 then 0x97c26c09443cf11c83c228e036600bc41e14f01510ebc4a707b8171182c38903301d3041813d16986481ca08b3036c0fd021c14320d47b92af811630b00d81d5464704285c2044428d10dc828044c11219383742010c2f26306f21a34033045016c20d037912980351f18a2630c4339 else 0x12a89810cd06361b8012904c808b0a383eb13b848f162858b12f08b50cc486103d80e10a505fb12c870a10005b20e7470e0acc0b9187417a171c98d20dc9830628540034441a16d838d020c161033453f03ec2610bb82d304f00de1d2842a1d0899402fc7ea17e810c025c9511bf887c) else (if page < 12 then 0x4cc1d81a3042f05883f502a41751b704ab1114385168859b0ce043f1ed064a02d83fe1c0c70021cc4e7205804b01603330e602ef1ad03531acc173051461017f40bb09b857a161457e120c7ed24d8937223c17e1d6c5c403642170374a3f16b83900e189a402c858415f06fa2ca049a else 0x1c8c49d0b4459420801cc1ab445f257c1b310181d0056c2f115e0b432b38bca2c8cabc2b0485c216cb9b2eec5a70230c341668b40141c12c28f86510ec86e2091821425a09a91c2cc2a18600280d901ea01a801016d47b307886b61a4019d06b41a6066031713dc19b03682df1cd40a7)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xa84516290441916d06ec219813e1d0c4b910089f72d8449925089a71814551268404a006018e2b249611838a6c1aac45c1014141005c14927f010f252c01a03885871adc989206807f1c0812604200ba062cb3d2e005a12aacaca180010b00d00571d786de0e9029d1dc8778218099f else (if page < 15 then 0x8468815e48a215dc8c81fc42fa048888c20c888b29848850ff48310e70b3213ec3ed1cf8a3718085271948219040809406a064b157474e1d9c32504e431302a037a209403710846ff11506ef071813f0e1001506e00e41d3c8cd2ce08a105f40c00b603ff1cfc14e0a4c96b1c902d5 else 0x289c23d08dcbd02d30aa22488b882a8cb6c29a89ee2c80b1d2c78b4e2f3c9c12df00821f5c97624282342e182381a88afd2cbcb0f2a5879d2c2ca9b2748a3b270ca322a14a832774a7b2a2490f2b74ade2bfcb302d48b812444af42bd4a952a502601880169127c812062005c228c387)) else (if page < 18 then (if page < 17 then 0x2c0090729788452accb6311c03bf23748af24346f114c4a071c246a32b4099e20e0a9a21604921d30bbc22b444a112c2f30254964024841f2a608b01cdc9ff2df4a8c26dc8692dcc1561e8477b1e880c8026c9171df083c1e8c6a01a849562dd47b62dd0aa91ec03582dacaa6020408d else 0x75056d15c49ac14a47e4079c6862564a29288893321109091f0c7c105d85601f78843028493221bc54d03804182de42d40d7c0a30af479015acacb23cc2c500f442516bc89a154c0e50f0c3b811cc68e1e440551d882ce1e3ca86237c13b0a6c3110d0003a20e873807e492e24bc950) else (if page < 19 then 0x12703602770a4b162415001dc3442c84857205484809547e21ceca081760c2411488e4140895a274468a155495e1cf0ab926c42212a40b1b10987c2150875f28288470b806f323d890c091cb1c0288b9f241007827e456c259ca6528b00741f8c7df0c549a82edc8c714c88592de8aae else 0x297c46c22b877700e41181b8487b1ce46e70464053060c7211c8899b031c7082e144421f847e516949d92450b0c12288a426d83cd26d03cb2b848cf20e47752e4411500f09df25708c1238846114c02410924b5524b083e1f108e1238c99d227c97809208fe2c3844d07781e10210399))) else (if page < 23 then (if page < 21 then 0x870076025806415a84f907dc4960eb42e1153c2e90bac2ea008002c08ac06723e8a3602600791d747611a787051be48ab23ec07e23606e62090b2e1db401d23a043e0780224080c5641bb8063161801e1744921230c8c50b988d90a4006f0d747da23541ca10802001b106da1c98a4c else (if page < 22 then 0x29e467c152855e06e431a0d8c31615244280fd0b1a023c21f151c4f40c601bc0c1c53e15508e90c149080c803281d8c8cc0c9c1ac06eca480cb043102400610b585700ba01fc0ef08d7228073607007870b302aa06908d422a4a7d23f03f81b0852b23c890007d09911f0049b0824218 else 0x1bd02f00b8c1eb28c42a600488cb0200b29226432f1a3c8a80c0440e00705390b9489c0fd85d501b80540b1864502141c408d40ec1aa455204d820a1cd033b064c3120ca454110282cd0e8805001042e2019420208f08a507148db102488927988e523e08ac159c52f15844b60b6452e)) else (if page < 25 then (if page < 24 then 0x20bc54814b02ed22e853716788b9109031907f42730d206d70d2c06b23c42bc09c42b81b7472d0f94354244c8ca21508d322fc6d61a0868008cca3424146920d408b70ce88c9190c22708a022c2a5c69b144c7680f6494928b80862458a2514306970f6027d09ec4ac0f78b0d06c88fd else 0x1a6432d21ac8de1b048ce09f022a0bf402a0bf834d06c02a8064831f2a4ca2314d00730a9482e06442dd28588c215d87412ae89d42a4875a146c4fe15989e00c842ff06402e7081402415d056919d01aa1ab08bb21f4919111850813e01d60c0002b018856212841d214e02ac22f091d) else (if page < 26 then 0x2bc067f2220ad300fc67e0d4885a2f381c701e818708c431b0b2005a075c39e145049106849fa10ac4f0225479b143c4ca144451014101fb14d422213c442215a04bb2700563229c9e514149ef13c80ac1b6438007d44011c9410e0f5c4750a801740cb830c070c2f606685650d30044 else 0x30dc56e0f681f310cc427107400019103d608bc60c1a90ad8239c5462300432201c69a0aa40520bec2f9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x11f81cc2910774151834a16d0a4409843410a34789119c7810594a4416cc28521381e3217c2a91a8c286045c46e1188a441e2823f048828e291021200ec607084c1960d6c22f0930a441d1434311d436d291021c0fc8a441d882450dc84a008d0a44120043711540010f486a40de06a2 else (if page < 2 then 0x5e0a4409b8a440d4c76d2910a441174740089c4650d90a442910a442910a441250a4429106cb291055b2910a44291046b093461a109c2230900a442910a44291021b09cc2202910a441198311087847312d828a0aec47f1520a4400bc3560d00a4408cc3680844a4412b875311f0244 else 0x2910a4412d4a442550a442910a442910a44171ca442910a44291046c2910a442910a44151c4992910a4417284b72910a442910a442910a442910a4429107212910a442910a441d747612910a442910a4415f0a4429106200344a44092c7692910a442910a441d0861516f8a4411a832a)) else (if page < 4 then 0x2910a442910a44117ca442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a4429108402910a442910a44291005a2910a442910a442910a442910a440d5ca442910a442910a442910a442910a442910a442910a442910a442910a442910a442910953 else (if page < 5 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44291049b2910a442910a442910354 else 0x2910a442910a442910a442910a442910a442910a442910a442910a4429104762910a4429104292910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44))) else (if page < 9 then (if page < 7 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else (if page < 8 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a4429104592910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a44291047a2910a442910a442910a442910a442910a442910a442910a442910a4414e0a442910a442910a442910a442910a442910a442910a442910a442910a442910a4415f4a442910a442910a442910a44)) else (if page < 11 then (if page < 10 then 0x2910a442910a442910a442910a442910a442910a441178a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a440c7ca442910a442910a442910a442910a442910a442910a442910a4429105722910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44) else (if page < 12 then 0x2910a442910a442910a442910a442910a442910a442910a442910a4405eca442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else (if page < 15 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44)) else (if page < 18 then (if page < 17 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44) else (if page < 19 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44))) else (if page < 23 then (if page < 21 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else (if page < 22 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44)) else (if page < 25 then (if page < 24 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44) else (if page < 26 then 0x2910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44 else 0xa442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a442910a44)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12f08ecbc2332f088fe02f015809ff01880bc04f2d08ecb42332d088ed01880b4057ac05e02b005f602f015802f580b405600bd602f01680afb01780b40572908cca4223f80dc05e027ce02f013801f380dc05e027dc05e027003e7014809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f08084032011c202100e80470808403a019c202100f80463e11d8f84663e111fc03e017007fe01f00d805e3a1198e84470817404201db601f00d802fb00f806c017d807c03a01bf807403600b8c8446c808403201784032017004fe03700f805eb80dc032017ae01f00c805f700f806402ff00c805c00f880b402200d9a02d0088036d00e804401b6807401a00bb402200d005f402200d005e20290088026100c804401324052019004c900c80440134806402200992029004801e900c802400f48044012007,0xa1109fb09e509cf09a20975095f09490933090508d708aa087c084e0821080b07f507c8079a076c073f071106e306b60688065b062e060005d205a405760560054a0534050704da04c404ae04800452042503f803cc03b60388035b032e030002d202a50279024c021e01f101c40197016b013e011100e300b50088005a002d0000) else (if page < 2 then (0xfe07903b80dff81e40ee057fe07903b819fe81b409a02dda06b02680b74819c092029b0853ec214db08526c213bb084bec212db084a6c211fb08476c2119b08446040c205d02cc081f40c205dfa06102e8077e81840ba04dc205d02d8077081740b604d8103c81840b3e40b204900cf90308164033840b204900cf90308164093e40b205700ce102c815c033e40c205902bd3c25f49088ff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e01ffc076037017cec25f3b08fcec223fc0f603f01dce817407a01f00f00760320157b01d80ac037f80ec05601b9b84be6e1299b847e6e111fe07701f80de6c0b601f00e006e032013005a6c0b603b00f8070037019005bf01b809c02f880bc052011c405e02d008e202f01680a65e12d9784a65e11f,0x9f409c60998096a093c090e08e008ca08b4089e08880872085c08460830081a080407ee07bf079007620734070606d806a9067b064d061f05f105c3059505670551053b050d04df04b104840456042803fb03cd03a00373035d034703310303029f02710244022e0218020201ec01be015a00f600c9009c006f0042002c00160000) else (0x3c41da0eb056f883a41920a9f907883a4193e20e90738327e41e20e9073fc83641ae0c9fa05f02f01760b205500eafc1760b304ddf02e016e0b2053025806dec0be05c02dc16409601b5682ac14a08deb05d82ac117ce0a9053821edc1520a7043d08274136095db05d827c1373e09d04d822f6414209904bd0826412e089a104c825c12bae0b704f825edc13e097043eb826412e087b704c825c10f9a09d046822eb413a08d045e482a4132089c905482441130207d03c8186040fe079030c081fc0fa0618103f81f40f37f0bedfc2f37f0b0dfc29f7f0a4dfc2777f09bdfc25f7f096dfc2537f08fdfc23b7f08cdfc2237d0bcdf42c37d09ddf426f7d097fd03d81b40bbfc0f605b01dff03d81ac0b7fc0fa07b01dff03e81ec0b7fc0fa07b035de42c37909bde425f7908cde4223e40ee05901cc081fc0f2077,0x9d609a709780949091a08eb08bc0866083707e1078b075c072d06fe06cf06a006710642061305e405b505860557052804f904ca049b046c043d040e03df03b00381036b0355033f0329031302fd02e702d102bb02a5028f02790263024d02370221020b01f501df01b101830155012700f900cb00b5009f00890073005d002f0000))) else (if page < 4 then (0x2a013c0980140078031f80e004801f00c0010ba057024007402e0087f027812007e00f0043f013c09003e0078021f009e04801e003c010e004f02400c001e0085d027812003a00f0042b813c09001700780215809e04800b003c010fe04e02400fc01c00870027012006000e0042e813809001d00700213c09c0480078038010fe04c02400fc0180087c026012007800c0042e813009001d00600215c09804800b8030010808207f40fbf607bf903cfb81dfb40dbd606be9034ee81776c0b7b2059d702be681372c09792049c7023df80fecc06762031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463401b1600b89004c3801e1400bf60eb06d82eff41f60db05dfc83dc1d20d9f907b835c16ff20f7073835fc41da0e9058c041e20ed074f883b419a0ad,0x9ba0971092808df0896084d080407bb0772072906e00697064e060505bc0573052a04e104980482046d04580443042e0419040403ef03da03c503b0039b03860371035c03470332031d030802f302de02c902b4029f028a02750260024b02360221020c01f701e201cd01b801a3018e0179014a011b00ec00bd008e005f002f0000) else (if page < 5 then (0x1f80e005d01f00c003af807002e80f006001d7002e80e606001d7f03f016c07e03e00dbf81f00b603f01e006dfc0e005b01f80c0036fe07e02b80fc07c0177f03e015c07e03c00bbf01f00ae03e01e005dfc0ae03f01cc05dfc0e005701f80c002efc07002b80f80600177c038015c07803000bb8015c07303000bbf01980ae03e013005df00cc05701e009802efc06402b80f80480177c032015c07802400bb801740ae03000e805dfc0b605701f806c02ee005b02b80c00360175d02d815c03a01b00bbf81f80ac03f01f0059fc0f805601f80f002cfc07c02b00f80780167f038015807e03000b3f01c00ac03e0180059f00e005601e00c002cfe06602b00fc04c0167f032015807e02400b3f81740ac03f00e8059c00ba056018007402cfe05b02b00fc0360167e02d815807c01b00b3f815c0ac03f00b8059f80ae05601f005c02cf805702b00f002e0165d02b815803a01700b3f81f80a803f01f0051fc0e005401f80c0028fc07002a00f80600147c038015007803000a3f81740a803f00e8051c00ba0540180074028fe05b02a00fc0360147e02d815007c01b00a3e016c0a803c00d8051c00b6054018006c028fe05702a00fc02e0147f02b015007e01600a3f01580a803e00b0051740ac05400e8058028e006402780c004800f7e02e813c07c01d007bf816c09e03f00d803d980b604f013006c01eba054027807402800f70027813806000f0072e813c09c01d0078039740ae04c00e805c018fe04f02600fc01e00c66027813004c00f0062e813c09801d00780315809e04c00b003c018,0x121911d01187114b110210b9107010270fde0f950f590f100ec70e7e0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x6c835c12fb60d7f405e02e01640a404a5d82dc1675a0a9052ce826412b9608d045e3829c10f4e097043d3823c10f8e089043c5821e2c10b0e085fa07903af7039fb03580afd81ac097b40d602bee069033fb02d812fb815c08ff407a01dfa03d016fa02d00efd01e80efd01d8077d01d80b7c80e4033e4072029e4052019f203901bf203700cf2037014f500afa015e402be80e7300afa033e4067d80dc067680a404bd00c80565806c0175806c017b006802e700b801e7004801fb51d5fa01cb7761b67f81f80f803f01f00f1fc0fc03f01f00e7fc0fc07001f80f8060fe07c03800fc0780307e03e01c007c03c0183f81f00cc03f01e0099f80e006601f00c004cfe07c03200fc0780247f03f017407e03e00ebf81f00ba03f01e0075fc0ba03f01cc075fc0e005d01f80c003a,0x96f094d093808ef08cd08ab0889086708450823080107df07ca07b507a0077f076b074a0729070806e706c606a50684066306430622060205e205c105a00580055f053f051f050b04f804e504d204bf04ac049904790459043a041903f903da03ba039a0382036a0352030902cd0284023b01f201a90160011700ce008500490000)))) else (if page < 9 then (if page < 7 then (0x74037705c00e3761a682c00611688620d802c69c325053009a4c116c1bc05ec6c5f905b00db1b17e415c02ebf45d105600b2fd174415002898449907701bb2f18d417403abf05a609400a4c307a01d3811bb41c0060db46af06b03500ac054db06c306b015ad415fc130018b4811c00ee58717073019b961c0c1c8064e046d906d016b761b0c1b405adb46b106a01536c1abc1a8054d606870660133ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1dac1fc07eed60fc03e7683a0f3e38bf0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bffe43cbdd869fa60c972417ed54043021000c004bf02000fe07d037017807c03b8003f41f40f906e02eec008003081780b80500104001fc0f407603081780b005001f0082c006102f01700b00500105f80fe07a03b01b80bc03efd07c83d7ac1960abfb075832fb41d60abed075832f741b60cb,0xb470b160ae50ab30a820a500a1e09ec09ba09880956092408f308ce089c0850081e07ec07c8079607640732070006ce069c066a0638060605c7059505560531050c04e704cf04b7049f0487046f0457043f0427040f03f703df03c703af0397038003690352033b02fc0298024e01f7017a012300cc00aa00880066004400220000) else (if page < 8 then (0x16004001840bc0580280082c008003081780b80580284a00d003801800a404c0249601b007803001680a80492803400e006002901200225003801800a404c0240045300d805c028013409400c88014004001100700300111002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a5c06e01f00bc0540260074b80dc03001780a804c00e9700f806002f015009801d1002800c0040011007002220050018008002200e0064600b003801000640280088e00f004001d00d0050019e20c905c02b4152088b805002741320960447f02fc1740b6057027a30058010006402c0088003f41e80ec06e02f2000f907b03d01d00b8be02000fa07a0360172000fd07d03d01d80bcf807003641ac0d40647003641ac0d406402625006801800a404c008bc02000f20760340163b81600af055029811d0007883b81d80e80684b00d803001680a8019d00d8068032418c088d0058028012208e0444001e20ee07603401610007883b81d00d00584001f20f40740360171c00a104f0270130090fc07683a81c80cc0567602f01600ad05202333015809004682281091c01d807c03a01900675638181f40da066016f40381cb807c03701800bc054011003cb009a03c01800b4054024b604800d80210007f03e81b80d805e02d813407d3a05d01e807c03b015006bab1c0c1c807903501a40533a05d00f8076039015006b811ac7b817c0b005782a811d5500140060024001e40ec06102f014006e01f00cdf010007d03a01b00b803cdd86afe405a02b015004401200500180093f03901680ac0540094301f983400a1e50e8417803c,0x134d12f6129f124811f1119a114310ec1095103e0fe70f900f390ee20e8b0e340ddd0d860d2f0cd80c810c380bef0ba60b5c0b120ac80a7e0a3409eb09a20958090e08c5087b083107e8079f0755070b06c10678062f05e6059d0553050704ef048b043404050395033e02e5028e0276022d01fb018b0134011c00ad006300310000) else (0x1ac40b405602a70235781e40c205a02cc780c205b01f00ec04001f0075f010007f03e81b00b803bbf20b605700d805d8d816c0ae01b00bae982b005974c150028bf60b601b5fb05700bb1b82e807597c190048d120cc0265f805600b2fc02a0051b6c1b405acb80ba01d63405b00db1a02b805d5fc13809800e0062fd02b015002c0146d907003680c005af8070036c1b20988003f41e80db05d8277811abc0b405602a702357835c0b405496013407802f01680a80536105d02000fa07a02e00f807602abe05c02c815c0a8053825810c0369401a00ce030014804400f2802480e006002901300923803c0100074034011002de010007903b01d0092038bf81d80dc068033811804d7f03d01780b805b025006ac207a02f01700b604a00d7e83e41ec0f107402e23005800f8064022007be02000fa07a02e00ce3802d0100074034005b705802a4148099043de00fa07903081240532c01d80bc05a02900678839c16e0ad054f8833415a0a904ef302b81500a70437502b81580ab0457302d815c0a70436d027813809b0456b02d813c0970436a02701300950427e03e01ea0e406a4001e40ec07403081780b005001c0082000fa06102f014004001d00a0032f008003c81d00ae03800bc6006e02000c80500220078e017007802000e80500171c03e818404001d00a00329006802c01400920460045e010007903b01d00b0038bf02000fe07a03b01b80bd7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00e,0x1165113310e71083102c0fed0fae0f890f640f3f0f1a0ef50ed00eab0e860e610e3c0e170df20dcd0d8e0d4f0d100cd40c8a0c4b0c0c0bb50b440ad40a7d0a2609cf0978092108ca0873082a07e00796074c070306b9066f063305f705bb057f0543050704cb048f045303d60366030f02b80261020a01b3015c010500ae00570000))) else (if page < 11 then (if page < 10 then (0xba409c048007002174813c09000f0042e902601200180085d204f026003c018ba409e04e007803974813809800e0063c41920ad0548266fc07f03e81e40e406e03301900bc05401f0088025ac4aa811e06a01780a803e010007c03a00e0027f03e81e80f206102f017007802000cc001e40e806803081780b005001c00827412c03d00f807603001680900176004001f40c2057010007402f6004001f40c205e02c008003b1e02f00f807602000f807401d0007d03081780a001d00c8032fe08003e81e80d803001680aa000fa07402d80ec04001d00a4400a002000e804401c00b0044780bc03b010007c02c00e9401e409203001480900112c01d80c005a024008802e5807d03580ec06002d0125f010007d03c81ac07602ddb05f02f01760b205500eb701980bc056028013a09404802137014007c030017809804001100700223006102a80e004001900446007002000c80580220058e00ec05a02000e8064017ac40d40660326b103e81b40cc04dc705702a014f5500520190050027ab9ac6800e006002000c80580280110070022f807d03d01d00d806101e5f00fe07d030813407602dbf45d109402b015003701800980118d8ba20ae05400dc04f55004e00d0050026bf02400217803f81f40f206101b80675883800c15500520110050026aa006402200a004f4037681f40da066016d54009df810007f03981b80bdcf8ddb760ad050027412808bbf02000fe06e0358178076037bf02000fe07d037017807602feac7032aa04b80dc06401f00c005e0290070012aa012402200a004c001840bc05002680f004001d00a0033b51abc0d40660324001840bc05802800e004001900b0052c008003f81840b60580100077ab1c0caa812e037019007c03001780b401c004d5e0e003001680ac054db06682ec14009d04cf6a381ca00d004901800a404c011,0x153c14fd14be147f1440140113c2138612e1124711cb114e10dd107910150fb10f4e0eea0e870e230dcc0d750d1e0cc70c700c1a0baa0b2e0ad70a800a2909f709b80989094a093208b6085f080807950749070a06e5068e0669062a05eb059f0587053d052504dc04780414037a033b02be027f0202019e010400b8006f00570000) else (0x1748130090030808403bda0b105702ac1152c03600f005a02a01200478017e0b10560180059ec0be05b829812c036aa811101f00f006e02f01680a802200a9d02e807c03c01d80c801a00b9600f005e02d015004400b740120010ba009800c5d004f007ae80270039740b4e022ba45a90115d22d3827804401ee806402e01600ad0548260120084ba009c04c0084023ac40e71803c818404001900b0022f00f807002000f806402c0140070022000c205e02480e0032014008cb00fa06b01780b40537c04001f40e806c0268076000fa07a03c81d80d806801e00e2000c205e028013405a01d00ccd816c07601f00ec0700370134d816c07601f00dc04c016bc02000fa07903401600710006102f013407801d00c80463005801c0080032014003e5c05d02b815802b9601b007803001680a40198d016c0ae054009f6c19a0bc050027412808beac70307303900cc064dc06602f01580a004a024011a08bfa05002680c004001d00a004401d0007d03a01840bc05b02800ec041a0060029013008002200e0060022000f206102f01400920290100066000f207603701a00ce058023009ae80fa06e01d80dc05e02d0148053801800a404c02000e804401c005dc03e01d80c005e02d012003801940076030016809002200e0058023f81f40c205e02a81400760209781600600290130080032008ac054027812002500f00425806c01800b404801d008ca006e02f01680a40320119600f005e02d01200440171002800b40400110070022f808003f81f40e806c01dca00ce04901800a4048019be02000fa074030816c077d60cd05802b414808b8c015c09202000c801ef007f03c81a00c20579401a006e02f01680a65003701780b40520089600c005a02a00e8016dc1520a004e826410f7803f81f40f204901bf3f07f03f00fc07c,0x14e114951459140213b9137012f0128c1235121011eb11c611a1117c1157111810a8106910510ffa0f7e0f1b0ed10e7a0e0a0da70d430cec0c950c320bdb0b9c0b450b060ab00a6409f40985091508a6083607c6075606e80679060a05a8054404ee0497044003e90392033b02e4028d024401fa01b00166011c00d20089003f0000)) else (if page < 12 then (0x14007603000e806402200e005de02e00f807601f00e806401dfc0fa07903701780b803b017fd03c81840bc05002680b4033b807c03b01780b405200e0067d02d80f807602a010007403355023803b00e80680320110034001840b605001e007c03a00cbe05b82c815209904380da5806c02680c005a02900ede010007903b01d00c20198e01f40c202000e80680292c03e81ac06002f01680925007903380c005e0290124b00fa04d01800b4048011d5e0e003c81680b2019be02000fa06b02d8136f807d03c818409a02d9401a005e029008801e3006102480a403a019bc01fc0fa07902c00def007d03c81840ae037e7e0fe07c01f80f1d041f009e03c007b5783800e6060aa81100420140092030017808003a011002756381955025c06e03200f805e02900880125007902480c0052024008c001e40ec06102f014004001900b63409602b815803b018009003a011c680ae05402400638d015c0a80188046fc02b0150090018c001840bc05c028008003a01a0064e817403e01d80c805a01a005ce817407f03e80f80760320155e025008003c819c06e030014c600c2049010006402c007ba409e04c02400c20210085d004f02400c2021ba009e04c024004374013809803080878013806a03301900c001cdb60da02bd6824411a086cd056823410d140860425702b013809002680b802000dd6217e06a02000fe07903701900bc05401f5e0100079033816004f600a0038018008003201400880380112e03700f805e02a014803a2005001780a40400110070022000f907a03c4192099bf45d105602a004b74813c09c04c007802b1c02680ec04001f00e8053c41d60bc05802b414808ca003701680a402200e006001ee902781380980480086e902781380980308086000fe07903a01b80d005e01f00de000fe07c83d01d00e605c02db2e04e817407301f00f003e01d,0x1569150714a5144313e1137f131d12b7125411fe11a7115010f910a2104b0ff40fa80f5e0f140eca0e800e360dec0dad0d6e0d3c0caf0c220bcb0b5b0ae80aa90a6a0a2b09bb095708f3088f083807df07a00761072206cc06a706780649062705c4053704ed0471041a03b6036c032d02e1028a023401d20186013a00ca00660000) else (0x5f02f01760b2056827411603ab001840bc058028013404001d9400dc05e0290120064023550047d041fc0e003f0182f017007602f010007c03a0140076362e884a016c0ae05602a00d0030ba009e04e016c037f00e006a03201700a004c82501110006102f013406001d008803b5884700c205901d80740331e03080f803e01a00b003a2002f014808003201100700323806102d80ec05a01d008dd204f0270120061010c001fa0f906f83501780b8f107202ec16e0ad054fc83c41d40e9ba05b02cfab1cb41ec0ee07503a01c80c605375039016e0a9053f5703976a3a081cb681ac0d4ea0730392e904b013809003601340780300168092aa04b00d803b01800b4022005ed073fd5e12807f03e00fc06a03200c005e0290127e83e41e20ed074039016f3a03e816c07c03b015007ee815f8aa811804f026012005801b802b681b20c904ce5e05d02d815c0330175d004f026006e017e705f02e016e0b204b00dae9027013009000a8042d80ec06e01f00e006e03201800bc04c00ee805802a414c088ec05802b415408ced60fe07e02000f207603701a00bc03e01c76a3a09abfb518d417406601780aff81c80dc06402480dc05e02d014804801c004bf02000fe07d03701900bc05401b808803e0128003f81f40dc05e01d80bc04001f00e803b811abcaa811e030815006e02f010007c0095500dc06801f00e005e02d0148038010004bc04d816c08003c81d00ae03e01b809bab1c0c2f80e404001f40cc06402d8137701840bc03701800bc05201f00c803af013605b02000fa07903380f806e032e806af0bf01fc0fa064030815007c02fdc05001f00dc05e029010006402200edc05001f00ec05e02d010007402200ec205e02680f807601f00e804401da00a0030014809003e019008803aaa044010805002480bc05a020008c001e40e806102e015c06e02000fe802800c0052024010006402200ee005a029013008003a0110070022aa05840bc03e01d807c03a011fe07d03c81b80bc04d01f00eeaa04b00d803b01800b4018006,0x17631700169c1645162d15ee157f150c14cd145d13fa13a1134a12e6128f124311ec11a31174115210df10a3108b1066104410220fa20f3c0f240e970e410dea0d6a0d3b0cef0cb00c5a0c0e0b840b480b0c0a7f0a5a0a0e097808e0085607c9073c06be063e05c2054404c4044803cc035d02ee027b020b019c012e00c800660000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x11c01e00b403a01a00c80466c0b603c815c07603700fc001fa0f907b03ac19a0998003c812406002901000666c0b603f81e40760370134001f20e806b82f816e0368403f81f40f607903bcb007602d01480440177c03e81e40c205b01ddf00fa07a03c818403b1c030813405a01d00cfc835c14009f04c8253f41f20f107482eff81f40c203b00f80776013e09d04c822010ffa0f105802b414808cbc02000f20760308124053ac42c00f804001fc0c205e02801340410007e83c419a0a004e8232bf04b025011c01e00e006002f01680a404001d0088012fd1744aa811d05602a0070030010006402800a0025d02aa047007c03b01c008003e01d00c804401df00eb0748320151b40d406482dc1320940446b02e884b01980ac05400f006002afd07c83c419a09dc6c5d109402d815c0ac0540124061ac42f80e004001f40f205602a00f0037ac42380e002b015007601d00cf6030016809004001d00c802efd1744aa812808c02b0150038018008003201400500125803c01800b404801b005ee033415a0a004e82531b17442500ae05602a006e03000454828013e09904a021ebf00dc03e0170050013701a007c03001780a404c00e0045d004f02701300219d02e80da06b01f00f0076032de05b828013e09d047022fa083e01c007803055409d02e813e09d04d821007c03c01d80c805e004ed617807f03e010007402c00defc02a0130090004cbc16c07601f00dc06002901300223005801c009c032014003d001800a404c02000c805402200e8003f41f20d806b82de000f9073835c193d58e5a12c07e83c41da03c01800bc05a024f1075039016e0b00548293c41dc0e706803301600ac054de010007f03c819406e029bf45d109402b01500380180098011da8d5e55409701b80c803e01800bc05a00e00276a357974025c06f033019007c03701780a4022004e7e6af0bf03f81f80f803c01b80c806102a00faf81700b705902b815009604780db2e04d81740b605702a0070016ba011804e026007002900b00471a02d813c07f01fe5c05d02d813c03feac6af039fc83501780b7050027413208c,0x183117da1783172c16d6167f162815df1595154b150114b7146e143213ea13a1135813011281122a117610cf10350ff90fa30f300ef40e810e010d9b0d3a0c860c2f0be60b730b2a0ade0a6f0a3009cc097609370890082a07eb077a072306b4066a062d05a0054a04e70490041d038302dc024201d2016c010600c7008800630000) else (if page < 15 then (0x57e2aa04d816c03e01b80c805201f00500135885f810007f03701900bc05401b80bee80270120061010ef03501920ad050027c13a0990470212e80260120061010fe03e01c80d405d82dc15a0a904e0260109ac41f006102d0166e802e813809001d80bc05a02000f8046e902601200490148027b583f81f80f8040f6b07f03f0102061d620fe07e03801030007e836c1760a004eeb107e038010207fc204901b80bc05a02900e8067b583f81f0081030db02000fe076037017807c037013005bf41f20f107703901a00bb05bdd004e026010007d03c81840bc03f010007eaa04600f206102d80fc05202000f806c0338d816c0ae03f80fc077ac0cba0f105b82b4152099bc02000fe07903a019c070029e006682f81700ae04e018003f3e03f00fc0740360176af2aa04b825812807f03e00fc06e032013406002f01680a401d74013809804001e40c205e02e00800111c01d80b404001f00e8016aa014007c03701800bc054029013008003a0110075f010007d03d018409a02dd6216007c02000f606102f0140041ac42f80fc07c02000fe07d03081700b205401e5f810808003f81f40f206e02f00fac008003c81840bc0490100046800ec06002f0168090040011005d54088018409a02f014808002355003a011006801a000f206102f014007002000c8058029cf81c80e003076a357955010007f03701900bc05401d80c005e00e0026b132e85801980c804001fc0c20540280080033c08d5e17804001e40e806102d015006f978ba213a05d02d815c0ac01f00f0035c0c2fc08003f81b80c805e01f00ec06f970bf012e05d02b00dc03e017804401d2c08e00c005a024010007402800b8003e81840bc0500100074034014aa812801b80c00520240088028009b00a004d01e00b4052020008803b0814009a03c01800740280110046b10be01fc0fa07a03c81840ac03cf107202dc15a0a904e8264109fa0f907883b81d00e406802df7815a09f04e826813208e04265e2e884b01740ae05602a00193605b00f806e032014806400f0006102f014009a01d00d0047f81840b603e01d80a803a019be02000fa07903581340772c01800bc05a02400e802e300790248080032014008f503a01c80b705802a4111f40be05e02ec16408b01d58010006102f0124032011,0x1a2f19a2192218e318661827179d175e16de16921653161415d5158b154c14ea14ab142e13cb133e12b11265120c11a8114510fb102d0fad0f560eaf0e580de50d4b0cda0c760c070ba10b620ae50ab309ff096508e5086507e5076506f40684061105a2053304c0045d03fa0397033102cd026a020801b1015a010300ad00570000) else (0x14209d04cde01f007fc02200f8083f41e30105f82e6e41620a1a5042f683341977a0b1050fe82f6f413be20b1048c041e20b1bf05c82c6fc17a0b1f905cc041f20f1ee06f03401940c6047668327400b740ab920c7044f203501980c80425380dc05e028012808c00edd066832ef008803ff81bc05fe20b1057dc82de000fd07883b819a0b08002f81600a0d2059024c0017c0bc05c02c2000be05e02e014142099048dc8266bc13e08fa104f8266fc16e09fbf057827e8413e091bf050827efc17609f89042f882c4153720a9bf05d82befc1760b7bd05df483641931a085f105882b6f415b0005e02e01600a0be05e02e01600a0bf409e016008403c010e005881c00c002e01655404001e40c205e028012406002f01000440196004001fc0c205b028008003bf80e003e01a80cc06403079028012405a02000c805002200eaa80be05b82c815208401b007c0320170027c83781a80cd04f827413208e0424001f40f204d016808003a014,0xb5d0b3b0b1b0afc0ad90ab60a940a7f0a5d0a3b0a260a1109ef09cc09aa098809730950090708f208e108cd08ab086f081807f607d607b50793077e0734070406e306a6066906470632061005ee05cc05aa058805660544052f050d04f804d604b4049f047d04680446043103f403b8036c03230289022501cf016000d300630000))) else (if page < 18 then (if page < 17 then (0xf907882f81780af8003c41d00d40580212f81700b004f8277570197a015a0a90534001fa0fa07a0334179980c804f027003c01ccc064027013001c00c6a02f813e09d0424f823c109e20e406a0344109fc0fa07902680ec06fac41a807d03c81840a804d01680832413a09904b5b80dfa01c5c0de02ff107203341760ad054ce826813208ceac70307201fc0de064f105f02f01700a0e8210103f01c80e1fc0fa03b01780b404001f00edd80efc41de0e4910478212000fe076017808003e01a8f01fc05e02000f806ac007f03e818403a0118e01f40c202000e80176013a09904447007802000e806800b6004001840bc0490100066000be05e02dc1415e08f0425f80fe076037016c07c03bf405d82dc148094cd064ef835013fbc0b704f826411d0107881f80f8078d7064831ed812c0176c09a04bce049023eb026812e4811c00f5400b2a085d2049023e9032d1025ef03380bf781ac05f920c7043f3832418fb40ba04dd9064831e020bf050e10288137081440230105f82f6020b9050c8016a005,0xc200be40b9a0b5e0b460b170acd0a840a3b09ff09dd09a1095908e608b708a20870082707f807ac0770073106cf06ba06980676062005d6058c0542051304c904720435041303bc0380036b0349030d02d002ae028d026c024b022a020901f501e001bf01ab0197017601550133011100f000ce00ab008a00690046002300120000) else (0x1abc23c0e006a015007c02000f805801d6004001840b80580104001780b801f8087f41d80db06803341196009602000c205e02680f006002d01480837601680ad1e03080f804001f00d003a7407d03580ec06e02fd004882381180888002c013a099cd04e826813397c10b97c0cb0007e83b01c80cc06402f0109ab80c2051d6065d0308146000c205502800f004001d00670232e858010007d03081780a0020d6065d02aeb032e819758197400bac0cba085ed60ec06e01f00f1ac42c008003c81840a804901044009a030016804401c008ba0090037014007c03701780a4040019d6065d0660322000c205e02480c005e019008eae028804757001757044005e02900f806402397c098048b002000c205e02a8083a01cc0b605702b4153c80be05782a410955022008402800c005a02000c8046aa00bc01e004e046af0b002000fa06102800800332803280e00600290136802c01400910460212c007f03e818409a020c203e018007c02c0110045d0050807003174814201e00e0062e8028403c01cbf01fc0fa06101d80bf57013009155029c11004201b80bc04d0180080022004bf02000fe07d037016c07dab8aa81100180080032011d6065d0260123e41ae0c905b827f2418e0bb05682741091002800c005a020008802e3c05e01f008003e016008d54088014005a02901000465c06e01f00dc05e029008d54008803c009d00dda07f0378193ab1c0c2fc08003f81f40c805e01f00ee3c05b01f00ec04001f0076482173410bdc0de068032812e087,0x1195111510cb108e10450fba0f950f3e0ef40eb80e880e590e410e290dc50da00d6e0d0b0c980c730c4e0c290c040bc50b5f0b080a880a5609f309ce09b6095d093808ee08a5086907f607c40751070706be0674061f05ed05ae057c0532050d0480042903d0039e0362031902c2026b021201bb0189014a00ca0073005e00490000)) else (if page < 19 then (0x3f81f40c205001d80bc04001ded46ed08082f016e0b003f01e00e0011d006482b413a091fe07e03681760b704d5d82dc1600218f016c06e02000f802f58955025c06e03200f806e03001780125c06e01f00c005e02a008f3831c17c0b805b82cb7684040f807803901c32e83800d406603073e035019ae9028412001e00e00438119740b4056bf02000fe07d03b00f8077b009d04c825b1b03c416202e0147163581976000fe07d037017807603700d7703501a00be050027c1092e03700f805e02a013007fc415e09104602235819741600a004c8246fc08003f81e40bc037017e5f0b001fc0fa06102a01400416e09f04c825011197c2fc08003f80f8077f20e705f02dc1640a6ee06b83401940b8050026412808e9701fc07c03001780a801d0007882f01520a0cbe10007c83c416197c2c008003f81840a002000ce5f0308147e81e80f206102f014009a03c0106b10bf03901a808003f81e40c805401f7b03781ae0c904c825b2f81a80cd1e03f80ec03e01d008eb032e81fc0fa07903700ec06f0007883901a80a90427c83c41d20d40660212e902e01600a104f805402197c2000fd07882c32f8017610353c41d80e80720350160084ed46af2aa04b80e406401f00ec06002f0027b835c14009904a65d0b0038010005e02a8082b41520a604473033415a0a904efe836c17609d04cf56381955025c06401f00bc05a02900265f02d015b2f8157581974aa811001800a4040011f106682b415208cfd07d03c41d80dce406a027413409904b0213e81e40c205e02680b4041ac420207e03865f0660322b01500a5,0x125211f01170113410eb10bc10720ff20f9b0f520f060ec70ea20e560e240dcd0d9e0d5f0d3a0cd70c810c2a0bee0ba20b4b0ae50aa90a5d0a1409a4094d091008d1086b084607d70757070e06e9069f063905ef05a6054d050e04f604de048803fb03bf0366033702fb02bf023f021a0202019c0160012400ce0079004700220000) else (0x1bc0bc05d827c13b7401a80be04200780393a0990478212bc10a03fc6855409702b81580a803f80f801c004ba008e02880340138d8bf20bb053025806dcfc2020f103f01f2fc08003f81ac0bc03e01de362fc835c17c0bb05300da9c06e02f012809200e004d54088013406002d0100044009740134099016804401b760b2056827c10c08401d5d82dc15a09f0430210075f80e006a03301780a004e82501192e03f80f806002f014801fb5832417007f03e01dc06ffa0f907883b0193dac1ce07c0308164033ac0cba07203501980b4056d6207d03081740adac425806602680ec06002d0127203501600a004e8246c0140091042fe83c417c0b80585d006f035017c09f0470210039bc0d405f027c13208e0425b828013e0990475d005b823803c018de04f826812c08eba00d405f021003c018f90788350153c80df06a0274132084d6207f0378192f017009104080fff41f20f1072036c19b55002e00a004d5400f803c009a80d0054827c123a00b004f8244111a80b704f8244109a80b7050027c109748afe0a10110078039ac40fa079030815009202901051007dd2050824003c0180087e83e41e20e406682eef01740b005702b410b97410a065de051ee06f02c015e0a004f8213501760a004f82136c14009d04a0233d01dc0e405f02f01700b0057825011c084d8050026412808d0455d205082400380180087202dc1600af0424001fa0f106a03241613a01f00f0076032015006a000fe07903a015c07c02000f806401dbb0aa811e02f00f804001f00c803a20030010004401c005b601d80e006e026010007c03a016,0x1275123911ed11be119c111c10dd109110520ffb0fa20f4b0ee50e990e430ded0d7d0d260ccd0c910c450bec0bad0b470afe0acf0a930a2d09d7099b095c092008d408a5085c082a07ee07a507730741070506c9068d06510605059f058b053f04f604ad04880474041e03e203a6031c02d30287024b020101aa012d00ba00700000)))) else (if page < 23 then (if page < 21 then (0x1ac425c0f903200f805e02d014803aaa04b80dc03e01780b4052004cba12c09403900f203c01c00c005a02900e8016aa02f81760b7056821003e01d00d80132e97402c00f807002781300800308140041da8d5e65d2e803e01c009e04c02000a003e010007f589abc2f817808f03801a808003e81e40a803e01e00e004001f00765d2aa047810a03e010007c03bda8d5e65d2aa05381c0064017807c036017aa811002800c005202000e80475819742c008003c81840bc04c01070235819742c008003081780a002000e8047811ac0cba160070020004001d008eb132e85801f80e0040008003a011aa811e02f00f806e02000f8028009c08d5e55408f015007c02000f806401c004e7c12e01f00ec06002f00755409d03c41c80cd05d02b415208401f00f007603700e8013c41da0d406402b4109ac0cba0f105782b4152099cba12803500e0060029002f56381955025c06401f00ec06002f0026af0bf03901c008003f81f40c806002a00fb5885f810007f03e81900a803ed5e0fe037819005f9741fc07903b816806fabc2fc0e004001fc0f2064030017807c037ee07202ec1600af0470213f41e20ee072035015a084eac7032fd155025c0ac054019007c0300178013781760b7056827c134084f605d82dc14c036cba0f106881837c1a80be05e02ec1700b7cba17e066032010007f03e81b807dabcaa811e08c03f8076038010007c03200a00277039015e0ad04f8213811abc0c205a02c80672e974023c09c02f00f804001f00c803b2e955025c0e003701900c003e01800bc05a00ed625d008f027813005401f00ec04000eb003f41f208003081780a00208003f81f40f205801f00ec06f55023c08403080f807601f00c8012b4122021cba55408f022807c02000f8074014004bf40f105880b0051780ba050027813a085f107203501520a00488213c41c80cd05782b414009e04e82501097402c205001800b404001d008ea031c13e09d04d8212800dc06002900f8064028011d5e12e03901b80c803e01780b405202200f80132e83800a2011cba0cc0640156000f907a03c41d00e40660264109600ae03e01c008003e01900a003af011804001e40ec0490100066e8047813c09802b80f804402000765c07b0258074036e406a03341960be05b821006dfa0db05e02ec16e09d01d7d02ec16e09a,0x1aa11a2e19c8192e18ae1821177a169f163915ac154614d3144613d3136012ed12601207114610fd10a4104b0fcb0f3e0ed80e990e4d0dc00d6a0d140c7a0c240be80bb60b600aed0a530a0a09be093e08a4082407c0075d06ea06c80648060905c0056a04ed0487043e03dc0342031002de026d01fe019a012700e80085002f0000) else (if page < 22 then (0x32f83c41c80be050027f58997cbf40d405602a013c08003f81f407c030017e5f07f03f01c008001f00835899742c008504001f40c205e0280083e813405a029010004401d974ba0161070027807c0300178080023974ba009c02f00f807002f01680a404001f00c804b2e95501c006e03000f805e02d01000472f83f81f00e4070035010003e0106b032e85801f80e004001840bc02000ceb032e83f81f80e0040018405a0290100074033ac0cba10007e83c41dc0b0d620e406a02000fe07902c00f807002000c80172f97e8ba255409704b02500ac05401e40dc04d01780a401dac4cbe0e406a02000fe07903080f8041ac4cba0fe06a033019008003c818405e02000feb032e955022002f0168080023c08cba55404001e40dc06101800a40400110076b10b003e010006102d008003e011d6208003e81d00c205602a0140076020cbe16007c02000fe07903081500a0020fd07703901a80d005d82dc13e0848003f81b80c205702800ec04001f008c001fa0f907883901b00d405b821358997caa814e08802100fe05e02800c0040011d6065d2e805801fa09f04001fc0f206102800800239742fc0fc04202000fe07903701900bc03efd07883901a809f04e826410997c2c00f804001fc0f206102f0140040011cba5d007c03801000790308178060029010007402200ed6065d04001e40c205e02600c0052020008803b5017c0af050027c1356004001fc0c205801000475784bc1c008003f81e406e02f00cc600b0038010006400b7402c20ba04201e80c203e01e00ec04001f00c8012900790338124032011e046b032e858010007903080832e9550220085018008003a011e0465d2aa05fc0dc05e02800f804001f0075d004782100380188003f41f20f10740390132084d406382d814009f04e826011c084ed46af0bf02000fe06402a00f8077ac0cba5d008803801bc0d4054827c13a08e04200c005a020008803b2e8214098048e046b032e955010006102800c0040019008d54088014006002000e8064023ac0cba55408800c0040019008803bc41c80d405d82b415209904278839017c0af0568238109e20d406482f01600ad054827e000f106a02b4109ac0cba17c0bc047023008003e81e407802000e8067f41e20e406a02ec16e09f04200e806dac0cba17803e81e40c205e01680a4041e20ec07203501920ad0548213c41c80bb0578213811974aa816107003500dc05402800f805e02000f803be81c00de06d83501980be05d82c813808bcba0cc06401840a360040018409a01f00ee803380f807003001780a404800ecba55409701b807c03001780b405200e,0x1df21da61cff1ca61c261bd11b511aaa1a2a19b71937189d184417aa16e9166915cf156914cf145c13dc135c12ec126f11fe116410bd10300fcd0f400e8c0df20da90d520cdf0c950bee0ba40b3e0ad80a4b0a0c09a8093808c507ea07b8072b06c5065205ef0599053604f9045203d5035502f202b602020178013900ef00800000) else (0xed66b032e83f81f80f803700ec06f55017406e02800f807603701780a403a011bf055408802e016c0b002800c005e02c0100074023dac1fc0fc04001b807602f010007c03a00ed405b828013e099e0465d2aa04702300fe07c014007e03b01800bc04001d00c8046aa01b80a003e01800bc0400170088038014004d406682a414009f04e82641095f8aa80f906682ec1700a004e82641080048003f81f20c906382dbf01f20e006a02f01500a004e826412008c0425d006a02f813e08401080472f85f810007f01d80bfb81c80de068032416e0b005682a411c084d6265f2e8035013803e018008003e011cbe55408f017807c02000f8066aa04a00d003001780a402e00a0026b12e805f413c09804200f806e020d625d007e038010005001800b404001d008e582b013808d0426b132e974013c08402f015407c038016808003a019c680e405f024410802e0146b12aa047810807f02a00dc04001f00265f2aa044006002d010004400955022005001800b4040019008dd02aa044013c09804802100a0030016c400a0020008803800b97caa812f04201b80bc030010004401dac42f81780a7035010007f03e81e40dc05e02b81500a004900755403c812406002d0148080022008c6816105b02b815006e01f00c35885801f008003f81840bc04d0106e01f00ec06002f00e806402200bf206701f00e006002f014809001dc0c1c808003f81f40f206402f013407c03bd6065d08882000fa07901800b4052011d6065d03e81e406002000e806402200ed6065d2aa01b807c03701800bc052020008df82aa04401580a80280080023ac4cba12f07002000fe07d037017007c03c01070235819741c007d03c807403397caa81100180080032011cbe17c0bc04d81fc0f807202d810007d03701900bc03e01b805aaa014007603701800b405202000880138198d8ba212e05702b00e406401f00dc02401100255408801840600290100074023974aa811e07000f806e02f010007c03a004e046af2e8047813c09c02b015006e02000755404001f40c205e017807403200ffd07c83c41c80d4068026411c084d6065d2e804001fa0f107703340a003801680a402200ef107203781a80ad054827c13a084d6065d03e81e40c205e00e80675883e01c80e006a02f8103e20e406a02b4140091f1072035017c0a004f8213c41c80be05782b4109fa0f907883901bc0d406802ec11c084d6216007c02000fa0610280082e815502c209c04c01f40c2037014808358997c2c008003e81840bc0500106b132f85f01f008003f81f40ac01dd6265f2aa03500bc03e018008003e01d008eb132f83500fa07903080b4052020,0x1e401dcd1d401c991c0c1bd01b021a681a051978192e1897183e17f2176816e81682160f159c150f14d3142c13d3135312ed1287120711bd113d106f0ffc0f960f230eb40e450db80d380cb80c2b0bc50b2b0ac50a6c099e091e08770811078406f706840614056004f0048a043103e80392034902cc026601e60173010000730000))) else (if page < 25 then (if page < 24 then (0x1dac1fc0b00578290128081030f403811ac0cba07f03c818407c020d6065d03e81e40c205e01680a40412c01800b405402400e8046f815009f04c8240109c08d6065d2e8155013009004001840a003001068832e84a01c00d4064028013209403c80c0052024fd06a032416e0ac05002741320900426ec357058010006102f0140040019d6055408802a00a00300168080023c08d5e5d008883f810007903081780a002000f803afc03901a80a001400432e04b81a80b705601b807c03001780471b17e41fc0fc06d035017c0bb05b82a413a08401b65c2aa02e816c0ae05602a006002f008eaf2aa04781c007f030015005e02000f80135017c0bb05b82c015a0a90425d0088838010007f03701800bc03001780a403e019008ff02a013c09001f80bc050010d6065d2aa03f80dc03e01800bc04001f00c8047b81bc0d0065031817c0b805b82c815c0a804380dbf81f80cc06582f81760b705680eaaa01800318d8ba20f106a03301900ae0188046c0132091042fc03d01e20e407003501780b205782b014009e04e8264109dacd6065d2fc84041e20ba05b01bbc41c80d405802bc15a0a904c8213901a80d00580264122084f107603901a80be05d82dc1600ae056827013209004200dafc02b0120031017f002d815809003000d806202fd0e17c0bc05381e20ed072038015a08003f81f40f206e03201800a803e0077882ec13e099f907883a41c80d40580213c41c80e006a02e813c06001f80bf2e15501740b605702b015003e0180047e01e20e407003501740b705682a014009e04e8264120084cba12c09403800f206001800bc05a029008c041e20e407003501760a9050027813a09904265d09783901c007f03e818007c03701780b75783f01f00e005b01fc0dc06001f00ec06e030017803b9f84041fc0f107002d80fc06001f00ec06e030017803b2e95501fc0fc07203801740b605702000c003e01800bc01de20bb05c02dc141fc0e0037818005fdac2fc10107882100dc02f00feb132e85f80fe07d03c81b80bc03efe05d027813003f01780637813e09a04c823810ffa0f906a02741331002800c002200e002fe03801a80a004e825010bf00e005f02dc15a0a004e8267f81c00ba03000fc05e01fcbc0ba05b01fc07e02ffe05b027813003f0178063f817409e04800fc05e010ba04f02400fe03f01780432e15501740b605401b807c03001780b403bfc0d4050027c13007e01d0063f41f20be05c02c3581974aa8110018008003a0110077203781a00be05b02c015e084,0x1cd51c6f1bfc1b891b321ae91a4f19a8192b18b81845179e175216d2162b15ab151e14bb140713a4130a126611f611d1115e112f10710ffe0f8e0f380e7a0e3b0dd80ce30cb40c5e0bee0b6e0ab00a23098b08fe084a079606d50699065d05f70584052e04e504a9045f040903a60350030402ae025802020175011200d600630000) else (0x197017409e01f80bff813c09803f0184042011ed60e4070035013a08e04201f00f1c80c905b82b415209d0426362fc83f81c80d406482f81760b705702a413c09d04c0210074036e006a03341760a904e8264109fc0d404f027413209001f80bc0217e8ba20fd06682a013a09903700f8076030017803b8119701a80b7054026012006e03081780a003e01800bc04001f008e362e882d81580a803f81c80dc06402480bc02400e00255408801b80bc05001f00c005e02000f80471a03901920b704e8240108031017804757058010006903081780a0030010007402200eed45d0088014006002f0100074032011ed45d004001840bc05002400c004001d00c804401dac4ba00e004e026010006102f0140060020008dd82dc1600a08003f41f20e006a02ec16e09c04ce5f07f03901c00d404001fc0dc06102800f806e02f01055405682a413208401b80bc04e004ba00de04f823810206102800c005e02d0100074032011ed60fe072035019208e040818781155010006102f014009003001000740320110075540b0817807602f00f80740239701740b604f0270131a80bb04f82441097481a80bb04e0260108061010eb12e8038013c09c04001fc0c205001deb82f81760b805b829b9015e099048dd82e01600af05065d0bf03901c00ba05b02000fe07903201800bc05401f65e05d02d813c07f01f807f2f97e41fc0e006a02e816c080037014004001fd626362fc85f81f20e405802bc10a08003f81b80c205001077035015e09f048eb032e97e0aa811008000c0040011d6065d2e80380132080030814007c03b018008003e011e046b032e974023811808003f41f20840308140060029010007403201100765d2aa038010a08002f014006002000e80472e974023c0e005e02e016009e04e026012005e010003b57974023c0e004f01fc0c005e02a00f804402000f806402200e0025d206a02f816009904802100c2021d626af2e805801fc0e4070035015209904202000c20500106b12fc85f81c80bf05702000fe02ed6255407002000c205e02800c005202000e804401dc08d6065d2e8155013809004001840bc05001857827c13209004276b07c83901a80c904701f38013c09d04c82175885e010808003f81f40f607900cf202c015e08403f80fc06c02c00feb132f955010808003f81b80bc037010007eaa017807c03b01800b405202000f807403200e9d04c82000c205e02800f806002000f804757974023c0e003001780a803e01d808003e0190070013811974aa80e0040015007c02000f8064009ac0cba16008083f80fc06102f0140041ac42c00e004001840bc0500100076d80fe07901f00ec070037010007c02c00ee0465d04001f40f206102a01400760370107023581974aa807f03c81d80c20370100074032011ba00af04f8264120084f8070027c132085,0x205d201e1fc81f551eff1e241dc11d511caa1bcf1b1b1a8e1a0e197418f4184d17b317841713165f15ec153814d2142b13c51379133d12d71257120e11df11a310ef10960ffc0f3b0eff0e8c0dd80ce30c560ba20ac70a5409930920087907df07a3074a070e069b062b059e0504047a03c6033902b9024601bc012f0088003c0000)) else (if page < 26 then (0x4001a80ba05802b815b978ba210007203501740b605600c005fac4cbe10007002c010300072035016c0ae054dd22aa027812000f0026b02e884001c80d405d02d81580a801800befd17441580a801880478f86872e8038019809c04c02000c205e02800c002200eeac7032aa04b80fe06401d80c005e004d5e5fa07f02d815009e04801b80a8030017808003201000765c05d02d815c0ac03f81f40dc03e018003b2f02e816c0ac04e01b80a003e01b00bc040011d605d12aa02e815009e03700f806002f01000640235502300be05b82c815208402c00e006c02000c8050009c08cba55408f03901a80be05d82dc15a09c0420178074036010007c03a0190074d80fe06701f00dc05e016ed617e07f03f01f008403700bc03ffc07603001780b404001f00ee5d2aa01b80a003e01b80c005e02d010006402200ee406b03501900a004f8274129970aa812808f02e813c06e02f00c005e02d01480672e95501c007f037018006002f016808003f900c70540260112084bc02000f206702c015c093fc0ba05b00fc05e01ffe05d02b013c03f01780b003d8d41fc0ba01f80bc03f7e41fc0b601f80bc03ffc0b605400fc05e02800fe5d2e803e01c009e04e026010006102f014007c02000f803b8119701a00ba04f027013009104702000c205e0178082aa04b81740ac03700f806e03001780b401dda8c6a55407002e80dc05e02800c005e02000feaf0b003f01f008003081640a002000cf3f32e85801fc08003f01840a0020ba00d404201fc0c203f017808403d0007f03ec1f20f407703781ae0d006682e811d974ba0160070027813008003f81840bc0500107e83e41c80e006a027411c084e406a02b4140091cba55409701fc0dc03001780b405201f8002ec16e091bb05b82000fe06e02f00c005e02000fca00d003001780a4010007e406a03401900be05d82dc15c0a804200daf011805f02e016e0b204001e40c205e028012404001900a65c0b082000fe06e02f00f8074036010007c01d0006102f013405a01d00ceb032e83f81c80de06803301920be05d82dc1600ae05682a012208e04600eb2e02e816c0ae05602a007c0300148022e8035010807f01f80bc0317402000de05e02e016601e00e7002781200850308084030011e046af04001f40d806102f014004001f00e8032e9027013006101080472e97401fa0e004f026010006102800f806002f00f8047581974aa814e08802100dc05e02800c004001100755402f014007603701800bc05202000f8046aa058410806102800f807603000f806402200ed6265f0b003e410006102f01400418d01c80d405f82dc15a0a904e826012008401880bc0235500dc05e02800f806002f00f8064022004,0x1ee71e9d1e1d1dd11d871d3b1cae1c621c5b1c531bac1b2c1a6b19de1944189d17e916e71690161d15bb151414b1140a137d133412dd1294123111e51199114310820fce0f410ea70e270db40d410ca90c0f0bac0b700af00ac00a4309ec096208a3080907b306be063e05e5057f051c04820436038202db024e01b40141008d0000) else (0xd6065e31b18d4bf45f92e91744aa80f107203801a80ba05802b813006102f00ec05e018e046b032e85801f80f804001840bc020ed66b032f17e42020fe06a02e813e084030817805e018e0465d2aa03801a807d03c81b80c205402800f805e02000f803ae895501c80e006a02e816009802f00bc03397c10808003f81f40f206102f0080033da8d6065d07e03901c00d405802b410808003e81e40c205e01d8080033744aa80e407003501740b005602600bc02fcbe57e2aa035016e09f04001f40c205e01780b72f83f81f80e407003501740b004f026010006101d00bc03197c1a808003f81f40f206e030817807602f0076b108082e80c205e01e00ec05e02acbc5d108003901a80ba05b02b005fc80d0066832c1600a98003901a80b705802b815809f04265d07f03f01c008503701840bc03e01072035013a0910426b132e84040c205e01d80bc0335501fe0e402f6b12fc1740aa80e006f02b01500a104f82380bc02fcbc5f905d02d81580a8037014005e02000e80640237e0aa80ac05402400a003b01b80a404001100265f2aa044015c0ac05400c005c02000f80472f15501740b605881780a002f016008003e011,0xd980c7c0bfc0b480a7a09ed096d088507f8075e069d06030590051d04d4046303e303a70341030f026801c10127009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1688 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3127 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000400000000060000000000000060000000006000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002001100100000040140000100000000000002400000000800800001000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3128 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3128 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3128 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3128 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3128 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3128 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3128 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3128 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3128 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3128 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3128 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3128 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3128 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3128 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3128 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3128 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3128 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3128 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3128 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3128 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3128 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3128 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3128 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3128 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3128 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3128 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 24, refAt (1664+i.val)<3128 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1688) : refAt i<3128 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3128, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1688) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3128, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1688
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158435800561a160015819880056066a0015846c80056149e0015846b80056116e001583fc800560fbe0015820c8005603b6001582e5800560f3e0015842980056036a001581c480056093a001583248005610a20015816e8005615da001580708005602760015806f80056021a001582ef80056002a01f781a2807de019a01f78163807de12a201f78565807de06ea01f780dd807de017a01f783e3807de05f201f785d3807de147a01f780fb80b5610da02d584ff80b56083602d5817d80b5605aa040f84f28103e0cbe040f86518103e106e040f840a8103e17aa07dc816ac0cdc05ab0333016ac0cbc05ab0325016ac0dd405ab07c7016ac0cac05ab0327016ac0ca405ab032d016ac235405ab08d7016ac0dc405ab0901016ac2b7c05ab092b0670407de19de01f7819b807de066601f78197807de064a01f781ba807de0f8e01f783cf807de147a01f7817c807de065201f78196807de066201f7819a807de071201f7824e807de0c9201f783fc807de0fbe01f781a2807de11aa01f78195807de064e01f7816e807de11c201f78435807de03b601f78429807de036a01f78685807de10a201f7816a807de06e201f7832f807de06de01f78651807de0a6201f7841b807de113601f785ea807de0e7201f780fb8103e109e040f864d8103e0fba040f840a8169a05ab0cef016ac1f1c05ab0331016ac0cd405ab0389016ac127405ab0649016ac1fe405ab07df016ac0d1405ab08e1016ac0cdc05ab0333016ac0cbc05ab032b016ac0c9c05ab08d5016ac076c05ab0adf016ac07dc05ab0d0f016ac164405ab04f7016ac328405ab0c9d044d4005619de00158192800560652001581968005606620015819a800560b960015846a800561a160015846c80056149e0015819b800560666001581978005611c20015819580056064e0015816e8005603b6001583fc8005615da0015809d80056021a001580908005611ae0015845b800560bbe00158246800560c5a001582418005601be001580708005601c6001584358005611b6001583cf8005610a6001580da8005610a20015816a800560c2e001580dd8005601720015805e8005606ea001583e38005605f2001585d380056147a0015800a8103e10da040f86268103e081e04b781b8812de13ca04b7832f812de194604b7841b812de102a04b785ea81f72081f08d50207c21b4081f03370207c0ccc081f032f0207c0cac081f03270207c235c081f02d10207c2b7c081f09670207c24ac081f0c9d0207c0364081f05e90207c103c096f089b025bc068c096f038f025bc270c096f019f02da4005619de0015819b8005606660015819780056064a001581ba800560f8e001583cf80056147a0015819480056065a0015846a800560656001581938005605ba00158435800560fbe0015842980056036a0015868580056002a04b781b8812de0cbe04b781b7812de194604b780df812de106e04b7844d812de0e7204b780fa812de12f604b78427812de0b2204b7827b812de193604b780cc81032002b0cef000ac0cdc002b0333000ac0cbc002b032b000ac0c9c002b08d5000ac235c002b07f9000ac1f7c002b01db000ac342c002b0adf000ac07d4002b0d0f000ac1644002b04f7000ac17a4002b040d000ac3274002b01a3000ac0054096f089b025bc25e4096f038f025bc0724096f050f04b24123619de048d83fc812360fbe048d80ed81236067e048d81a18123605c6048d806681236058e048d82f58123612a2048d839f8123609d6048d80e9812360de6048d81ba812360376048d80e6812360f8e048d817c812361246048d80b68123603a2048d80cf81236096e048d815c812320bbf0cef02efc1f7c0bbf032502efc0ca40bbf032d02efc0cc40bbf033502efc0e240bbf049d02efc0d040bbf09f102efc0b540ba502dd80d480b76132e05f8816ac33bc05ab02c7016ac033405ab02e3016ac120c05ab0325016ac0ca405ab032d016ac238405ab0337016ac0ccc05ab032f016ac0cac05ab08d5016ac236405ab07f9016ac076c05ab0331016ac0cd405ab0aed016ac105c05ab04eb016ac0b7405ab00f3016ac048405ab01cd016ac0b6405ab0371016ac248c05ab048f016ac060405ab034f016ac209c05ab05df016ac1f4405ab02d504b2417e6035205f98025817e6189605f984e8816ca05bb0cef016ec238405bb05f9016ec226c05bb02d1016ec0b1c05bb00cd016ec0b8c05bb0331016ec0cd405bb062d016ec236405bb07f9016ec076c05bb0389016ec2bb405bb0417016ec13ac05bb00f3016ec048405bb02d9016ec207c05bb048f016ec128c05bb07d1016ec0b74080905cb86788172e19de05cb80da8172e064a05cb81948172e065a05cb81988172e066a05cb86858172e10a205cb86908172e0f2e05cb867f8172e133e05cb80ed8172e0fbe05cb83fc8172e10d605cb86938172e17a605cb86978172e066605cb84738172e124e05cb819b8172e149e05cb845b8172e072605cb825d8172e120a05cb82418172e067e05cb81a18172e1a3605cb82358172e1a3a05cb81958172e034e05cb841a8172e064e05cb86988172e12b205cb86568172e037605cb827d8172e15f605cb85d08172e191e05cb80988172e163205cb82e580dba1a630cef0698c0ccc1a6303370698c0e4c1a6304830698c0d0c1a6302e30698c24f41a6301a90698c22a41a630b070698c0b4c1a6300d90698c04341a6301210698c0e2c1a630b050698c07441a63050d0698c073412450d2f8678834be19de0d2f8693834be17a60d2f80da834be1a420d2f867f834be0ff20d2f83ef834be03b60d2f83cb834be133e0d2f8192834be06520d2f81b5834be1a5e0d3181c9834c6120a0d318241834c60f960d31819f834c606860d318171834c6092e0d318089834c6059a0d31809e834c6027e0d31838d834c6096e0d318286834c603a20d3180e68248a1a5f0cef0697c0cbc1a5f032b0697c0c9c1a5f03250697c0ca41a5f036b0697c349c1a5f0bd30697c06d41a5d) (ReplayFast.packedGroup 3 0x1bd851e806f6037a01f781b8807de0cbe01f781b7807de194601f78216807de106e01f7844d807de17aa01f7839c807de09f601f78427807de193601f783ee807de102a05a680dec33bc037b07c700dec2384037b033700dec0ccc037b032f00dec0cac037b032700dec2354037b086b00dec342c037b033100dec0cd4037b08d900dec293c037b08d700dec22dc037b095d00dec2144037b090700dec2b7c037b034f00dec226c037b04fb00dec2814037b00c900dec213c037b0d0f00dec1f74037b04f500dec06f403ef096f00fbc1bb403ef07d100fbc0d6c03ef02d700fbc333412c90015867780056066e0015819980056065e0015819580056064e00158192800560652001581968005611aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bd81c4806f6093a01bd83ef806f60ba601bd84f8806f6002a01bd819b806f6066601bd8197806f6065601bd8193806f611aa01bd8435806f611b201bd8527806f611ae01bd845b806f611b601bd83fc806f603b601bd82e5806f60f3e01bd8429806f6036a01bd8428806f609f201bd8694806f6016e01bd80dd806f6171e01bd83e3806f605f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1bd8685806f6064a01bd8194806f6065a01bd8470806f6181a01bd8090806f6021a01bd8079806f601be01bd8198806f6066a01bd81a0806f60c5a01bd814d806f60906) (ReplayFast.packedGroup 0 0x6f619de))))))
def a0 : List (Nat × Nat) := [(10,0x6b02e895502020e40700350160098030817805e019), (222,0x1ac0ba255408083901c00d4058027813007e030817805e020), (366,0xba40e406a02ec1600980420184042019), (582,0x3b598d8bf217e0be05e02020e406a02ec16008403f81b80c205e02800bc040019), (741,0xba255407203801a80ba05802600bc02f), (751,0x1ac0ba210107f03901c00d405801f80dc06102f008003200e), (1688,0x197cba40f807203501600a104202000fe07d030817803c018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8195802fe11b200bf846b802fe03b600bf80da802fe094200bf81b8802fe05a200bf805f8041e01720107855e8041e1496010785938041e0252010780938041e027a0107809f8041e152a01e8805fc33c4017f0cef005fc0ca4017f032d005fc2354017f0997005fc2014017f079f005fc20d4017f09ff005fc3134017f07ab005fc1fe4017f0331005fc0cd4017f0389005fc0d94017f0483005fc0cfc017f07df005fc0e8c017f06af005fc173c017f0857005fc2f4c017f0337005fc0ccc017f032f005fc235c017f08b7005fc2364017f0419005fc076c017f0375005fc0be4017f0839005fc06ac017f0901005fc041c017f0adf005fc0224017f0071005fc02fc041b0b370106c179c041b05e30106c16ac041b0ab7044d4041e19de0107846a8041e10da0107841a8041e05c6010785e98041e058e010781988041e066a010782e78041e0caa010781c48041e06ca0107819b8041e0666010781978041e0656010781938041e10d60107846c8041e11ae010784288041e03d2010784958041e0f02010781a78041e1136010785028041e019e010783ee8041e19c2010784b78041e020e020d829d8083601f6043e8082c33c4020b0cef0082c0054020b0bd30082c1f7c020b03250082c0ca4020b032d0082c0cc4020b03350082c0e24020b03650082c0e8c020b06af0082c0b1c020b07f90082c120c020b033f0082c173c020b08570082c1954020b0d0b0082c2364020b0a4f0082c235c020b08b70082c236c020b08d50082c076c020b05cb0082c0414041b020d010bc294c042f0139010bc04f4042f013f010bc2efc042f0923010bc0734042f0549010bc18bc042f05e1010bc033c042f00fb010bc18741135020d867780836066e020d819980836065e020d819480836065a020d846a8083610d6020d83cf8083610a6020d80da8083610a2020d80dd808360172020d81ba808360f8e020d817c80836174e020d851e808360cbe020d865180836106e020d85ea808360392020d81d7808360cfe020d844b8083617ae05a280e4c33bc0393083700e4c197c039308d500e4c214c0393085100e4c213c03930c9b00e4c1f740393081502d34041619e20105867780416064a0105819480416065a0105819880416066a0105846b8041611aa0105846d8041611b20105852780416037a010583fc804160712010581b28041609060105819f804160fbe010581d1804160d5e010582e78041610ae010585e980416066e0105819980416065e010581958041603b6010581b88041605a2010580828072614a601c9857880726025201c9809380726027a01c9809f8072603e601c9854a807261a1e020c8082c33c4020b0cef0082c0cdc020b03330082c0cbc020b032b0082c0dc4020b03250082c0ca4020b032d0082c0cc4020b03350082c235c020b08d50082c236c020b08d90082c293c020b01bd0082c1fe4020b03890082c0d94020b04830082c0cfc020b07df0082c0e8c020b06af0082c173c020b08570082c1954020b0bd30082c076c020b08530082c06d4020b01bb0082c02e4020b03750082c1f1c020b0ba70082c0b5c020b01f30082c0ebc020b0adf0082c0224020b002b0082c041403930b3900e4c0dbc03930c7700e4c2f940393021700e4c0724081f0a0b0207c03f4090d02d7867780b5e0f8e02d783cf80b5e147a02d7817c80b5e0ff202d7824180b5e067e02d7817180b5e058e02d7819b80b5e066602d7819780b5e065602d7819380b5e11aa02d7843580b5e11b202d7846b80b5e0fbe02d7820c80b5e03b602d7819880b5e10a202d7842780b5e1a1e02d782c880b5e083602d7827b80b5e107202d783c080b5e120202d781a780b5e113602d7850280b5e019e02d783ee80b5e19c202d784b780b5e020e02d7829d80b5e01f6043e80dec33bc037b0cf100dec173c037b038900dec0d94037b03a300dec215c037b048300dec1fe4037b07df00dec2f84037b012b066d40056066e0015819980056065e0015819580056064e00158192800560652001581968005611aa001582e580056002a01bd80de80b5e035202d7862580b5e132e02d784e880b5e09f202d78022813ea037b0cef00dec06f405af0015016bc0cdc05af0333016bc0cbc05af032b016bc0c9c05af0325016bc0ca405af032d016bc235405af07f9016bc1f7c05af01db016bc172c05af079f016bc342c05af02d5016bc13e405af0835016bc313405af09ff016bc13ec05af04f5016bc0b5c081f00df0207c34b4081f08490207c0cfc090502d7867780b5e066e02d7819980b5e065e02d7819580b5e064a02d7819480b5e065a02d7846b80b5e116e02d783cf80b5e15be02d785c180b5e06e202d7804580b5e06de02d7854c80b5e10be08ca816ac33bc05ab08e1016ac0cc405ab0335016ac236405ab0a4f016ac235c05ab08b7016ac236c05ab08d5016ac1fe405ab01db016ac02f405ab02d5016bc2b2c05af012b016bc04e405af013b016bc0f9c05af08f3016bc29ac05af08af016bc0cfc14dd02d5867780b560ff202d583ef80b56066202d5819a80b56071202d5824e80b56068602d5834780b5609060ab080fbc33bc03ef08d500fbc236403ef07f900fbc076c03ef0acb00fbc241c03ef013b0535406f6002a01bd819b806f6066601bd8197806f6065601bd8193806f6064a01bd8194806f6065a01bd846a806f60b9601bd8685806f6037a01f780d4807de189601f784cb807de13a201f7863e813ea037b0cef00dec0c94037b032900dec0cb4037b033100dec0cd4037b038900dec1274037b09f100dec342c037b07df00dec174c037b02e300dec0054037b08e100dec0cdc037b033300dec0cbc037b032b00dec0c9c037b08d700dec22dc037b08d500dec076c037b05cb00dec214c037b0c0d00dec037c037b012100dec06f403ef01a700fbc2e1c03ef0c4d00fbc22a403ef04fb00fbc0b4c03ef00d900fbc2e0c03ef0adf00fbc0e2c03ef008b00fbc0dc403ef01d100fbc0dbc03ef0a8f00fbc217c1195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf82e5802fe0f3e00bf80da802fe020a00bf841a802fe13fe00bf820d802fe017e01ab8083806ae017201ab8525806ae0b0a01ab809c806ae027a01ab809f806ae039a01ab85df8248a020f0cef0083c1eac020f03290083c0cb4020f08d50083c21b4020f08350083c0cdc020f03330083c0cbc020f086b0083c214c020f08510083c0dd4020f065f0083c278c020f0ca30083c2054020f08370083c2f540fb900bf8678802fe19de00bf83cf802fe106a00bf84ff802fe064a00bf8194802fe065a00bf846a802fe189a00bf83fc802fe066200bf819a802fe071200bf81b2802fe090600bf819f802fe0fbe00bf81d1802fe0d5e00bf82e7802fe10ae00bf85e9802fe066e00bf8199802fe065e) (ReplayFast.packedGroup 2 0x2fe19e200bf8677802fe0ff200bf8192802fe065200bf8196802fe066200bf819a802fe071200bf800a802fe06ca00bf8241802fe067e00bf83ef802fe074600bf8357802fe05c600bf82e7802fe10ae00bf8685802fe11b200bf8527802fe11ae00bf845b802fe11b600bf846a802fe03b6))))
def a1 : List (Nat × Nat) := [(10,0x3581744aa810107203801a80b004c01840bc02f), (95,0x3581744aa810107203801a80b004c017805e020), (131,0x1ac0bf20fe07e03901a80bb05702b413e036), (222,0x6af2aa04041fc0e004201b80c0054017808003e004), (228,0x1ac0cba0fe07203781a00ca06482f81760b705802b815a091), (251,0x358197420207f03e81e40dc06102f00f805a020), (362,0x3581974aa810107f03800fe06102f00bc04001f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40f81e08103e0906040f86968103e028a040f80a180d120783033f01e0c2fec0685039b867780e6e125e039b819b80e6e0666039b819780e6e0656039b81b780e6e152e039b81b880e6e010e039b819380e6e10fa039b80e680e6e0f96039b80da80e6e064a039b819480e6e065a039b806f80e6e01ce039b807580e6e15be039b833980e6e1956039b865480e6e1a2604fc80aac33bc02ab032500aac0ca402ab032d00aac0cc402ab033500aac0e2402ab049d00aac214402ab034100aac120c02ab039300aac0cdc02ab0ae900aac235402ab033300aac140402ab0a9700aac24bc02ab087d00aac2eec02ab032f00aac174c02ab032b00aac051c02ab0ab500aac0dbc02ab037100aac04341521001586778005619e2001582e580056064a0015819480056065a00158685800560cf2001580ed800560fbe001583fc80056002a015581c980556120a015582548055609060155819f8055602aa039b80d480e6e041a039b847480e6e1042039b84e780e6e065e039b85cb80e6e0656039b819380e6e0afe039b8647813fa041b0cef0106c25dc041b01a90106c0e4c041b04830106c0d0c041b02e30106c1f2c041b09970106c083407370b8f01cdc2e840737013d01cdc0b5c0737032701cdc0cac0737046f01cdc0cbc0737058501cdc1aac0737050301cdc07340737077301cdc23040737092301cdc0744073502d782b280b5e0b0e02d7827c80b5e06be02d7868780b5e008a04ac8106c25dc041b02dd0106c0c9c041b046f0106c12ac041b013d04a84055619de0155867880556002a01558482805560f9601558254805560ff2015583ef805560832015582e580556064a0155819480556065a015586858055602aa020d8474808360fe6020d8410808361a22020d8197808361072020d805c80dd202ab0cf100aac33bc02ab07f900aac005402ab039300aac120c02ab033f00aac1f7c02ab034300aac0b8c02ab04a900aac241402ab04bb00aac076c02ab05cb00aac1e7c02ab085300aac0c9402ab032900aac0cb402ab0d0b00aac07fc02ab01a700aac20d402ab07ab00aac313402ab09ff00aac265c02ab080500aac080402ab020500aac0c9c02ab032b00aac0cbc02ab08e700aac24f402ab0aef00aac2c1c02ab00b900aac043402ab046f00aac0be402ab020d00aac11cc02ab09e300aac197c02ab0155016bc11c405af0639016bc0b1405af0753029d40836127a020d8583808360242020d80868083601e6020d849380836116e020d8488808360726020d8241808360686020d83e580836120e020d868f808361182020d822c80836168e0b048102c33bc040b03930102c120c040b033f0102c0d0c040b02e30102c12a4040b04fb0102c22a4040b02d30102c0364040b0a650102c0434040b01210102c1bb4040b038b0102c1bcc040b01110102c0744040b07730102c248c040b01cd01e04080619e202018677808060fbe020181c9808060906020181a1808060ff20201819f80806120a020183e5808060952020180ed8080606520201819680806019a0201869280806005202018197808060656020181938080612ce0201850980806157e0201809d80806021a020180908123203ff039300ffc120c03ff034300ffc0cfc03ff07cb00ffc12a403ff032500ffc0ca403ff032d00ffc342c03ff020d00ffc080403ff01ff0102c2bec040b0ba10102c0cbc040b01290102c04ac040b013b0102c0cac040b091d0102c2c2c040b03270102c2694040b0a130102c13e4040b04fb0102c343c040b04f50102c211c09dd01ff8677807fe10d601ff81c9807fe090601ff81a1807fe05c601ff80da807fe037601ff805c807fe171e01ff805e807fe0cbe01ff827c807fe03fe0205865180816064e0205816280816106e0205819580816040a02d7819780b5e101602d7836e80b5e01ae02d7808680b5e024202d783a980b5e126a02d7826080b5e021e03ca8100c0e4c040304830100c0d0c0403033f0100c1f2c040304a90100c0c94040303290100c0cb404030d0b0100c080405af07fd016bc02f405af0cdb016bc2bec05af012b016bc04ec05af013f016bc0cbc05af03e7016bc23cc05af091d016bc2c2c05af032b016bc284c05af0327016bc0dc405af04fb016bc0b4405af0d0f016bc1b2405af04e7027a408060f960201827c80806040202d7819380b5e05a202d7848380b5e065602d7819780b5e122202d7849380b5e127a02d7858380b5e118202d7845b80b5e01e602d7808680b5e024202d785a380b5e0e3602d780888244a041b03930106c120c041b03430106c0cfc041b07cb0106c12a4041b03250106c0ca4041b032d0106c342c041b00cd0106c3494041b032f0106c0cac041b03270106c06ac041b020d016bc0dc405af0029016bc13dc05af0105016bc2afc05af0217016bc04ec1741021786778085e10d6021783cf8085e10a6021780da8085e10a2021780dd8085e0172021781ba8085e0f8e0217817c8085e147a0217832f8085e19460217841b8085e17aa0217833f8085e112e021785eb8168a005302d30014408360952020d869280836065e020d819580836064e020d80668083605a2020d805f808360052010480d5c0e4c0357048300d5c0d0c035700cd00d5c0cfc035702e300d5c1f2c035707fd00d5c02f40357098700d5c336c035709d500d5c04ec11f90105827b804161a1e04fc805fc284c017f0089005fc2afc017f00df05a7400a6019a0029806c800a609ca00298276800a6021a0c1a800ac33bc002b0cf1000ac1fe4002b07df000ac076c002b05cb000ac0c94002b0329000ac0cb4002b0331000ac0cd4002b0389000ac0cdc002b08d9000ac0ccc002b032f000ac005400530bd30014c173c005303650014c1954005303a30014c120c005308570014c1abc0053033f0014c0b1c005302e30014c02fc005309770014c0dd4005300b90014c292c005300ff0014c04cc0053013d0014c04fc005304090014c10fc005305e10014c00a4020b089b0082c33740c39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20580e680816152e020580aa808160f96020580da8081603b2020581718081603fe0205868980816040a040f82378103e017205848102c33bc040b05cb0102c0054040b087d0102c2eec040b0d0b0102c0e6c040b03930102c120c040b07610102c0554040b01d90102c07fc040b09970102c3134040b01a70102c0d0c040b0a970102c0c94040b03290102c0cb4040b03270102c0dc4040b02050207c0334081f00290207c02fc12cd039b867780e6e10fa039b85dd80e6e125e039b854b80e6e1a16039b80aa80e6e064a039b819480e6e065a039b819880e6e066a039b81c480e6e093a039b832480e6e10a2039b819b80e6e15d2039b819980e6e065e039b819580e6e06de039b81b880e6e0736) (ReplayFast.packedGroup 2 0x103e0376040f805c8103e0f7e040f83e380dd2040b0cef0102c0054040b05cb0102c2144040b039b0102c0e4c040b04830102c0814081f033f0207c262c081f07c503e94081619de0205800a8081610fa020585dd808161a16020582e5808160736020581c9808160906020583b0808160686))))
def a2 : List (Nat × Nat) := [(10,0xba255408083901c00d405802600bc02f), (20,0x1ac410808003f81f40f206102f008003a019), (95,0x32e95501c008003f81840b002f0168080032011), (130,0x2e903901a809e0420078038010), (170,0xba210007f03901a80b003f01840bc020), (213,0x35883f81f80f804202000fe061017808003e019), (255,0x6b12e895501f80f807203801a80bb04f026010808003f817805e020), (256,0x35897e42020e407003501760b0050824010805e017808003c019), (258,0x2e895501c80e006a02c0130084030817805e020), (262,0xd6265d07f03e01c80d405d82c013008404001fc0fa06102f00bc044021), (267,0x6362fc83f81f80e406a02ec15a09d04201fc07e02f), (363,0xba40e406a02781300840308088042018), (461,0x6b02e895502000e406a02ec160084030817805e020), (480,0xed66b032e83f01f006102f00b4052020), (519,0x31b17e42000bc05801fc07e02f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55383c98154e1426055383e68154e0112055384548154e002e03dc82a4c33c40a930cef02a4c00540a9301a102a4c2f4c0a9301db02a4c07ac0a93090502a4c1f7c0a93039302a4c120c0a93034302a4c1fe40a93033f02a4c14c40a93086b02a4c2f1c0a9307b902a4c0c940a93032902a4c342c0a93046b02a4c0dac0a93032b02a4c2bbc0a93032702a4c06ec0a930cc702a4c13d40a930d3102a4c0dc40a930797042c414c619de05318171814c60f96053182fd814c6092e05318089814c6059a053184ea814c6027a0531809f814c6080a05318286814c603a2053180e68248a09eb0cf1027ac33bc09eb07f9027ac0e4c09eb0483027ac0cfc09eb07df027ac0d0c09eb0905027ac076c09eb086b027ac2f4c09eb0d0b027ac214409eb0907027ac10dc09eb036b027ac24f409eb0aef027ac2c1c09eb08c1027ac06ec09eb0cc7027ac037c09eb0d31027ac183409eb0959027e410de19de043783fc810de072604378241810de067e04378168810de00ca0d1880f5c33bc03d707f900f5c1f7c03d701db00f5c21ac03d7001500f5c2f1c03d701a100f5c2f4c03d7032500f5c0ca403d7032d00f5c342c03d7033700f5c0ccc03d7032f00f5c0cac03d7032700f5c10dc03d7036b00f5c2ef403d701eb027ac0b5409eb04fd027ac14c409eb0d2d027ac0e8c09eb0483027ac174409eb04f5019f414c619de0531819b814c6066605318197814c6065605318685814c6064a05318194814c6065a05318198814c6066a0531846c814c6149e0531846b814c6116e053180d0814c617a605318470814c601be05318079814c615be05318645814c606e205318045814c6153a036e827ac33bc09eb0337027ac0ccc09eb032f027ac0cac09eb0325027ac0ca409eb032d027ac235c09eb08b7027ac068409eb0bd3027ac12dc09eb0371027ac2a7409eb036f027ac022c09eb0ac3027ac243c09eb00df0457412de120e04b7856f812de01be0a6a80f5c33bc03d7001500f5c0c9403d7032900f5c0cdc03d7033300f5c342c03d701a100f5c2f4c03d7043700f5c0dac03d70bbd00f5c0cbc03d7032b00f5c0c9c03d7032d00f5c0cc403d7033500f5c236403d70a4f00f5c235c03d708b700f5c238403d708db00f5c1f7c03d701db00f5c21ac03d70bc700f5c06d403d7038900f5c127403d7034100f5c27c403d705d300f5c32dc03d7048300f5c0b8c03d700e500f5c037c03d7010d00f5c048403d704b700f5c0dc403d70a9d00f5c0dbc03d7042d00f5c226c03d7073900f5c13f403d7062300f5c34a403d7037500f5c06ec03d70c7300f5c2f1403d701eb027ac07440aa504b78677812de068204b78241812de064a04b78194812de066e04b78199812de06d604b785de812de0f3e04b78197812de065604b78193812de065a04b78198812de066a04b7846c812de149e04b7846b812de116e04b780d0812de17a604b78470812de11b604b785fd812de120e04b7856f812de06de04b781a7812de09fa04b7863a812de0c4604b78694812de03d604b781ba812de037604b78376812de05f204b780eb812de0bde04b783818168a086f0cef021bc0c94086f0329021bc0cb4086f0331021bc0cd4086f08d9021bc293c086f07f9021bc1f7c086f0389021bc1274086f0649021bc0b74086f00b3021bc0ecc086f033f021bc0d14086f0483021bc18b417f903b3867780ece0ff203b383ef80ece03b603b3824b80ece027603b3845780ece1a5a03b3853580ece06860482816ec33bc05bb0337016ec0ccc05bb032f016ec0cac05bb0325016ec0ca405bb032d016ec238405bb08db016ec236405bb07df016ec076c05bb0331016ec0cd405bb0389016ec127405bb0341016ec27c405bb05d3016ec32dc05bb0483016ec0b8c05bb0c07016ec043405bb0121016ec14d405bb0375016ec11f405bb0205016ec0dc405bb0755016ec0dbc05bb02c5016ec10b405bb04eb016ec102405bb089b016ec0b6405bb070b02474081606620205819a808160906020584708081605c60205829a8081608fa020584b28081611b2020584838081609a20205844d80816199a048e800ac33bc002b0325000ac0ca4002b032d000ac0cc4002b0335000ac0e24002b0d0b000ac2144002b05cb000ac1e7c002b00150102c081405bb04a9016ec0d9405bb0a3f016ec2e9405bb0337016ec235c05bb08d9016ec2ba405bb08d5016ec236c05bb03a3016ec120c05bb03b3016ec0ccc05bb033f016ec2a5c05bb092f016ec2eec05bb0677016ec1db405bb032f016ec0cac05bb040f016ec0dbc05bb0371016ec294c05bb0131053e40816002a020582e580816064a0205819480816065a0205819880816066a0205868580816040a02dd80d480b760f8602dd83d580b7605ba04378474810de139e04378197810de065604378193810de0b66043780258324a05bb0cef016ec06a405bb07c3016ec1eac05bb01bb016ec1e7c05bb0943016ec25dc05bb0679016ec2a5c05bb087d016ec073405bb02dd021bc0c9c086f0471021bc11cc086f032b021bc11bc086f0087021bc0cbc086f050b021bc0ccc086f08e7021bc249c086f0083021bc0cdc086f0a4f04b940b7605ba02d68102c33bc040b00150102c172c040b079f0102c0c94040b03290102c0cb4040b0d0b0102c0554040b07cb0102c0814086f0191021bc23a4086f0885021bc1fcc086f079b021bc2354086f08b7021bc0cbc086f0393021bc0cac086f0483021bc103c086f0d11021bc1b84086f0371021bc1234086f0761021bc1f84086f0b85021bc0c2c086f06e7021bc1e84086f0583021bc10dc096f03b1025bc061c0789048d867781236064a048d819481236065a048d846a812360726048d82418123611d2048d8197812360656048d844181236110a048d854381236133a048d83e58123608b2048d81a181236137e048d85168123606de048d8075829fa08b30885022cc220c08b30a11022cc267408b308d5022cc075408b3059f022cc04ec08b30b41022cc23441549) (ReplayFast.packedGroup 3 0x21780ed8085e0652021781968085e1a16021785d08085e17460217810b8161609fa0585827b816161426058583e68161601160c248273c33c409cf0cef0273c1fe409cf03930273c120c09cf033f0273c1f7c09cf03430273c241409cf07cb0273c076c09cf086b0273c2f1c09cf07b90273c068409cf03310273c0cd409cf02d10273c154c09cf091d0273c2c2c09cf09a50273c284c09cf04fd0273c02f409cf0cdb0273c04ac09cf013f0273c212c09cf08ff0273c068c09cf06c90273c067c09cf09090273c139c09fd055386788154e19de055383fc8154e0726055382418154e067e055383ef8154e0686055384828154e0f960553809d8154e01be055385d08154e1746055380dd8154e09fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34302c2c24140b0b01db02c2c0cc40b0b033502c2c04ac0b0b013b02c2c04f40b0b013f02c2c24740b0b0b0b02c2c26940b0b0a1302c2c13f40b0b00bd02c2c29cc0b0b084b02c2c23fc0b0b02d302c2c068c0b0b019f02c2c242409fd021786788085e19de021783fc8085e0726021782418085e067e021783ef8085e0686021784828085e0f96) (ReplayFast.packedGroup 0 0x2c2c33c40b0b0cef02c2c1fe40b0b039302c2c120c0b0b033f02c2c1f7c0b0b))))
def a3 : List (Nat × Nat) := [(10,0x5d12aa03901c00d405802600bc02f), (245,0x3581744aa810107203801a80b0042017805e020), (258,0x76a35819742f817804001f40f206102f00ec05a020), (267,0x35898d8bf25d22aa05f82020e407003501760ad04f024010806102f00bc052020), (366,0xd605d108083f813207e0308178076020), (473,0x1ac0cba10103f81f40dc06102f00ec05e020), (539,0x358840417406102f00ec05e02d), (556,0x19741a808504001fc0f206e030817807c020), (582,0x5d107e835010a08003f81840bc03e01780b404000e), (603,0x3581974aa808003e81e40c205e01780b4040011), (627,0xd6265d2e904041fc0e407003501780b004f026410806102f00bc05a020), (634,0x6b131a9748aa810107203801a80ba058024010805e01780b4040018), (664,0x6b1072035016008404001fc0fa079030817807602f), (676,0x2e895502020e407003501740b0042017805e020), (681,0x6b132e97482c210107002f01700b004f024010805e01780b4040018), (706,0x6b132e97482fe10107203801a809e04c824010806102f00e005e020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10982cc804260136010980848042e0c3e010b82168042e06c6010b81a38042e02a6010b848f824da00bb0cef002ec06c400bb006d002ec0d2c00bb017f002ec248c00bb0631002ec1b4c00bb079d04c84016e06de005b81928016e0652005b81968016e0662005b819a8016e149e005b81b88016e0b26005b853e8016e010e005b80418016e010a005b82f38191a00b30cef002cc005400b301a1002cc2f4c00b30181002cc21ac00b30bc7002cc0cdc00b30333002cc0cbc00b3032b002cc0c9c00b30c2b002cc06ec00b30d0b002cc0c9400b30329002cc0cb400b30331002cc0cd400b308d9002cc293c00b308d7002cc22dc00b308db002cc1fe400b307df002cc076c00b301b5002cc0e2400b3049d002cc192400b30851002cc0dac00b3005b002cc00d400b3033f002cc0d1400b3062d002cc1cc400b30aa9002cc0a6c00b3012b002cc04c400b30133002cc04d400b30059002ec047c00bb07b3002ec0dd400bb01eb037b40166064a0059819480166066e005981998016606d6005980d08016617a60059819780166065600598193801661856005980dd80166065a0059819880166066a0059846c80166149e0059846b80166116e005984ae80166036a005981b88016600ca005981648016614fa005980448016607ca005981b78016600ba0059841a8016610da005983d98016606ea005983958016600b2010b80d18042e173a0318802ec33bc00bb01bb002ec22dc00bb01a9002ec068400bb0bd3002ec06d400bb0663002ec0f4c00bb04fd002ec141400bb0319002ec0a8400bb005d0085c19a40217035b0085c068c021708eb034c400d619de00358192800d606520035819b800d60666003581b5800d6037600358197800d6065600358193800d6065a00358198800d6066a0035846c800d6149e003583ef800d603b6003580d0800d6036a0035824b800d6026200358099800d6026a0035809f800d6006a010b81b88042e023e010b841a8042e10da010b86958042e0f66010b81ba8042e12b6010b84788042e0346010b82478042e1386010b80cf83372006b02cd001ac044c006b0337001ac0ccc006b032f001ac0cac006b0327001ac0194006b0745001ac0284006b0399001ac2514006b034f001ac10cc006b01a3001ac0224006b00350085c23ac09fd005b86778016e064a005b81948016e066e005b81998016e06d6005b84038016e0376005b81978016e0656005b81938016e1a16005b81968016e0662005b819a8016e11b2005b85278016e11ae005b845b8016e11b6005b83ef8016e03b6005b80d08016e17a6005b80da8016e0712005b824e8016e0682005b84f88016e0ba6005b82418016e05c6005b802d8042e023e010b83d98042e06ea010b81568042e03d6010b80858046e0a26011b808d80476023a012380918085e07ca0217830c818aa021702c10085c0cc4021703350085c1cb402170a4d0085c042c0a9901eb819b807ae066601eb8197807ae064a01eb8194807ae065a01eb846b807ae036a01eb862c812c2023f01a9008fc198c023f03d30076c33bc01db071905da4016e064a005b81948016e065a005b81988016e066a005b81c48016e093a005b82e98016e0682005b819b8016e0666005b81b58016e0376005b81978016e0656005b846d8016e11b2005b80d08016e17a6005b81b88016e01da005b83d98016e06ea005b81568016e00b6011f808e8047e023e01eb8091807ae11e201eb830c8123a00b702c1002dc0b8c00b70483002dc0cc400b70335002dc1bbc00b704d1002dc1cb400b70a4d002dc123c00b7010b002dc016c0a99014f81718053e021a014f80908053e0dde072c8076c0cdc01db03330076c0cbc01db032b0076c0dc401db03410076c120c01db03250076c0ca401db032d0076c0cc401db03350076c0e2401db049d0076c174c01db036b0076c06ec01db03270076c236c01db03510076c236401db0a4f0076c235c01db08b70076c068401db0bd30076c238401db01a90076c06d401db06790076c198c01db03d30076c07ac01db011b0076c047c01db06930076c03b4029f008900fc403b605ea00ed81b8803b600ca00ed8192803b6065200ed8196803b6066200ed819a803b6053a00ed8341803b6090600ed80768053e142a014f83218053e06de014f81ab8053e08fa014f82828053e132a014f81fe8053e0b46014f80e58053e029e053880f5c0bd403d7033500f5c0d4403d706ef00f5c177403d7044d00f5c0d5c03d7034f00f5c14f403d7099500f5c20dc03d703c704c8403b600ca00ed8241803b601d600ed8076807ae021a01eb8090807ae07ca01eb8321807ae09a201eb823e807ae0b3a048e80c0c33c403030cef00c0c1fe4030307df00c0c076c0303086b00c0c005403030bc700c0c068403030bd300c0c1ee4030301b500c0c342c030301eb00c0c0e4c030304bb00c0c24140303048300c0c0cfc0303054900c0c1e7c03030bbd00c0c085c0303032b00c0c0cbc0303033300c0c239c0303093d00c0c2bbc03030b0700c0c0d64030301bb00c0c02e4030300bd00c0c04840303079300c0c11bc030307ff00c0c34c40303058500c0c11cc03030bc500c0c07440303018101a6c05fc069b046701a6c0d340b2300d702c8c043c0795058586788161619de058580ed81616127a058583fc8161607260585824181616067e05858583816160242058580868161601e60585806f81616124e0585845b816161222058583ef81616068605858482816160f9605858483816161182058585a3816160c1a0585858280792042f0cf1010bc33bc042f0015010bc1524042f0bbd010bc1e7c042f07f9010bc07ac042f0393010bc120c042f033f010bc1f7c042f0343010bc2414042f07cb010bc076c042f086b010bc2f1c042f01a1010bc2f4c042f07b9010bc0c94042f0329010bc0cb4042f0d0b010bc0c9c042f04e7010bc0dc4042f0a9d010bc0dbc042f02c5010bc1614042f0ba1010bc2e8c042f021702c8c06ec0b23032f02c8c34c40f25) (ReplayFast.packedGroup 3 0x5d8095801760262005d809e8017614fa005d82cc80176111e005d81b8801760f22005d824d801760692005d802e8042e054a010b83168042e0cd2010b81a18042e067e010b80cf8042e085a010b843280d1a02130cef0084c1fe4021307df0084c076c021303310084c0cd4021303890084c127402130acb03474016e19de005b81998016e065e005b81928016e06ea005b80da8016e0962005b81958016e06de005b817a8016e137a005b81948016e065a005b81988016e066a005b85278016e116e005b83ef8016e03b6005b80d08016e17a6005b81c48016e093a005b81a08016e13e2005b82e98016e0906005b83168016e05c6005b819c8016e00b60109824d804260b46010981a48042600ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5985e3801660342005985e980166064a0059819480166065a0059819880166066a0059868580166066e005984ae8016611ae0059846c8016611b60059819980166116e0059852780166065e0059819580166064e005986158016603760059802c8016e177a005b84bb8016e0cc6005b81ba8016e1762005b817a8016e06de005b802d801760212) (ReplayFast.packedGroup 0 0x16619de005980c0801660352005983fc801660fbe0059843580166002a))))
def a4 : List (Nat × Nat) := [(26,0x1ac0ba210107f03901c00d405f82e813209004201fc0fa06102f00bc04200e), (44,0x1ac0ba255408083901c00d405802100bc02f), (118,0xf807203801a80ba05b82b414009e04e8264120084), (132,0x32e85f82020fe04201fc0dc06403081780a803e), (167,0xe046af0b082000fa0790308150076037), (192,0x1744aa810107203801a80b0042017805e020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59837c8226a002b0cef000ac06d4002b0325000ac0ca4002b032d000ac0cc4002b0335000ac342c002b04a1000ac005400b301a1002cc1ee400b30bd3002cc016400b70191002dc23a400b707f3002dc1e6c00b708d5002dc267400b70bcf002dc22dc00b7032f002dc0e4c00b704bb002dc157400b70a4f002dc0cac00b70483002dc0c9c00b70341002dc016c00bb08ed002ec017400db079f0036c2ef400db07bf0036c1e5400db040f0036c198c00db07a10036c344400db0cf90036c1b8400db036f0036c0dc400db0c6d0036c021c00db09150036c2a9400db00810036c01ec00db09e90036c268c00db0a7104c74017619de005d847680176064a005d819480176065a005d846a801760726005d8241801760682005d847480176065e005d819580176064e005d84ce8017606b2005d819880176066a005d8527801760976005d85e7801760f52005d8410801760fe6005d83dc80176036a005d867f801761a2e005d81b58017606e2005d84a6801760166005d8032801760592005d8331801761a22005d83f680176091a005d83b080176137e005d81858017606de005d82c98017605f6005d853f80176010e005d80dc80176010a005d8054801760d3a005d80508017603ae03c8802dc33bc00b708e9002dc0cbc00b7032b002dc0c9c00b70325002dc0ca400b7032d002dc235400b70393002dc120c00b70883002dc068400b70bd3002dc221400b70a87002dc06d400b701db002dc1f7c00b707f9002dc300400b70343002dc0cfc00b70c1d002dc198c00b70af9002dc2b8400b700df002dc13f400b704f7002dc2f4415650059867780166002a005980d08016617a6005983dc80166064a005986858016600b2005b854b8016e125e005b843e8016e039a005b85dd8016e00da005b81c98016e0906005b81a08016e0686005b83b08016e00b6005d83cf801760f7e005d83ca801760376005d83d0801760352005d857780176065e005d81958017606ea005d81b88017606de005d84a880176025a050a802dc33bc00b70059002dc21f400b70bbb002dc342c00b70015002dc068400b70bd3002dc01b400b70393002dc120c00b70761002dc0d0400b707b9002dc016c00bb01a9002ec0174023f07ed03ca4016e19de005b802c8016e10fa005b85dd8016e1a16005b800a8016e0342005b85e98016e00da005b81c98016e0906005b83b08016e125e005b854b8016e11da005b84358016e178e005b81928016e0652005b808f8016e0236005b802d8048e15de012381938048e065e032a808fc33bc023f087d008fc2eec023f092f008fc2a5c023f086b008fc2f1c023f01b5008fc344c023f0bf7008fc345c023f01bb05774016e19de005b802c8016e10fa005b85dd8016e1a16005b800a8016e0342005b85e98016e00da005b81c98016e0906005b83b08016e125e005b854b8016e11da005b84358016e178e005b81928016e0652005b808d8016e15de005b802d8047e0f9a011f83fe813f202370393008dc120c02370341008dc0cb402370cc7008dc02cc02370b8d008dc33240237020b008dc083c02370a13008dc1f34023700890612401b619de006d8476801b610d6006d85e3801b60342006d85e9801b6064a006d8194801b6065a006d8685801b6066e006d846b801b60666006d845b801b6065e006d8195801b6064e006d802d801b6177a006d833180e6a00b70cef002dc2a5c00b7032f002dc0cac00b70371002dc24bc00b7036f002dc021c00b70593002dc0c9c00b70851002dc21ac00b703b5002dc074400b701b5002dc0c9400b70329002dc345c00b7036b002dc344c00b70065002dc0b2400b70663002dc0fe400b70155002dc021400b700b304a24016619e2005986778016610d60059800a80166178e005980d08016617a6005983dc80166064a0059819480166065a005986858016603b6005983ef801660ff2005980c08016603520059802c8016e0726005b825d8016e120a005b82418016e0f96005b81a18016e067e005b81718016e00ba005b83cf8016e177a005b84bb8016e10b2005b80dd8016e1742005b809e8016e027e005b808d8016e153a005b802d801b60cc6006d8193801b608e2006d8195801b608de006d8162801b6085a006d83a9801b6065e006d8355801b60d2e006d8460801b60c3a0772802dc33bc00b70a9d002dc1f2c00b70393002dc120c00b70343002dc0c9400b70329002dc0cb400b707b9002dc1e7c00b70859002dc06ec00b70ba1002dc04fc00b7013d002dc04ec00b70139002dc04cc00b70131002dc0b8c00b701a1002dc2f4c00b701b5002dc342c00b702f5002dc126c00b705a3002dc064c00b7011d002dc0cbc00b708e7002dc244400b70927002dc24f400b708b7002dc0e3c00b7006d002dc016c023f036f008fc11a4023f046f008fc2194023f019f0595401b60f96006d8162801b60ea6006d849a801b600da0598808ec0d0c023b0325008ec0dd4023b00ff008ec1aac023b04b1008ec1d7c023b01c7008ec067c12c1011b86778046e177a011b80d48046e0216011b83318046e064e011b82398046e0656011b82378046e0bba011b81978046e0a0608c08085c33bc021707b90085c1e7c021708590085c2ef4021707f90085c1f7c021704190085c21ac021708510085c2ec4021709fb0085c0bd4021709010085c0bec021701710085c2174021708eb0085c2424021703a90085c0bcc021702e90085c251c0839005d8677801760342005d85e9801760726005d8241801760686005d819f801760a62005d8171801760f96005d825d8017610d6005d85e380176064a005d81948017606d6005d82358017611ce005d848880176124e005d849e801760656005d845b80176064e005d8615801760376005d82cf801760272005d809d80176027a005d809f8017600b6005d8234801761182005d806b801760bba005d81fe8017606e2005d83b9801760e82005d8279801760c3a005d815a801760ea6036e802dc2d1c00b700c9002dc275407f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x598192801660652005981968016611c2005983cc80166066e0059819980166065e005981958016606e2005981b580166059200598032801660f4e005982c98016606de005981938016606620059819a8016611b2005985278016611ae0059845b801660fd2005983f380166036e0059802c8016e0ec2005b865d8016e00da005b80598016e128a005b80a28016e00f6005b80428016e15be005b81cf8016e03c2005b80fa8016e1136005b84d58016e0196005a8036c0c9400db03290036c0cb400db08e10036c0cdc00db03330036c0dac00db032f0036c0cac00db036f0036c0c9c00db03310036c0cd400db08d90036c293c00db03890036c127400db05d30036c051c00db00d10036c140400db07ed0036c017400db083f0036c26ac00db01bb0036c13e400db0ce300fc4017600ca005d819b801760666005d8197801760656005d81938017611ae005d802d8017609f6005d84548017615be005d803882fe200b70065002dc22dc00b7005b002ec0e3c00bb04bd002ec013c00bb052301f14016e0e76005b83628259a00b302c9002cc019400b30331002cc0cd400b308d9002cc293c00b308d7002cc22dc00b308db002cc06dc00b30059002dc02cc00b70945002dc1cc400b700eb002dc021400b70343002dc23dc14d5005986778016611c2005983f480166036e0059819880166066a005981c480166093a005981a0801660ba60059865b801660906005980748016615ba005981cf8016603c6) (ReplayFast.packedGroup 0 0x16619de))))
def a5 : List (Nat × Nat) := [(10,0x2e895501c80e006a02c00bc02f), (44,0x3581744aa80fe07c03801a80ba05b82c4130084030817805e020), (46,0x6b032e955014209804801b80b005001d80c005e02d014809004001e), (133,0x8083901c00d405d82d81580a004e8264120084), (141,0x6b131a95501fc0e005d02b015009e04e024010006102f00fc05e020), (142,0x76b31b17442f00fe07c02d815c0a804e826410007f03a01b80bc03e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b0065c164c0197036f0065c0dc4019703270065c342c019703310065c0cd4019708d90065c293c019708d70065c22dc019708db0065c01d401970a810065c01fc0197007d0065c02040197007b0065c020c019700850065c2b7c019704fb0065c0b0c019700cb0091c20d4024709ff0091c18dc024704ff0091c1c940d8500cb81938032e116e00cb86748032e09fa00cb85308032e194e00cb83b08120a00eb0cef003ac1e7c00eb0337003ac0ccc00eb032f003ac0cac00eb0327003ac21ac00eb0901003ac06d400eb0325003ac0ca400eb032d003ac214400eb01bb003ac02e400eb00bd003ac0dd400eb0ca3003ac1f1c00eb0a3d003ac06fc00eb089b003ac017c00eb04fd003ac006409f1005f86778017e0f3e005f84298017e13fe005f85498017e0836005f820c820e200330cef000cc0cdc00330333000cc0cbc0033032b000cc0dbc003302c3000cc164c00330371000cc0c9400330329000cc0cb4003308d7000cc22dc00330b4f000cc182400330007000cc006400bf0061002fc01c400bf01cd002fc1a5400bf03bd002fc01e400bf01d101dd4017619de005d802c801760f3e005d800a801760f4e005d83cc80176066e005d819980176065e005d8195801760b26005d81b78017606e2005d8193801761a16005d8192801760652005d8196801760662005d819a8017611b2005d85278017611ae005d845b8017611b6005d83f4801760fce005d80db801760682005d82418017600ba005f85408017e00fe005f803e8017e0102005f803d8017e0106005f80428017e15be005f80f18017e0586005f85308017e03f2005f841a8017e13fe005f831b8017e09fe005f839281b0a00bb0cef002ec0ca400bb032d002ec238400bb079f002ec0cdc00bb0333002ec0cbc00bb032b002ec0c9c00bb0d0b002ec0cc400bb0335002ec236400bb0a4f002ec235c00bb08b7002ec236c00bb086b002ec06d400bb0389002ec127400bb01bb002ec017400bf07e1002fc1ef400bf011f002fc0dd400bf0cc5002fc017c00eb02bd003ac032c00eb0835003ac21b400eb09ff003ac2c3400eb0501003ac01d4024704fb0091c22a402470af70091c181c0247076f044d401d611c20075819b801d6066600758197801d6065600758193801d600ea0123827f8048e169e01238030819ea00eb02d1003ac0cdc00eb0333003ac0cbc00eb032b003ac0c9c00eb0763003ac226c00eb00f9003ac1bac00eb007503264047e19de011f83cf8047e10a6011f84358047e10a2011f84318047e05f2011f83ae8047e1946011f841b8047e02f6011f81de8047e0dea011f81d68047e0ca2011f81828133a00bb01bb002ec0ca400bb032d002ec238400bb079f002ec0cdc00bb0333002ec0cbc00bb032b002ec0c9c00bb0d0b002ec0cc400bb0335002ec236400bb0a4f002ec235c00bb08b7002ec236c00bb0389002ec127400bb05d3002ec0b1400bb005d008fc0dd4023f0cc5008fc017c023f00cb008fc20d4023f09ff008fc265c023f011f0091c13ec024708a90091c2b7c024702cf0091c181c024700710091c146c094d011f84708047e066e011f81998047e065e011f81958047e064e011f808f8048e09fe012385a78048e00c2067a808fc0cc4023f0335008fc0e24023f049d008fc174c023f00cd008fc2384023f08d7008fc22dc023f08d9008fc1d8c023f089b008fc016c0cf900cb85c78032e19d200cb828e8032e00c20b4e802ec33bc00bb0331002ec0cd400bb0389002ec127400bb0d0b002ec174c00bb0bfb002ec140400bb0341002ec120c00bb08e1002ec1e7c00bb0853002ec236c00bb0351002ec235c00bb08b7002ec236400bb086b002ec06d400bb0851002ec218c00bb07c7002ec2e9c00bb0ad5002ec328c00bb03af002ec06fc00bb0a03002ec226c00bb0357002ec034c00bb005b002ec32dc00bb00d101874016e149e005b80738016e01d2005b807581d3200b30cef002cc005400b307a7002cc1e6400b30337002cc0ccc00b3032f002cc0cac00b30593002cc0dbc00b30371002cc0c9c00b30d0b002cc0c9400b30329002cc0cb400b30331002cc0cd400b308d9002cc293c00b308d7002cc22dc00b3086b002cc1fa400b307e7002cc06dc00b30851002cc345c00b3036b002cc1f1c00b30065002cc0b2400b30059002dc06a400b709ab002dc162400b707eb002dc23ec00b70a81002dc14a400b70083002dc021400b700a9002dc0e7c00b703f9002dc226c00b701d1002dc1dbc00b703bd002dc073400b70621002dc329400b702af002dc15cc071d0059867780166064a0059819480166066e005981998016606d6005983d3801660f3200598197801660656005982c98016606de005981b880166065a0059819880166066a0059846c80166149e005983f4801660fce005980db80166071200598005801660682005982418016606ca0059802d8016200170cef0005c0b24001700650005c0cdc001703330005c0cbc0017032b0005c0c9c001708d70005c22dc001700b30005c25140017007b0005c021400170adf0005c0e7c001703f90005c13ec0017089b0005c0744001702c30005c002c00bb03bd002ec07340c41005b81928016e0652005b81968016e11c2005b819b8016e0666005b81b58016e065e005b81958016e0b26005b81b78016e06e2005b81938016e0662005b819a8016e11b2005b85278016e0682005b82418016e1976005b819c8016e00ba005b827c8016e03f2005b802d8338a00bb08e1002ec019400bb0337002ec0ccc00bb032f002ec0cac00bb0327002ec26ac00bb005d0065c01b4019704fb0065c22a401970adf0065c01c417f1006d846d801b6066e006d8198801b6066a006d8062801b60196006d81b1801b611320346802dc0c9400b70329002dc0cdc00b70333002dc0dac00b7032f002dc0cac00b70593002dc0dbc00b70371002dc0cb400b708d7002dc2e7c00b701f9002dc0b0c00b7073b002dc2d3c00b70007002dc0e3c00b70061002dc013c0d29) (ReplayFast.packedGroup 3 0x3750065c284c019707c70065c28f40197005f00f94017619de005d802c801760f3e005d800a801760f4e005d819b801760666005d8197801760656005d81b7801760f32005d81b880176064e005d868580176064a005d819480176065a005d819880176066a005d846c80176149e005d846b80176116e005d846d801760fd2005d83f380176036e005d80da8017600ba00cb8065804e6024601398540804e600fe0139803d804e601060139856f804e609f60139808f804e60d9601398674804e611360139841a804e613fe01398375813fa023f07a1008f4048e036a012380dd8048e01720123808f80dd2019703250065c0ca40197032d0065c23840197079f0065c0cdc019703330065c0cbc0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcb83cf8032e0b2600cb81b88032e064e00cb845b8032e064a00cb81948032e065a00cb85408032e15e200cb803f8032e00fa00cb80418032e010a00cb80f98032e106a00cb84ff8032e03d200cb831b8032e0e4a06c2803ac1e7c00eb0337003ac0ccc00eb032f003ac240400eb0325003ac0ca400eb032d003ac06ec00eb00b9003ac01d40197) (ReplayFast.packedGroup 0 0x32e06de00cb85e98032e0586))))
def a6 : List (Nat × Nat) := [(5,0x6b032e95502000ee068026012007f03700ec06002f01680a4048020), (12,0x3581744aa810007703401580a8028013407e0300178080032011), (44,0x1ac0ba255407203801a80ba04c02100bc02f), (45,0x6af2aa05841fc0f803f019009a03001780b405200e), (46,0x3581744aa80e40700350130084030817805e020), (47,0x3e01c80de06a02ec16e0a404f8260108036), (54,0xdb46b032e83e41a80b704f81840b2019), (58,0x6b02e895502000f807203801a80bb05602a013009004201fc0c003f01800bc04001e), (101,0xbf45d12aa03801a80bb05602a0130090037018007c030017808003c004), (143,0x2000f907203501760b705702b0150084), (145,0x6362fc84001f20e406a02ec1580a804201fc07e02f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x761003fc033400ff0029003fc2b8c00ff0ae7003fc0cfc00ff032f003fc29f400ff0ad5003fc2af406e9007d81a0801f60f96007d80da801f60ffa007d830d801f6073a007d808f801f60ec20ca68031c33bc00c700150031c1e9c00c7036f0031c1e6400c703710031c00e400c70d0b0031c009c00c703930031c120c00c703410031c12a400c7086b0031c1fa400c707e70031c06dc00c701b50031c0c9400c703290031c0cb400c700b90031c02f400c70063003ec20d400fb086d003ec01cc00fb0375003ec0e7400fb032f003ec284c00fb0891003ec244400fb00df003ec253c00fb033f003ec2c3400fb0343003ec1d84158d0073841a801ce12020073808f8017a00c70cef0031c164c00c7036f0031c0dc400c703270031c0e4c00c704830031c12a400c704bb0031c0c9400c703290031c0cb400c708510031c13f400c704f90031c284c00c707cd0031c224400c706090031c001c00c702c30031c00ac00c700610031c01c400c701cd0031c207400c706950031c0ef400c700790031c014400c701d10031c130c00c7053b0031c15ec00c705550031c276400c702b901ed400e619de00398685800e6004e003981c9800e60906003981a0800e60f9600398254800e60aba0039825d800e610d60039800a800e60fd2003983f3800e60f4e003983cc800e6036e00398250800e60072006381958018e065e006382358018e11ce006384888018e124e006380598018e14aa006381ac8018e06a60063845b8018e00fe006380408018e0262006380758018e010a006385a48018e16ce006384528018e0eca006383b08018e028a00638031801ce09f60073802c801ce10da0073862a801ce195e00738481801ce09fe007384db801ce0b5206c68031c11c400c704730031c33bc00c700b30031c0cac00c7032f0031c24f400c709270031c239c00c703330031c1f2c00c700650031c0b2400c702ab0031c17dc00c7044b0031c1a7400c701990031c230400c704670031c23e400c708d30031c18a400c706510031c072c00c7046f0031c1a8400c701c701874016609f6005985b0813f200730cef001cc342c00730027001cc0e4c00730483001cc0d04007307cb001cc12a400730015001cc1fa4007307e7001cc1e9c00730799001cc06dc00730325001cc0ca40073032d001cc0c9c00730371001cc0dbc00730039002cc017400b304fb002cc016400c7086d0031c018c00e709110039c249c00e7093d0039c29f400e7007d0039c03ac00e7094f0039c24fc00e7033f0039c1d8400e70c550039c32bc00e704690039c176409fd006380d38018e06de006381938018e09f6006381618018e0b26006381b88018e0f96006381928018e06520063868b8018e06d6006383d98018e1356006380328018e10de006384b38018e0c6e006383868018e0d8a0063825e8018e00c600738411801ce0a0e0073823f801ce00e6009b806280f6a00c705930031c0dc400c706c50031c0dbc00c702c30031c29f400c7038f0031c1b5c00c7007d0031c19ac0a89005d8509801760f9a005d84488017600f60a80802cc1f2c00b301b5002cc0c9400b30329002cc0cb400b304fb002cc13f400b30cab002cc020400b30085002cc2d8400b30713002cc0dac00b307d90514400e619de0039800a800e60f4e003983cc800e60b26003981b7800e606e200398193800e61a1600398013800e6072600398241800e6068200398254800e610d6003983f4800e60fce003980db800e6064a00398194800e610a2003980dd800e6198e00398059800e60172003981b5800e608d6003981ba800e6122200398493800e6127a0039802c800e6106a00398436800e6135600398437800e60fde0039802e800e60072006385a88018e01be006384a78018e067e0063860f8018e15a2006381858018e1206006381e28018e19660874801cc249c00730d0b001cc077c007301e7001cc18dc00730075001cc176400730063001c401d6127a00758234801d611820075862a8153a007302c3001cc176400730443001cc00e400eb0073003ac013c00eb072501c740176064a005d81948017606d6005d849380176116e005d849e801761222005d81b78017606e2005d81a0801760f96005d81a1801760ec2005d856b8017601be005d80738017601d2005d80758017616a2005d85728017603be005d837c8230200b30cef002cc249c00b308b7002cc12a400b3093d002cc0e4c00b30483002cc0d0400b300b3002cc214400b30203002cc2e2c00b30b2d002cc182400b300df002cc073400b3093f002cc0ef400b30765002cc19140ec1002786778009e002a002783f48009e0fce002783d38009e0f32002780db8009e036a002781928009e0652002781968009e06620027819a8009e0712002786858009e0cf20027819b8009e11ae0027846c8009e11b6002781998009e116e002785278009e06a2002781978009e0656002781938009e06e2002781b78009e0b260027802c8009e0f3e0027802e8009e0352002784cb8009e0b120027803a8009e0196002785e98009e06ca002782418009e0246002785408009e01060027804d8009e0202002781a18009e0fc20027808f8009e06ea002783658009e175e002782588009e0d7a002781a38009e004e013984ee8152a02030a810080c0214020300830080c04c402030bd30080c0b0c020303310080c0cd4020305cf0080c19e4020304a10080c2cf40203096b0080c13c402030bb30080c07f4020307670080c1154020301150080c0fac0203010101864048e03760123805c8048e107e03748065c16cc0197004b016b401d6068200758241801d606ca0075863e816ca00bb0cef002ec016400bb0015002ec1e6400bb0337002ec0ccc00bb032f002ec0cac00bb0371002ec342c00bb0325002ec0ca400bb032d002ec0cc400bb0335002ec236400bb0a4f002ec235c00bb07e9002ec1f9c00bb07a7002ec06dc00bb0389002ec017400eb0365003ac0e8c00eb0677003ac334400eb00cb003ac048c00e9) (ReplayFast.packedGroup 3 0x1ad0033c179400cf03e30033c019c0985006386778018e0072006383cf8018e1a16006380138018e0726006382418018e0682006383e58018e0952006384358018e002a006383f48018e0fce006383d38018e0f32006380db8018e036a006381928018e0652006381968018e064e006381b88018e06de00638031801fe00ba007f827d801fe00fa007f827e801fe106a007f8436801fe13fe007f827f801fe059e007f803f8026e023e009b85868026e073a009b83b48026e067e009b80268026e01b2009b858f8026e16620400803fc33bc00ff02c3003fc342c00ff0393003fc120c00ff0341003fc1f2c00ff04a9003fc21ac00ff0329003fc0cb400ff0331003fc0cd400ff0851003fc0d0c00ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e70033c1e9c00cf07990033c06dc00cf01b50033c06ec00cf00b90033c02f400cf046f0033c1f1c00cf011f0033c20fc00cf0ca30033c01cc00cf05d10033c1d8400cf03af0033c06fc00cf01ff0033c2b5c00cf08c10033c280c00cf00df0033c039c00cf00eb0033c03cc00cf06510033c228400cf0c470033c2f6c00cf01ed0033c148400cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a90033c24f400cf09110033c239c00cf00390033c1e7c00cf08530033c342c00cf03930033c120c00cf03410033c1f2c00cf03a30033c21ac00cf00150033c1fa400cf) (ReplayFast.packedGroup 0 0x33c33bc00cf00630033c0cac00cf032f0033c249c00cf08b70033c009c00cf))))))
def a7 : List (Nat × Nat) := [(19,0xd605d12aa03901c00d404c02100bc02f), (28,0x1744aa80e40700350174098042017805e020), (44,0x197cba455408f027813009002f00f8040010), (46,0x1974aa80e003700f806002f01680a4040011), (49,0x17e8ba255407203801a8098042017805e020), (51,0x1744aa80e4070035013008402f00fc05e020), (57,0x8003901a80bb05b82b81580a804f8260108036), (58,0x3b5997c1fc0e406a02380c205e02400b403a019), (62,0x1dac2000fe07203501760ac054024010806102f00c005e029010007c032010), (101,0xba40e406a02781300900420184044021), (145,0x31b17e42000bc05001fc07e02f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d0026c0204009b00850026c013400b70bbd002dc13f400b708ff002dc23cc00b7019f002dc068c00b70909002dc13fc00b70b23002dc1c2400b70375002dc27cc00b70a25002dc1e8400b702f9002dc0ba4088d004d867780136064a004d819480136065a004d8685801360662004d819a8013611b2004d85278013611ae004d845b801361502004d8042801360106004d804080136066e004d8199801360342004d85e98013610d6004d84288013619ea004d81b58013600ca004d81648013607f2004d80e880136077a004d80e680136009a005b827e8016e1346005b84368271a009b08b70026c1364009b08f30026c00c416bd00398677800e60342003985e9800e60f72003983f4800e60fce003983d3800e60376003985fb800e60072004d847d801360fd60662801cc33bc007307e9001cc1e9c007301bb001cc2fdc007301a1001cc2f4c007307b9001cc1f9c00730799001cc06dc00730329001cc0cb400730d0b001cc0134007307cb001cc02e4007300bd001cc13f400730a13001cc1f3400730039002dc0e4c00b70483002dc016c00cf079f0033c216400cf08a90033c309400cf07650033c1d8400cf06e705564016e19de005b81c98016e0906005b81968016e0376005b85fb8016e017a005b827e8016e1426005b84488016e01be005b80388016e0f9a005b80598016e0342005b85e98016e0f72005b86858016e06d6005b84888016e129e005b810a8016e0fda005b842c8016e0ffe005b84548016e0236005b800b8016e17f2005b83848016e0ec2005b803c8016e094e005b85568016e039a0532801cc33bc007304fd001cc224400730071001cc018400730037001cc19e400730563001cc0c8c007301bb001cc2f4c0073086b001cc06d400730329001cc0cb400730337001cc235c00730039002dc0ccc00b7079f002dc0cbc00b70859002dc0dd400b708a9002dc328c00b702cf002dc1b6400b70709002dc06fc00b702b7002dc129c00b7071d044d4013619de004d80dd8013617a6004d83f480136036e004d819480136065a004d819880136066a004d8685801360cf2004d81a0801360906004d8316801360726004d84ae8013611ae004d84708013610c2004d801c801360f3e004d842c80136009a005b86628016e0426005b80fc8016e0ac6005b84548016e057a005b856f8016e0646005b81678016e006e005b80308016e00e206d88026c33bc009b079f0026c214c009b03310026c0cd4009b0d0b0026c0d04009b04830026c0e4c009b08db0026c0d44009b08d70026c22dc009b08e10026c2364009b086b0026c1f9c009b07a70026c1e64009b01b70026c06d4009b03890026c1274009b08630026c0be4009b011f0026c328c009b05d30026c06fc009b0bfb0026c226c009b05010026c016c009b0cb70026c0344009b030f0026c072c009b00d30026c0d5c009b018d0026c133c009b090b0026c1c0c0af900398196800e611ae0039845b800e6066e00398199800e6171a003981b5800e615be0039839d800e600ca0039803d800e6071e0039802780f8a004f0cef0013c0054004f07e90013c1f9c004f07a70013c1e64004f01b70013c342c004f06790013c1284004f0027001cc0e4c007304bb001cc1574007304a9001cc120c00730341001cc1f2c007300390026c06a4009b00670026c0cac009b032f0026c239c009b09110026c249c009b03590026c22dc009b009b0026c0314009b09970026c032c009b04730026c11c4009b04890026c0aac009b01310026c0214009b01010026c11bc009b077d0026c18a4009b004d009cc0af402730765009cc1d8402730143009cc11a4027307e1009cc276c027309dd009cc1a74027302b1031a404060f3e010183d0820fa018b0cef0062c0cbc018b09270062c22dc018b08e70062c06a4018b03930062c120c018b03410062c12a4018b04bb0062c1e64018b07a70062c2404018b01b70062c19e4018b046b0062c2954018b01310062c02a4018b0b670062c1d94018b07610062c1fb4018b030b0062c1f84018b00c50080c21b4020309ab0080c32bc0203065b0080c106c05f500c5867780316035200c583f6803160fc200c5842c80316061600c58435803160fd200c583f3803160f4e00c583cc80316036e00c580da8031610a200c580658031607a600c582398031608e200c5838b8031600ca00c5816480316055600c580e680316030a00c580bb80316079200c5829d8031603ae00c5854180316055e00a0804dc0cac013701bb004dc02cc013700b9004dc11ac0137046f004dc1e7c107d006786778019e0072006780d48019e1a16006780138019e0726006782418019e0682006782548019e0976006784358019e002a006783f48019e0fce006783d38019e0f32006780db8019e064a0067833c8019e0942006784288019e064e006781b88019e06de006780658019e10da006784cb8019e12b2006784d58019e03760067868b8019e11ce006784938019e148a0067845b8019e0262006780318019e073a006781ba8019e191e006782358019e16ce006784528019e028a0c7a8031c249c00c709110031c239c00c703930031c120c00c703410031c1f2c00c7055d0031c1df400c706290031c315408d100398677800e61a1600398013800e6072600398241800e60682003983e5800e609520039825d800e610d60039800a800e60fd2003983f3800e60f4e003983cc800e6036e003980da800e610a20039801c8018e0f3e006380318019e0656006781978019e11ce006784888019e124e0067849e8019e06b20067845b8019e00ce009b803f8026e0fc2009b808f8026e08de009b862d8026e12e6009b83b28026e0286009b80408026e010a009b85a48026e1342009b83738026e0cc2009b85a98026e0fa6009b81de8026e161a009b84ee8026e10da009b86778026e124e009b845b8026e00b2009b82398026e08e2009b82908026e0d3a009b80268026e057a009b8158818d200ff0393003fc120c00ff04a9003fc1d8415dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4fd0033c268c00cf086d0033c2ddc00cf0d170033c0e7400cf093d0033c01fc00cf0c5b0033c2c740ec9005b86858016e0726005b82418016e0682005b83e58016e0342005b85e98016e065a005b83fe8016e1956005b80408016e07ce005b84798016e033e005b80d18016e1212005b827f8016e09c6005b81b58016e1222005b8493813ba009b0cef0026c0c94009b00150026c009c009b03270026c1e64009b03710026c1e9c009b036f0026c164c009b00390026c0684009b0bd30026c1ee4009b07e90026c1f9c009b01b70026c06d4009b03290026c0cb4009b03310026c0cd4009b0d0b0026c0cdc009b08d70026c2364009b08db0026c0ccc009b08b70026c293c009b032f0026c2a04009b) (ReplayFast.packedGroup 2 0x2dc33bc00b70325002dc0ca400b7032d002dc005400b701b7002dc009c00b70327002dc1e6400b70371002dc1e9c00b7036f002dc164c00b70039002dc342c00b7004d002dc0e4c00b70483002dc0d0400b707cb002dc017400b701a1002dc2f4c00b7086b002dc1fa400b707e7002dc016c00cf))))
def a8 : List (Nat × Nat) := [(19,0x5d12aa03901c00d404c02100bc02f), (28,0x17e4ba455407203801a80b104c82100bc03f01780b4052024), (38,0x1ac0bf45d12aa03901c00d4042017805e020), (45,0x17e8ba255407203801a80ba042017805e020), (49,0x1ac4cbe17e07f03901a808e030817806e02f01680a402400e), (63,0x6b132f83f81f00e4070035007c020), (77,0xbf610005001fc07e02f), (128,0x8002ec16e0a0)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d81b78013606e2004d819380136064a004d819480136065a004d8543801360976004d85088013609f2004d827e80136000e004d8161801361122004d80308013601be004d834a801360e5e004d80d68013600a2004d83b0801361292053a801cc0e4c00730483001cc0d040073032f001cc0cac00730371001cc12ec00730325001cc0ca40073036b001cc33f4007300b3001cc295400730065001cc0b24007307c7001cc04c400730085001cc02a4007303f9001cc0314007308a5001cc07440073033f001cc1fb40073030b001cc0f24007302fb001cc075c007301b900504009e19de0027800a8009e0fd2002783f38009e0f4e002783cc8009e036e002781928009e0652002781968009e06620027819a8009e1a1600278013800e60342003985e9800e60072004d819580136065e004d81998013611ce004d848880136124e004d819b80136149e004d81c9801360906004d81a080136009a005b82358016e00b6009b80338026e0352009b80808026e08de009b84b98026e0262009b80628026e0efa009b83b28026e0dce0aac8033c33bc00cf032b0033c0cbc00cf03330033c0cdc00cf03930033c120c00cf03410033c24f400cf01b50033c01fc00cf011f0033c11bc00cf0c5b0033c1d9400cf06e705564016e19de005b81958016e065e005b80268016e08d6005b85de8016e0f3e005b86858016e0666005b819b8016e0726005b82418016e0682005b81d18016e0342005b85e98016e127a005b84938016e1222005b84738016e0f72005b84358016e036a005b80dd8016e0136005b805c8016e017a005b847d8016e0ffe005b82378016e023e005b86518016e162a005b82e88016e037e005b856b8016e1182005b806f8016e01ce005b80748016e01e6005b84508016e17b6005b80f68016e0a42005b80f28016e0bca005b82f68016e01ee04c28026c33bc009b0d0b0026c0ccc009b03370026c0e4c009b04830026c0d04009b04bb0026c249c009b09110026c239c009b01a10026c2f4c009b00b30026c2954009b01310026c0314009b0b670026c1d94009b07ed0026c2ab4009b030b0026c24b4009b065d0026c21d4009b06fb0026c075c009b01d30186400e619de00398013800e60342003985e9800e60f720039800a800e60fd2003983f3800e60f4e003983cc800e6036e00398192800e6065200398196800e61a160039833c800e6064e003981b8800e606de003982c9800e60072004d80268016e0352005b802d8019e0726006782418019e0682006783e58019e00ce015385de8054e0202015383318054e0272015380ca8054e0236015381ce8054e06ea015383e68054e008a015381978054e1502015382b18054e11ce015384888054e124e015380988054e00f6015381918054e018a015384678054e16de0210808dc046c02a700830284404e619de0139817a804e60fce01398080804e6177a013983dc804e60fd2013983cc804e6108a013981ea804e605fe01398328804e6083a013984ca804e6090a0139817480ea2023707cb008dc32ac0237088f027e4019e19de006786858019e002a006780db8019e0f32006783d38019e0fce006783f48019e004e006781938019e06e2006781b78019e0b26006781928019e0072006780268019e00b6006781c98019e0906006781a08019e0976006780d48019e0342006785e98019e10d6006782508019e00ce011b84368046e16ee011b868b8046e11ce011b84888046e124e011b85228046e116e011b80988046e00c6011b80628046e06ea011b858e8046e08d6011b83b482d9a00cf0cef0033c0c9c00cf03710033c0dbc00cf05930033c016c00cf03930033c120c00cf03410033c12ec00cf01a90033c068400cf0bd30033c1ee400cf086b0033c06d400cf03250033c0ca400cf06630033c1fac00cf09fb0033c1ef400cf03d30033c019c0237036b008dc239c02370911008dc249c02370a45008dc04c4023700c5008dc075402370b1d008dc31ec02370769057e40316072600c5824180316068200c581a1803160ec209388033c1fac00cf07cb0033c164c00cf03710033c0c9c00cf01a10033c2f4c00cf00650033c0b2400cf00670062c13f4018b07cd0062c25c4018b01310062c0214018b08a50062c0fe4018b033f0062c0744018b0c710062c2fc411c9006781b88019e0592006780328019e0fd6006783e58019e0b26006781b78019e0342006785e98019e064a006781948019e065a006783fe8019e1956006780988019e010a006784528019e07f20067819f8019e03a2006786388019e17e208e4802dc33bc00b701a9002dc068400b70bd3002dc21ac00b701b5002dc0c9400b70329002dc0cb400b70331002dc0cd400b70851002dc0cdc00b708d7002dc236400b70333002dc22dc00b70a4f002dc0cbc00b70a81002dc04c400b70083002dc021400b7005b0033c1e7c00cf0bbd0033c040400cf06630033c0dd400cf06cb0033c26f400cf09fb0033c0bd400cf06bd0033c226c00cf03470033c065400cf01c30033c211400cf04cd0033c203c00cf063f0033c0c040fb9005b86778016e064a005b81948016e065a005b81988016e066a005b846c8016e149e005b819b8016e0666005b846d8016e0352005b80da8016e0712005b824e8016e19ea005b81b58016e0e26005b85bb8016e00ca005b81648016e0332005b83318016e0d9e005b83f58016e05ea005b83408016e0db6005b841b8016e17e6068e8026c33bc009b03250026c0054009b00270026c0c9c009b07990026c0dc4009b07a70026c0dbc009b05930026c00e4009b01a10026c2f4c009b07e90026c1f9c009b01b70026c06d4009b03290026c0cb4009b0d0b0026c013400b70393002dc120c00b70341002dc1f2c00b7005d002dc016c00cf0bbd0033c13f400cf07fd0033c32ac00cf00810033c020c00cf00850033c0f9c00cf08f30033c067c00cf01a30033c242400cf04ff0033c1c2400cf09b50033c142400cf039d0033c1e8400cf011f0033c2c54194d) (ReplayFast.packedGroup 3 0x4d819a80136149e004d8254801360976004d8508801360f32004d83d3801361202004d83f380136036e004d80268026e148a009b80988026e018a009b802d8026e0ed2009b851d80cfa00b70cef002dc1f8400b7030b002dc1b9c00b70839002dc160c00b703b1002dc0f3400b7018701e24013619de004d83cf8013610a6004d81c9801360906004d81a0801360656004d83f4801360fce004d83d3801360f32004d80db80136036a004d8192801360376004d805c80136017a004d80918013606ea004d80d4801360fea004d817c80136009a005b802d8026e0ca2009b82678026e02c2009b82118026e031e0a00802dc0dd400b702f9002dc055c00b7044704f6401360726004d8241801360682))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32d004dc2354013704a9004dc23a40137032f004dc0cac01370327004dc307401370663004dc0e4c01370483004dc0d0401370883004dc221401370a87004dc02e4013700bd004dc0dd4013704fd004dc21cc01370c31004dc1d9401370c5d03b04013619de004d81c9801360906004d81a0801360656004d8192801360652004d8196801360662) (ReplayFast.packedGroup 0 0x4dc33bc01370bbd004dc0ca40137))))
def a9 : List (Nat × Nat) := [(19,0x2e895501c80e006a02100bc02f), (28,0x1ac4cbc5d12aa04001fc0e406a02e81580a404a01900c205401800bc048004), (38,0x1ac4c6c5d12aa03f81c80e006a03301900bb058826012808a043019005e004), (45,0x4001fc0fd07c83801a80c805d8290130094), (51,0x2fd84001fc0e407003501760ac054026410806e03080f805e020), (77,0xbf255408003f81c00d405d826412008502f00fc06002f), (98,0xd6217e07f03e01c80d403201840a803e), (141,0x65d2e9155013c09003f80f806e03001780b4052008), (156,0x6a02ec1620a004e8264110084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d80268028e066600a384888028e124e00a3819b8028e06a600a381c98028e090600a381a08028e0146016183cc805860f4e016183e4805860fce016183f48058606e2016182c98058606de016185fb8058606e60161867b8058608d60161805a8058609fa016180b0805ee11f6017b83f58198a02c30cef00b0c342c02c3033300b0c0cdc02c3039300b0c120c02c3034100b0c24f402c3091100b0c224402c3003700b0c01c402c300df00b0c253c02c3033f00b0c1fb402c307bd00b0c22a402c3066500b0c309402c3051f00b0c118402c3076100b0c074402c309b700b0c276c11c900a386778028e1a1600a3800a8028e009a00a381998028e066e00a381c98028e090600a381a08028e127a00a384888028e0f7200a380dd8028e10d600a381928028e0cf200a385e38028e185600a384e68028e0ed200a3819f8028e129e00a3806f8028e01e600a385678028e095a00a381918028e0146016180fd8058602e2016183ef8250201470cef0051c21ac01470bc70051c0ccc014703370051c239c014703930051c120c014703410051c26ec0147098d0051c308401470c3d02b14013619de004d80dd80136064a004d8197801360136004d81b9801360682004d83e480136188a004d8241801361856004d81c98058200730cef001cc19e400730d0b001cc005400730153001cc06ec00730327001cc21ac00730325001cc214400730105001cc013400730393001cc120c00730341001cc026c007300390051c1e64014707a70051c1f24014707e70051c1fa4014703710051c164c0147036f0051c0dcc0147046b0051c02bc014704770051c1f1c014700a300bdc05ec030307ed00c0c2b440303066100c0c0c2c0303071700c0c062c0303079d00c0c0f140303018500c0c24b40303017700c0c0bfc030303c900c0c15dc03030cb300c0c0bb40849017b849e805ee0726017b8241805ee0682017b83b4805ee067e017b8642805ee01be017b8073805ee01d2017b8090805ee1122017b8269805ee096a017b827d805ee126a017b828a82302014703930051c120c014703410051c028c02f700b500bdc239c02f709bb00bdc24f402f7091100bdc06ec02f7076100bdc0d0c02f7017100bdc2b5c02f7033f00bdc038c02f7013b00bdc037c02f707ed00bdc101c02f7089100bdc1ef402f700fd00bdc13ec02f706c704b3400e619de00398192800e60136003981c9800e6090600398193800e6037600398082800e60072017b81b7805ee02f60181854b806061282018184948060606e2018181a1806061602033e80bdc33bc02f7032500bdc026c02f7039300bdc120c02f701bb00bdc076c02f707df00bdc1fe402f7034300bdc0cfc02f70b0100bdc349402f7017100bdc0dc402f70b0f01044026e19de009b81978026e0136017b83e480dca009b0cef0026c19e4009b03270026c06ec009b01050026c0c94009b03290026c0cb4009b0d0b0026c0cdc009b08d70026c2384009b03330026c0cbc009b036b0026c0dcc009b07c90026c20f4009b098d0026c2a6c009b08bb0026c026c009b03750026c0dc4009b036f0026c0554009b0b2900264054e19de015380dd8054e064e015384358054e064a015380db8054e02ae015380a9805ee0f72017b85e3805ee1856017b84e6805ee02c2017b81c9805ee0ed2017b8241805ee0682017b819f805ee0136017b8473805ee127a017b84dd805ee02f6018180b8806060fbe094080bdc33bc02f7086b00bdc06dc02f70bc700bdc0c9402f7046b00bdc0dcc02f7083d00bdc263402f70c2100bdc2a6c02f708bb00bdc30f402f70cf300f8405c60146002680b0c0c9402c3032900b0c0cdc02c3033300b0c0dac02c3009b00b0c0b7402a9015386778054e19e2015380db8054e0376015381938054e064a015384288054e020a015380a980586161e0161867f80586148e016181b98058603b6016183ef80586065e016182358058606660161819b805860726016184828058609060161805180586004e033e80abc0ca402af032d00abc0cc402af033500abc0e2402af04a900abc0d9402af033700abc0e8c02af033300abc026c0ced015386778054e06e2015380db8054e0376015381938054e064a0153801c8054e06de015386798054e020a015380268054e10fa015380aa8054e17760153804d8054e0666015384948054e066e015381c98054e0906015381a18054e1602033e8026c33bc009b0cf10026c1f7c009b07f90026c013402a7039300a9c241402a7048300a9c026c02a7034300a9c2c04067d01058677804160352010585888032e0196010586878161a01370329004dc0cbc0137036b004dc0dcc013700af004dc263406e9004d8677801360fbe004d80dd8013610d6004d819480136065a004d819880136066a004d81c480136093a004d819b801360666004d81978013606d6004d81b980136131a004d81ba801361702004d805680136015e004d841a80136020a004d84f880136040e004d858b8174a00730cf1001cc33bc007301bb001cc1e940073092f001cc26fc007308bb001cc2734007301db001cc0dcc0073032f001cc11ac00730333001cc0cdc00730393001cc241400730483001cc02bc007300a3001cc0cfc00730477001cc009c007301a9001cc26ac00730a1f00654009e06660027819b8009e0726002782418009e0686002781718009e11ce002784dd8009e127a002784888009e15ae0027856c8009e02760027807e8101a002b0cef000ac0c94002b0329000ac0cb4002b0331000ac0cd4002b0d0b000ac0054004f01b70013c1e64004f07a70013c1f9c004f07e90013c2404004f0027001cc0b94007302e7001cc0644007308e9001cc220c00730885001cc2084007308d5001cc26740073032f001cc284400730393001cc12ec007304a9001cc293c0073032b001cc0c9c00730371001cc0dbc00730593001cc00e4009b004d004dc2ef401370c1d004dc198c0137009b00a9c291402a7005d00a9c020402a704fd00a9c29c409fd) (ReplayFast.packedGroup 3 0x3430064c0cfc01930c070064c2cec01930a2b0064c03241135015386778054e0ff2015383ef8054e03b60153846d8054e11b2015381988054e066a015382418054e15520153809d834b201470cef0051c1f24014708510051c06a4014700cb0051c20d41331004d8677801360682004d824180136064a004d819480136065a004d84708013611b6004d819880136066a004d81c480136093a004d80aa8013603b6004d83ef8013613e2004d86038174a00730cef001cc005400730325001cc342c007300390026c12a4009b01570026c0cdc009b07c90026c0ccc009b032f01b9400e619de0039833c800e61a160039800a800e602a6003980dd800e6064e00398192800e60072004d80d0801360f72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x161819a8058607120161824e805860c920161842880586009a0161806480586152e016184978058610fa016185748058606e2016181b7805861776016181e0805860906016183168058617fa0161844580586068a016183478058602860161809d8237201930cef0064c2384019308db0064c2364019301db0064c1f7c019307f90064c054c0193) (ReplayFast.packedGroup 0 0x161867780586064a0161819480586065a016184708058611b60161846c805860662))))
def a10 : List (Nat × Nat) := [(10,0x1744aa80e407003500bc02f), (19,0xcbe0f804001fc0fa07a0308178076020), (28,0xbf45d12aa03901c00d405d02100bc03f), (38,0x35817441fc0e406a02c00fc06102f00ec06e020), (77,0x32f17e41c80ba04201fc07e02e), (81,0x5d2072035015e0980420184044021), (100,0x1ac0cba10107201fc0c205e01f00ec06e020), (101,0x5d2072035013c0980420184044021), (130,0x5d2072035017c0980420184044021), (169,0xed46b032e84040fe06102f00f8076020), (171,0xbf20fe07203801740b0042018007e02e), (176,0xd605fa2e883f81c80d405802100c205e01f00ec06e020), (184,0xcbe0f804001fc0fa06102f00fc076020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b001cc19e400730177001cc1da40073033f001cc060400730343001cc00e4026701bb0099c1e84026707ab0099c309c02670afb0099c11dc026700cb0099c04cc030f013d00c3c04fc030f050300c3c2f1c030f0b2b00c3c11a4030f066300c3c067c10c901818677806060fbe094080bbc33bc02ef07f90494400e619de00398685800e6064a00398546800e606e600398197800e606660039819b800e6072600398241800e6068200398488800e606860039849e800e60ec20039833c800e6064e003983cf800e6025e0039856b800e6024200398086800e611ce00398171800e60072017781b7805de058a017784d3805de0ea601778460805de098601778260805de01ae0177808780f2a025f0cef0097c06a4025f01050097c1ee410b100398677800e6064a00398546800e606e600398197800e606660039819b800e6072600398241800e6068600398685800e60ec200398473800e60682003984dd800e6127a00398493800e61222003983cf800e6064e003983d2800e60f26003980d4800e61a4a0039856b800e61a6200398079800e6021a00398090800e6182e003984d9800e608ee0039832f800e606e200398168800e6120e00398460800e6168e00398489800e60222071a8002c33bc000b00150002c0c94000b03290002c0cb4000b03310002c0cd4000b03890002c342c000b08510002c0014007304a9001cc173c00730365001cc0cdc007308d9001cc1954007303a3001cc120c00730333001cc19dc0073032f001cc0dac0073085b001cc0dcc007307c9001cc263400730375001cc2f2c0073087d001cc2ba400730bbb05bf4001619de0005801c80016064e0005800a80016064a00058685800160cf2000580a6800160666000584738001612220005819b8001606a6000581c980016097600058241800160682000584dd800160146000580db800160f32000583d3800160f92000583f3800160fd2000581b8800160b26000581b78001606e6000582358001602f600058002804be0616012f8097805de155a017782ca805de039a01778496805de0cba017780bb8060608d2018184db806060df60181829d806060ca2018182308060603a6018184148060603120181841d8060608ee0181802a810f2025f0cef0097c19e4025f07e90097c015c025f030b0097c1fb4025f01d90097c1f84025f01d50097c0c94025f00150097c1f24025f03730097c11ac025f07a70097c1e64025f09010097c06dc025f0d0b0097c0ccc025f03370097c0e4c025f04830097c0d04025f093d0097c249c025f00ef0097c11dc025f065b0097c0af4025f02ad0097c2ca4025f02fb0097c0774025f041b0097c31ec025f06cd0097c21b4025f07d30097c0164025f01ef0097c2774025f00970097c007c011d00ef8677803be061600ef83f6803be0fd200ef83f3803be066600ef819b803be097600ef81c9803be127a00ef8473803be10d600ef8428803be15a200ef838b803be038e00ef83ce803be039a00ef80c2803be02ee00ef8234803be079e00ef829d803be0ede00ef80e5803be105200ef8187803be01de040a802bc33bc00af086b002bc015c025f0b1d0097c2e6c025f086d03314015e0196005782bf8015e10da005786578015e191e04fe8002c0ccc000b03370002c0e4c000b04830002c0d04000b09270002c1da4000b033f0002c252c000b01130002c04b4000b012f0002c04d4000b013f0002c1d14000b04e90002c134c000b08c10002c0e3c000b09350002c001400af00f5002bc015c0785017b8199805ee066e017b81c9805ee0906017b81a0805ee1222017b8473805ee00fe017b83b0805ee0686017b8062805ee0352017b8096805ee025e017b809e805ee02f60181819f8060603020187823b8061e0f8e018784d58061e0196018783318061e05ea018785f88061e08d2018783378061e032a04d680c0c0ccc0303033700c0c03fc030305b700c0c1b7c030309d30460405ee0666017b819b805ee0726017b8473805ee1676017b82168230201470cef0051c0534014703330051c0cdc014708e70051c0e4c014704830051c0d04014709bb0051c2444014703270051c21ac014703250051c2144014700a300bdc2a5c02f7092f00bdc21f402f703b500bdc250402f7092900bdc33ec02f7037100bdc0dbc02f701cd00bdc074402f7034300bdc031402f7033f00bdc0b4402f702c500bdc04fc02f702e300bdc18bc02f706f302024028e19de00a381998028e066e00a384738028e072600a382418028e068200a384dd8028e122200a381948028e065a00a380ed8028e0fbe00a383fc8028e021200a385778028e068600a3819f8028e026600a3809e8028e027e00a381718028e0146017b8235805ee059a017b8089805ee0a2e017b838d805ee03a2017b8286805ee039a09228051c0ccc014703370051c0e4c014704830051c0d0c014708e70051c0d04014709bb0051c0dcc0147098d0051c028c02f7037500bdc2cac02f70c4500bdc175c02f7019f00bdc308402f7066300bdc071c12c1014d86778053610d6014d8192805360652014d842880536065e014d81b58053606e6014d83e480536131a014d832d8053606ea014d80a6805ee0726017b8241805ee0682017b80b5805ee152e017b8497805ee10fa017b81da805ee06e2017b81b7805ee039a017b85dd805ee03a2017b8164805ee057a017b83b0805ee0686017b807f805ee02f60181819f806061316018183e281f4a02f7011302a8405ae19de016b81c9805ae0906016b80ed805ae0fbe016b83fc805ae0686016b819f805ae01fe016b8515805ae12c6016b83b9805ae027e06ee80a6c33bc029b083d00a6c1f24029b032700a6c0c94029b032900a6c0cb4029b085100a6c0584029b01a900a6c028c029b095300a6c1ee4029b0c2100a6c198c029b07eb00a6c23b4029b02f500a6c1f7c029b07f900a6c1064029b0bcd00a6c0bec029b0a1d00a6c1f4c029b09e100a6c2194029b014d00b5c05ac02f705a300bdc0bbc077d) (ReplayFast.packedGroup 4 0x45619de0115833c804560f3e0115819980456066e011582548045603760115809780456124e01158685804560726011582418045606820115848880456127a011583b08045606860115856b8045601be011585a880456095a011580868045601d201158162804560976011581a980456151a011582b28045610d6011584288045610c6011583e3804561946011585d38045615aa011580df8045603de0115846080456022a018780d08061e0ffe018784c78061e0b42018781678061e0bda018782488061e01ee0187815d8061e0ea60934808ac33bc022b07c7008ac2e9c022b00e7008ac0384022b02c5008ac06ec022b0d0b008ac120c022b0341008ac1e7c022b0853008ac0ebc022b035f008ac280c022b0651008ac1184022b0c47008ac034c022b082b008ac1d64022b01ad008ac10e4022b03fb008ac0454072d01338677804ce0cf2013383cf804ce037601338097804ce1a1601338546804ce06e601338197804ce06660133819b804ce072601338241804ce06820133849e804ce124e01338488804ce1602013384a7804ce068601338070804ce01be013383f0804ce023e013385a8804ce10b20133823b804ce095a0133805d804ce09fa013384d1804ce135201338436804ce0bb20074801cc33bc00730325001cc005400730005001cc2a3400730373001cc0cbc00730333001cc0cdc007308e7001cc342c00730393001cc120c00730341001cc26ec007304a9001cc0c9c0073))
def a11 : List (Nat × Nat) := [(2,0x5fa2e895501c80e006a02e810805e), (28,0x5fa2e895501c80e006a02c010805e), (43,0x17481fa0f907203801a80900420184044021), (81,0xbf45d107f03901c00d405d02c010806102f00f805c022), (119,0xcbe5d207e83e41c80d405b82c41300840308178052020), (138,0x65f2e915501fa0f807203801a80bb05b82b0150090042017807e03001700b4052024), (151,0x5d2072035017c0bc0420184044021), (153,0x17e4ba455408003901a80bb05602a012008403e81840bc03f01800b805a029), (166,0xcbc5fa2e883f81c80e006a02e810806102f00f805c022), (181,0x1ac420207f03080f8076037), (187,0x197c1fa0b0), (189,0xcbe5f92e903f81f00e4070035015c0ac04802100c205e01f00ec06002e01680a4048022), (192,0x197c1f20b0)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6983e3801a6066a00698527801a601ca0069806f801a601e60069825b801a6191600698232801a60b82006983cb801a60eaa00698214801a6185e0069848c801a618d207d2802ac33bc00ab01bb002ac21ac00ab0851002ac2f1c00ab0d0f002ac015c00ab056b002ac02c400ab005501434015e0f5e0958802ac02c400ab075b01424011e19de004780dd8011e036a004781a08011e0ed60047819f8011e192e004780598011e017a004785c88011e08be004781b58011e0ad6004784fe8011e196a004784d68011e0ade004785098011e1092004782708011e01be004780cc8011e002e004785508011e08ca004782e08011e0f2e0047854c8011e05ee0047852d80eaa002b0cef000ac06ec002b01b5000ac0cbc002b0329000ac0cb4002b036b000ac331c002b0331000ac02cc002b00ab000ac15ac002b09fd000ac2704002b0335000ac0d04002b0375000ac26b4002b0047000ac0e24002b0483000ac15bc002b049d000ac0ce4002b0393000ac284c002b0501000ac2c5c002b00d9000ac174c002b07df000ac01b4002b0a97000ac0c3c002b0d13000ac037c002b01b706324001619de0005868580016064a0005819480016065a0005800a80016000a0055847480156110600558442801560fe600558410801560f52005583cd8015611aa005584ce80156065e0055850880156072600558254801560656005581b980156090600558193801560f92005584fc8015612aa005581a08015617fe005584dd8015600a6005583cf801560f460055843f801560686005580628015608b20055809e801560352005584bb801560f86005586218015606ea005583fc801560f720055819f80156172e005582bf80156095608708029c33bc00a703290029c0cb400a708d50029c267400a703930029c120c00a703410029c26ec00a707f30029c208400a704a90029c1f2400a70bff0029c27e400a708830029c221400a70a870029c23a400a7032f0029c214400a7036b0029c00e400a707ed0029c1fe400a70053002ac116400ab0343002ac30ec00ab013b05164014e19de005383cd8014e0f52005384aa8014e0f92005384748014e065e005381958014e064e005380d48014e0f86005383d88014e14420662801cc33bc007308d5001cc267400730393001cc120c00730341001cc26ec007307f3001cc2084007304a9001cc1f2400730bff001cc1e6c007307a9001cc2554007309f9001cc23a40073032f001cc0cac00730327001cc221400730883001cc284400730d11001cc0cfc007301a9001cc044c00730a51001cc2e5c00730135001cc198c007307b1001cc1edc00730ac1001cc0e44007301a3001cc06c407310005867780016002a000586858001610a200058002800e6065600398236800e6065e003983e4800e6107a003984c6800e6149200398199800e611ce003980bb800e6030200398237800e608d60039819b800e60ed2003981c9800e60906003981a0800e6067e003981a1800e6137600398057800e610d200398394800e605c600398160800e601fe00398460800e6027a043e8002c33bc000b086b0002c0054000b03250002c342c000b06790002c0c9c000b0005001cc1e7c00730a8d001cc0dcc0073032f001cc0ccc00730927001cc0cdc007304a9001cc24f4007300390029c06dc00a707990029c1f9c00a707e90029c0dc400a700e70029c014c00ab0055002bc1f8400af09a1002bc1b9c00af0661002bc0c2c00af0b0d002bc0ec400af00570034c1f4c00d30a0f0034c21b400d301c70034c05d400d306510034c063400d303150034c072c00d3030f0034c039400d300df0034c2d4400b100558677801560f4e005581b7801560fd2005583f3801560f32005580db80156064a005585468015606e6005581978015606660055819b80156072600558241801560682005584738015606b2005582548015609760055848880156064e00558428801560ec2005581a18015600fe005580628015603520055809680156027a0055808080156132e0055823b801560196005583318015601fe005582db8015605ea0055809c80156122e0055836f8015609860055829d80156032a005583288015608d2005580e78015602f20055825980156105e0055848f80156035a06588029c33bc00a707a70029c0dbc00a707990029c0dc400a707e90029c1f9c00a701b70029c0c9400a70a8d0029c0dcc00a7032f0029c0ccc00a703370029c0e4c00a704830029c0d0400a704a90029c12ec00a709270029c244400a708e70029c0c9c00a706790029c1da400a7033f0029c2bec00a70a510029c06a400a7012d0029c040400a709970029c11dc00a700cb0029c198c00a701390029c065400a704b30029c015400a700530034c130c00d303a50034c0e3c00d3010f0034c01a409bd00e786778039e007200e783d38039e06de00e783cc8039e06e200e783f48039e0fce00e780db8039e064a00e7800a8039e000a00e785468039e06e600e781978039e066600e7819b8039e072600e782418039e095200e783cf8039e064e00e784358039e1a1600e780dd8039e026600e7819f8039e01ce00e983f0803a6023e00e984d0803a60dce00e98330803a6061600e9842c803a60fa600e98507803a60b0600e98586803a60d3e00e98436803a60ca200e9822880eba01cf0cef0073c0c9401cf00150073c001401cf0a8d0073c0dcc01cf032f0073c0ccc01cf03370073c0e4c01cf04830073c0c9c01cf04a90073c00e401cf01b70073c1e6401cf07a70073c1f9c01cf07e90073c0dc401cf036f0073c04cc01cf033f0073c19e401cf079f0073c06ec01cf012f0073c164c01cf08e70073c342c01cf03410073c26ec01cf093d0073c249c01cf09110073c1d8401cf03430073c2b5c01cf013b0073c037c01cf00e70074c03a401ef010d007bc2d4401ef0115007bc11dc01ef00bb007bc024c01ef05b7007bc13f401ef06df007bc101c01ef04c3007bc21bc01ef08c1007bc0b7c01ef00f700c3c16840775) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d8280801b6050e006d814b801b6093a006d8058801b60712006d84fe801b61382006d8154801b60596006d8163801b60a8e006d82ab8228a00d300050034c342c00d300550034c15bc00d308090034c06ec00d300690036c069c00db08350036c21b400db086f0036c27f400db09c10036c272400db02a90036c0b4c00db00d90036c1c8c00db04e10036c151c00db03130036c068c00db00110036c1cdc00db00e10036c270c00db04a50036c067c00db074b0036c16d400db02890036c1f6c051900698677801a6000a00698685801a600aa006982b7801a61012006983e6801a60726006980da801a60ad60069863f801a6198e00698058801a6199600698198801a611b200698696801a6050a) (ReplayFast.packedGroup 2 0x698677801a6036a006980ed801a6152e00698034801b6028e006d8143801b60162006d8055801b60ad6006d8689809e200d30cef0034c2a5c00d301b50034c0a1400d300b10034c02ac00d3056b0034c344c04ed005580dd80156000a005586858015600aa006982b7801a600d2))))
def a12 : List (Nat × Nat) := [(2,0xba255407203801a805e), (10,0xcbc5f92e803f81f80e40700350174084030817807e02f), (28,0x19741fc0fc07703801a80ba05782140bc03b), (35,0x3b59978bf05d02aa03f81f80e006a02e8160084030817807e02f), (41,0x5f907f03901c00d405d02bc10a05e), (42,0xe045f82aa03f01f00e407003501740b004202000fc06102f00fc05e020), (43,0x3b81a80d005f027c122084), (52,0xba00fe07e03e01c80d405d02c010808103f018407e02f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a70073c15bc01cf08090073c1ffc01cf08ab0073c2d3401cf003f0073c01c401cf05710514402ce101200b383e6802ce068200b38241802ce072600b38198802ce11b200b3846d802ce12ba00b3819a802ce149e00b3819d802ce151600b38280802ce0ba600b380a3834b200ef0cef003bc342c00ef0341003bc120c00ef0047003bc01a400ef0015003bc21ac00ef0005003bc128400ef0851003bc2f1c00ef084f003bc343c00ef0057003bc15b400ef0569003bc15ac00ef02a9003bc1ff400ef00770059c0ca4016704650059c02ac016701db0059c24bc016704630059c021c016702c30059c305401670af3022f402ae0ad600ab83fe802ae072600ab865f802ae11c20cc0803bc1ff400ef0341003bc120c00ef0393003bc0cb400ef036b003bc257400ef0675003bc0cec00ef00d902804005619de00158435800560cf200158002800560ace00158191800561a16001584288005603760015800a801de0952007785e9801de1772007785c9801de12b20077802b801de13fa007780d4801de0ade007783e6801de00ee00ab80db802ae0f3200ab83d3802ae015600b380598039e08be00e781208039e045200e7846b8039e153e00e781678039e058600e7801b8039e00c200e7803881b62015707cd0055c0a040157024d0055c08c4015700170055c10ac015700710333401de19de007783e6801de10a2007780dd801de10d6007785dc801de12b2007780d4801de00ae007780d0801de09520077819b801de174a007780da801de00d200778023801de015600778059801de17220077822f801de06d60077813d801de04fa0077813f801de0f8e0077846c801de166e00778194801de0caa007780a0801de165e007785e1801de00ee00e782e08039e0f2e00e7854c8039e085200e781a38039e0ac200e7829d8039e019e00e780e68039e01f600e78414814ba01570cef0055c011c015700690055c1064015701a10055c06ec01570bb90055c21bc0157041b0055c0aa40157086d0055c1f340157035d0055c0da40157031b0055c0c74015708510055c21ac015709590055c06a4015700570055c20d401570ba50055c12a4015701b50055c2494015703410055c0a04015702910055c0a4c015704830055c02ac01cf02cb0073c0b1c01cf02e30073c2cbc01cf03650073c09d401cf03670073c0cb401cf03890073c1f1c01cf036d0073c231c01cf03770073c02c401cf07970073c33fc01cf01db0073c137401cf08f50073c0d5401cf00c70073c114c01cf037b0073c0e0c01cf03210073c0e0401cf037f0073c0c7c01cf037d0073c01dc01cf05c10073c0de401cf0a990073c0bdc01cf01650073c195c01cf07d30073c14440b4500b181a0802c6090600b181b2802c6071200b18463802c6095200b18597802c6065a00b18194802c60f9a00b18154802c6178600b18126802c60a6e00b183c38228a002b0cef000ac06ec002b032f000ac0cac002b0327000ac0014002b0679000ac2144002b00150058c1fb4016307f90058c291c0163012f0058c24bc016300470058c06dc016307e90058c15bc016307cd0058c2024016300b10073c325c01cf00b30073c02f401cf0b910073c068401cf045f0073c0dac01cf056b0073c27f401cf083f0073c0cc401cf03290073c20d401cf086d0073c21bc01cf0d090073c119401cf04630073c315c01cf0ced0073c0b0c163500b18677802c6008e00b183f4802c60ade00b18404802c6036e00b183fc802c6125e00b1833c802c6065e00b18195802c6064e00b180dd802c60fda00b18097802c610a200b18523802c61a1600b181a0802c6090600b180588039e065200e782328039e08c600e785998039e055600e780308039e00e200e7803d8039e01be00e7802a8039e019600e7806d8039e199600e7822e8039e0a3a09c0806dc33bc01b7030b006dc011c01b707f9006dc1fb401b7086b006dc214401b70ad1006dc1c5c01b701c7006dc061401b7030f006dc072c079d00cb81a08032e090600cb81c98032e12ba00cb819d8032e066200cb819a8032e11b200cb85278032e055600cb83e68032e0e9a00cb82e98032e0b92089a8058c33bc016303930058c1fa40163056f0058c2024016307cd0058c06dc016307f90058c06ec0163032f0058c0cac0163032d0058c0dac01630cc70058c15ac016309fd0058c2704016308350058c21b401630b830058c2a8c016300370058c00ac01630c570058c2dd401630c3305114011e19de004783fc8011e10a2004784c58011e0f8a07d2800ac33bc002b01bb000ac0014002b0d0b000ac0054008f00470058c06dc016307990058c1e9c016307e90058c1194016304630058c15bc016302ab0058c1f34016308090058c02bc016300510058c2ccc01630c970058c02f4016300710058c0b0c016300070058c27f4016306070058c01e417f100518404801460f9a0051815580146068200518241801460726005185f68014600c2005180388014601be0051802a801460662005184ae8014611b20051819a8014606760051828080146196e0051806d8014615ee005182aa80146061e0051844d80146091e005183e08014600a204808057c15bc015f0b6902d8401560376005580da80156065a0055822f801560162005582e2827f2008f0cef0023c342c008f00050023c0054008f01bb0023c06d4008f032f0023c0cac008f03270023c21ac008f06790023c011c00ab0483002ac01b400ab0069002ac0154015f0c970057c02cc015f00bd0057c2e44015f045f0057c0dac015f056b0057c26b4015f08350057c21b4015f00af0065c076c01970a970689402be19de00af81c9802be11ae00af845b802be0ade00af8470802be034200af819b802be036a00af8428802be1a5a00af85fa802be01be00af85e1802be0b8200af85b2802be119600af81a3802be121a00af8004802be033203f08034c33bc00d307df0034c2eec10f900558002801561a16005580348015200db0cef0036c21ac00db01050036c2f1c1855) (ReplayFast.packedGroup 3 0xff831d803fe057e00ff80ce8156201d30cef0074c01a401d3086b0074c214401d30bc70074c213c01d30d0f0074c015c015500778685801de068200778241801de008e00778034801de002a00778002801de00ee00e982b7803a60f9a00e98404803a601d200ff82b5803fe13fa00ff84e0803fe106a00ff8436803fe01ee00ff8196803fe065200ff8232803fe178600ff850d803fe18ae00ff83808314a01ef0341007bc120c01ef0393007bc257401ef033b007bc140401ef0b1702e9403a619de00e982b7803a6036a00e98059803a6065a00e9822f803a60a8600e98194803a608ca00e985e1803a60ee200e983f5803a601ce00e9842c803a60f4a00e983e382eda01cf01a50073c0b2401cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f70080c1e4c020300ff0080c15b4020308ab0080c13cc020304e30080c0b2c0203002f0080c1f4c020300430080c029c020304410080c29740203090d0080c11740203042f02d2403fe19de00ff817b803fe0f4a00ff80d3803fe0f2e00ff80d0803fe075e00ff8213803fe0fa600ff81eb803fe18f200ff80ca803fe0cb600ff822e803fe05f6) (ReplayFast.packedGroup 1 0x2030cef0080c00140203056f0080c1e5c020300470080c01a4020304190080c1e940203))))
def a13 : List (Nat × Nat) := [(10,0xcbc55407203801a80ba042017807e02f), (35,0xfd0720350160084), (40,0x1740aa80fe07e03501740ac05402100fc06102f00fc06002f01680a4040011), (42,0x32e17402580d405d02b010803f01800bc048011), (52,0xf90720350160084), (54,0x5d2072035017c0b00420184044021), (59,0x1978aa80e4070035017c0ba05802b010807e030817805e020), (85,0x7022e803e01c00d005d0278138098048823810006102f00f805e020), (87,0x17401a80be04802100c2021), (88,0xfe07002b012007e03e81e40c002f0100074032011), (89,0x1974aa80fe07e03e01c00d403f01840bc03e017808003e011), (101,0x65d2aa04b825812807f03e00fc03001780b4052011), (109,0x5801fa0f9072035016e08403081780a0020), (115,0xba0554050827412008403080f807603001780b405401f), (116,0x38117401c80e006a02f81740b0048821010006102f00f805e020), (123,0x65d07f03f01f007e030817803a019), (127,0xc685d007a03901c00d405d02b41520a104802100bc03e010007c03200e), (128,0xc6855407203801a80be05d02c015a0a904802100bc03e01d808003e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8090087c0cc4021f03350087c0e24021f049d0087c1924021f00d50087c030c021f01a10087c069c021f07cd0087c0cbc021f032b0087c0dac021f01050087c1f0c021f08ed0087c22ac021f0c490087c3144021f0b790087c120c14cd01058002804160ade010584048041600d2010580238041606620105819a8041607120105824e804160c920105806a804161a16010583e58041601860105806e804160342010580d380416064e0105816a8041609ea010586248041608ae010580458304a01bb0cef006ec0cc401bb0335006ec1f2c01bb0005006ec342c01bb092f006ec0b5401bb0393006ec30a401bb0483006ec04ec174500d580a280356028603448061c0cc4018703350061c069c01870a750061c29dc0187013b066d4029619de00a583e580296008e00a5803480296036a00a5843580296000a00a586858029610a200a585e3802961a1e00a5802b802960ada00a582b4802960ad600a58154802960ffa00a5804a80296065a00a5822f802960a8600a58194802960dca00a58017802960cea00a582718029608ca00a5819f80296008600a5802080296010200a5805380296098a00a58241802960e9200a584ab80296072a00a581c78029601d200a5806e81a92012b07fd004ac1f2c012b0331004ac28cc012b0335004ac04ac012b0389004ac336c012b049d004ac120c012b062d004ac0e4c012b0bfd004ac2364012b08db0347401de19de00778023801de00d20077800a801de036a00778435801de000a00778685801de10a2007781a0801de00ee009580528025603660095867f8025603b600958406802560fee00958589802560ade00958061802560ad60095841a8025610da0095808a802560f660095806a80256065a009581948025608ba009582e1802560a7e009582318025601ce009582b680256012a010582b4804160ef20105817a804160fa60105866a804160d7e010583e78251a012b032d004ac1174012b0329004ac118c012b02bd004ac06d4012b053f004ac117c012b0809004ac1f34012b0b7b004ac1d1c012b052b004ac2df4012b0061004ac01ec012b00950082c037c020b006b0082c2064020b08b30082c1a44020b068b0082c319c16bd00e7815e8039e0ade00e784048039e0f9a00e784668039e0d4600e780038039e103200e7840b8039e0b3600e784b48039e019a05d2806ac202401ab07cd006ac076c01ab0341006ac120c01ab0393006ac0cc401ab08d9006ac236c01ab095d006ac303401ab0335006ac293c01ab033b006ac037c01ab00f3006ac043401ab0c8b006ac140401ab05d3006ac022c01ab02e3006ac08ac01ab0227006ac14d40e5900c386778030e000a00c380528030e036a00c3867f8030e101a00c385898030e0ade00c384048030e03b600c380238030e00d200c386858030e034e00c380598030e07a600c3822f8030e01ce00c382b68030e01da00c382b48030e18a200c381ff8030e062600c3806a8030e01b200c384f88030e106200c3824e8030e018608f48073c33bc01cf056f0073c1f3401cf07970073c01a401cf0d0b0073c041401cf02f70073c1a6c01cf017f0073c163401cf0a8f0073c066401cf07d30073c109c01cf05690073c138c01cf004301d34029619de00a580238029600d200a580da80296000a00a5868580296021e00a582b7802960f9a00a584048029601ce00a582b5802960f6600a5809680296065a00a5822f802960a8600a581948029608ba00a5823280296178600a585f180296125e00a580ed80296014200a585cc80296112a00a585a78029607ba00a581a4802960ada00a5800b8029613ce00a580af815a2014302c90050c0ab4014308090050c1f34014300710050c01ec014300a50050c037c014305750050c297c014303a10050c028402330989008cc0c4c023302a3008cc1404023301190300404b61012012d81a0804b60906012d81c9804b611b6012d84ae804b60676012d8280804b60ba6012d80a3804b6096e012d8121804b6180e023e8073c15bc01cf08090073c06d401cf01a70073c02cc01cf03d30073c0cb401cf045f0073c150c01cf07c70073c0ca401cf04650073c2f0c01cf02c90073c1dc401cf07eb0073c039c025b07950096c076c025b0c130096c15b4025b0b4d0096c00fc025b00710096c15c41451010f86778043e008e010f80348043e036a010f84358043e000a010f86858043e0336010f85e38043e109e010f86878043e0ada010f82b48043e01ee010f81968043e0a86010f81948043e08ca010f8087804b60ad6012d83d6804b60f66012d84d7804b61362012d85f4804b6032a012d804383262021f05690087c15b4021f00f70087c117c021f02a90087c0d04021f04830087c19e4021f04a10087c069c021f07fd0087c17f4021f04e30087c00bc021f00ab0087c1f5c021f00dd0087c0354021f00d90087c010c021f00410087c029c021f04310087c0e54021f0a0d0087c0a54021f04c50087c1514070d00778685801de068200778241801de008e00778034801de002a007780da801de000a0077803b8043e19fe010f80ed8043e01d2010f82b78043e0f9a010f84048043e021e012d82b5804b613fa012d84e0804b601ee012d8196804b6022a012d82e1804b611920c52808ac33bc022b086d008ac20d4022b0797008ac21ac022b0851008ac2a64022b07d3008ac3454022b090d008ac1f74022b05a5008ac0bc4022b02eb048d4043e000a010f86858043e0682010f82418043e036a010f867f8043e03b6010f80748043e0ade010f84048043e0f9a010f83cb8043e008e010f80348043e0166010f81968043e08be010f81948043e0202010f82e18043e08c6010f86448043e08ba010f83e38043e0f26010f80828043e1156010f82718043e007e0b248082c0cb4020b08090082c06d4020b05c30082c0ca4020b04630082c3224020b045d0082c1f34020b03410082c120c020b01a10082c321c020b0c6f0082c0ffc020b08190082c205c020b00cd0082c174c12d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbc30096c286c025b0b5b05764046606620119819a804661012011983e6804660f96011983098046612fe0119819f80466049e01198241804660c5a011981c982ff2021f00050087c0054021f00770087c0294021f056f0087c2024021f07cd0087c1f2c021f010f008cc0cb402330329008cc2f0c02330727008cc01ec18d5010f80028043e002a010f803b8043e014a010f82b78043e1012010f83e58043e008e010f80348043e036a010f86858043e0662010f819a8043e0712010f824e8043e0c92010f806a8043e0186010f806e8043e021e01198194804660b86011982328046600ba04628087c342c021f00050087c0054021f00690087c011c021f00770087c1f2c021f00a50087c15bc021f) (ReplayFast.packedGroup 2 0x29600ee00a583e580296008e00a5803480296002a00a5800280296014a010f82b78043e0f9a010f84048043e021e012d84fe804b61382012d8096804be065a012f822f804be0652012f830981192025b056f0096c2024025b03310096c0cd4025b03890096c1274025b06490096c0354025b01190096c0dac025b03290096c1194025b))))
def a14 : List (Nat × Nat) := [(59,0x65e2aa03901c00d405d02c010807e030817805e020), (74,0x1974ba00fe07e03e013808403f81840bc03e017808003e019), (80,0xaa811107f03f017408003f01840bc03e01d80dc06002f01680a8040011), (82,0xcbc55407203801a80be05d02c0158084030817805e020), (97,0x32e97401fc0fc07c038013008404001b80c205001f00bc04001f), (106,0xed20fc07c02040fe061), (110,0x32e95501c80e006a02a413208404001fc0c205e02800bc04001f), (115,0xba00fe07c02400fc06101f00dc06002f0148098040019), (130,0x65d31a97e8aa810107203801a80ba05802b012008403f81840bc03e01d80bc04001f), (138,0x3901a80b005682a413e084), (140,0x32e83f01f00ac03f818407c03b017808003a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6be8042c33bc010b02f50042c21ac010b08510042c2404010b0b710042c1aec010b07d30042c1a64010b014b0042c05f4010b04210319401de19de00778435801de178e00778687816b2000300150000c06d4000300050000c01dc000307cb0000c027c000300a50000c15bc000307cd0000c2024000300dd0000c15ac000307b30000c021400030cff0000c0454000301db0000c03ac0003032d0000c117c000303290000c1174000305c30000c14fc000304630000c2d0c000304cb0000c2df4000303ff0000c0654000308030000c1aa4000300010082c15a4020b01c70082c1b8c063100eb80ed803ae101200eb83e6803ae0f9600eb8034803ae036a00eb8074803ae06d600eb8194803ae08ba00eb82e1803ae0a7e00eb8231803ae168600eb8200803ae166a00eb8098803ae0e8603ea8074c076c01d307cb0074c011c01d300690074c02a401d3033f0074c0d0c01d3053101d9402a6090600a981c98054a010b009f0042c0014010b00dd0042c15ac010b07b30042c0054010b00770042c0294010b056f0042c2024010b07cd0042c1f2c010b01b50042c03a4010b032d0042c117c010b05430042c0ca4010b045d0042c1194010b0bc30042c1c9c010b02ad0042c0b24010b06130042c01ec010b00850054c02a401d705710075c15a401d70b4f0075c0f7401d706ad0075c279c0ad900e9804f803a6000a00e9806e803a60ad600e983d9803a60cb600e983d6803a610da00e9841a803a6002a00e9803b803a6014a00e982b7803a6101200e983e6803a60f9600e98023803a600d200e98685803a6066200e9819a803a6071200e9824e803a60c9200e9806a803a601d200eb82b4803ae025e00eb8082803ae06d600eb8194803ae08ba00eb8232803ae178600eb802e803ae19ae00eb865e803ae08c600eb82b6803ae00f600eb8075804ce18520aa68097c33bc025f086d0097c20d4025f00470097c21ac025f08510097c0ed4025f08ed0097c2aac025f07dd0097c1fc4025f030301d64041619de010583f58041600d2010580238041606620105819a8041607120105824e804160c920105806a804160f66010583d6804160832010580da8041610d601058428804160fee01058082804be0ada012f817a804be05f6012f8480804be16e2012f835d804be0fa6012f834c804be0296012f80be804be084206328082c1f2c020b0d0d0082c2364020b08db0082c2bb4020b013b0084403a6101200e983e6803a60f9600e980d2803a6023200e98672803a606d600e98194803a608ca00e985e1803a6002e00e981ee803a600f60cbc806ec001401bb0015006ec01dc01bb009f006ec029401bb056f006ec202401bb07cb006ec011c01bb0069006ec06d401bb0d0b006ec069c01bb03d3006ec037401d30cff0074c203401d300e90082c0cb4020b01050097c15a4025f00ed0097c04b4025f05c30097c31ac025f0c6f0097c0494025f0cdb0241404b619de012d8213804b618f207d28082c33c4020b07cb0082c076c020b08090082c117c020b0ad30082c1f34020b0c510082c1b94020b09330082c0b2c020b06110082c2de4020b08bf0082c1e2c020b00a70082c120c020b08f50082c1604020b044f0082c25b4020b073d0451403a619de00e980da803a619fe00e980ed803a6034e00e98002803a60ade00e98404803a60f9600e98023803a600d200e98685803a605aa00e98061803a6072600e98076803a6090600e982b4803a6174600e9809d8302a01bb0005006ec005401bb0077006ec027c01bb00a5006ec15bc01bb0809006ec1f3401bb07cb006ec037401d3032d0074c0ca401d30bc30074c1c9c01d3007b063540376000a00dd800a8037600ee00dd804f80376014a00dd82b780376101200dd83e580376008e00dd803480376036a00dd868580376066200dd819a80376071200dd824e803760c9200dd806a80376018600dd806e803a601d201058194804160b86010582318041600ba04648074c342c01d300050074c005401d300690074c011c01d300770074c1f2c01d3009f0074c029401d3056f0074c202401d303310074c0cd401d303890074c127401d306490074c035401d300c30074c0cbc01d3032b0074c0dac01d301050074c046401d308ed02b44029619de00a5843580296000a00a5842880296178e00a58427802961a1e00a58052803a60ad600e9841a803a60f5a00e984d7803a6136200e98589803a6116200e985ac803a60fba00e983ea8333a014b0cef0052c0014014b0d0f0052c15a4014b086b0052c2f1c014b056d0052c213c014b00470052c01a4014b01b50052c342c014b01a70052c1ff4014b00950052c0cb4014b045f0052c1b94014b02cb0052c00bc014b04e30052c0cfc014b00430052c0204014b04830052c210c014b00ab0052c076c014b0a970052c24bc13ed009f803b8027e008e009f800a8027e036a009f80028027e1a16009f80528027e19fe009f80ed8027e01d2009f82b78027e0f9a009f84048027e013e012d82b5804b613fa012d84e0804b6022a012d8096804be065a012f822f804be0b86012f84bf804be1192012f819f8318a025b08090096c1f34025b01db0096c06d4025b012d0097c0dac025f03290097c170c025f04630097c2a84025f0c250097c037c15d9012d84bf804b61a1a012d819f8054a013f0005004fc342c013f01b5004fc33fc013f01db004fc03a4013f056f004fc2024013f07cd004fc1e5c013f07cb004fc011c013f0069004fc043c013f032d004fc117c013f0329004fc0404013f05c3004fc118c013f0c6b004fc00fc013f0125004fc01ec013f08f3004fc0fac013f009f02cc4043e19de010f80ed8043e0f96010f80618043e05aa010f80d08043e0f72010f81c98043e0f26010f82418043e1156010f85d18043e02760c0a8074c33bc01d307cb0074c011c01d300690074c21ac01d308510074c2f1c01d30d0f0074c015c01d300e90087c15b4021f05690087c15ac021f04830087c0254021f07fd0087c2de408bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f847a8027e118a009f80638027e116e009f85068027e0ad6009f802b8027e0f66009f83d78027e04ea009f829682fa200db04a90036c0cc400db08d90036c0cd400db03890036c0d9400db03a30036c120c00db06770036c1abc00db033f0036c1db400db0acb0036c0b4c00db01290036c049c00db013d0036c04fc15290001867780006008e00018034800060832000180da80006065e0001819580006064e0001843580006000a0001833c8000610a200018000801b60352006d80368027e00ee009f82d88027e0eee009f83bd8027e106a009f84368027e0f66009f83dc8027e0fd6009f817a8027e0cb6009f817d8027e010a009f838a8027e0ef2009f850c8027e0fa6009f83ee8027e0f9e) (ReplayFast.packedGroup 2 0x14b045f0052c15a4014b01b50052c015c014b056b0052c313c014b07fd0052c2154014b04e30052c1f1c014b00430052c1d44014b058f01454027e19de009f85e98027e1a1e009f82b48027e0552009f80cd8027e174a009f84358027e10a2009f81a08027e0526009f81488027e0906009f82fa8027e058e009f81b28027e0712))))
def a15 : List (Nat × Nat) := [(0,0x1978aa80e407003501740b004201840bc02f), (54,0x65d07f03f01f00e004201b80c005e01f008003a019), (59,0x2e803901a80b004882100c2021), (66,0x72035016c0b005702b014a0a004f8274132084), (79,0x2fc1740aa80fe07e03e01c80e006a02e812208403f018007c03b01780b4054020), (82,0x65c2e803f01dc0e006a034017c0ba04e026012208403f81800bc03e01780b4040014), (84,0x76a32e84040fe06102f00f8076020), (116,0x65d08083901a80b004201fc0c205e01f00ec05e020), (135,0x32e9740aa810107f03f01f00e005f02f016008403f81840bc05001f00bc04001f), (150,0x3901a80b705682a413a084), (151,0x2000e406a02d81600ac050027c13a084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5846c8029611ae00a5819a802960d0600a5849080296149e00a5803d8029601820c8a8020c1f34008301b50020c0cb4008305430020c0ca4008304650020c118c00830b330020c0b24008302ab0020c01c40083007b0020c1cec008305710020c0f840083004f01c740006002a000180da80006000a000186858000600d200018023800060002004183998010617a6004180d080106008200a58043802960ade00a582d7802960f9a00a580068029616d200a583d980296014a00dd867f80376022a00dd80ed8037601ba00eb80758040608be010181b5804060b860ba88075c1f3401d70d0b0075c2e9401d701b50075c03ac0203032d0080c0ca40203045d0080c170c0203053f0080c118c0203088f0080c2eb4020306b70080c1a9c020301310080c21e4020302d90080c0c5c0203049903c4403ae0f9a00eb85d2803ae095200eb80da803ae175200eb8045803ae045a00eb8117803ae12620220806ec33bc01bb07cd006ec0a0401bb0275006ec08c401bb008b05d540296008200a580028029617a600a580d080296010e00a582b7802960b5e00a585b4802960f6600a582af802960f9a00a580d4802961a1600a585d2802960e6600a580238029600d200a580da80296025e00a580ed80296013e00a5806e80296175200a58052803ae01120240806ec1f3401bb01b5006ec0cb401bb0329006ec117401bb0bc3006ec1c9c01bb0ce7006ec04c401bb09510147402960f9a00a585d280296095200a580da80296175200a5804480296178200a581258029612620248804fc33bc013f07cd004fc0a04013f024d004fc09d4013f008905d54021e19de008780d48021e10d6008784288021e144e008784278021e1a1e0087850f8021e076e008784588021e0d6a008785ac8021e106a008783ee8021e0faa0cce8020c342c00830ba50020c2f4c008300470020c01a4008301b50020c0014008300870020c33fc0083009f0020c15bc008307cd0020c02940083032d0020c117c008303290020c04cc008300dd0020c010401d7056b0075c045401d707b30075c170c01d704630075c117401d706150075c2eb4118d0041819480106000a0041804f801060ade004183e68010603b600418043801061a16004185d28010617a6004180da80106034e004181e980106008200eb82b4803ae025a00eb82e1803ae08c600eb8161803ae17ba00eb8461803ae020a00eb84c1803ae06ca00eb80de803ae074600eb8241803ae0fae00eb8357803ae0bf6033e8020c1f3400830bd30020c24cc0083002f0020c1894008300430020c010401d705f30075c213401d7028f0075c1b5401d70103021a40376026600dd805280376065a00dd81948037608be00dd803480376008e00dd80da80376010e00dd867f80376013e00dd80ed8037617a600dd80d0803761a1600dd85d280376000a00dd806e803ae0ad600eb84fe803ae022a00eb8154803ae08c600eb8354803ae058600eb8075804060712010181b280406074601018241804060d5e0101819f8040605c60101839f8040609ba01018093804060bc203da806ec04cc01bb00a5006ec0cb401bb0329006ec117c01bb0005006ec01a401bb0047006ec06d401bb0087006ec33fc01bb009f006ec15bc01bb07cd006ec076c01bb0d0b006ec2e9401bb0bd3006ec040401bb00dd009ac170c026b0463009ac0e24026b0bdd009ac0d94026b0983009ac0e8c026b0483009ac06f4026b06af009ac0cfc026b07d702fd404ce19de01338052804ce08be01338196804ce000a01338034804ce008e013380da804ce010e0133867f804ce013e013382b7804ce0f9a01338685804ce174a013385e9804ce0e66013381a0804ce052201338241804ce058e013381b2804ce071201338075804ce020a013382b5804ce022a013383d9804ce0b86013385d5809d2020b056f0082c0e24020b08c70082c2314020b07cd0082c0684020b01b50082c342c020b01a70082c2614020b0c810082c0f4c020b00430082c1704020b06d50082c320c0ad100eb8002803ae0ade00eb8463803ae118a00eb8194803ae0f9a00eb80d0803ae036a00eb806e803ae0ad600eb84fe803ae022a00eb8154803ae0b8600eb8354803ae167e00eb85b9812e201bb0005006ec15bc01bb08c7006ec231401bb07cd006ec06d401bb0101006ec170c190100a5867780296000a00a5803480296008e00a580da80296010e00a5867f80296013e00a582b7802960f9a00a580ed802961a1600a585d28029617a600a5825480296066200a5846d8029611ae00a5803680296066a00a581c480296037a00a581b2802960ad600a584fe80296090600a5808a802960f6600a585d480296179600a580458118a013f0cef004fc021c013f0d0b004fc2e94013f0bd3004fc06d4013f0005004fc343c013f0b13004fc15a4013f080d004fc1ebc013f0805004fc0aa4013f006d004fc15ac013f0751004fc117c013f07fd004fc00bc013f04e3004fc17f4013f07d3004fc0b2c013f0043004fc1f5c013f01bf004fc163c013f0843004fc06f41145008786858021e174a008785e98021e000a008780438027e0ade009f83e68027e013e00a5819680296065200a585e1802960e4e00a580988029600f600a5844e80296071200a581b280296074600a58241802960cee00a5835780296067e00a583b681cfa013f0ba5004fc2f4c013f04a9004fc2bc4013f0241004fc0934013f024b004fc0924013f02cd004fc044c013f0603004fc0b8c013f0141004fc1cfc013f089b004fc049c013f0135004fc04dc013f013f004fc2adc013f0707004fc1014013f096b004fc0acc0d65008786778021e17a6008780d08021e1a16008785d28021e036a008784358021e000a008784288021e0336008786878021e0ad2008781548021e00da008781968021e08be008782a18021e0652008782328021e013e008780528021e018e008780d78021e010e00dd866c80376171200dd83d9815aa018f0cef0063c118c018f0be90063c2034125d) (ReplayFast.packedGroup 3 0x6580d38019618d60065857a8019600f60065806d8019612e20065803283402020707cb0081c2024020708a50081c25fc020701250081c31ac13f900eb82b7803ae101200eb83b0803ae068600eb80758040e0202010380d38040e10de010385fb8040e13fa010384e08040e18c2010385508040e01be0acc8080c1f2c020308090080c1f340203056b0080c2bd402030c6b0080c323402030abf0080c00fc02030c350080c221c0ee500eb83e5803ae101200eb808c803ae0ad200eb84fe803ae182600c2806ec0d0401bb0483006ec0e4c01bb00a5006ec117c01bb0283006ec090c01bb022b006ec257401bb0653006ec218400b900a5824180296072600a5814e802960f9a00a58020802960662))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa50032c037400cb07cb0032c1f3400cb00eb0032c040c00cb033f0032c0194020b09fd0082c2704020b0aa10082c184c020b00df0082c1194020b00db06834019619de0065868580196002a0065800080196036e006583cc801960f4e00658002801960fd2006582b7801961012006580528019601ba0065808180196067e00658075801960f96) (ReplayFast.packedGroup 1 0x32c33bc00cb0d0b0032c005400cb00010032c06dc00cb07990032c1e9c00cb00050032c1fa400cb056f0032c202400cb))))
def a16 : List (Nat × Nat) := [(0,0xcbc55407203801a80ba05802100bc02f), (32,0x32e15501740ac054014007c03b01800bc040011), (50,0xcbc65d2aa03901c00d405f02e810806102f00ec05e020), (67,0x2e803901a80b004c0244108021), (79,0x39f84041fc0e005d02d815807e03000f805e011), (82,0x1da8aa80fe05d02b015008402f014007c03b01800bc040011), (99,0x17e01c80d405f8210050010), (110,0x15501fc0e005d02b015008403f01780a003e01800bc040011), (128,0x65d2e815501fa0f8070027810007f030817807c03b01800bc040011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b000ac06ec002b00150041c15bc010708090041c020c013b01b7004ec1e64013b07a7004ec1f24013b095f004ec0dcc013b045b004ec1194013b0b33004ec0dac013b02c9004ec0aac013b0037004ec0184013b0071004ec037c013b00c1004ec02d4013b09fd004ec2704013b0bf9004ec02740dfd00c1822d80306065a00c1819880306066a00c181c480306093a00c181558030609aa00c1825380306059200c18404803061a1600c181a080306196e00c1824180306072600c1846b80306111a00c1839080306071e00c1812c80306018200d181398034601b600d182e980346168a00d1806880376113600dd8187803761022071e8060c120c018303930060c2364018303310060c0cd4018302ab0060c2bdc018304d30060c226c0183048f0060c03d40889008386778020e0376008380008020e10d60083804180306065a00c1822d80306131a00c1803280306106a06848041c33bc010700470041c01a4010700050041c342c010700010041c00540107056f0041c06ec0107032f0041c020c01830b0f0060c33fc018303730060c116c018301db0060c0dac018300a50060c02d4018307570060c15ac018309fd0060c2704018307c70060c20d40183086d0060c21ec018301150060c20cc018302a90060c0b2c018305470060c118c018306a90060c015c018302c30060c0364018305570060c1d2c0183025d0060c1f6c04c100a586788029619de00a580ed80296161e00a5819880296066a00a581c480296093a00a580238029600d200a5840480296000a00a5868580296068200a582e9802960a0200a5848280296196e00a582418029605c600a58691802960a6a00a5846d8029611ae00a5807280296021a00a584b2802960ada00a584e080296180e00a584468029609b200a5812c80296082600a583aa80296058a021e8041c33bc010703310041c0cd4010703890041c1274010700470041c01a401070d0b0041c00540107056f0041c2024010701bb0041c21ac010700830052c0dac014b03290052c116c014b098d0052c22ec014b00650052c2ccc014b08350052c037c014b06870052c32dc014b05d30052c051c0a01008386778020e06620083819a8020e07120083824e8020e0c92008380238020e00d20083800a8020e0ade008384048020e0376008384358020e00960083804d8020e016a0083806a8020e08ca008382b58020e13fa008384e08020e002e0083864e8020e106a008381548020e09c20083802b80196131a0b80802bc098c00af026f002bc20dc00af02c7002bc155c04bd004b81988012e066a004b81c48012e093a004b81a08012e0ba6004b82808012e0906004b80a38012e05c6004b829a8012e11ba004b81c98012e12ca004b80868012e0242004b82ea8012e040a004b811f8012e131a023a800ac33bc002b01bb000ac21ac002b0851000ac1fa4002b0bc7000ac343c002b0057000ac01a4002b0047000ac15b4002b0569000ac15ac002b000d000ac03dc002b032d000ac1a14002b098d022d40036016a000d861f8003606d6000d84c68116a00030cef0000c0cbc0003032b0000c21ac000300050000c342c000308510000c06d4000300150000c0004001b01b70006c1e64001b07a70006c1fa4001b056f0006c1f34001b004b0006c12a4001b0bd30006c2e94001b01a10006c0194001b01a90006c16bc001b000d0041c157c01070b110041c20d40107086d0041c26ac01070aab0041c15e401070be30041c1f7401070a130041c2364010708d70041c070401070a310041c01ec010700c10041c0fbc010708cf0041c1f44010700130041c226c0107082501c74019619de006585d28019617a6006583f4801960ade006583d3801960f32006580db801960102006585788019600ca02408040c1f34010301b50040c0cb401030be30040c2f9c010303290040c02040107007b0041c020c014b04650052c118c014b06670052c334c014b00170052c1ecc014b086f02b44019619de006585d28019617a600658254801960fd2006582b7801960f9a006583cc80196036e006585788019614260065846b80196153e006585ec801961446006582bc80196049a0065803d8019613fa006584ef801960bfe038e8025c33bc009700050025c0004009707e90025c15bc009707990025c1e9c009709010025c1f9c0097086b0025c342c009708510025c0194009701a90025c012c014b07770052c02bc014b05b10052c1dec014b00450052c0124014b0aaf0052c1ee4014b09bd0052c0bd4014b07e30052c1ecc014b0ac90052c3254014b02fb0052c1064014b0b6b0052c1e0c014b03a90052c1f4c014b02f30052c2db40fb90065867780196000a00658000801960fd2006582b7801961012006583d3801960f32006580db80196002a00658032802960082045e8032c33bc00cb0d0b0032c005400cb00010032c06dc00cb07990032c1e9c00cb00050032c1fa400cb056f0032c202400cb00dd0032c1f2c00cb00650052c0dac014b03290052c1194014b005d02314019619de0065868580196002a0065800080196036e006583cc801960f4e00658002801960fd2006582b78019610120065806e801960f96006584808019610d6006580528019600ca00eb83f1803ae0fca00eb8035803ae114a00eb819f803ae01d600fb8185803ee01f601018436804060f660101865780406163a0101832d80406083602fa807dc202401f701b5007dc0f4c01f70af5006d403ae19de00eb8685803ae002a00eb8000803ae036e00eb83cc803ae0f4e00eb8002803ae0fd200eb82b7803ae101200eb8052803ae01ba00eb83e5803ae00d600eb8452803ae067e00eb8032803ae065e00eb83b0803ae068600eb8080803ae07da00eb81f5803ae13de00eb824f803ae12a200eb83d9803ae01fa00eb807d803ae022e00eb8672803ae06ea00eb84eb803ae159200eb8232803ae0ee600eb805f815b200d707cd0035c049400d701310035c0f7400d703df0035c25c400d704010035c01ac095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb54806ec15b401bb02bf006ec15a401bb00f7006ec020c01bb00d9006ec0b4c01bb0143006ec2bac01bb0b09006ec2d7401bb0b57006ec1d0409c900d18677803461a1e00d1843580346178e00d1842880346065a00d1822d80346131a00d1861c8313a013b0cef004ec0b2c013b056f004ec2144013b0331004ec03dc013b0335004ec0e24013b049d004ec1924013b00d5004ec020c013b0113004ec0364013b06e5004ec13b4013b056b004ec0d0c013b0c39004ec1ebc013b0483004ec0dcc013b0237004ec2fa4013b039305754020e06620083819a8020e07120083824e8020e0c920083819f8020e068a008382418020e0c5a008381c982ff2002b0cef000ac0004002b032f000ac0014002b) (ReplayFast.packedGroup 2 0x9d8677802760002009d8002802760ade009d8068802761a1e009d82b48027610d6009d85e3802760ada009d80238027600d2009d800a80276065e009d86858027610a2009d804e8031e06d600c781948031e08b600c782328031e131a00c7861c8031e08ba00c7806e8031e018e))))
def a17 : List (Nat × Nat) := [(0,0x65e2aa03901c00d405d02100bc02f), (6,0xcbc0e405d02c013c08403f80fc05c01f), (10,0x1978aa80e40700350174084030817807e020), (37,0x19741fc0fc07c03901600ac04201f80c205e02800ec05c020), (43,0x7e03e015c08003e01840bc04c0170064028011), (50,0x3901bc0d005f02c015e084), (53,0xaa817f037014007c03b01800bc040011), (64,0x32e1740aa80d405d02b0150084037017807c0300178080032011), (65,0x32e83f01f007f03e018407c020), (78,0x65e2aa03901c00d405d02c01580840308178040010), (82,0x65d2aa04041c80e006a02f81600ad04201f80c205e01d80b8040011), (96,0xaa816009604a01c80d405702100fc06102f00ec06002e01680a4040011), (104,0x32e03901a80ba058024410802e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa62808bc15ac022f0809008bc0684022f001f008bc29dc022f00e5044940416000a0105807a804160ad6010584048041600d20105823280416005e0105805480416002e0042806ec050c01bb014701424029608be00a5804180a1a008700d90021c1054008703130021c16f4008708010021c03940087002d0531400be19de002f8002800be0ad6002f8404800be0342002f800f800be1126002f801f800be01ca002f8599800be14ee002f80ed824ba001f0cef0007c0274001f08090007c011c001f00690007c0054001f00010007c19e4001f00050007c159c001f03230007c0294001f032d0007c0ca4001f045b0007c2634001f00f50007c1174001f056b0007c0ab4001f07fb0007c0374001f0a970007c023c001f056d0007c2f24001f04630007c03ec001f05690007c0b2c001f04e30007c00bc001f00430007c00fc001f00970007c1104001f0a6d0007c1dfc001f000f026d403ee19de00fb8587803ee152e00fb8406803ee03b600fb83cb803ee0ff600fb8404803ee182600fb817a803ee001e00fb850e803ee0fa600fb84f0803ee10ca00fb80cc803ee033e00fb81f8803ee007e08928047c33c4011f01db0047c2024011f02bf0047c007c011f08930047c025c011f00e50047c023c01f70313007dc1c0401f703ff007dc0b8401f70cb9007dc033401f70bef007dc228c01f700d704b640376000a00dd807a803760ad600dd83fd80376055a00dd84c6803760cb600dd833c803760ace00dd81918037608ca00dd816480376006200dd805480376002e00dd827180376005e00dd802180376007e00dd8053803760b7600dd81ec80376088200dd828c80376071e00dd835c80376056e00dd814f8260201530cef0054c15b4015300f50054c011c015300690054c1064015305690054c22ac015307eb05e6400c60ff600318156800c6003e00318449800c6007e00318053800c60a3200318252800c6006205ba8052c33bc014b009d0052c2024014b00470052c01a4014b00150052c0004014b032f0052c0014014b0d0b0052c2144014b03310052c0374014b07970052c2a5c014b01db0052c0294015300830054c02a401f702cd007dc149401f70113007dc0d0c01f7093b007dc0b8c01f70535007dc040c01f700fb0082c2634020b0b0f0082c28dc020b03750082c2034020b056b0082c031c020b07fb0082c1b94020b056d0082c15a4020b0bc90082c304c020b02f50082c2874020b04630082c003c020b09e10082c0d3c020b01990082c2b6c020b00df01f8403ee19de00fb854b803ee020600fb8054803ee068600fb80ed803ee033600fb807d8041608ea010582b68041602020105841a8041610da08328081c05ac019101018677804060ada010183dc804060f2e010182b5804060dca010182b4804061156010180768040607a60858807dc044c01f70809007dc149401f702cd007dc031c01f700cd007dc13b401f70835007dc21b401f70a2b007dc036401f709cb007dc1ecc08e900a586788029619de00a5806e80296152e00a580ed80296066200a5819a80296071200a5824e80296013a00a5840480296008e00a5803480296002a00a5800080296065e00a58002802961a1600a5842880296068200a584828029613e200a5865b80296014a00fb82e9803ee090600fb846d803ee11ae00fb8072803ee021a00fb8090803ee05c600fb8691803ee029e00fb8446803ee0dde00fb82b6803ee12ca00fb807d8040604b2010181ba80406146e0101852c804060ad6010182318040607ce010181628104a01f70cef007dc2a5c01f7080d007dc066c01f70005007dc1ecc01f7056b007dc03b401f7060502b44037619de00dd819880376066a00dd81c480376093a00dd832480376013a00dd840480376008e00dd803480376083200dd800a80376000200dd8002803761a1600dd802580376010600dd806a80376059a00dd829280376022600dd806e803ee131a00fb832d803ee01ea00fb82b5803ee018e00fb8372803ee0ada00fb82b4803ee115600fb83f582f3201eb0cef007ac21ac01eb0835007ac1ec400c900dd802380376066200dd819a80376071200dd824e803760c9200dd8034803761a1600dd800080376013a00dd840480376009600dd806a80376002a00dd804180376083200dd819780376000a00dd81b98037608ca00dd806e803d601ea00fb82b6803ee0f7200fb807d80406106a01018436804061066010183da804060cb601018037804060ad2010183f58040605ea0101804280bea00df01130037c202400df08490037c036400df01210037c286c00df04490037c01bc08f100fb82b6803ee08ca00fb8089803ee101200fb8292803ee033600fb81e9803ee0ad600fb83fd803ee0dca00fb82b4803ee115600fb8476803ee182600fb8054803ee0b7e00fb81a1803ee0a0a00fb8171803ee120e00fb82d1803ee0a6a00fb80cb803ee01f60101823f804060ee60101807e80c4201f70809007dc226c01f70a6b007dc124c01f700df028c403d600d200f58023803d6010600f58198803d6066a00f581c4803d6093a00f58324803d601aa00f581b9803d608ca00f5806e803d6022600f58404803d60a4a00f58166803d6018e00f583d6803d60f6600f5823a803d601d600f582b4803d6025e00f580b58032201d708090075c005c09c100dd86778037601ba00eb82b6803ae138200eb83dc803ae0dca00eb82b4803ae115600eb83f58216201bb0113006ec202401bb0525006ec0b3401bb00c7006ec069c01bb09fd006ec005c09c100c780d08031e101200c782b58031e196200c783fd8031e157200c780728031e145e08d6804ec33bc013b0047004ec01a4013b0419004ec0054013b0001004ec21ac013b0005004ec342c013b0851004ec15bc013b0bc7004ec213c013b0d0f004ec15b4013b0569004ec106c013b00d1004ec03dc013b0083004ec0274018f07970063c2a5c018f0b130063c2014018f080d0063c1ebc018f09930063c15ac018f045b0063c1b9406d5) (ReplayFast.packedGroup 3 0xdd823280376112200dd8038803760de200dd8155803760c9600dd828f803761a0a00dd81a4803760ad200dd8453803760d620474804ec19e4013b056b004ec1fec013b03e7004ec23cc013b047b004ec24cc013b019f004ec068c013b0569004ec2424013b056d004ec2824013b02c3004ec28a4013b04c9004ec11fc11ad000f86778003e002a000f80008003e000a000f86858003e00d2000f80238003e013a000f84048003e001e00dd822f8037606d600dd81948037608b600dd84c68037601ea00dd832d8037608ba00dd82b580376014a00dd806e80416020a0119808b804660ada011985e48046608c60119807d804660ad20119806c80466008601198189804660fb2011980088046601ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45b004ec15bc013b0465004ec0cb4013b036b004ec2024013b02ab004ec2244013b002b004ec00fc013b0061004ec01c4013b00df004ec0304013b06f1004ec129c013b009d0082c069c020b08350082c21b4020b00dd0082c0744020b03bd0082c0734020b03f70082c0af4020b02c30082c271408e900dd843680376034e00dd82b78037606e6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcef0007c0004001f032f0007c21ac001f00050007c2144001f00150007c003c013b01b7004ec1e64013b07a7004ec1f24013b07e7004ec1fa4013b095f004ec0dcc013b) (ReplayFast.packedGroup 0 0x1f))))))
def a18 : List (Nat × Nat) := [(7,0xcbc55407203801a80ba04201840bc020), (23,0x65d2fc15501f00e4070035015809e04201840bc03e01b8080032011), (24,0x2aa02e80bc05001f00ec06e02d010007c032011), (33,0x2aa02000fa06102f014007c037010007c03a00c), (55,0x2e802e810007f03e818407c03b016808003a011), (71,0x10107e03e016c06102f00f806e032010007c032011), (82,0xfe07e03e017407c03080f8074020), (84,0x17401c80e006a02c81600af0560210038018), (99,0xcba5d007002e813c08404001fc0f406102f015007c03c01d8080032011), (110,0x6362e815501bc0ae05602a013e09004201b00a003b01800b8052020), (117,0x4001f40c205e0168074032011), (122,0x1c80d405802bc13e084), (125,0xfc07203801a80af056827813a09904201840bc03e014808003e011), (128,0x5d007f03e01c80e006a02e815c0ad04f024010807f03e8184076018), (129,0xcba10107201fc0c205e01f00ec06e020), (139,0x65d2e803e01c009e04001840bc03e01b8080032011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x333004bc0cdc012f0393004bc120c012f0341004bc24f4012f0927004bc2444012f01a1004bc2cb4012f003f004bc037c012f094f004bc24fc012f033f004bc1d84012f07ed004bc1f84012f030b004bc036c012f065b004bc0bec012f041b004bc0694012f09fd004bc02d4012f0b53012a4024619de009180dd80246001e009180db8024600020091849380246000a009183f4802460ade009184468024606660091819b8024611ce0091868580246072600918241802460682009184dd802461692009183d3802460f320091825480246127a0091825d8024612220091867580246192e0091805c80246017a0091823580246165a009182b58024601be0091841a8024610da0091857f80246129e0091849f802461a120091819f802460ec20091806d80dd2001f0cef0007c0004001f03330007c0cdc001f08e70007c342c001f03930007c120c001f03410007c26ec001f03a30007c0cf4001f04a90007c24f4001f09270007c2444001f086b0007c0014001f06790007c1284001f01770007c0604001f00150007c0354001f033f0007c0d0c001f007f0007c05c4001f094f0007c3494001f01bb0007c04ec001f010d0007c0484001f056d0007c325c001f09c10007c189c001f0bc70007c26cc001f056f0007c003c0123001f0048c3064012302350048c15a4012308ab0048c2e5404a9001f86778007e0666001f819b8007e0726001f82418007e02ee001f819f8007e0302001f81a18007e05c6001f81d18007e067a001f806a8007e01b2001f81698007e160a001f81c58007e0a1a001f80e88007e039a09228007c2444001f093d0007c253c001f01210007c0434001f00f30007c037c001f03330007c0cdc001f08e70007c26ec001f08670007c1464001f08c10007c2d1c001f04930007c27ac001f082d04894000619e20001867780006000a0001868580006065e000180008003e001e001f82548007e17a6001f80d08007e003e009180d4802460122009780db8025e0f92009783f48025e0f1e009784af8025e04b60097822d8025e0ade009782d78025e0556009780038025e065a009785b48025e1356009785098025e11ae009780dd8025e04ae0097831e8025e111a009782938025e0e42009781c78025e013207108048c06a4012301a10048c12a4012300690048c011c012300870048c15bc012305af0048c2da4012300f50048c26ac012301bb0048c096c0123045b0048c09ac012302670048c09a4012302570048c0cb4012301410048c21a401230a2b0048c033c1135001f86788007e19de001f80078007e17a6001f82548007e0002001f81978007e10d6001f80028007e1a16001f84288007e003e009180db802460f32009183d3802460f92009183f3802460fd2009183c78024612be009181b98024604b60091822d802460ade009181558024605860091800380246065a0091861b802460662009185098024611ae0091801580246007e009180308024600e20091819a8024607ee0091837880246039a0091851c80246077a009182b58024603a20091841a80372003f000f000fc2f4c003f04a9000fc0004003f0005000fc342c003f0069000fc011c003f009d000fc02b4003f056f000fc007c012301a70048c03d40123025b0048c116c012302670048c09a4012302650048c09ac0123032d0048c0504012302cd0048c1954012303310048c2364012308db0048c0cd4012303890048c294c012303650048c04a4012301270048c04f40123013f0048c216c01230a950048c24c4012309fd0048c1ecc04ad001f85e98007e0952001f86858007e0cf2001f82b58007e0ff6001f800f8024608be009181408024604fe0091813e8024604b6009181988024611b20091846d8024611ae009180a080246131a0091819a80246188200918095830b2003f0cef000fc1fec003f0bd3000fc342c003f0851000fc0304003f083d000fc2634003f0105000fc0cb4003f045d000fc0ab4003f02bf000fc007c012308930048c025c012300a70048c0244022701ad0089c0efc022701b10089c044c02330c09008cc16e4051d011381a08044e0526011381488044e0906011383218044e0dfa011381b2823d2020b04a90082c0cc4020b08d90082c236c020b08d70082c0cd4020b0c110082c0e24020b012b0082c0d94020b03a30082c120c020b06770082c1db4020b0a53019f4030617a600c182548030608b600c181338030604d200c181328030604d600c1819680306028200c1832a80306066200c1846c8030611b600c1846b80306181e00c1844480306066a00c1809583042015b00470056c01a4015b04a90056c343c015b00d10056c15a4015b03310056c01b4015b08d90056c0cd4015b03890056c173c015b03650056c1954015b03a30056c216c0ced009d80238027600d2009d8254802760376009d803b80276034e009d807a8027613fa009d812d8027608b6009d81338027604d2009d81328027604d6009d815480276065a009d80a08027605c6009d8163802760226009d832a8027609ba009d81988027611b2009d846d80276165e009d819a8027610b6009d8243802760bc2009d807e802760812009d809e8101a00ef056b003bc003400ef0281003bc09ac00ef00ad003bc263404e9000f86778003e10d6000f80028003e1a16000f84288003e001e007780d4801de002a007783cc801de0f4e007783f3801de0fd200778480801de0ade007783bb801de015e007782d8801de0ef600778022801de0092007783dc801de0fc60077841a801de10da007784d5801de15920077817a801de192a0077817d801de0832007785b5801de0f06007781d4801de05e6007783e9801de16da07dc800ac33bc002b01a9000ac21ac002b0851000ac01a4002b0047000ac01dc002b0419000ac1ddc002b05b1000ac1dec002b07b9000ac20d4002b086d000ac300c002b09ab000ac1fac002b02f5000ac196c002b02fb000ac0214002b0715000ac1de4002b0a19000ac1f4c002b07dd000ac1f3c0d7d) (ReplayFast.packedGroup 3 0x99800780266036e009983cc802660f4e00998002802660fd2009982b780266111a009985a48026601220099804b8026600fe009980ea802660f920099825480266127a00998488802661606009986818026616c6009985578026601be009984a7831ea012f0495004bc2954012f0489010c4024619de0091800280246001e009183f4802460ade009183cc802460f4e00918480802460f92009180db802461a16009180008024606660091819b802460726009182418024606820091825480246127a00918488802460376009180488025e012e009984e080266016a0099805d802661a060099812a8026601be009984a780266067e0099806d802660ec20099856380d0a012f01bb004bc342c012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa783d38029e120200a780db8029e095200a7849e8029e034200a785968029e007e00a7806f8029e16c200a7806d8029e0ad600a7832d8029e10da00a7817d8029e195e041a804ec0ccc013b0337004ec1da415f5009986778026600020099847380266124e0099819980266066e009981c980266097600998685802660906009981a0802661376) (ReplayFast.packedGroup 1 0xa786778029e1a1600a780008029e066600a7819b8029e012200a7803f8029e013a00a781858029e0fda00a783f08029e000a00a780078029e0fd200a782b78029e0f32))))
def a19 : List (Nat × Nat) := [(0,0x32f15501c80e006a02e810805e), (7,0x2aa03901c00d405d02c010805e), (10,0x2e803901a80ba05802100c2021), (15,0xcbe17c0bc03901a80b004201fc0c201d), (59,0x32f17401fc0e407002e816009e042018007e02e), (72,0x55407203801a80ba042017807e020), (75,0xeac7032aa04b81740ac05401b80c803e01800bc01c004), (76,0xaa80e4070035017408402f008003e018), (78,0xcbe0fe07e038007c020), (83,0x55407203801a80ba0420178040019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21800080086151a0021843580086000a002186858008610a20021820c80086006600218431800860f8e002185d3800860042004581d7801160f32004583d3801160fce004586518011612020045841b801161072004580b18011612f20045850080116031e0045832780116075a004580bc80ef2006700330022c00f4008b04750022c02ec04e5003d805e800f6016e02788019c069c006701a10019c15bc006708090019c19e4006705670019c0c8c00670033001ec116c007b0475001ec0cb4007b00bb001ec0cc4007b0341001ec09c4007b0335001ec120c007b0147001ec0334007b038d001ec22d4007b0a4d001ec0384007b00e5001ec25d40c8100338404800ce017a0033805b800ce198a003381a0800ce04ee0033822e800ce0906003380a3800ce05c600338066800ce058e00338196800ce072600338551800ce09d6003381ff800ce11ae00338045800ce1786003380e6800ce01c200338113800ce10ee0033845e800ce086a003380b380c6200430cef0010c00140043000f0010c15bc004307fb0010c069c004301a10010c2024004301bb0010c000400430a8d0010c1e7c00430d0b0010c218c004307c70010c0be400430c5f0010c1efc004303af0010c076c004300210019c116c006703730019c0cb4006703310019c29dc006703350019c0384006700e50019c037c006700f10019c0e2400670b4b0019c1274006706490019c006c006704650019c002400670b330019c1464006702730019c0cfc006703450019c1e14006704a50019c120c006703e90019c171c00670033001ec03f412c9000983fd800261012000985a58002605f20009801d800260686000982418002607260008800dc33bc003707c7000dc1e7c00370a3d000dc0be400370863000dc2a3400370853000dc21ac00370851000dc2f7c0037067f000dc328c003705a3000dc20dc00370897000dc2f5417ad000983fd80026153e00098404800261696000984318002608ca000982df8002600360009828c800260f0a00098252800260012003d81f4800f61136003d8153800f601ae003d807c80fca007702f9001dc1f1c00770863001dc2024007702e3001dc0334007702c7001dc105c00770435001dc074c00770319001dc2904007702ef00b64008619e200218677800860f3e002180dd800860f8e002183df8008603b6002182b78008610120021868580086017a0021848280086003a0021828080086052e0021819d80086093a002180668008612ba002181c48008607fe002181968008601be002181948008611860021844e8008604660021832f82f0a003b0cf1000ec33bc003b079f000ec1f1c003b07bf000ec2414003b0d0b000ec0d04003b01db000ec15bc003b0809000ec00740043032d0010c0ca400430021001dc25f400770389001dc2fbc007700df001dc230c0077089d001dc118c0077065f05e14008610c6002184048008610a60021817180086019a0021816380086082e002181ff8008603a60021807080086140e0021852080086086a0021855d8008605de0318800ec0be4003b07c7000ec218c003b01a7000ec0684003b0809000ec29dc003b095d000ec235c003b00e1000ec0cec003b05d3000ec0b8c003b00cd000ec0b1c003b0417000ec10d4003b01d3000ec0c64003b0a41000ec0bbc02d9000f86778003e0002000f85468003e0f3e000f84358003e000a000f84928003e1a16000f83f48003e189a000f85e38003e1a1e000f80348003e008e000f82b58003e0ada000f82b48003e0836000f820c8003e001e001d822d80076065a001d807b800760176001d823a800760f8e001d84dc80076003a0021847080086072600218241800860686002183ad80cfa003b0cef000ec0004003b079f000ec1f1c003b09b9000ec2a34003b0d0b000ec2494003b0005000ec21ac003b0c4d000ec1fa4003b0bc7000ec343c003b0069000ec011c003b041b000ec1064003b000f000ec116c003b032d000ec0cc4003b0335000ec0e24003b049d000ec1924003b0839000ec0be4003b056b000ec15b4003b0569000ec03dc003b00bb000ec0aa4003b084f000ec06ec003b0853000ec29dc003b00e1000ec0394003b001d0010c0cfc004303450010c120c004300cd0010c0b1c004307350010c2aec00430ce10010c00f400430cdf0480400760ada001d82b4800760552001d82b58007609c2001d83ad800760e46001d80cc800760686001d801d800760ce2001d8477800760906001d851a80076032a03d08007c15a4001f056d0007c15ac001f079f0007c02f4001f00b70007c03dc001f032d0007c1174001f07c70007c20e4001f09b90007c003c003b08e3000ec0e24003b049d000ec174c003b075b02804003e0f3e000f83e38003e1372000f82b68003e0ad2000f81548003e0ad6000f8007800760a02001d814b80076093a001d8163800760e6a001d814c800760712001d801080076003a004581b080116118a0045818c8011605fa0045817480116083e09788007c1e7c001f07c70007c26e4001f056d0007c15a4001f02a90007c15ac001f084f0007c06ec001f00d90007c1384001f075b0007c1c8c001f03130007c0664001f07d90007c174c001f06710007c00b4001f0a790007c0384001f08ef0007c1274001f038f0007c2404001f01490007c23d4001f050f01444000619de0001843580006000a000186858000610a2000180008003e0666000f819b8003e0952000f8007801160f32004583d3801160fce004583f4801161202004582b7801160122004580d4801160eee00458057801160b62004583bd80116008a00498024802660f72009983f1802660f660099841a8026610da009985648026605ea0099864a8026605f60099820c802660f0600998374802660fa600998266802660ca2009985b680266060207dc8048c33bc012300010048c0ccc012303370048c21ac012300050048c342c01230091004cc01fc0133009d004cc029c0133056d004cc0264015b0b1d0056c21b40ad5) (ReplayFast.packedGroup 3 0x210048c011c012301b70048c1fe40123092f0048c214401230a470048c00140123000f0048c15bc012307fb0048c069c012301a10048c2024012301bb0048c000401230a8d0048c1e7c012308530048c21ac01230d0b0048c218c012307c70048c2e9c01230ca30048c0ebc012301bf0048c280c012306510048c071401230c470048c06b4012300450048c0ca40123032d0048c0124012300bd01b9401261012004981a0801260906004981c98012612ba0049854f8012612ca0049844d8012606760049806f8012601a6004982e980126019a030e8022c0684008b04650022c118c008b06a90022c2ccc008b02c30022c0aac008b006101fa4008619de002180d380086034200218007800860376))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0b0010c2144004300210048c1fe401230a470048c011c0123092f0048c06dc01230091004cc01ec0133095f004cc0dcc01330475004cc001c01330b33004cc02ec01330025004cc00ac0133055b0138401ee017a007b805b801ee198a007b8661801ee047e007b822e801ee1666007b8196801ee00c2007b8038801ee00f600ca8048c33bc0123) (ReplayFast.packedGroup 0 0x10c33bc004300050010c003c0043056f0010c2024004300010010c2a340043))))
def a20 : List (Nat × Nat) := [(0,0x15501c80e006a02e810805e), (4,0xcba5f82aa053023c11808803e017c0bb05b82b012008404001f40c205e010007c032011), (7,0x18d8aa80e40700350122084030817807e020), (13,0x3f81f80e406a02f81760b705802b413a084), (14,0x1740aa80f8072038017c0bb05b82c012008403f01f40c205e017808003e019), (16,0x6362aa03e01c80e006a02100c205e01f808003e019), (25,0x31b1740aa80fe07e03e016c0ae04802100c205e01f808003e019), (29,0x2aa046017c0bb05b821010007d03c81840bc02000f8064022004), (30,0x3f81f80b603e00fc05e01f), (34,0x17e0aa80ac05402400a00300130080032011), (36,0xcba55407f03e00fc06102f0158090030010006402200e), (61,0x55407f03e016c0ac054014007e030017808003e011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4986788012608b6004981968012606620049819a801260712004981678012603b6004982f88012611be004981a08012604e20049813680126120a004983a78012604e6004986068012609060049831680126120e0049823e80126070a0049864880126021a0049844d80126199a04a2801bc33bc006f01bb001bc1e7c006f056d001bc1ee4006f0859001bc22ac006f09c1001bc1fec006f0c970011400ae19de002b83cf800ae0f72002b83df800ae05f2002b8431800ae10b2002b83ff800ae151a002b8435800ae17be002b85e2800ae1946002b80c1800ae02fe002b8327800ae0c72002b8409800ae02b6002b80ae80ee200470cef0011c076c004708090011c008c005708310015c1404005702530015c1274005700890015c005c005703890015c19b40057078d04514008e10120023806c8008e0626002380718008e01be002380908008e108e00238011800ae0cda002b850d800ae0b9a002b8123800ae0fb602448011c0be4004708630011c1e7c004708530011c02240047008b0011c09440047021d0011c1bb4004705ef0011c075c0047070302d14004619de0011800280046001e001182b7800461012001180dd80046000200118546800460f3e00118435800461a1600118428800460022002383f08008e0fbe002384df8008e00d20023842c8008e152e002380db8008e023e002380098008e0ad6002384fe8008e106a002384368008e13fe002381548008e1542002385868008e006e002380158008e011a002380108008e0172002382088008e06820023839b8008e016a00238206802ba004308090010c0dd40043045d0010c1194004304630010c34240043032d0010c315c15d5001386778004e036e001383fd8004e0026002184af8008606e60021823a800860586002182328008616660021801280086142e002181558008600560021801f8008600c2002180388008607d2002182638008605720021836081c8200270cef0009c1fec002700bd0009c02dc00270cc50009c330c002703410009c11740027023f0009c011400270b330009c120c0027032d0009c0aac0027004f0009c01e4002700710009c0e4c002708d70009c183c0027038f0009c0734002700130010c0ef4004301d101dd4004619de001180d080046000a00118007800460ade001184048004603760011819580046000200118546800460f3e00118685800460042001182b58004613fa0011841a8004610da001184ff8004600ae001180088008e036e002383cc8008e1542002380158008e01be002380468008e0f9a002380538008e18ae002385118008e08ca002381618008e0bb2002383448008e0652002381ba8008e00460049819680126017200488053c2024014f03ff0053c029c015b00cd01a14023619de008d83d3802360f32008d80db802360342008d82b78023612be008d81b98023608ea008d8161802360d12008d8046801120127056f0049c02b40127033f0049c02d4015d001182b7800461a16001180238004600220093822d8024e08ea009381968024e06620093807b8024e066a009380498032e071200cb824e8032e0c9200cb806a8032e018200cb819f8032e04de00cb82418032e07260c048060c0aa4018308090060c2124018304e10060c038401830411039b4004619de001180238004610da0011841a800460ade0011868580046002200c1819f80306016a00c1805780306152e00c1808a8030603b600c1805380306011600c181128030601720232805ac2024016b0089005ac315c014d00af811e802be017202528008c33bc0023056f0008c1f34002300470008c0aa40023086d0008c20d4002301a10008c202400230d0b0008c0364002300ad0008c2a5c002301150008c076c002304e10008c0c4c002300110057c1cdc015f00e10057c037c015f04a50057c1044015f05970057c1d2c044500ad82b7802b6101200ad8056802be068200af807b802be065a00af8194802be178600af8232802be18ae00a68056c02e4015b01430056c0dd4015b00eb02324015e19de005780028015e0042005782b58015e106a005780d08015e0002005784318015e00be0057802b802b60f3200ad83d38240200af0cef002bc21ac00af0851002bc001400af0021002bc15ac00af0001002bc2b5400af07c7002bc06ec00af09fd002bc0aa400af0835002bc003c00af056f002bc202400af0a8d002bc1e7c00af07bf002bc076c00af0099002bc0dcc00af0091002bc015c015b054f0056c1c3c015b02390056c068c148500998677802660002009983cf802660f8e009983df8026603b6009984358026610a200998002802660ad60099856a80266106a009984ff8026613fa009980d0802660ade0099854680266013200ad8196802b6065200ad8048802b6067e00ad8053802b60b8600ad83ba82f0a014f07cd0053c2024014f08c906314026619de0099868580266000a0099800080266151a009982b58026613fa0099841a8026610d6009984288026615aa009983cf802660f8e009983df8026603b6009982b7802660f9a0099804c8029e05f200a784318029e055200a784ff8029e101200a781988029e066a00a781c48029e093a00a783248029e014e00ad819f802b6068a00ad8241802b6019a00ad8163802b6072600ad8611802b614d200ad805f802b611ae00ad8045802b601c200ad8670802b6043600ad80838118a014f01db0053c0aa4014f00010053c0014014f056b0053c265c014f086d0053c20d4014f056f0053c2024014f02d30053c1384014f07230053c0244014f08490053c151c014f07370053c068c014f02010053c0384014f09c30053c226c014f019f02da4026605f200998431802660552009982b7802661012009981a08026601ee0099819680266065200998048802660a020099814b80266093a0099806680266058e009981c48026607fe009982ab80266118a009980708026618c6009986708170a012302a90048c2024012300eb0048c1c8c012304650048c068c1485) (ReplayFast.packedGroup 3 0x4986778012605f200498431801260376004983cf801260ada004983dc8012610b200498455801260ade004984e0801260ff60049840480126151a00498429801261a160049825080126008e004983df8012603b60049801580126006e0049822d8012606e6004981968012608ca0049819880126059e0049800b80126066a0049846f801260be2004981a8801260092005780278015e067e005781378015e0906005785f58015e0726005785348015e06ae005784b28015e0a32005785998015e021a005782678015e0a1a005780ca8015e0bde005780e68015e0e0a005780b48168a009f08090027c0364009f08490027c1054009f05bd0027c0484009f02bb0027c068c009f04030027c075c1401))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4985468012610a600498435801260092007983cc801e60f4e00798480801e619460079802b801e602b6007980ac801e602a20079841c801e60da2007982d1801e60832007980c681c0a00af0cef002bc0be400af0863002bc1e7c00af0853002bc214400af016f002bc18e400af068d002bc12fc00af064f002bc1f7400af0307002bc0c2402e5) (ReplayFast.packedGroup 1 0x12619de004982b6801260f72004980dd801260f3e0049851e8012605f2004984318012610b2))))
def a21 : List (Nat × Nat) := [(8,0x18d8aa80e4070035010806102f00fc040019), (9,0x18d8aa810007f03b81a00b605882b81580a804801780a003f010007c032011), (16,0xc6c5d02aa03f81f80e006f02d81580a8050827c11c06102f00d806002f0100074032011), (17,0x2e815502020fe07e03e017c0bb05b82b013208403f01840bc02f010007402200e), (21,0x1c80d405f02ec16e0b00568264120084), (27,0xba055408083f81f80f806a02ec16e0ac04201840bc03f0178080030011), (36,0x18d8ba055407c03901a80bb05b824010806102f00fc040018), (39,0x5d82dc10007f03e81840bc03c010007402200c), (43,0x1c80de06802f81760b805b82b8150096), (70,0xc6c5d02aa046016c0b1057027012005001f80b8040019), (72,0xbf00de05d82dc13e08404001f40c205e0100074032011), (73,0xc6c5d007f03f01f00de05b02b013e09004701840bc03f017808003a019), (76,0x2aa03e01c80e006a02f816e0b004802100c205e017808003c019), (83,0x2e805801f0080030817806002f0100074032011), (90,0x76a2e8037813e08e030817805e02d0100074032011), (96,0x155010007f03e81840bc0370100074032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3851e8000e001e000381958000e151a000384358000e000a000386858000e10a2000380018001e0ade000780038002608b6000981b980026065a0009819880026066a000981c480026093a00098324800260012001182b58004613fa0011856a8004601ee001180418004601aa00908004c33bc001300050004c000c0013056f0004c0684001307c70004c0004001307a10004c1e7c00130a3d0004c2a340013086b0004c0024002301b70008c1e9c002300570008c1aa40023019f04564002619de0009800180026034200098000800260f8e000985d380026034e000981d78002606620009819a80026000a000982b7800261012000983d0800260f3e0009868580026008e000983df800260036000980ed8002614ee0009853a8002601c2000980728002601be00098078800260012033e8003c33bc000f00030003c0684000f07c70003c0004000f07a10003c1e7c000f0a3d0003c218c000f00050003c001c0023056b0008c02640023005f0008c1e64002307a704804001e19de000780028001e0006000782b78001e1012000783e38001e0002000783d08001e0f3e0007851e8001e151a000784358001e0022000784978001e0f7e0007802b8001e036e000780cf8001e1126000784568001e007e0007800380076169e0a228008c33bc002300030008c0684002300010008c1f1c00230ba70008c069c002303af0008c00140023056f0008c2024002307a10008c1e7c00230d0b0008c076c002307e70008c1fe40023001b0008c0044003b07cb000ec043c003b0ca7000ec0cb4003b032905e14004619de001183fc800460fce001180ed800460ade00118404800460f420011868580046003a001184188004604a600118066800460112001181ff8004601be08b88001c33bc000701a10001c1f1c000700010001c1e840007079f0001c28f4000702f90001c218c00070a8d0001c214c0007086b0001c001400070d0b0001c2144000707e90001c31340007084f0001c343c00070ca90001c011c0007056b0001c15a40007041b0001c076c000704190001c0aa4000708390001c00940007032d0001c0ca40007045b0001c1ff4000700110001c240400070ca30001c015c000704630001c20dc0007019f0001c0b0c00070bd50001c1564000708810001c200c00070003018c400960ad2002582b58009601ee0025804180096005a002584cd80096134a0025840d8009614660025807280092005b05690016c15ac005b01a10016c3304005b04e10016c1f641365001182b4800460552001180ed800460ad600118431800460ffa00118008800b60f96002d804a800b6193e002d845f800b61082002d8542800b61146002d81c4800b6093a002d8324800b6002e002d840d800b6004a002d819f800b6068a002d8241800b6019a002d8163800b6141a002d82458113a004b056b0012c15a4004b0a850012c2104004b08a30012c0364004b04e50012c0334004b03430012c120c004b0a350012c0444004b06710012c10ec113d0017865c80ffa00230cef0008c15a4002302a90008c076c002301a10008c0044002f08e3000bc0e24002f049d000bc174c002f09f1000bc0334002f00d9000bc1394002f074b000bc038c002f09f502064004619de001180ed800460022001784188005e0a02001780668005e093a001781ff8005e01ca09848008c218c002300d90008c1384002303130008c1f64002300e50008c1e1407cd000f86778003e0002000f85468003e0f3e000f84358003e000a000f86858003e10a2000f80dd8003e001e001182b7800461012001180088005e0ada001784e08005e0f72001783fd8005e10b2001784558005e00920017803d8005e0fbe001784df8005e00d20017854b8005e036e001780568005e08b6001784af8005e06e60017823a8005e065a0017815e8005e164a001782328005e004a0017801f8005e00c2001780388005e059e0017800b800b60556002d81f4800b60a82002d82c5800b617f2002d8016802be05b600af852b80e3a015b0cef0056c2a5c015b01bb0056c2704015b0c970056c02dc015b0cc50056c330c015b03410056c08fc015b045d0056c2ccc015b04830056c0b3c015b00170056c0aac015b032d0056c0184015b00710056c0e4c015b05410056c1c24015b08d70056c0744015b038f0056c0ef4015b01cd02ed401ee19de007b8002801ee0002007b8007801ee0022007b8024801ee0376007b83cf801ee0ada007b83dc801ee10b2007b8455801ee0ade007b84e0801ee0ff6007b8404801ee151a007b8685801ee015a007b80db801ee0f32007b83d3801ee00f600af822d802be12be00af81b9802be08ea00af8196802be057a00af8592802be08ca00af805d802be004a00af801f802be00c200af8038802be059e00af8155802be04e200af81f4802be14f600af801681c82015b0cef0056c33c4015b00050056c0004015b000f0056c0044015b00490056c15b4015b01bb0056c1e7c015b07b90056c2164015b07ff0056c22ac015b056f0056c2704015b07fb0056c2ef4015b0a8d0056c342c015b00470056c1efc015b01db0056c02b4015f0a9d0057c022c015f045b0057c11d4015f032d0057c02ec015f03310057c0d04015f02710057c2414015f02730057c0cd4015f04830057c0b8c015f0ab50057c236c015f00d90057c182c015f00e505904022e0376008b84e08022e0ff6008b864b8022e016e008b86618022e04ee008b822e8022e011600af856280cb2015b01db0056c06ec015b09c10056c2024015b003d0056c116c015b03730056c11d4015b032d0056c1194015b00bb0056c0cc4015b02cf0056c005c015b03410056c09c4015b02730056c0cd4015b05f10056c120c015b02e30056c0b04015b0a4d0056c11f4082d003d8678800f603b6003d80dd800f61382003d864b800f6016e003d801e802b6120a00ad813b802b6047e00ad822e802b6096e032c8024c33bc00930a8d0024c0124015b07df0056c26fc00f30cef003cc2a5c023d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9841c800260b460009854480026031a04188003c33bc000f00050003c0004000f07c70003c2e9c000f07bb0003c15bc000f07fb0003c2024000f07a10003c1e7c000f0d0b0003c011c000f07bf0003c00ac000f01db0003c008c000f07cb0003c043c000f0ca70003c0cb4000f032905e14000e19de000383e38000e0002000383d08000e0f3e) (ReplayFast.packedGroup 0 0x9802b80026106e000980ad8002602b2000980a8800260da2))))
def a22 : List (Nat × Nat) := [(1,0x31b15501f00e4070035016e0840308178040019), (3,0x2aa03e01c80e006a02dc16009904201840bc03e017808003e01d), (4,0x3e01c80e006f03501a00c905f02ec1700b705902b81500a40508270132084), (7,0xc6c55407203801a8084030817807e020), (11,0xd5e16007e03e010006102f0140040019), (18,0x1974ba055407f03f01f00e004f027010006102f00f8040019), (30,0x5d02aa04041fc0fc07c035016c0ac04201840bc03f0178080030011), (60,0x10007c83901a80bb05b82b8150084), (69,0x5d007f03e01c00d405b02a0108080030817807e02f0100074030011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1689 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1689 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1689 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1689 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1689 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1689 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1689 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1689 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1689 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1689 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1689 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1689 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1689 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1689 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1689 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1689 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1689 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1689 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1689 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1689 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1689 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1689 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1689 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1689 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1689 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1689 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1689 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1689 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1689 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1689 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1689 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1689 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1689 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1689 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1689 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1689 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1689 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1689 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1689 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1689 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1689 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 4, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1689 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2628) : outRef i%2≠0 → outRef i/2<1689 ∧ newAt (outRef i/2)=i := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := routePg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := routePg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_18 : i<1152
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
        · by_cases he18_19 : i<1216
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
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases he31_36 : i<2304
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := routePg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := routePg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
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
        · by_cases he39_40 : i<2560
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2628 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2628 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2628 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2628 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2628 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2628 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2628 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2628 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2628 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2628 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2628 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2628 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2628 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2628 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2628 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2628 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2628 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2628 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2628 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2628 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2628 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<2628 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<2628 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<2628 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<2628 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<2628 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 25, newAt (1664+i.val)<2628 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1689) : newAt i<2628 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
