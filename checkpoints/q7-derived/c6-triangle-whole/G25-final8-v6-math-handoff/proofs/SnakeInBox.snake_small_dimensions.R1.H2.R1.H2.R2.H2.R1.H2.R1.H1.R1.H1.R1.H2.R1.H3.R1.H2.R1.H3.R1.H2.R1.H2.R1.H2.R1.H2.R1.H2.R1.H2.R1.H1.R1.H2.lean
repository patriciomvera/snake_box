import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xbe42ab0ab42b41424a182858a10282ca0627ec5791374a0f2828a0527e851d041851c041451b2838a0427e44de02584dc02544db09382640d1822409f02350ce4a09280c9f828089f70f9413003fc39b0e680fe27d83010c0c302024013104b812d03ac0ea03780db037c0dd0370089 else (if page < 2 then 0x1b2870528a8a2928a0a232884a1f2878a152834a08280462b1ab4a272874a001c1c6051a6860b1a6ca2628505dc17746901b9053c2894a242888a202870a132830a0727f849c1a506930fc03eb19883860e2c3850e2043b111056c10e044615c0439172056b28483972868a1127f05d4 else 0x1b946d11ab869e1a706951a446821954635184c5e4165c58a14f451f14584e213484b311503f30e803900c2c2cd071013204200e201ec98c276097627509c027b893024d093324689ad24789e922d45f0226495d16e45bc219895c23fc9221fe47e31f2c7ca23f886422608651b1c6c9)) else (if page < 5 then (if page < 4 then 0x105c4141048411103c40e103440c102c40a1018405101040310043ff0ff43fc0fec3fa0fe43be0eec3b70ea83a90ea03a70e983a50e8c3a20c601f707d81f507d01ed07b01ea079c1e607801df07781dd07701db07681d907501d307481d107401cf1c707111c206fc1be86eb1ba86e6 else 0x1714381143c4d10bd04d00bcc4cf0bc859d167059b13382f103b0092290c6b81ad46b4196865918f063b18e45ec17ac5ea17985e516c05af16b85ac16ac5aa155c55615505531548551153454c152c53f14b852d14b0528149c52313f44fc13ec4fa13e44f413cc4ed13944e412f0419) else (if page < 6 then 0x28e8a3928e0a3628d4a3428cca3228c4a3028b800c1804610205c7c226d0818123848a188485e27d492524909b327bc90027a89eb2768868268c9d3271c9c521548f225fc8f1257895b23c08581fd47ef1f307c81f1c7931e446f816784e10e783080fa853b0fa05fa0fa453a0e1037b else 0x1a7487121b49a7034089e20407ce23d89bd25241291f7c7d21f408de252894e253082326809a1205090524a47261fb411f290084d07c86141c745e7145491b0e58a3d0f307ba206400b0210a3b25349d20bbc5c2157853514085f51b183cb1b5c67c19ec65c1b9c01e1c047041c50710))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x22c4f61f643bf24288ab1ee496225847bd1ef87bf1fb07c1260c9d926088961fa07bb218474f2710472047430702280f904785e31a84612132812603340cc04a809d189016c05ac16f05fc19f06b40a902f02e202ec11b0ba411c26507db263c86023800bd1ff87b723f07ee248097b else 0xe085ef16f40a503140fc0360a3e02884e0137c3831b140d50b70521020ca3f15cc02c25e00d71b483e2081002d19c0a4104386751504542170c55f17d865d14dc5041a5c5f71710560193067413a04e91a588ae0d64673262c2f614185b718242e817804da136451a0bfc0e924c497d) else (if page < 10 then 0x1bd897c06e00be18b80aa05a82060ab0387267c24f0b9022b023838a14801a004a04e323ac6d404d402b04fc06e0444098030c0ef076026609480f508200a818287f7024c5bf0d8068f14305d61c301d707881cb0cbc3b1221055815645b116c8171026c2070f8c187048009905b80f6 else 0xb005951460804023c4a412c0606028401914006ba13bc4a80c8055514bc7e00b4071e173861717b87c0028c1a5059c0a7134c6b0201899821500b90a5c4af129809c0cdc5d2252c654257c3e60b8c99705cc02e03987e20f1c20113f83360c8c3311af04240f344b812e47200a842e6)) else (if page < 13 then (if page < 12 then 0x4345bb26d41c606882df1f680c0177ca3c0b3c02306081830164121166035804501420544143052c23611c048205000a4096c5fc24080ed05c013615c411202c0086048c37c0f9c38f03f42550aa00ac0e2423e02348520fb822c03c05da1c0c5e9150041d16686b322c804c0a8c596 else 0x176c6b70390076038c5f826ac63a23b09071cb03c9218c61904542fd16e00c8249c20f24a06f521b85e20f688ba09404c21af44810f7092603a05900e7c7d405540bf28b0a2b04d081622a010b12885c125dc8b422389ed256891423ec6f327589c1277807129088f51834517003c306) else (if page < 14 then 0x2b460e02cc1a9245496f04ac25603cc968082410325ac911081420317b48ed085822a13602020cec6311bec94f0fc43ef22289930f5c5f92020803261403901085f1010c1380f6c3331c087f02418611241049020f83df0d3c33c03ec18a03e8016040085300600ab24b44ab12c8599 else 0x1ad83c50c840f1013c0b60bb0020053c56d128c72f128472a0b80104014026f1c6c0510f406d01c686cf18949690eb82e50cfc5d51808181220c8050a944531100409069c0ca188829820f40f2021439d05642e11b083c40f284e6226c0610dbc02a008801d058c01303e02ea0050015)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x26b89c8207c81e208094021247cd06e858824dc93825989b220848d819480e022a89dd26ec9bf251482b221c9f027d093c2334986229081d21fc8c8231883522fc8c0232c792246091924e496726102c4193479424b892f235c8d607908e3089811814882250c8855d0e903b90c543fe else (if page < 17 then 0x24403f80fdc636196010701e407a1e6865719a868d1a3844b1a6444c1a606ac1ba01c0070866323a064f1a9865f0b149a201b007221d483306f41b9113444e27cc97e239c8e41e908e5266c8af211495725548e6255898027c881b01b467e194c9b6198064e199078d271885b26a89cc else 0x20a01091ec07b10f0897924e81ee25447b61aa478b22949c919943af0c5075e1d808901ce420e27549dc26e89c21e4046019e08fa1bf86b9135435125205de242c6d520e48dc26706f0056c60c277c7370e4c2691e8c1d51eb480901d436e2368238101c5fe26e485626a48ce232492c)) else (if page < 20 then (if page < 19 then 0x11288c321307b51b806db0b2c12427403ce1a146df01fc7b4273c3000d942530b309d1020493622b454407246470c4c7951ddc24100d437409447291ea02ee086448721043160c303b20c7857419200da0928248191804d1358070182011a08342870ac02af19e403224481010280677 else 0x12207d308f480e2348722234c95025483d60dd466d1e605e10b9c78e09705cb1de83551e3c89123e00801dec0781e1c7a51d547a724749ec237c67616140631a286861d403b31ff00b821406f1269820c23bc82724fc60f126050a228c6d9174068b0600857233c1531cf087720b884b) else (if page < 21 then 0x1ea88791d941c11dc09bc1d341c70c68992261c8a01afc7ae1b6859119b89cb24c89e81d989591df478022c07781b7007d0bdc17605e80c911243d919e8843224c29d1aa036102c87a901982b2256084822c45491bbc8071ac815f23288f713c077226548e21d9c7cf1e742b122f056f else 0x57467f1fac2ca1a045130b185a322503b50eb442122983ab168863200dc03105340d31ac45ba1af870b1aec7b21c4c50d1e887a6012812f17c87d80e3068c02789961be462c22a45331e5c84425183c81cc431b20447ac24f476a0c648c71dc491c1b586301fc49b7160c03420dc7d1))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x1543d410b43050974637234401c01700e710c48c2186061c161045220fc77e01ac06a0bec5c001f01be0b2048f1b006c1229c8e106ac96518a0342006876c0e48179065073e231480d1f787ab1b885c606bc07301504b11ebc80c20c483011404480f444eb22ec74c1d3882f098075c else 0x1648754054072701d064122540580a640b7011425409e062906ec42c098c8be230482a10bc75b1cb8786012c5fd173c7dc05d015418f863f190c1910a242211cfc2c905249701e148b324ec3791d6477f0b389080a4c2c719108b7262078303b893e19ac55010403d820901a609a88c4) else (if page < 25 then 0x1bc16219a478802d08420af813c17ec34d0aa813a0a2029b0a701a1088835d0308232092401b011c13b0d10258064c2791cc82c2158c7180a8883c1da070e1df07361c481950f90021125445b124470f090c50822f46c80a3c0460a2c47d014849a0a304ea245c2821e3087c0ae861e else 0xaf42b31d0475118981b200a07462364581110425a1dbc5b6188c886221453418a87631fa8799222478224d4578169c8ee07c01f123302b706fc634150c2680104947173026721f425e061087e1e7c0110678157014c19221d005620a433809d835a11bc3710fb405712b005e0908539)) else (if page < 28 then (if page < 27 then 0x1d2c8f920b4838206827b1d582a00988463007c04015682921d103ac0f4c79c0c5c1cd0d881ce113c2750f7433d0a5404e16504301e8068009947430d3872d0dcc1e916d42b9016c77602e810208c45f422483300a102c11e585931d1c7521bb07581d2075715a056622043120ef4577 else 0xcd01b708b422e1db823a08ec139082c2180be84420f3c9410c9c146214443d100843f10f8435063c4a51634370125857614144931aac4aa109800020d81680d301bc0ed021500f46a7267429f0a001f80ae003c16002bc00948ac09c85e80c3c21d0a508d5159c291055821a15a4869) else (if page < 29 then 0x11d484e18685b4078c28516cc245115474218545ca15c853811e857d0d503430d5c5be210005a10a417b0c94376162491311ec7490dfc6a5228838021cc84a2098247240422901249031de433a01104f109c091624a85612438944159078415a82bf162c6f227c43e0059057b019c03e else 0x29103d20de036d0dc84800844774217c1171d1421c08d021e0da0223086c23f1d8803b1a8847f00bc3f2128024b048824c08cc22f11a876d098422711f078110dc28d0a382bb12b83411d4c4651b2c4270d583640a287690d4c273088078a0aa47891a906a3181c95325505c711b0548)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xf782db1bd86f61bd86f61bd86f600e01331bd84e31bd85d108085aa05386f60bbc5fc1968179000050b0ab817e0aa43e313185d6076027e15c84d0175c691130c1740da8562070c43b0a4443a018c61415c44db189c5de089843c050c596106c431192c43f0b6420c05fc51305ec6a6 else (if page < 2 then 0x143016a1bd83e61bd82121bd85121bd86f619082521bd82be1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f60a486f604f86f616ac6f61bd86f617b46f61bd829302d86f61bd83e911403e81bd86f608e46f61bd86f6086c6f61bd86f61bd86f61bd86f61bd86f61bd84cc else 0x1bd86f61bd86f61ad06f61bd86f61bd86f61ae06f61bd86f618486f61bd86f618806f61bd86f61bd86f61bd86f61bd86f61bd86f61bd82ab03202ee05046881acc6f61bd86f61bd867b1bd86b01bd86f604b86f605783911bd84df14e06f612e861f1bd86341bd86f61bd85011bd8122)) else (if page < 5 then (if page < 4 then 0x1bd86f61bd86f61bd863d1bd86b61bd86f61bd862d1bd86f61bd857d1bd86251bd86f61bd86f61a146f61bd86f61a8c6f61bd86f61bd86f61a1c6f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86361bd86f61bd86f618dc6f6 else 0x1bd86f61bd86f61bd86f618586f6123862c1bd86f61bd86f619c85b3083457f17686f616006f6189057616b86f61ac862918e44f61a486f61bd865607b86f61bd81591a884fa18d460b17bc4701a945c71bd866a1a0c53013346f603242c00af41711bd86f61adc17a15e46f61bd86f6) else (if page < 6 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd861c1bd86f61bd86f61bd86f615dc5101bd86f617fc6f61bd86f61bd86f61bd857c172c6f61bd86f61bd86f61bd831f1bd86f61bd86f61bd86f61bd852917486f617986f61bd86f61bd86f615284e81bd84f91bd86f61bd84e91bd86f6 else 0x1bd84be1bd84c01bd86f61bd86f61bd848717e060811dc6f618e06f615e063318a85dd1bd86f61bd86f61bd86151bd86f61bd86811bd84e01a104bf197c5c01bd86f61bd86f619a46f61bd86f618886f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f613986f61bd86f6))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x64c38d131c6f60fc05d31bd86f617606f6133c4f212c054813c46f6132c6f61bd854b1bd86f61bd86f613b06f61bd86091bd866013bc6f618ac5db1bd86f61764554193c6f61bd86f613ac6f61bd86f61bd86f61bd86f61bd86f61bd86f6111c6f61bd86f61bd86f615386f615ac56a else 0x13103dc1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd84b717b028b1bd86f61bd85b016bc34c099c6f607546f61bd86f61bd86f61bd86f61bd84f41bd86f61bd86f61bd86f619244a51bd86f616b41801bd85751bd84da12244ea1bd84a91bd86f61bd86f618446f613dc5a5) else (if page < 10 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd819405981980e386f61bd84b81bd86f613146f61bd846d13284c916a46f61bd86f60de418d1bd84b2 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6)) else (if page < 13 then (if page < 12 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6) else (if page < 14 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else (if page < 17 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6)) else (if page < 20 then (if page < 19 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6) else (if page < 21 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6) else (if page < 25 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6)) else (if page < 28 then (if page < 27 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6) else (if page < 29 then 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6 else 0x1bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f61bd86f6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x26c0b601f00e006e032013005b101680a4023880bc052011c405e02d008e202f01680a65e12d9784a65e11f9784765e119978447f81bc07e02ffc05e02b013cb423f2d08ecb42332d088eb01d80bc057ac05a02b005eb01780b4057780b405600bec05e02d015ca423f2908cca4223f80dc05e027dc05e027003e701780a404f780a404e007dc05e029013e101080640238404201d008e1010807403308074032011c202100f8046100f80640230807c03a0198f84763e1198f84463a1198e84470817404201d8403a01b006f601f00d802ed807c03a01bec03e01d00dfc03a01b005c642230807c032017ae03700c805f700f806402ff00c805c00f3405a01d006cd016804401b6807402200db402200d005f402200d005e20290088026100c804401324052011004c900c804401348064022009c8044012007,0x9ce096a093d091008e308b608a0088a0874085e08480832080407d707c107ab0795077f0751072306f506c8069b0685066f0659062c05ff05d105a405770549051b04ed04c00492046504380422040c03f603e003ca039c036f0342031402e702bb02a50278024a021d01f101c301950168013b010f00e200b500870059002c0000) else (if page < 2 then (0x4081fc0fa0618103f81f40f37f0bedfc2f37f0b0dfc2937f09ddfc26f7f097dfc23f7f08edfc2337f088ff03d81dc07ffc0f607702fdf42c37d097df42230207f03e81eff81ec0b603bfe07b035816ff81f40f603bfe07d03d816ef2161bc847ff81dc0ce037fe07903b80dff81e40ee057fe07903b819f681ac09a02db0853ec214db08526c213bb084bec211fb08476c2119b08447081740b20218103081740b3840be05d02cfd030817403b840ba04d00efd030817409be40b204900cf90308164033840b204900ce102c815c033fc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b80be7611f9d02e80f403e01e00ec06401a9b84be6e11f9b8447f81dc07e037,0x8ff08d008a1088b0875085f08490833081d080707f107db07c507af07810753073d0727071106e206b406860658062a061405fe05d005a2057405460518050204ec04d604c004aa0494047e04680452042403f503c70399036b033d030f02e102b302850257022901fb01ce01a001720145011700ea00d40070005a0044002e0000) else (0x1ce067e1030ef817f740bbb605bd902ceb815f540ab92049bf01fde80f6e407362031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e01791008c7803e3401b1600b89004c28017ec1d60db05dfc83dc1ea0d9f907b839c16ff20f7073835e020f10748346020f107683a7c41da0cd056fe83c41da0adf107683ac15be20e906482a7e41e20e9064f883a41ce0a9f907883a41cfc20dd06d8277e817c0bc05d82c815403afb05d82cc137f60bf05d82cef81700b7059029812c036f605f02e016e0b204b00dbdc16e0b304bfb82fc16e0b3bf05782ac14fd60bb05782aeec15a0ab045d4829c14a089e7054829c10f6e0a9053821f9c15e0a9053d0827c136097db05d827c137ae0b704f825e040fa079030c081fc0f2061,0x91108fc08e708d208bd08a80893087e08690854083f082a0815080007eb07d607c107ac07970782076d07580743072e0719070406ef06da06c506b0069b06860657062805f905ca059a056a053b050c04dd04ae047f0450042103f2039c036d033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x70032013c060024007b8017409e03000e803dfc0b604f01f806c01ee005b02780c003600f7f02b813c07e017007be015c09e03c00b803dc00ae04f018005c01ecc057027809802e00f5d02b813c03a017007ad815c09e01b00b803dc00ac04f018005801ecc056027809802c00f5d02b013c03a016007ad815809e01b00b003d5c0ac04f00b805801ef805402780f002800f7002a013c060014007b3015009e02600a003d740a804f00e805001eb6054027806c02800f5702a013c02e014007ae816c09c01d00d8039c00ae04e018005c01cae04e00b804601cfe04f02700fc01e00e7c027813807800f00733013c09c02600780397409e04e00e803c01cb604f027006c01e00e57027813802e00f0072b013c09c01600780395009e04e00a003c01cc804f026009001e00c7f033012007e0260043801980900300130021c00c80480180090010cc06402400980480087f02b812007e0170042e815c09001d00b80215c0ac04800b8058010ae054024005c0280085602a012002c0140043f813c09003f0078021f009e04801e003c0109e04801cc03c010e004f02400c001e0085d027812003a00f0042b813c09001700780215809e04800b003c010a804f024005001e0087f027012007e00e0043e013809003c00700215c09c04800b8038010ac04e024005801c00854027012002800e00427813809000f007002101040fe81f7ec0f7ee077f503af681b7ac0d7d2069,0x1087103e0ff50fac0f630f1a0ed10e880e3f0df60dad0d640d1b0cd20c890c400bf70bae0b650b1c0ad30a8a0a4109f809bc0973092a08e10898084f080607bd0774072b06e206990650060705be0575052c04e3049a0451040803cc0383033a02f102a8025f021601cd0184013b00f200a90093007e00690054003f002a00150000) else (0xf203901bf203700cf2037014f5012fa015f404bc80579012e6015f4067c80cfb01b80ced0148097a01900aec01a00b9c02e007ed4757fe07e03800fc07c0307f03e01c007e03c0183f01f00e003e01e00c1f80f806601f00f004cfe07003300fc0600267f033019007e0260123f01980c803e0130091f00cc06401e0098048fe07e02e80fc07c01d7f03e017407e03c00ebf817407e03980ebf81980ba03f0130075fc0c805d01f809003afe07002d80fc06001b7e038016c07c03000dbe01c00b603c018006dfc0cc05b01f8098036f806602d80f004c01b66032016c04c02400dbf81f80ae03f01f005dfc0f805701f80f002efe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005dc00ae039818005df00cc05701e009802ee006602b80c004c01770032015c06002400bb8016c0ae03000d805dfc0e005601f80c002cfc07002b00f80600167c038015807803000b38016c0ac03000d8059980b6056013006c02ce005702b00c002e0167f038015007e03000a3f01c00a803e0180051f00e005401e00c0028fe06402a00fc0480147c032015007802400a38016c0a803000d8051980b6054013006c028e005702a00c002e0147f02b015007e01600a3801580a803000b00516c0ae01b00b8047c00cc04f018009801e,0xef00ecf0eaf0e8f0e7b0e680e550e420e2f0e1c0e090df60dd60db60d970d780d580d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a2a09e10998094f090608bd0874082b07e207990750070706be0675063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce008500490000)) else (if page < 6 then (0x1ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030012fc08003f81f40dc05e01f00eef807f03e81e80f205c01e7702ec1600af053023b981ac0c8063821a000fc07083781b40d806a0340199dc0be05802bc14c08eb002000c205e02e01400416003081780b80580280082fc07f03d01d80dc05e01f6f02f814009f04d025bf41f20f5fb07582afb41d60abed075832fec1da0ebe9073829fdc1d20e7eb073fd83741b7b20d704bec835c18fb60d7db06aeb8357d01780b805902901297a0a5f505cd98296f4167760b7059d682a414b3a09904ad5826c1173608d045e3829c10f4e097043c5821e2c10b0e085fa07903af3019e9033809ee816c037640ae017fa03d00efd01e80b7d0168077e80f4077e80ec03be80ec05be4072019e4052019,0x99d0985096d0955093d0925090d08f508dd08c508ad0895085607f2079b0752071606a5065c060505ae0557050e04ec04ca04a80486046404420420040b03e903c703a50390037b0366031d030802f302de02c902a7028502630241021f01fd01db01c601b1019c017b016701460125010400e300c200a200810061004100200000) else (0x17c04001f40f406c02e7c03801b20d606a0263e01b20d606a0320131f00e006c83581a80c89401a00600290130023f01ba0da06a0330139bc0be04f826812c08ed0058024411c08c0447702f81600af055029a000f107703b01d00d0f107703b01d00d00584b00d803001680a8019d00d8068032418c088d805c026412c0940446802c01400910470222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c38014209e04e02601210007f83d81dc0de05f4001fe0fa077037817dbc0be050027c13408ef807483981c80c80547e03b41d40e406602b33015809c0468228109d40ba05602ac1151c01d807c03a019006740381ec02e014009904b0252d81200360084001fc0fa06e03601780b604d01f6402a01300890430213801980c805d0180075d58e060e403c81a80d20298003c41dc0ec06802a6740ba01f00ec07202a00d702358da604e00735813c09804b821bb817c0b005782a811d550014006002554042802800dbb0d5ff20f107703b01a00b0fe07c03dc1cc0d68881d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c16a0afe09c00e72c38183900c9b68d620d402a6d835783500a9ac0d0e0cc02675639683a80d55501140840050013b483f01f007c03c76b07c01e3b583f80fddac1f807c,0xfe50f9b0f520f090ec00e760e2d0de40d9b0d520d080cbf0c750c2c0be30b9a0b500b060abc0a720a2909df0995094c090308ba0871083507eb07d3078a075b06eb06a20659060005b6055f0547052204e6049d046b0439042103d8039c0345031302e102af027d024b021901e701b501830151011f00ed00ae006f004a00250000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x4600b001f00c804400f980c805b02a006c028e705c02c01520a40446a82d813803600e78839c16e0ad054f8833415a0a904edb02781300970437f03e01ee0d605b7f03dc1cc0d605b5b02b81500a70437302b81500a70437302d81500a70437502b81580ab0457302d815c0a70437f03f01f60da05d7f03f01f60ea06d7f03ec1d40da05d6d02e813c09c04ded027813809b0456b02d813c0970436b02d813c09804bea02701300950427e03e01ea0e406a4001e40ec07403081780b005001c0082000fa06102f014004001d00a0032f008003c81d00ae03800bc6006e02000c80500220078e017007802000e80500171c03e818404001d00a0032f008003c81d80e805801c5f810007f03d01d80dc05ebe02000fa07a03a01b00792c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900114c03601700a004d025003220050010004401c00c0045f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d2e03700f806002f015003a20050018008002200e0044600b003801000640280088c016007002000c80580291801c008003201600a00223803c01000740340140064700b803c01000740340148e017007802000e80500190007e83d01e20eb05df883241700ad0548222000fd07a03b01b80bbf606f03601ae0c604b4001c20de06e03401411802c00800320160046e02f014009d04a0232b813c090047822810dec0ee074039c18c0a6ca055026811c08c045fd03b81d80eb06502aa000f907b03d01b00b8,0x131712cd1284123b11ff11c31187114b110f10d31097105b101f0fe30fa70f6b0f2f0ef30eb70e7b0e3f0e030dc70d8b0d0e0c9e0c470bf00b990b420aeb0a940a3d09e6098f093808e1088a083307dc0785072e06d70680062905d2057b052404cd0476041f03c80371032702de0294024b020101b7016e012500dc0093004a0000) else (0x5e010007d03c815c06e019db05f02f01760b205500eb1a03d817c0b8059025806db80a003e01800bc04c020008803801118030815407002000c80223803b016808003a019005d540148064014009eae6b1a0038018008003201600a004401c008c680ae05400dc04f8d8ba20ae05400dc04f7803f81f40f206101b80675883800c15500320110050026aa004f2e03b015203a01700b2d015807403600f006c02e00a00373e376df810007f03e81b80bc03b017f56381955025c06e03200f806002f01480380090007c83d81c20d505c5540248044014009ed46af03501980c96004001fc0c205b02c008003b1802c012407002000c8050023d58e0655409701b80c803e01800bc05a00e0026af07001800b405602a76a381c001840bc05c02800c0040011007003358835c0b4054bf20b605700d805d8d816c0ae01b00bafd82d806d7ec15c02ec6e0ba01d6890660132fc02b00597e0150028db60da02d65c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054ba20ac05400b00517e81580a801600a36c83801b406002d4001fa0f406d82ec13b1802c015406e02000f8067811abc0b405602a4001fa0f4070836c1771802c00dc04001d00c805a5804d01e00bc05a02a014df02e01640ae054029c12c08601b5f010007d03c81b00d603b8e013407802000e80680297804001e40ec07402480e26e07603701a00ce0460134bc0ec06e034019c08c026bf81e80dc06c03581280556103b01780b0057023005a3e04a015006801c00c005c001e20ee074034015bfa0f907b03c41d00b8,0x121311bc1166110d1091103a0fe30fa40f8c0f100ed10e850e2e0e090dca0db20d660cf70cdf0c7b0be10b970b580b190ab50a5109b7096b095308d608a408650826080107dc07b70792076d0748072306fe06d906b4068f0650061105d20593054904f204b30469041203bb034b02f4029d024601ef0198014100ea009300490000)) else (if page < 10 then (0x6b1039c001fa0f907b036017197025c0ba05702b00dc03e018003a30079030808003201600463405b02b80fe03fbc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d0006102f012407001900a0047e81e40c204901680a40236004001840bc05c0280067fc1f20f107703781ae0beba409e04e00840320118c016009202901000640290006102f013407801d00c80463005801c0080032014003eb103c81680b2019cb80ba05702b00572e01f00ec06002f016809801d2c03600f006002d01480331a02d815c0a8013f403981700b605802b81520a4eac70307303900cc064fa05002680c004001d00a004401d55025c06e01f00bc05a0290070012f016007c037014807c03201100770030014809804001d008803800bb807c03b01800bc05a0240070032aa04600b0037010006401400897816006002901300800320088e00f003e01d00a0044017580a804f024004a01e0084b00d8030016809003a0119400dc05e02d01480640232c01e00bc05a024008802e3807d026808003a014008c400a002d010004401c008be02000fe07d03a01b0077760b0056829013a08b8c015c09202000c801fe41ae0bb05b827c06d18030815406e01f00cde00fe07903401840af2803400dc05e02d014de00fe07d03c812406fcfc1fc0fc03f01f2e9027012001c0085d204f024003c010ba409804800600215541c00980300062e9027813801e00e78832415a0a904cd5507e02b80f802eaaa0fe05701f805dc00b6042818006dc00d505b018006d6c05e02c00f806e026010007c03200ee0060029013009004001100700300111c02d813404001d00d00500236004001f40c205e02c008003b1e02f00f807602000f807401d0007d03081780a001d00c803220050010007402200e00580223c05e01d808003e0160074b0076030016809002200b,0x1537151f14d51462140b13cc135012e1127e122911d2117c113010d91076101f0fe00fa10f3d0ee60ea70e440df80d890d160ca70c390bca0b640b000aa90a5309fc09a5094e08f708a00849080007b6076d072306d9068f0645060605c705880549050a04cb048f0450041103d50399031c02a1023d01d90175011200ae00570000) else (0xc680ae05400c40237e01580a804800c6740ba03f81f407c03b01900aaec1600af056829011918030812404001900b001ee80278120061010dd004f0260120021ed617c07e03e00fe05c01de5c05d02d815c0ac0540030011740130037011005c014004aaa0fc05401f00515541f80e003e0182aa82b815002e0145d004e02600c2021aaa0a804c00a00315541c00ae03000baaa83801580600166482a4114089afc555009450218109ac42fc08003f81b80c805e02a00f806fac42fc08003f81f40dc06402f015007dfa0db05f02ec16409f01d7b82d81500a70435802800e006002000c805002200e0044b80dc03e01780a805200ebc04901b80bc04001f00c805001d1002800bc05202000880380117e8ba20ac05400975783800d40660320183c41d60bc05802b414808c8003f41f20eb06e02f3f41f20bb05c02c81480949400dc05e02901200440116003e81840bc058024808002374813c09c04c024004374813c09c04c0184043a0070030014809004001100700300111c02680ec04001d00d0066000fe07903a01b80d005e01f00dff41e20ee0740340161ac40f206a0348126000fe07c83d01d00e605c02dae9026012006101080763004901b808003e01900a4001fa0f407583701791e02f00dc05e02000f806401dd58e0655409701b80c803e01b80c005e00e00255408880f807803701780b40540110056b0278130097044d5507f02700fc01cba009000855507002a00c0028ba009800c555057026005c018aaa0fe04c01f80315541fc0e003f0182e8027803d74013801cba05a70115d22d4808aec13e09b0430212e80270130021008c001f40f205701b8080032014,0x132012e112a2123e11f5119e115f112010c7106110080fc90f8a0f4b0f0c0ecd0e8e0e4f0e200dfb0dd90d590cd90c830c470bcb0b740b050aa10a620a1609c00976092008c90865081907cd075106fa068a06410602059e055204fb04b1044d03b3033302f702b802930254022f01f001b10172014d0128010300de00a200630000))) else (if page < 13 then (if page < 12 then (0xa003e01800bc054026010004401c00ce705f02e016e0b204b00da020fb07003741a80ccba409c04c024002a010b603b01b807c03801b80c806002f013003af016007c038010007c03401900b0053a01600a90530222e8046013809801c008002c008ed60fe07e02000f207603701a00bc03e01c76a3a09abec207f03e81e40e406e03201780a803e01c0088025fc0e406e032012406e02f01680a402400e00263405d02b00dc03e01d80c806002f00d003a000fe07d037017807602f010007c03a00ee046af2aa04780c205401b80bc04001f0025d00f807603001680a804001d00d0032f013605b02000fa07903380f806e0329b046016c07602c00f806e02000f8066e80f406e01f00ec06002f0168038019b80a003e01b80bc05202000c804401db80a003e01d80bc05a02000e804401de40a004901800a4040019008803b0817809a03e01d807c03a0110074a023003701800a404c01f00c8047e81e40ec06102f01700920380106b10b002000fa06102f0140092020d005001800a404802000c804401dc00b4052026010007402200e0045540b0817807c03b00f8074023fc0fa079037017809a03e01df703b41d60be05b02c015e0a8a003b0180074032011007002ef017007c03b00f807403200ea00300168074034019008803bf81f40f206e02f017007602fdc03e01d80bc05a0290070033e814009a03000e8064022008aa811c01d8074034019008801a000c205b02800f003e01d0065e010007d03c81240520199601b009a03001680a403b7804001e40ec07403080663c05e01d80bc03e019005c700fa06101680740340119601f409a0300168090023d80dc05e02d0148038011abc1c007902d01640331802b812403e019008ca00d002f014804400ffa0db050027c13a094d0e0cc03e81740ac01d8e01f409a01d00c80463803b00e806402200bbc01fc0fa07902c00df9f83f81f007e03c66032017406501d6a82d815c03601774107c02780f001e9f82c8074036019eaf07001cc0c10007083781b00d004ef56381955025c06e03200f805e02900880125007902480c0052024008e3405702a0120031,0x186017e4178e174416f8166e15f215b6155014c3149e13f9136312d6124c11bf114210c410460fc90f4d0ed10e620df30d820d130ca00c310bc30b5d0afb0a980a3609d40972091008ae084c07e60783072c06d5067e062705d00579052504d9048f044503fc03b00366031c02d202930257021b01dc019f016d01230096003f0000) else (0x174023009e04e02600b0037e820f807001e00c1740aa811804e026007002000b0044015d80c005a02a010007c03a005bf00a804c0240013740aaa13a05d01e807c03c01dc001f20e706b8327c41d20e706601e0098048f1075039016e0b00548293c41dc0e706803301600ac054e802c013a0990488238109ac4ba455504e00731c16c09804bf3f35785f81fc0fc07c01e00dc064030815007d74823809c04c024007802000d00400197e02300a804e026012003800b5f02e016e0b205702a012c08f01b5f808802b013809002800c0040008f107703a81d00e406803301600acba011804e026007002900b0046000fc07c83c41dc0e706602c0159d58d5e073f807b83641a80c804c5e010007903981600716003081780b0050026808003bfc0e006f835413d2801b80bc05202400c8046aa008fa083f81c007e0305801f80f8066032010006102f0140090020d0e16007c033010006102f014004001d8003fc1f80f807883901bc0d606602f816c0b0056554094046006e03001480980400190056362e884a016c0ae05602a00d0030ba009e04e016c037f00e006a03201700a004c82501110006102f013406001d008803ae802d813809801f00e006e032013008002c008d625d02aaf6a3579740aab8409203801800640280110076f03741b20d405f028013e08e8003c41c20de066828013b1001780a4040019008803801974813c09c04801840430007c83c41d40e405f02dc15e0368003f41f20df06a02f0171c20dd06b0277e41b40d904cfc83c41d40e9ba05b02ce000f107703901a00cd05802a7ab1cb41ec0ee07503a01c80c60537570397c83841b40d9da06b0353a81cc0e49400dc060029013004400bda0e7fe20e505c02c01520a6be02000fa07a03c81340797e8ba212c05602a009a03c01800aae9046013c09c04c00e006e02201000780140080025d004f026006e017,0x1591153814f91479141813d91373133612e0128a122711d11192116310c910490fe30f730f000e900e2a0db90d940d4b0d010c9d0c610c0a0bf20bb30b280aa80a030983091008d1086107fe0764073f070d06ab064805f1058d054104d00479044a041b03ec03ca036602f302db02ac028a0268021101f901b0015900e6003f0000)) else (if page < 14 then (0x1840a004d01e00c003a01400880235885f00fe07d03d01e40c205601e6802800e005a0290100074022008d6212e037019007c02f01680a401d0007e83c41dc0e406802c0153fa0f907883b81d00e406802df2f17442580ba05702b015000c8003081780a004d00e8068023b80a003e01780b4040011005fe83e41c20de06802ec16f1c030813407801d00a00465803001780b404801d005c001fe0f107203781760b78003c41c80d006682bc1531803c812404001900a004630037014807c032014008fd02f81780bb059022c075e20ea07202dc1600a905247007802d00e80680320118e017009a03b00e80640233605b01fc0f203b01b809a3002901000640260118c012406e01f00e8067f81740b604f021407f0807f03e81ec0f2077fd07c83c41dc0d00585f00fa07a03c818403babc1c007d02e815803b0007c83d01e20c904cfe83e41e20e905dff03e818407601f00eeaf2e815542740fe07e02e807c03c01dfe83c41600ad0520232000fd078833414009d0464001fe0f907703901bc0be05dd5408e02ec13e09b04200f004001d00a00440095f825812808e00f007003001780b405202000e8044009e20ee05f02ec15e0ad01d5d02aa027813005001e00e006001d0088012e8155023803e01d80e004001f00e806402200eb002000fa06102c014004001dd625d22aa8260031740aaa0fe07c01f80f1f40ee07603ac11a08bf807583a41900a8ed617c07e03e010007a02e00f3e01d20e4064031c151ac42c00f804001f40c205e0280083c41920a905302475885801f00e004001780a002000eeb108e03800ac05401d80740331803c818406e01f00e80663803c015808003a019005e3405b02600bc03e01c00c805e029010007c01dd80c005a024010007403200bbf45d12aa04a02300ac05400e006002000c80500140049600f006002d012006c017b80cd056828013a094afc03700f805c014004dc06801f00c005e02901300380110007f83c41d00d005802b6e80278138061010dd004f02701300219d02e80da06b01f00f0076032,0x1785171616a3163415c1155d14fa1494143113cf1379132212cb1274121d11c6116f111910c3106c10150fbe0f740f2a0ee10e980e4f0e050db90d6f0d330ceb0c6b0c220bcb0b670acd0a1909c30936089c083807f907ad0764072806c20679060605ca055704f1049a044303a903480294023d01f401a8013900e200a300640000) else (0x55507c03800f0060aaa0f804e01e003955416209803800b00317405c01f00f0076032017808003a011005d5405f02dc1640a904200d803e01900b8012fc155415809c04801400600200088022000fa07902680b404001d00a5d008881b80bc03e01800bc05202000f804401c004aa811002800c005202000e804401dac42fc08003f81b80c805e02a00dc05f7401380900308087781a80c9056828013e09d04c823810974013009003080873014209b0480234109ac4aa811c08c01e409a029010007403201600a4e817403e01d80c805a01d005d54096047023003001680a404001f00e806400974017409c04800ec05e02d010007c023dac1fc0fc07c0206aa047c06002d014808003e01d00c80123806102680ec05a02000f8077b583f81f8081030eb107f03f01c0081ed60fe07c02040c3dac2fc0f907a03c41b00b704001b80bc03efd07c83c41dc0e406802ec16f74014209100f0072000fa07902480a404001900a4001f40e804d016808003a019c680ae04f00fc06f8d816c0ae03f80fc0777407a03700f807603001780a803400ed6065d07882dc15a0a904cfe83c415e0ad0520233ab1cb42580fd05f02ec16404d01e00e806002d01200478019a0be05c02b813806000ff0033417c0b804e018005e01f9f00fc074036017007b57955025c12c09403f81f007e037019009a03001780b405200eba009c04c02000f206102f0170040008bf021010007f03e81e40dc05e01f5801000790308178092020008f883a81c80b705482901234007603001780b4048020008802eaa007402200d0035f010007d03a016c07801ba004d01e00c005a02a012008002200e8003c81840bc05001c008003201600a73e07203800c1748aaa0e004e0180039da8ba455504e0072fd17441e80bc05b82c812802c0144001fa0f406d82f01375500fe07d03c81c80dc06402f015005e02d014807c009ac4cba160066032010007f03081500a002000ceaf09701c80dc06401f00bc05a0290110038009c80dc06803200f806e02f01680a402400e0025d02aa046013809801b80a404000a00265c2fc04b81740ac03700f805e01100755402f00f807001f00c805002200a0024b0238030016809004001d00a002e000fa06102f014004001d00d0052aa04a006e030014809002200a00255408c00a404001f00c8050014004,0x1ab31a741a3519e9195f18d2185217ef174816d5165516161599155a151114771413137912f912ba123a11d6119711581119108c10290fea0f870f240ee50e990e1c0dc30d7a0cc60c630c000bb60ae80a6809f70993093d08ce088f083807bc073f070d06c10682060f05c50511047703dd034702c7024701c7015600e600730000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x1ba0cd065ee83572c11f8e08fd1047f883bc15fe20d1048eb831c10f7804401ffc0de02ff105882befc16e0afb905bef832f7c11f0005f02c0141a40b2049b2049004f0828413b010788387841bc0dc06c0343c41c20d18002f81780b805850826412372099ff07883be020ff078ff82fc15ffe0bf04fff82fc1774209f04ed7827c11f4209f04cdf82dc13f7e0af04fd0827c1237e0a104ff0828413f7e0bb04fc48217c41620a9b9054df82ec15f7e0bb05bde82ee88134023340931a085f105882b6f415b0005e02e01600a0be05e02e01600a0bf002c01080432f83e41c20a0c204901c00c005a01d00c8046aa04400a0030010007c02200ce005881c00c002e0166102801240700300168074032011aaa0ac04c00b0031da8aaa0ae017555056028413802c00f0072aa82a013802800e55504e0260038018aaa0b104f01c005001e,0xa1d09fb09e609d109bc09a70985096309410921090008de08bc08a70892087d084d082c080b07e907c6078a0768072b070906f406d206af068d066b06490627060505e305c1059f057d055b05390517050204e004cb04a9048704720451043d0428040603f103b403780346031402b2024c020301940155012300ca008b004c0000) else (if page < 17 then (0x2000bb05782a6c413c07001700a003d6209e03800b005001ece057023eb02d812f5812c0175400b9400b2a085a204bbe051c205f02bff02f815ef815c03ffc0be05bbe05b00fe102f816f7817ff81bc0d74401f7c01fb40ba04dbf05e828708144093fc0c205fc2051026e102880474418f2005a80168413a099a104e8246f00f803fe011007e102f807ff817c03f0107e83c6020bf05cdf82e4143720b1050d28216f41620a1fd05ede8277c41620918083c41637e0b9058df82c41437e0bd058fc82e6020f9078f703781a00ca063023b400b740ab94093aa0cdaa04d9a049ca04de406a0330190084d906aea825754193ea0d5,0x7a20772072906e006bf069e067d066906550640062c061805f705d605b5059405730552053e051d050904f504d404b204910470044f042e0419040803f603d403b20392037303520331030e02eb02c902a702920270025b02460224020101df01bd019b01860163011a010900f500e100cc00b800a400900054003f002a00150000) else (0x1a80be04f82581235f81b00b8050026412800bc9042e68217801aa09c0300072000f90740354171f20f105f02f015faa0ae04800b8021000788394161ab810bac41aa06102fc001e20e806a02c01097c0b8058027c13bfe0f10708357281373019009e04e0078039980c804e0260038018d405f028013e09d0426a02f813e09d0426a82f014009d04d4f823c1091e03080f803e016008fe83e41d00d8ff07883b01d00e18003841bc0d506870837c1a9e20e406a0344109ac41a807d03c81840a804d01680835881840be054ee074039c1ae0b70537e03e01980c803e01e3f01c00cc06401f00c12e01f00c005e02a0137d03c818409201d00cf883b01d00e106802c2dc06fe20e406682ec15a0a9eac70307201fc0de064be05d82a4140091f105f02f01700a0ff07c83901a80bee8210103f01c80e11002480c0052020008803aec077e20ef07248823c1090007f03b00bc04001f00d5800fe07d0308074023b80bc04e826810b980c804e0240038010bc05802b4154085f106682b415408c8e00f004001d00d0016c0080030817809202000cc0017c0bc05b8282d80ec05e01f00dc05201f00c8046b013c085016007afc07f03b01b80b603e01dc001fa0f107703a019be80bb05b82901299a0c9df06a027e000e105f02f017009fe105f02e015e0ad,0xf210ee50e8c0e770e620e260de90dad0d710d410d290cf70cad0c710c420c2e0be50b9c0b530b170adb0ab90a6f0a400a0409c709a5096908f608c4087b083207e9079f0757070e06f906b00664062805ec05b00571051a050504e304c1046b042103e5039c0360032402da0283024601d6019a014300f900bd00a80086003c0000))) else (if page < 20 then (if page < 19 then (0xe046af02f815003fe20e105d82a413ffe0f107602472f82172f81975802140cbac0cba051008c001840aa05001e008003a00ccbe0d5ba00d505d827c039ac0cba055d6065d032eb032e801758197410bac0cba0d5c680b605702a010007f03c817802d74012006e02800f806e02f01480800330006102f012406002f00c8047570144023ab81abab800be20ec07403401600af80038417c0b804ee3405f80d805d980c804c0240030010cbe04c0245d006e0230038018d0058024411c085e405f02bc152084aa8110042014006002d010006402355005e00f002702357858010007d0308140040019dc03e01b80bc05a02900c8047401600a00488230109700b605802b8152085b082000fa074030813404001d00a4901680a404001d00c8046c007f03e818409a0208003e41e20ad048dd0050807003174814201e00e0062e8028403c01cba00a100f0062fc07f03e818407602fd5c04c02455402800ec06001d00c8044013ab8aa81100180080032011aa811002680c0040019008eb032e8130091c80c805a02b015009804800900125c03e01d80c005e02d01344006002d010004400b7c04001fc0fa06501dd54088014006002000880323c05e01f008003e016008d54088014005a02901000465c07f01b80bc0520119701b807c03701780a4023abc1c007f02f8152aa004401e004f9078838415e0a9dc03e01d80c005e02d010007401710018008002200c00470235781840be054,0x10bc107d104110120ffa0fe20fbd0f8b0f280f100ed10eac0e870e620e3d0e180da50d250cc20c9d0c850c6d0c240be70bb50b6c0b470b080acc0a900a1d09eb0978091608cd0884081307be07740737070506c606940662061805f3058d053404db04a9043a03e30399034f02f6029f024601fc01a50166013400f80089003f0000) else (0x32f85800fe07d03081500a0020b704f8264128088f205e02480f806e01f00c8047b81ae0d006502e014009904a023a000f105e02a4141c80cc06402e01400990440212000f105c02b414197c1fa0f107082c32f84001f20f10584e80d603b01b807c03b97c2c008003f81840a002000ce5f0308146e815c0ad0488216f008003c81940b0038bc046010007903a012404001900a7e83e41e20ee07403501a00c80424780fe03b00f8074023ac0cba07f03e81e40dc03b01bc001e20e406a02a41090007f03c80dc05e02000f8067e41e20e906a0330109f40be05e02ec15409af605f02e016e0b205365f002f882f815e0aa0424d002f883b01d00e406a02c0109700b0054829810ba80be050027c132084b605802b8152085f90788354153fa0f907b03a3fc1c20d806802835783f80c205f02a75638181bc0c802feac7032aa04b80c803e01780b4052004cbe05a02b65f02af2035013a09a04c82581097402000be05c02c003c01cd0058028012208cd6065d2aa044006002000880236016e09f04c82535884040fc070cbe0cc0645b01d80bc03e01b809804001f00b0046b01500a5d5056028013a090f907883b81d80e8057df010007d03281700796004001840b80580106e02680ec06e02f01680a7541760a004f8277f01980c803e0197f81f40f407902c00f806fbb00b40568f018407c02000f806801de80b205682a4129c20d504fc4009a030010007402200ed806402a014009904a02401090005802741330005e02c0132091f107083701b0091,0x1192112c10f0108e101e0fe10f7e0f410f020ec30e790e130dee0db20d680cf70c870c3d0bd70b8d0b2a0ae10a980a4f0a3709fb09e709910955090c08d008a10872083607f707b80738071306fb06a5064c061005aa056e053c0517049a0478043c03f303a9035f030a02ce0292023d021801c101850163010c00a90079003c0000)) else (if page < 21 then (0x16e0b005782a410ba80bb05b8274133a80b7050027c1094401ff20f107203841bc0d40500212000f107703941a10007883b81d80d4058024410974814209000f006002174016e0940440078031fe0fd06f02eff41f20f10720334177fa0f107283801a80cc04e65d06a827c0c1780ba05802b815a085cba085032df0280102031de051f9078839c1abfa0f4078837015bfa0fa07a03c41cda80bb050027c109f80f807203501980c805e02e01650007883901c20d405782b4109c80b705802bc109e20e106f035019209df107203841a80af05482132e8330190065d600cc06400163005501c00800320168003f81e40e805701f008003e0190076ec2aa04780bc03e010007c03200ec680b6057027813809802f00e0040008d5e0fe02f815003ffc0fa06102800ec05e02000eeb103f817c0a9e20ec07402bc123fc0fc06d02ec16e09ab002000c205e02c0080023aa09e030817ec007d030812403e019c203e01b80c003e0190088023c416c0ae054821758955025c06e03200f806e03001780125c06e01b80c005e02a008f3831c17c0b805b82cbc41c20cc0640247f41f40f10668276b810a04c02400bb7684040f807803901c3b01600ad05202332e83800d406603044009a030016808002200efd07082f817009fd705f02e016e0b205363607882c405c028e406603201780b805902901090007e83e81aa0bccbe0fd0788384141dc0d406802f814009f0427882bc12208c0445c02d814009e04c82165c06e03380f805e029008f882ec1700a004fdf810007f03c817806e02f,0x11e511a9116d1131111d10ba107d10190fcd0f810f520f090eb30e810e380e130de40dd00da10d650d290ced0c7d0c190bdd0b940b3e0b0c0ada0a900a1309a0092008e1087f084d081107c80771074206f80696065a05da0583053a04fe04c20486043a03fe03bf0368032c02e302a40241020401c5016f013300ea009300570000) else (0x1d58e0655409704400dc06401f00bc05a020008803b801980c80300157a816e0af053822b2e83800a2011cba0cc0640157e01980c804c00e4053fc0cc06401f80a2011cb80f604b00e806df40bb05b826ae803781780bb00f0072e802ec11c01e00e5d006f02f017609d00f6f02f017609f04edd006a02f810801e00e65c07d03d810803a01b57821407f8d8aa80ae04f003c0098d0aa812e05702b015007f01f003800974013003f01b80c005a029010007402200e9401940700300148023801980c803281831b17e41760a604b00dbfc1e209f04881839f84041e207e03e7f03801980c803f01835410b5541fc0cc06401faaa04d825c12805b01b807c03701800bc0534009d04d0217ac15a0a9042d54088013406002d0100044009740134099016804401bdc0bb05782b40756e0af0548290111dac1ce07c0308164033ac40fa06102e815ae80270130038018008002c0110060022000fd07a03981b80bced60fa07883980f2075cc06402e816c09e03f80ff5704001c20de068028013b8d01760af0520230059600a00488217c41dc0e50580247f41e20be05c02c2e803781a80be04f823810801cde06a02f813e0990470212e802dc11c01e00c6f027c1340960475782b41540858003c41d80d0057f202bc15209f0425d006a02f810801e00c7883901c20af04ffe83901c20d40500213e41e20d4054eb103f81bc0c9780b8048820407fdc0eb06f03581a00c8047022ff41f20f1072036c19bac41f206f03200beaa007c01e004d406802a413e091d0058027c122088,0x11cd112610ea10ae107c104a10010fb80f790f4a0efe0ebf0e730e370deb0d9f0d7d0d310cb10c240bda0b9e0b520b160ad70a8e0a790a3a09ad097e094f08e9089d0861082507d9079a071a06d00684062e05d50589055a051e04e2047c042603e703ab037c033f030302b7027b0232020301d10195013200e900aa0078003c0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x55405f02ec16e0ad042007c03a01b00265d2aa047810a03e010007c03b974ba011e04e021407c02000ff6a3579974aa814e070019005e01f00d805eaa04400a0030014808003a011e006a8180098048ff07c83b81c80e104fd5408f017807c037010007c014004c6855409b04b825011e05b02b815003e01c00c004001f00265d2bf016806e01f00b802b5899742c00cc06402000f206102f015004001fd6065d07882bc15209fd5e17e072038010007f03e81900c005401f6b10bf02000fe07d032015007dabc1fc06f03200bf2e83f80be01f8003f41e20a9048fe83c41dc0e406a02b4109d58e065fa2aa04b81580a803200f806002f0026b12fd04b81580a804f019007c03001780132e02e816c0ae05602a007c038018005bd81760b705300db2e8330190005cc064024003e00fd600cc0640144023abc2c00fe04001840b80500105550700330190060cba0f10688183e41e20e104f8276000fe0708354141ac4aa812e03700f805e02d014803b7c1a80be05e02ec1700b7cba17e066032010007f03e81b807dc08d5e16004001840a002000e806757955023c11807f00ec07002000f8064014004ee07202bc15a09f0424780bc03e017808003e01acba5d008f02700bc03e010007c03200ed625d008f027813005401f00ec04000e8003f41e80f106a828013a0940480213901760af056827f301700a904c824411dce0d80680324152088e805c02c0152085cba0cc06401a80cd0007f03e81e40b003e01d80df2e955025c06e01f00dc06002f016803a30037010007c032005aa811e042018407c03b00f80640095a091010fe03e01780b80590217c415a0a004c824411de20a90500274123e20a905002741239741c005f00feaf070017c0a801fd5e11e070015007602f010007c03b7e81e20b101600a2f016e0b0050027fc41c80d40548280122084f1072033415e0ad050027813a0940426a82e813c09d048dd00b0814006002d0100074023a80c704f8274136084,0x16a7162715c1155b14ce1468142c13e3137012af125611bc117010e3107d103e100c0fcf0f790edf0e520dd20d960d640d280ce90c830c440c120bd60b990b260ad00a5d09ea0950090708b0083007b0073206f606ad0664062805e90586050604bc0449042703de03950359031d02eb02ac023901fa01be016800eb00af00490000) else (0x18d02000f106a034015c09004200c7f41e20e406a027c13a09904265d2e803e01c008003c81840bc030014808003a0110076682a813e09a046022c1091802c00e0040019002e5d07883440980488003f41c20db05f02f017609aaa812c09404780bc03e01e00e006002d014809004001f002702357858010006102c0140040011aa811002800c004001100457e08f017807c03b01b808003e0110025200f206702480640231e02b80f806e02000f80475885f82000fd06a82ec10007f03700fae803841a80bb042004401fac4cba554072035410808003f81780a803e01b808003f974aa811004280c004001d008eb032e83c41dc0be050027fc41760af054827e000f104f8264123c08d5e16004001f40f2061028008003f0007e83e41e20e80720264109a80c705b028013e09d04c0238109f20f107703841a80b004276a357974023c09e04c015007c0200088013b51abc2fc08003f81900a803e01deb10bf039010007f032015007c037f105b82bc152088d6211e02a00f807602000f806401d974aa8110066032006002000e804401d97410a04c0246b004281300919741aa04c0246362fc84b81a80bb03700f806002f014807c01d974aa811004280c0052020008d54088014006002000e8064023e20e506402a413009004265d06a8144023ac0cba55408800c0040019008803a000ff07703901bc0d405bfe83c41c80e106a02c0109fa0f107203841a809d8003fc1f40d405f02bf8119742c00e00400080033e20e406a02ec15a0a904c8212000f106a02b4109f20f107082bc15a011f107202ec15e0ad054f6a32e98d8ba00fe057027813003e0180080023ac010a051008eb006a8130091ac0cba0f1070837813bfe0f107203781a80bbf107202ec15e0848f813405401d00d0038017fe0f107282bf2e8330190061028e6032015c06102880bb5783f813c06f017807ac0080030813403e01dd505c02a014009904865d2aa04b80dc03e01800bc05a0290076af2e815542c00fe07e038003a011f105b82bc15a09f,0x173916c6166315af1559150f14d0146c13ab133812df125f121511be113e10e510310fcb0f720f360ef90e790e150da50d4f0cc20c4f0bdc0ba00b2d0aad0a7b0a490a17097d091708b1085b082907b6075f070906c00676061d05ba057d053404eb0451041f03ed03a10358031c02c502960257020e01c20178012f00af003c0000)) else (if page < 25 then (0x4400a0020008803800b97caa812f04201b80bc030010004401d7401aa0d006402f81760a004f826012208e04202000fa06102f0143fc1f20f10720350160084ba009c04c00fc070030016808003e01100478839017c0b705782471a03e41e20ae04800c4023d58e0606402f00dc05e029010007c03201100770307202000fe07d03c81900bc04d01f00ef5883f81f80f803f81e407803b01b8074033ac0cba11104001f40f203001680a4023ac0cba07d03c80c004001d00c804401dac0cba55403700f806e03001780a4040011bf055408802b015005001000475897e02200ac0540140040011d620d404001fc0fa06402a00f805e02d013003b2e95501aa07d03c80c004001d00c8047b51abc0fa07203201840a004901780b405201f00ce5d2e802700bc03e01780b405202000f806401197caa8110018008003e019008e5f2aa044006002000c8046bf155016c07602f00f806e026010007c014004aa805001d80dc06002d0148080022004d6255408e01840a003b01c00c003a019008803b58197410007d03c818404001d00ceb12aa04780fe03e01b808003e01d008f02357974023c09e04e01580a8037010003b58858023c0f8040018407c03b010007c023fa0f907883901a80d004c8238109ac4bf010007e83e41e80e806a02ec1580a804f024010a06102a014007c037008eb132f97e8aa80d405602a010007f03e80f806002fd620f807203801a80be040eb107883841a80a003f81f40f206402a01240780300148090023e20e406a02b4140091f1072035017c0a004f82132f83c41c20a003e78839017c0af0568213f41f20f107203781a80d005d82381099742000f906a82dc0fdac4ba017f04f026010007f03e80f80760200076b12e8026010007d03c818404001deac7032aa01900c205001d80c005e02000f804401c004d6216007c02000fa0610280082e815502c209c04c01f40c2037014808358997c2c008003e81840bc05001065f078838416007cd6265f2aa00f80760300178080032011cbe12f03e81e406002f01680a72f83c41c80be050027f2e97401980c804e02600fa079030e5d2e805841c009e01f00c005e020008f02357955023c06102a00f806e02000f8044009974aa80e0037018007c02f016808002397c1fc0f807203801a808001f00832e9740aa809c037017807c03c01780a404001f00e80640099742c00d504001fc0f20610106b032e955022002f01680800237e82000fd07883901c20b001600a2000fd07883901c20b0054df82e802a013009003080f806e03000f8046000fd07c83c41c80d806a02dc10997c1fa0f907882741337e8ba210007883501a008401880bc0239742fc0fc04202000fe07903701900bc03e,0x1efb1eb11e311d561d001c731c2a1bd11b371aaa1a1d199d191d1890182a17c4172a16aa16031569150314aa1410139012f612831203117610e910790f770ed00e770da90d600d0a0ccb0c820c050bb90b1f0aac09f809920912089f086007e0077a072e06bb063b05a1052104ae03ed0387032102ae025701ca0159010d008d0000) else (0x32e15501740b605702b015003e01800472e85f825812807e83c41c80e006a02e81580a8050027413208403f818007c03001780b40230007f83f01ea0f107203801a80a004f02741320900424041e20e407003501760a9050027813a09904265d0bf04041e20e004201fc0dc06001f73f08083f81e20e005b01f80c003e01d80dc06002f0076af2aa04781c006002f015007c02000f807401c004f107203501400990488213c41760b805b8283f81c006f03000bfb585f82020f104201b805e01fcba55404280f806001f00e8046000ed07483901c20d40680280109dc0e406f03501a00c805f02f01760b805b82b815008401b6b132e85f80fe07d03c81b80bc03ef107082bc1337e41e20e407082b8133e20e10570264059978bf20e106f03401740b604001fc0fa07901f4001c80e106a0274109b40bf05b826c115f80e006a028013a094042fe83ec1f20bb04cf203841a80be05802bc109c20bb05c02c015ffc0e006a82780c003f017df907082f817609f01d00db541760b70527f027812003f01b80bc0217409e04801fc07e02f0087c838417609f9703501760b805b81b807c0300178046aa035413c02f007f202bc15a03fc6c5f907082f016003601765d2aa04001c20d503700f806e03001780740235500fe06e02f014006002f00f8074022004fd07c82f81700b0ed66b032e83f81f80f803700ec06f55017406e02800f807603701780a403a011d505b028013c099bf055408802e016c0b002800c005e02c0100074023dac1fc0fc04001b807602f010007c03a00ed405b828013e099b7050027c132085aa806e02800f806002f010005c02200e0050013a01bb425c06401f00c005e029013003b811974aa811103701780a003e010007c02200eaa811c05f02ec16e0ad04201f409a02000f8074032004d6265f2e8035013809004001840bc054018008001daa0b8056827c13a099d625d00a4044013009003401600a00490100074009aa0a904f8264123ac4cbe55408e04600fa029010007c03a019d6265f2e8035013803e018008003e011cbe55408f017807c02000f806758974023c11804f027013007901b80835899742c00d504001840bc0500100067589974ba016006a0260100061028007758974023c09e04c02100a803e00e8012e904001c80e106a0278138090042008758955023c08403f815006e02000f8012aa04400a00300168080032011ba05540880278130090042014006002d,0x1be21b621a39198718ef186f17bb171416be1682164615e0157a1509144b13d813a9135d13211287123d120111ab116f111910dd1087102e0fff0fa90f530f240ea60e670e380ddf0d450cb80c7c0c090b7c0b400a990a0c09d0099408fa087a07e0072c0685063c0595055904cc044c03e6036602e6026601e6016600e600800000))) else (if page < 28 then (if page < 27 then (0x35017609f04882135c17c0bb05c02dc14dc80af04c82475415e09f048f7039c16e0b0057823a0009d04c82000c205e02800f804001f008ff835013e0990426b12e803801a80cc04a0230110021008e5d2aa038010a08002f014006002000e80475885801980c805702000fe07d03081780a002e0106af2e804781c009e03f81800bc05401f008804001f00c804401c004aa811e03f80dc04001f00e8044009ac4bf217e07202fc15c08003f80bb5897401f00a104c82000c205e02800f8060020008d7827c1320900425d007e038010a01e00e6b132e955010a080030814007c02000f80778013c09d04c82172e03701b001c00c65e07202c015e09c048021003e01900865c05d02d813801f00ce5e05d02d813809000f8064021fc0e002f807e7413208003081780a003e018008003e011d6216007002000c205e028008003b978bf20ba05b007c03a019cb855408803b81c20af02800e8040011e046d932f18d4aa80fd05f02c80bc03a01800b405202000f80740320160025f807702dc15e09f0480228063c08d5e16003e81e40c2050010007fe01c009f04c82175802140ab2c01800b405402400e8046f815009f04c8240109fc0f206e030814007c03700e80679016c0b004f026412208e0426ec357058010006102f0140040019bf00e406a0280050010c6c5f907f03f01b40d405f02ec16e0a904e821006d970aa80ba05b02b81580a801800bc023abcaa811e07001fc0c0054017808003e004d405f02ec16e0b005682a41098d0aa8101076035015c0ad054028013e08403f81b80a003801800bc0220088e016c09a02000e802f581974aa80fe03700f806002f010007c032011fe07e03301960be05d82dc15a03afe07e032c1760b704d5540300062fc83c41c20d005802bc15a098042807c0238d8ba20f106a03301900ae0188046c0132091042c001e20e1057026410a031f1072033016c0af04c8244109f00f407883901c00d405e02c815e0ac050027813a09904276b3581974bf210107882e816c06ef107203501600af05682a4132084e406a034016009904882131b17e41e80f107403901a80be05d82dc1600ae0560284132084bf00ac04800c405fc00b605602400c003601880bfc417609f04cdd007003501980940460220038018aa80f107203801a80ae050027c13208403000c005e01cf107203801a80ba04f018007e02f,0x1b1a1ade1a951a661a3719ee1963192718a7181a17731698162515b2150b14cf148313f613ba137b12fb12af1249121a1190111d10c410440f4f0ee90e760e3a0e150dbe0d750d060ca30c300be40b3d0abd0a3009cd08d8088e07f40784073b07160689061605e70590052d046f03fc038c03360268022901c60197012400700000) else (0x76a2aa82600319701740b605702b00fe07d03700f806000ed60554056027813806e01b80c005e02000f0064023ac0aa80fe05d02a013c09c03700c005e02000f0064023c20d405b827c1095500dc05e02800dc06002f00f8064023970aa810007083781a00b704e014007e030017807c032011aa810007083781a005001f80c005a01f00e806402200eba055404e00e006002f016807c032016008e5c2aa035016e06e01f00c005e02d00f80740320119b01fc0ce03e01b80bc02ddac2fc0fe07e03e010806e017807ff80ec06002f016808003e01de105d82dc16155416c09801b00632e95500dc05001f00dc06002f01680800320110077203581a80c8050027c13a094fe05d02d807e02f00fff02e815809e01f80bc05801ec6a0fe05d00fc05e01fbf20fe05b00fc05e01ffe05b02a007e02f014007f2e97401c009e04e026010007f03081780a003e010007c01daa0ba05b0278122061010e342bf04d825c12805b02b815008403700f8061abc2c00fc07c02000c20590280080033cfccba16007f02000fc06102800832f95542fc0ba05b02000fe06e02f00f805f55025c0cc06401b80d403e01800bc05a02a014e5d2e805801c009e04c02000fe06102f01400419741fc06102fdd006a82ec130061010dd82dc10007f037017806002f010007f901a80d006402f81760b705702a0108036bb054827c123840ae03e01c008003e01900a003a000c205e02680b403a019cb85d02aa02e81580a804700bc03000fba010006f02f01700b300f00738013c0900428184042018008d5403f81b80bc05001800bc03e0190088013f810a06102fff83f41c80d405f5d204e02600c2021008e5d2e803f41c009e04c02000c205001f00c005e01f008f0027812006102f8043f81c00d504f01b80c005001800bc0235500dc05e02800f806002f00f8064022004cb80ba04f00fc05f74013c09d04c824010006102f014007c030008e362e882d81580a803f81c80dc06402480bc02400e0024001fa0f907b835016e09daa811003701780a003e01800bc04001f008d5507002e80c003afe06a028013e09c04200fc05e01c00c5d008803800c005001800bc04001d00c80475897401c009c04c02000c205e02800c0040011bb05b82c01418d02000a004800c405f0007f03c81840920370178080023ab8c680e406a033016c0ae056827c13208404001840bc05000e804401d7401bc09f04702040c205001800bc05a02000e80640238d0bf010005f024006202fcb80ba05b0278138098,0x1caf1c7d1bf01b491a951a5919d91918186417d7173016d91666160415d5159614ef148c144313e01394134812f2123111db114110c1104e0fc10f270e8d0e5b0e0f0d920d080cd90c6a0c140b940b2e0acb0a3e0a0f09d3098708d3088a080d0780074106a705f3059c050f04d0045303c6032c02fd02b10241015900a5004c0000)) else (if page < 29 then (0x32f83e010007f03e81e80c205e01d8082000fe07e83e41c00d406402ec14809804a6b10bf03f81f00e406a01900c205401f4001c80d405d82dc15c0ac054027c13008401b65f2e9155023c09e04c02400bc03e01000432e95501c006e01f00c005e02d0148080023f00e406f03501760b7052027c13008401b6b02e895502000ee06802b015005002680fc06002f0100064023ac0cba55408003b81a009804801fc0dc03b01800bc05a0290120082020e407003501760b6056028013a09904802132e85f82020fe04201fc0dc06403081780a803ee046af0b082000fa0790308150076037d620e406a02c010808003f81f40f206102f00ec05fac42020ba030817807602f016e5d06a021410007f03c81b80c205e01f00831b17e42000bc05801fc07e02fd625f908083901c00d405d82c0142090042017805e02000f006758821010007f03e81e40c205e0100074033ac41fc0fc07c021010007f03080bc04001f00ceb02fc83f81f80e406a02ec15c0ad04f80db5819741fc0e406f03401940c905f02ec16e0b005702b4123abcaa810107f038010806e030015005e02000f8013581974aa810107f03800fe06102f00bc04001fd605d108083f81c80e006a02c00fc06e030817804001900776b3581978bf210107f035017409f04201840bc02f00c65f04202000fe07d03c81840bc02000ce5e2e884001c80d405d02d815802fe406803341960b0054e5d07f03f01c008503701840bc03e01072035013a0910426b132e84040c205e01d80bc0335501fe0e402f4001c80e106a02e813c09dcbc5d005d02d81580a804f027012002f00cdd107f83901c2098e40708350123aa0ac04f8274121ac0aa80d505d02b0150098048014006002f0100064023fe0fb07a03901b80da06402f81740b005682a35815501fe0e406f035417c0ba058027012008e0178074032011bf055405602a012005001d80dc0520200088013fc1c80d505b02c015e0a8ff07202bc152084cbc0ba05b02b805c01f00e80671a155016c0ae05602a00a003e018008003e0110025f806a82c812003101780a32f95502200ae05602a006002e010007c023fe0e406a02c01530006a02e81600ae056eb02fc83fc1c80d40174001c80d405b02b8153fe0bb05c02c35817442000e406a02e816c0ac05400c005ffe0e406a02f8160084ba20fd06a82f806202fbf45d105602a0062011d605d12aa03fc1c80d405800bf8f86b10b003f01f00e0028008003ba1cba00e0066027013008003081780a0030008803b2f17e41c20bc04f81fc07e02feac7032aa04b80fe06401d80c005e004aa807f037014006002f00f8064022004,0x1e121d921d071c871bef1b621ad51a4b197d18a2180a177016f0164915e3155614f01422139512fb126e11ad1106106c0fab0ef70e770e040dbb0d3b0cff0c990c670c100b830b440b150ad90a25098e08c0082607d00794072e0687062e05a10565051b04cf0485045603c90380033402e80282027b0273020d0166010000800000) else (0x7c03901c00de06a034017c0bb05c02dc1640ae054029014209c04c821006d5501f00e4070035016e0b004c82100c205e01f00bc04001f00ee362aa03e01c80e006a02dc10806102f0080033974ba055407f03f01f00e004f027010006102f00f8040019d5e16007e03e010006102f0140040019c6c55407203801a8084030817807e020ba00fe07c03801a80b6054021010006102f00fc05e02000e80600230007c83901a80bb05b82b8150084e406f034017c0bb05c02dc15c0a804b5d82dc10007f03e81840bc03c010007402200ce406a02f81760b705802b41320900426362e815501fc0fc070037816c0ac054028413e08e030817806c030017808003a019008e362aa04001fc0ee06802d81620ae05602a012005e02800fc04001f00c8046e805801f0080030817806002f0100074032011c6c5d02aa046016c0b1057027012005001f80b8040019aa808003f81f40c205e01b808003a019008f6a2e8037813e08e030817805e02d0100074032011bf055405602a01200500180098040019008ff03f01c80d405f02ec16e0b005682741095502300be05d82dc10808003e81e40c205e010007c03201100255407203801a80ba042017b2f83f81f80e001f0083ab1c0caa812e05d02b015006e03200f806002f00700132f85f02f00e406a02c010807f0308076e803901a80ba05802100c2021cba5d007c038013c080030817807c037010006402355010007d03081780a003e01b808003e01d00665d2fc15501f00e4070035015809e04201840bc03e01b80800320118083f01f00b6030817807c037019008003e019008d5405d01780a003e01d80dc05a02000f80640239742020e403f81840bc03e01d80dc041c80d405802bc13e084ba00ba04001fc0fa06101f00ec05a02000e8046000fa06102f00b403a019008e5d07e03e00fe07c03080f8041c80de06802f81600af04265e07202e816009e04201fc07e02e00fd540bf81b80a003e01d80c005e020008e5c2aa02e81580a802800f80760300178080023cfc2020fe07002e816c0ac03f018007c02f008dd0072035016009804882100439741fc0fc07c038010806e030017807c02000e8067901a80b605802b81580a5050027c13a09904265d08083901a80b004201fc0c205e01f00ec05e020ed20fc07c02040fe061cba5d007f03f01f00e004c021010006e030814007c02f010007f2e97401fc0fc07c027010807f030817807c02f010007c0337401fc0f804801f80c203e01b80c005e02901300800335502220fe07e02e810007e030817807c03b01b80c005e02d0150080023c80d405802b415209f04265d07f03f01f007e030817803a019cba55407f03f01f00e006a01f80c205e01f00bc04001f008ff038015809003f01f40f2060017808003a019008fe83901a80b004265c2e804b01a80ba056021007e0300178090023f20e406a02c0109744aa80e407003500bd7e41fc0e407003501740af042817b2e83f81f80ee07003501740af042817807797c1f20b0cbe0fd0586b108081fc0c203e01d80df5817e8ba20fe0720350160084030817807c03b01b80832f17e41c80ba04201fc07e02e,0x23cb22d9220b217120b020301fb01ed51e641de71d501cd31bb71ac21a28197418e7184017b31729165b160215b615021482141c137512db1200115b10c110410ff80f5e0efb0e950e3f0dbf0d3f0ca50c0b0ba50afe0a6709c0097408a607e50731064905f3058004bf041b03df0345030902bd024a01bd01980173011a00660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1920 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2628 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100001140110000498441121200001000000000000000000040000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2629 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2629 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2629 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2629 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2629 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2629 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2629 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2629 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2629 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2629 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2629 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2629 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2629 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2629 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2629 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2629 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2629 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2629 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2629 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2629 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2629 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<2629 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<2629 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<2629 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<2629 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<2629 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<2629 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<2629 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<2629 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<2629 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1920) : refAt i<2629 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2629, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1920) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2629, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1920
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ed00b1c353c02c70967065b4030e1c1600c387478030e1dae00c3828a8030e1a0e00c382868030e107e00c380898030e0a3200c384258030e0f9e00c385ca8030e0f4e00c384658030e1c8200c3874a8030e01860163817a8058e05e2016382178058e02c603cf80c780f3e174a03cf84ed80f3e17fe03cf83cd80f3e09b203cf821a80f3e1c4e03cf849880f3e04f604cc80b1c382c02c70e8f00b1c145402c7011300b1c146402c7084b00b1c3b5c02c70d0700b1c143402c70b9500b1c058c079f050b01e7c24c4079f098501e7c3544079f0cf902bf4058e1c16016382178058e05e20163874a8058e1a0e016382868058e107e016380898058e0a32016384258058e0f9e016385ca8058e079e016380b1811de174e0477826c811de0b020477821a811de195a0477813d811de006204778027811de00d604778041811de099a0b6e81e7c0554079f050d01e7c20fc079f051901e7c212c079f064901e7c1424079f02eb01e7c342c079f043701e7c0a2c079f001101e7c3b2c079f097101e7c1e44079f030101e7c00c4079f044901e7c0eac079f08d501e7c2f9c079f002101e7c312c079f095703454030e109600c3874c8030e0fda00c3875d8030e01fe00c3806180f3e0a1603cf84c280f3e1ca603cf819a80f3e185603cf822480f3e01ee0de88061c3aec018700ff0061c1fb4018702f90061c0bf40187083f0061c02ac0187028f0061c2284018700b90061c03dc018700c301e7c0384079f03ab01e7c2354079f0de901e7c267416f1011387058044e1196011384138343a014f0e0b0053c0f34014f0ef50053c3b5c014f0b950053c3a3c014f0e410053c229c014f01510053c029c0227042d0089c0c7c022704410089c0bd40227027d0089c044c079f088501e7c235c079f0d7f01e7c1ecc079f0aa501e7c1464079f026501e7c212c079f03cf023bc20dc08ef0b5d023bc3a5408ef09db023bc15f408ef0437023bc284c08ef0c65023bc19dc08ef0793023bc0a2c08ef001f023bc039c08ef004f023bc11dc090f0ad90243c1bfc090f0e7b048f40f3e05f203cf817e80f3e065203cf822e80f3e0c1603cf874d80f3e1d7603cf875383b8202270e0b0089c3a3c0227011301e7c1464079f0ecd01e7c3b24079f018f05d24044e1c16011387478044e1c82011384138044e1c8a0113874a8044e0a160113874d8044e1df20113807f83aea014f0e0b0053c0f34014f0ef50053c0bcc014f0ed70053c2e54014f0e8f0053c3904014f00a70089c1434022708850089c235c02270d7f0089c1ecc02270aa50089c14640227084b0089c044c079f016701e7c1e7c079f07af01e7c2ee4079f025f01e7c013c079f006b01e7c020c079f00b301e7c0bd4079f0ee501e7c0be4079f0c4101e7c3614079f02fd01e7c25a4079f0b0d01e7c10dc079f0b6301e7c2b240641011387058044e1afe0113828c8044e110a011383d98044e11ae011385528044e172a011387208044e1d2a0113808980f3e05ea03cf817880f3e04be03cf84ed80f3e1d3a03cf80c7808ea04bf042f012fc0bc404bf0519012fc212c04bf0435012fc136404bf0581012fc257c04bf07ed0750408ee0a32023b8425808ee086e023b8685808ee16060ee48089c212c022702650089c3a6c022707ed0089c3aec0227028f0089c03fc022708a10089c3af402270ee10089c121c022707050089c1394022700f70089c0c84022701490089c205c0227000d0089c054c0227072f0089c10dc022703090089c08ec0227011305fc4029e1c1600a780a88029e079a00a7877a8029e1dae00a785ca8029e1d1e00a787208029e114e00a7812f8029e0a3200a784258029e014e03cf841b80f3e16ba03cf874a80f3e13b603cf80b380f3e052e03cf817a80f3e05e203cf826c83b72052f084b014bc055c052f0b9f014bc1d441b4d00a787058029e1d1e00a7812f8029e0a3200a780a88029e1dae00a785ca8029e119600a787208029e014e029784ed80a5e052e03cf817a80f3e05e203cf821780f3e17fe0c08814bc3a64052f03cf014bc03fc1d7500a787068029e109600a7841f8029e02a200a780c78029e079e00a7817a8029e085e00a7813e8029e003200a782918029e1d8e00a780198029e017200a781378029e052e00a782938029e1dee00a7816d8029e0e4200a7869b8029e124e00a780538287a079f084b01e7c3a64079f07ed07524097e1c16025f876b8097e172a025f84658097e1d1e025f87208097e104e025f84528097e1c8a025f874a8097e0a16025f812f80f3e174a03cf84ed80f3e079e0655817a81956085e0655813e80dc2079f050b01e7c3a8c1d350371841f80dc602ae037180a880dc605e20371821780dc614820371821b80dc6086a0371829180dc6108e0371803b81d6204bf0e0b012fc383404bf050b012fc099404bf0827012fc20fc04bf0157012fc054404bf018f012fc3be404bf02f5012fc10bc04bf027d012fc148c04bf054b012fc290404bf0035012fc00cc04bf00b9012fc051404bf0699012fc2e2404bf0371012fc0c1404bf0927012fc052404bf025f01e7c0ca4079f03c701e7c1954143d03cd870580f361dae03cd85ca80f36079a03cf840d80f3e15220ef081e6c382c079b0ed701e6c1f9c079b0cef01e6c1ea4079b0ef501e6c2e54079b07a701e6c3a3c079b0e4101e6c3bec079b051501e6c2a5c079b093101e6c1f44079b051901e6c212c079b0a7d01e6c3a54079b07d301e6c3bac079b0efd01e6c063c079b042d01e6c0c7c079b02f501e6c10dc079b028b01e6c0044079b097101e6c16cc079b03cd01e7c3bb41d7503cd821680f3605ea03cd817c80f3605fa03cd819480f3608ba03cd842580f36060603cd811a80f36046e03cd86e580f36089203cd814c80f36079e03cd805c80f3601a203cd820e80f3604e603cd81e68235214fb0e0b053ec29f41dff07e7077fc33bc1dff07a9077fc1e9c1dff0b41077fc0ab41dff08b9077fc2e541dff08cb077fc1e7c1dff07af077fc268c1dfd) (ReplayFast.packedGroup 4 0xb87058002e1c82000b876b8002e172a000b80618002e1d2a000b811b8002e085a000b817a8002e05f2000b817e8002e1d1e000b828a8002e0226000b828c8002e1096000b86838002e0a1a000b83248002e0a12000b81758002e001a000b82858002e1262000b84c28002e1aa2000b81548002e1cda000b867c8002e086a000b800580ed608ee03b5813180ed6169a03b5849a80ed60d4203b580bc80ed60d1a030c8131c20f404c7084b0131c02e404c700b30131c0eac04c708d50131c31fc04c703b50131c098c0d1504778706811de05f20477817e811de06520477822e811de109604778181811de1352047786e5811de0892047784b5811de12ce0477805c83062001b084b0006c02ac001b0ecb0006c0b6c001b08170006c003408ef00b905b8408de085a0237817a808de1d7602368061c382c01870e8f0061c1454018701130061c14640187084b0061c3b5c01870d070061c143401870b950061c3904018700c3023bc059c08ef079f023bc1ebc08ef03cf023bc0bd408ef02f1023bc10bc08ef04d9023bc389c08ef0435023bc319408ef004f030640f3e0a1a03cf841f80f3e0a3203cf842580f3e05f203cf817e80f3e02c603cf83a880f3e089203cf819a80f3e12d203cf85b180f3e19420d9680b1c0be402c702fd00b1c0ca402c7045d00b1c146402c70c1b00b1c212c02c7050d00b1c367402c70dcb00b1c142c02c7))
def a0 : List (Nat × Nat) := [(5,0x2fc15501f00e4070035016c0b004202000c205e01f00dc040018), (6,0x155010007d030817807c037010007c03a011), (83,0x18d8aa80f807203801a80840308178040019), (97,0x55407c03901c00d405b02100c205e01f00bc040018), (137,0xe406a0264122084), (177,0x1974ba055407f038013c09904802000c205e01f00c005e020), (283,0xfe07e03e015c07c03080f805c020), (285,0x2fc17401f00ac04802000c205e017808003a019), (303,0x6342e803f81f00b605702a012006101f00bc040019), (305,0xafc161030817807c037010007c022008), (331,0x32e98d8ba00fe07e83e01c00ae04c018407c030017808003e011), (440,0xc6855405b02b81580a804e017807002f010007c03a019), (486,0xc6c55407203801a80b704201840bc020), (487,0x1974ba055407f03e01c009e04c82400c205e01f00c005e020), (1342,0xf807203801a80bb05b82c4132084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35900bbc3b6c02ef020d00bbc01e402ef007b00bbc05dc0409020d841f808360fce020d8676808361a42020d86df808361982020d81818083600e2020d822480836062e0a4280bbc053402ef083f00bbc1ea402ef08b900bbc119c02ef007900bbc342c02ef022300bbc087c02ef022100bbc0bc402ef0d3300bbc0a6402ef02f500bbc05dc041b0a450106c0be4041b096b0106c112c05f900a787058029e001600a786908029e1dae00a787478029e1c8200a780b68029e014e020d828c80836046e020d80b3808360f3e020d83d780836104a020d812d80836041a041785728105e012e0417804e8090a041b05190106c1fbc041b01510106c119c041b04170106c0c84041b042f0106c0874041b020d0243c19dc090f02f50243c0a2c090f02810243c099c090f09370243c1724090f0af90243c247c090f006703914105e0fde0417804c8105e04460417856d8085a04b70e0b012dc1fbc04b7016d012dc348404b70151012dc2e5404b707a7012dc232c04b708b9012dc1f9c04b70b41012dc36f404b70eef012dc3bc404b70e79012dc221c04b7014f012dc143404b7009d012dc096c082f0223020bc085c082f0255020bc0a0c082f0003020bc099c082f09cd020bc1e94082f0ac3020bc004c082f046f020bc017c082f048f020bc09dc082f0067020b408de1c1602378747808de014e0237828c808de02da02378690808de1dae02378465808de1c8202378748808de1d2a0237811b8121e0a1a048785728121e110a0487852b8121e04ca048781b98121e079a048785d28121e1d3a048780c78121e08ee0487804c8121e06060487812e8121e04b60487810b8121e08920487803d8121e0006048783a48121e062e048781948121e12b6048782db8249a08ef07ef023bc119c08ef023f023bc090408ef042f023bc083408ef02f5023bc01ec18d103cd81e6811de01320477812e811de1d2e025a81e6c1fbc079b046701e6c3424079b023f01e6c0904079b042f01e6c31a405e90373870580dce11ae037385ca80dce0fce037381da80dce0212037381b983bba076b0e0b01dac0ab4076b07e701dac229c076b0d2301dac28dc076b0aef01dac2064076b014101dac289c0c1d0373815680dce0fce0373845c80dce11ae037381b980ed6023e03b5808681412046f0e0b011bc3a54046f0e91011bc3a3c046f00a7011bc1464046f07ef011bc05b4046f0d21011bc0544046f0ed7011bc2e54046f07a7011bc232c046f0e41011bc055c046f0097011bc0274046f0243011bc0c0c046f025d011bc096c046f07e7011bc0ab4046f0b41011bc33bc046f0449011bc1f4c046f0359011bc0c5c046f018f011bc3b6c046f0329011bc088c046f0957011bc256c046f0079011bc3204046f028d011bc007c046f0031011bc0374046f023701dac0ebc076b014f01dac1ddc1ddd02378194808de0532023780a9808de0e4a02378577808de1322023780c5808de0b42023783038249a014f0e0b0053c05b4014f0d210053c3b5c014f0b950053c1e9c014f08cb0053c3a3c014f0e410053c209c014f0d7f0053c3914014f0e910053c3a54014f050d0053c142c014f00970053c20fc014f009d0053c090c014f025d0053c096c014f07e70053c2d04014f02990053c1cdc014f0a8d0053c0954014f09cd0053c1d1c014f02230053c34b4014f0b7f0053c327c014f0eef0053c00d4014f014f01d74002e1c16000b876b8002e172a000b83248002e1d1e000b82848002e05d6000b87208002e1dea000b81e68002e001600a7840d8029e152200a787488029e174a00a780b38029e104e00a7828c8029e109600a78053808de0a2a02378683808de0a1a0237841e808de04360237811a808de05ea023780b1808de063e02378220808de18ca02378018808de07560237846a808de02a6023780a7808de136602378285808de0c760237801082db2046b02f1011ac10bc046b04d9011ac389c046b0435011ac3194046b004f03064058e0a32016382868058e107a016384258058e05f2016380b1808d605fa023583aa808d60ea602358224808d612d2023585b1808d619420d96810dc382c0437081b010dc1b1417a900a787058029e1d1e00a780058029e1d2200a784138029e0a3200a784258029e02ce00a7840d8029e174a00a785488029e079a00a7877a8029e1dae00a785ca8029e119600a784538029e02a200a780538086e063e021b82208086e1426021b821b8086e18ca021b833b8086e04fa021b86048086e04ce021b80278086e00be021b81dd8086e0a1a021b80c08086e110a021b846b8086e0f66021b85528086e06da021b80c281302014f0e0b0053c3b5c014f0b950053c0f34014f000b0053c2a44014f081b0053c2e94014f0e910053c059c014f08270053c3a3c014f05190053c212c014f00c30053c0bd4014f02f90053c0bf4014f03290053c1174014f0ef50053c0bcc014f08cb0053c3904014f00a7010dc143404370885010dc235c04370a57010dc1ecc04370aa5010dc30d404370265010dc2ee404370ee9010dc00b40437001f010dc01ac043703cb010dc1c9c043703c7010dc0c04043704a7010dc3b7c0437090f05864030e05e200c3826c83b72014f0e0b0053c055c014f07ef0053c0544014f084b0053c3904014f0b9f0053c306c014f03030053c3714014f07ed0053c1d54014f0d270053c3684014f0df50053c365c014f0a6b0053c2734014f08710053c01ac014f021b0053c1be40415000b87058002e079a000b877a8002e1dae000b85ca8002e0c92000b87478002e0a12000b81758002e014e000b828a8002e1a0e000b82868002e0226000b828c8002e1096000b80618002e107a000b82168002e063e000b82208002e05ea000b8005808d60f3e023583d7808d618ca02358018808d607560235846a808d602a6023580a7808d6136602358285808d60c760235801082db200170e0b0005c030c00170ed70005c2e5400170e410005c3a54001702370005c002c046b00ff011ac040c0469) (ReplayFast.packedGroup 4 0x8361c16020d86908083604fa020d87208083619da020d874a808361d22020d874780836110a020d876b808360f66020d846b80836154a020d87568083605ea020d81788083604ca020d86bf808360a32020d83d38083615ce020d84ed808361d3a020d80c780836086e020d8685808360516020d800880836040a020d84ad808360652020d818b80836068e020d8224808360cfa020d8180808360a02020d8364808360732020d83238083601d60a008102c1fbc040b0d210102c0544040b0d910102c16f4040b06ef0102c007c040b01530102c19ec040b014f054f405de1c160177874a805de1d2201778053805de001601778720805de19da01778690805de1dae017783d3805de115201778465805de1d1e0177845c805de0fce017783d4805de168201778677805de0fa6017781b9805de031e01778286805de02ee0205828c80816114a0205872280816076a02058285808160e6e020580a98081604ca020587568081610120205859b8081602de0205801a8081601da020586f48081608920205818b80816065202058493808160822020581478081604ba02058451808160766020580c48081603160ae280bbc382c02ef0e8f00bbc390402ef08cb00bbc3b5c02ef07a900bbc3a5402ef07e700bbc1e9c02ef0b4100bbc33bc02ef037300bbc143402ef07d300bbc063c02ef0e9100bbc029c02ef000b00bbc348402ef015100bbc053402ef))
def a1 : List (Nat × Nat) := [(5,0x6362aa03901c00d404201840bc020), (83,0xc6c55407203801a808402f00fc05e020), (97,0x31a155016c0ae05602a01200500180080032011), (177,0x1974ba055407f03f01c009e04c82400c205e01f00c005e020), (187,0x18d8aa80e4070035016e0b0042017805e020), (258,0xba0554070037813e09c04701b80c005001f00e006002f016808003a011), (262,0xaa80e407003501600a904f82100c005e01f00dc05e020), (269,0x1fa0f907202ec132084), (282,0x31a155016c0ae05602a00a003e018008003e011), (441,0x3f81f80e406f034017c0bb05b828413e084), (474,0x1fc0fc07203781a00be05d82dc13408e), (486,0x1fc0fc07c038016c0ac048018007e02f0100074032011), (571,0x7e03e01c00b6054018006c02f0100074032011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81814a8020606da0081850d80206030a0081826080206010200a781128029e0e0600a780078029e00b603688040c382c010301510040c2e54010307a70040c22e4010307e70040c1ea401030b410040c3bc401030e730040c35ac15c90001870580006000a000180058000608ce0001876b80006172a0001803f80006085a0001817a8000612d20001872080006046600018116800060c2a0001817c8000605fa0001819480006062e0001845a800060892000184b5800061a4200018748800061d2a00018117800060462000183ad8000618020001814c8000601f20001800080206044a008182988020608fe008182548020603020081822580206123e008184e580206030a03408000c3b5c000307a90000400161c1a000587058001600160005876b80016172a0005803f80016085a0005817a8001605f20005817e8001606520005818b8001608ce000584b38001612d200058116800160c2a000587208001604660005818f800161a42000580a8800160f4e00058465800161d1e000584538001602da000580028020602ce008183cf802060f5e0081841280206104e008183c78020614260081833b802060a320081813380206135a0081857c802061212008182e58020600be0081876e8020603020081814a8020602ba008181b68020609aa008180c2802060982008180e98020615ca0081846d80206013600818773802060fce0081815680206168200818778802061b7a00818777802061afa008185138020606fa0081828e80d9a000b0e0b0002c05b4000b000b0002c119c000b0ed70002c2e54000b007f0002c10b4000b02f50002c25a4000b0e410002c08cc000b022d0002c1854000b02f90002c0bf4000b03290002c0c5c000b08b50002c1124000b096b0002c3484000b0e8f0002c3a44000b0e950002c08bc000b075b0002c08c4000b00010002c0894000b009b0002c0204000b0ae50002c0994000b028f0002c1404000b06c90002c112c000b00d30002c0b94000b00fb01e1400061c160001876b80006172a0001803f8000600160001874a8000604620001872080006085a0001817a8000605f20001817e8000606520001818b80006089200018748800060eb6000181178000608ce000184b380006063e00018690800060f4e0001845480006119600018747800060fce000185a08000619de000181b9800060a1a0001856f8000600020005828c800161c8a00058285800160e720005813280016101200058114800160ee60005810c800161a4a0e568000c382c00030e8f0000c3904000308cb0000c3b5c00030e950000c1f9c000307a70000c2d0400030cef0000c0dcc0003050d0000c0ab400030b950000c08c40003042d0000c0bd4000302f90000c0bf4000303290000c0c5c000304490000c3a440003075b0000c08bc00030d210000c0544000304670000c053400030af90000c0d6400030edb0000c0864000300010002c0824000b057d0002c31ac18c90001814680006085a0001817a8000615f20001845c8000605320001817c8000605fa000182338000612ce00018690800060eee000180008001609720005800f8001600620005806e80016071a000581d7800160e4a05a28000c382c000304670000c10b4000302f50000c259c00030d210000c0514000300050000c0004014f02270053c0ba4014f012f0053c04340be5007f8705801fe0016007f8690801fe02a2007f8179801fe1dae007f8747801fe1c82007f8676801fe014e007f803f805de02ce017783cf805de0f5e01778412805de104e017784d1805de0a320177807e805de02ee021381098085605ea0215817880856086e0215849f810d204270e0b0109c059c042704670109c305c04270c6705864083605e2020d826c808360cee020d821b808360b92043480bbc10bc02ef021d00bbc305c05e900fd8705803f6172a00fd83d3803f6119600fd845c803f60fce00fd83d4803f6168200fd8778803f6198200fd8777803f61ce600fd8038803f6029e00fd84898143200ff0e0b003fc029c00ff000b003fc390400ff0ced003fc348400ff0151003fc3b5c00ff0b95003fc232c00ff0e8f003fc3a4400ff0e95003fc05dc00ff020d003fc143400ff083f003fc087c00ff027d003fc180400ff0523003fc00d400ff0033003fc01c400ff0085003fc03b400ff0b21003fc37a400ff0449003fc03f400ff0317003fc146400ff0329003fc391400ff02fd003fc142c00ff067f003fc17c400ff02f9003fc1b4c00ff0175003fc051400ff02f5003fc10ac00ff02f1003fc084c00ff04d9003fc10d400ff03a9003fc01fc042b070d010ac09b40d2d021387058084e16560213834f8084e025e021381f28084e05460366807ec3a3c01fb020d007ec143401fb0d21007ec20fc01fb0e41007ec3a4401fb0e95007ec087c01fb0523007ec01c401fb0ced007ec088401fb090d007ec085c01fb0213007ec085401fb00fd04ec4087e0486021f811f8087e0482021f807e8087a04430e0b0110c053404430e8f0110c08340443050d0110c20fc04430e950110c3a4404430e410110c33b404430d210110c054404430ed70110c2e54044307ad0110c276c0443018f0110c087c0443027d0110c1804044305230110c00cc044300310110c02e4044300ed0110c2c8404430a470110c37a404430e550110c1124044309230110c2ea4044302f50110c0bc404430d0b0110c0aac044308b70110c2024044303950110c05140443055d0110c12d41481021f86768087e08ce021f81218087e085e021f811f8087e0482021f817a8087e0e5e021f817c8087e12d6021f84b38087e01da021f869780bf2041b0e0b0106c3a54041b0e910106c3904041b0ced0106c3484041b01510106c3b5c041b0b950106c3a3c041b08850106c235c041b0d7f0106c1ecc041b0aa50106c1464041b02650106c3ab4041b02f50106c0bc4041b042f0106c0834043f0581010fc10d4043f0677010fc2434043f006d010fc01ac043f03cb010fc1c9c1205) (ReplayFast.packedGroup 3 0xb86138002e1c9a000b80688002e01c2000b828a8002e1da2000b83e78002e126208b08002c0564000b0a570002c382c000b000b0002c15cc000b082700024002e02a2000b80898002e0aea0d208002c3abc0ae500018706800061c160001876b80006172a00018465800061d1e00018720800060c920001845380006001600018233800061a42000180a88000600fe0001821680006063e000181198000605ea0001817c8000612d6000184b38000605fa00018002800060002008180b3802060f3e008183d780206104a00818413802060f1e00818509802060cee008184d1802060a320081813380206135a0081857c802061212008182e5802060062008180278020600be0081876e802060302))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9eb003fc0c0400ff0751003fc0b4c00ff0a6b003fc1b1400ff08d3003fc278400ff081d003fc3bc400ff052b003fc19cc00ff0439003fc05d400ff0611003fc193c00ff042102854002e1c16000b817d8002e05fe000b819a8002e0892000b81818002e08ce000b84f48002e1d0e000b87448002e1daa000b83a98002e0602000b81828002e02da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe0b003fc390400ff02fb003fc0bfc00ff0335003fc112400ff0303003fc27a400ff09b5003fc001400ff0b95003fc232c00ff08a7003fc315c00ff00b3003fc27fc00ff) (ReplayFast.packedGroup 0 0xff))))))
def a2 : List (Nat × Nat) := [(0,0x31b15501c80e006a02100bc020), (2,0x1740aa80e406a02ec108021), (5,0x197cba00fe07203801a80bc05802100bc020), (63,0xcbe5d02aa04001c80d405d82a010806102f00c0032011), (126,0x5d008003901a80bb05b82a014809804201b80bc03e01800bc040011), (262,0x31a02d815c0ac0540260120038010007402200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d382868074e15be01d3828c8074e031e01d380e980826085a020982208082605ea0209804d808261352096480e9c025c03a7009d00e9c375403a7007b00e9c18dc0479017783d3805de02da01778086805de000a01778570805de138a017784bc805de05ee0177847d805de11f2017780bb8074e085a01d3818f8074e171a01d382208074e05ea01d3813e8074e12ca01d3819a8074e089201d381818074e013601d382868074e110a01d3807882bb202ef07a700bbc05b402ef010d00bbc001402ef0ae100bbc271402ef08ed00bbc0ca402ef045d00bbc050c02ef094300bbc05dc03a7030300e9c164c03a7044900e9c028c03a7028300e9c0cd403a7096500e9c0bd403a7042f00e9c1d1403a7009700e9c221403a70aed00e9c099403a701d30104c1464041307b905554074e12ca01d3817a8074e05e201d3821a8074e173a01d382bf8074e0006054e80bbc05b402ef07a700bbc25e402ef02f700bbc23ec02ef08f900bbc01fc02ef009d00bbc026402ef02f500bbc143402ef032100bbc0ff402ef096500bbc2e3c02ef088500bbc0a0402ef00f10576404361c16010d840e80436103607d28078c099401e303350078c112401e301510078c1d4401e303050078c1a7401e307210078c028c01e300b50078c053c01e303a30078c23fc0ced005b87058016e0002005b84768016e0652005b83d08016e0f62005b84178016e11f6005b847c8016e0286005b83248016e1d1e005b82848016e05d6005b87208016e08ce005b86908016e0b12005b856b8016e159e005b818b8016e12ca005b830a8016e116a005b82248016e05ea005b81788016e00b600f1819e803c600fa00f180e9803c6092a00f18134803c601e2010d821a80436021a01778216805de14120177828c805de173a01778717805de0f3a0177854e805de0e7a017780b0805de0602017780bb808260af602098479808260116020983dd8082617d6050c8078c382c01e304950078c119c01e309650078c0bd401e3007d0078c23b401e303290078c0c5c01e303470078c23ec01e308f90078c2b5c01e305890078c185401e308b50078c2bf401e307b10078c20bc01e307ad0078c272401e30a910078c2ca401e303fb0078c057401e3067d0078c060401e304d50078c1b5c01e300cb0078c03c40413040d0104c22340413087902254074e1c1601d380008074e11f201d3847d8074e00b601d3819e8074e08ce01d384b28074e05ea01d381788074e15ae01d384768074e065201d3818b8074e0b1201d3830a8074e1c8201d385678074e116a01d386908074e02a201d387478074e117201d383f38074e018a01d3821a8074e050201d380868074e085a01d384a88074e18ea01d385538074e0a3201d3833b8074e173a01d380bb8074e103601d384798074e0c4a01d383ce8074e105201d381628074e0afa01d3821b8074e0a1601d3826a8074e1dba01d3814a81bea02ef08ed00bbc0ca402ef031700bbc112402ef030100bbc23ec02ef08f900bbc2b3c02ef046700bbc259402ef02f500bbc01f402ef034700bbc2b5c02ef058900bbc185402ef08b500bbc2bf402ef067d00bbc1d6c02ef05c500bbc2d9c02ef0bc100bbc03e40b61010d84b28043605ea010d817880436086a010d803e8043602ca010d806e804360a32010d84f3804361556010d8420804360f72010d821b804360a16010d82868043600ee0de6806ec059401bb0965006ec0bd401bb02f1006ec10d401bb0143006ec2e7401bb057f006ec000c01bb0585006ec01ac17d900c58705803160fce00c582338031612ca00c5817a8031611f200c5847d80316067a00c5803e8031611da00c5819480316062e00c581a38031615ae00c582c4803160c2a00c5845a8031615fa00c583d880316105e00c580a180316139200c5854880316165200c585e4803160cde00c581fd8031602ba00c5833e80316030200c5821680316158a00c5826a80316128600c5826f80316018e00c581d48031601de00c5820580316111a00c5843c8112a00fb0ae1003ec024c0859005b87058016e0002005b82338016e12ca005b817a8016e05e2005b847d8016e11f2005b856b8016e11da005b81948016e062e005b82c48016e0c2a005b87208016e159e005b845a8016e1a42005b80a88016e15fa005b83d08016e0f62005b80a18016e1d1e005b80028016e092a005b813e8016e00fe005b806e8016e086a005b802d801f60a32007d83f9801f61556007d8420801f61292007d83dc801f61412007d8285801f60296007d8286801f6085a007d826c801f61482007d8679801f60d2a007d8239801f6006a007d8038801f604da007d834b80ea200b70e0b002dc1e9c00b70467002dc259400b702f5002dc23b400b70329002dc0c5c00b70347002dc162400b70615002dc348400b707a1002dc20bc00b70143002dc053400b70b9d002dc242400b7095f002dc10b400b70aad002dc1eac00b708f3002dc01f400b70911002dc099c00b7067d002dc175400b7004f002dc017c00b705cb002dc1c0c00b70bc1002dc0cec00b7000f002dc016c018b00c501b4403761c1600dd847d8037611f200dd85678037608ce00dd84b28037605ea00dd80028037600fe00dd824a8037611da00dd819480376062e00dd822480376068e00dd83d680376152200dd849d80376165200dd843f803760cfa00dd80c080376031e00dd841b80376019605ee803fc2b8409ed00058705800160f4e000583f3800160f520005815680016154e000583e98001610360b1a8000c382c00030e8f0000c390400030ed70000c1e9c000300050000c000400ff02f7003fc0bec00ff09b5003fc274400ff02ff003fc0cd400ff0467003fc112400ff09e9003fc002c00ff0167003fc1ebc00ff0825003fc209c00ff0519003fc242400ff007f006ec145401bb07cf006ec341c01bb050d006ec029c01bb0c9d006ec35d401bb0843006ec05b4116100a783a88029e043607548040c382c010308250040c1ebc01030b950040c3bc414f9) (ReplayFast.packedGroup 4 0x12387058048e022a012387208048e1d1e012380008048e00b6012380bb8048e000a012384bc8048e05ee012383d08048e105e0123847d8048e11f2012384768048e0286012383248048e114e012382208048e085e012381908048e07fa012384a18048e05ea012384b28048e14c60123857b8048e09fe012385b18048e1c8e0123835f8048e086e012383888048e00ee012380778048e1cea0123873d8048e0a32012383f981b32022b0e0b008ac3904022b0e8f008ac0004022b005b008ac05dc022b0005008ac1e9c022b08a9008ac1e84022b07b1008ac20bc022b08f9008ac23b4022b08a7008ac1eb4022b0a91008ac24ec022b0b29008ac21fc022b03fb008ac0594022b0a09008ac1eac022b0bdb008ac04dc022b018f008ac20dc022b060f008ac1464022b050d008ac2c6c022b01150091c212c0247032f0091c1fec024703830091c048c0283014100b9c17ec02e7061100b9c227c02e701730109c142c042701d30109c0bd4042704610109c10bc0427028b0109c00440427000d0109c25c4042705b30109c0c0404270449020e4082610960209847d8082611f2020983968191203a70d5f04b2405de1c1601778706805de000a017783d3805de12f20177817b805de0f42017783d8805de10de0177847c805de0286017780b6805de15c2017784e2805de02ee01d3828a8074e1a0a01d383e78074e1a0e01d3868d8074e0fa6))
def a3 : List (Nat × Nat) := [(0,0xaa80e4070035010805e), (2,0x5d82dc160085), (45,0x2aa03901c00d405801800bc020), (62,0x63404281fc07e03b), (63,0x63405b02140fe03f), (64,0x7203801a80bb05b82c4132084), (83,0x3b583f81c80bb04c8210102061), (98,0x15501c80e006a02e816e0b005482140fe060), (110,0x7563819ac0aa80a804281b80c803e0178080032011), (120,0x35897e01fc0f8070035017c0a804f81840bc05001c008003a019), (134,0x7c82f81780b0), (138,0x55407203801a80bb05802a40bc020), (145,0xaa80e407003501760b0057017806c020), (187,0x2e815501fc0e006a02ec160085030817807e020), (233,0xcba55404282000c205001f008003e01d), (260,0x2c00fc07c02141000790308178040011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21182c080846086a0211833b808460502046e804fc23ec013f08f9004fc2594013f0af7004fc2c9c013f0753004fc10a4013f0c8b004fc027c042308790203402be00b600af8425802be029a00af80a0802be000200af808a802be01e200af8747802be1c8200af8057808460da2021186a1808460a2a02118107808460b0200c28107c25e4041f02f70107c0bd4041f03190107c2594041f07430107c0cd4041f03030224402be1c1600af80b6802be000200af808a802be01e200af802d802be1c8200af83f3802be015e020f85538083a01e3079d0532402be1c1600af80b6802be0fce00af8553802be000200af80a1802be121200af802d802be109600af80a6802be028200af808a802be0f6200af8437802be11f600af847c802be11da00af8747802be1c8200af8286802be14de00af86b0802be1a8600af8132802be024600af8178802be0b0200af821a802be0cee00af83b7802be15ea00af8016802be016600af8078802be0c5e00af82a7802be1dee00af84b2802be178200af8057808460db2043080a0c382c0283016d00a0c04540283005b00a0c00040283082f00a0c3a3c02830e4100a0c1eb402830a9100a0c24ec0283066f00a0c2a9c02830ac500a0c083c0283050d00a0c0504042305190108c1fcc1505020f847d8083e11f2020f80ab8083e02ee020f81788083e085a020f821b8083e0122020f804e8083e1b3e020f81268083e0496020f81238083e12ca020f857b8232202ef097900bbc0bd402ef031900bbc259402ef009500bbc0cd402ef03030224405061c160141802d805061096014180a6805060002014183d680506127601418417805060cde014185628050602da014185538050615220141808a8050611da014181948050608ba01418305805060f6201418437805061d1e014187208050614de014186b08050604ca014180918050605e20141821680506086e01418685805060476014180088050619060141875380506005a014181e38129a024702650091c212c0247016d0091c23e4024709790091c0bd4024703190091c259402470e9b0091c024c024702870091c310402470e090091c1394024700b50091c2884024706e30115404561c160115802d804560002011583d0804560f620115843780456105e0115847c80456028601158747804561c82011583d380456000a011580bb80456022a01238091805061412014183d5805060af20141828c8050611e601418425805060282020f8107808460a1a021181088084e05ea021381788084e155a0213821a8084e0afa021386328084e04ce0213813d8084e1812021380188084e009e0213802f8084e02a2021385f88084e05160d048108c212c042307a10108c1ec40423086f0108c23e4042309650108c05cc04230c410108c3b341a09020f87058083e00b6020f87478083e0002020f83d88083e0f42020f80918083e1412020f828c8083e1096020f83d38083e0f56020f84798083e105e020f82bc8083e022a020f87208083e02ee020f84538083e02ae020f84428083e1a0e020f83e08083e15da020f828a8083e05c6020f80ae8083e02e6020f817a8083e05e2020f82be83b7202e708fb00b9c23e402e702f900b9c259402e70a6300b9c2bdc02e70c4100b9c39ec02e700f70321405061096014184bc8050605ee0141847d8050611f2014182178050606420141817a8050618ca014184b28050614c60141857b8050601ce0e7a8091c382c024701150091c390402470e8f0091c00040247005b0091c05dc024709790091c0bdc024707b10091c23ec024708f90091c229c0247012300a0c050402e7042d00b9c0c7c02e70b8d00b9c0bd402e7096500b9c298c02e70af700b9c0cd402e7044900b9c0c0c02e70a8f00b9c391c02e701730107c1464041f07f30107c346c041f0aab0107c2104041f09490107c2a04041f06cd0107c052c041f050d0107c1d441ba501738705805ce105e017383d0805ce0d7e0173841b805ce0f4e017380a6805ce18c601738073805ce1cf601738086805ce05a601738362805ce0f660c4480a0c382c0283012300a0c045402830e4100a0c3a3c0283000100a0c016c0283017700a0c00140283097900a0c0bdc028302f300a0c1e84028307b100a0c21bc0283082f00a0c23e40283014300a0c050402e7051500b9c341402e70d0700b9c346c02e7050d00b9c146402e7084b00b9c05cc041f03030107c1fb4041f0d690107c32dc041f00b90107c01e4041f007b0107c2284041f04250107c1afc0601017380a1805ce128601738476805ce065201738224805ce0bda0173819a805ce12ca017384ba805ce1a820173817a805ce0bc601738178805ce09b2017382c0805ce00e201738651810d202830e0b00a0c048c0283011500a0c390402830e8f00a0c00040283005b00a0c05dc0283000500a0c1e9c0283086f00a0c20bc028308fb00a0c05440283027d00a0c050402e7081d00b9c206c02e7010d00b9c1e6c02e70e7d00b9c1ecc02e7050d00b9c05cc041f05190107c2104041f09330107c142c041f03710107c0bd4041f09650107c298c041f0a870723405ce0286017384a1805ce0a460173805c805ce00a601738019805ce11da01738194805ce08ba0173847d805ce02e6020f82538083e1462020f81088083e008a020f803d8174202e70e0b00b9c212c02e7014d00b9c050c02e707ed00b9c380402e70e4700b9c0bd418e5014187058050604fa014180a8805060286014184a1805060f620141847d8050611f201418476805061c82014180a0805ce0a32017383f9805ce155601738420805ce150201738285805ce0a1a01738300805ce04ca01738291805ce1b720173827a805ce0a960173801a805ce006601738257805ce0d3201738182805ce041e01738127805ce089201738239805ce1a52041c80a0c23ec028308f900a0c05340283084b00a0c097c028302f500a0c259402830a6300a0c2bdc0283033500a0c39ec0283044900a0c03dc0283030300a0c1d440e25) (ReplayFast.packedGroup 3 0xaf8181802be048a00af85c783172013f0e0b004fc0504013f016d004fc0004013f0115004fc03c4013f005b004fc23e4013f0143004fc0a6c013f0e8f004fc3904013f08a7004fc0534013f084b004fc2424013f00af004fc2074013f081b004fc0434013f0cb5004fc1f84013f02af004fc20a4013f0657004fc142c013f060f004fc0fac013f0183004fc0844013f092b004fc027c023f020f008fc16040185009f845c8027e13a6009f850a8027e023e009f80c48027e029e009e8108c0534042301570108c05dc0423042d0108c160404230d9f0108c35bc0423075304b24027e1096009f80a68027e0f62009f84378027e0a1a009f85378027e0f7e009f81328027e013e0211817a8084605e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f808a8027e01e2009f802d8027e0f62009f847d8027e11f2009f84768027e1d1e009f87208027e02da009f80a08027e013e00af828c802be0fe600af868d802be150200af828a802be0da200af8286802be0fce00af80bb802be154e00af8178802be085a00af821a802be086e00af8048802be013a00af86cf802be0b2200af8124802be049a) (ReplayFast.packedGroup 0 0x9f87058027e0002))))
def a4 : List (Nat × Nat) := [(79,0x55407203801a80b0057017807e020), (120,0xba05802b815a085), (138,0x2aa03901c00d405d82c00bc020), (145,0x63507f03f01f00e407003501740ae04281840bc03f0100074032011), (185,0xcba0fe07c03901c00d405f02140c205e02800f804001d), (187,0xc6a0fe05d021407e01f), (263,0x18d41fc0ba05b02b810a03f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b00b9c2a4402e70ae100b9c25e402e7057d00b9c319402e7003100b9c05cc042b050d010ac074c042b0431010ac0c64042b0b7b010ac10bc042b0d5d0604405ce1c160173840d805ce103a0173847c805ce0536017383e0805ce0f760173816e805ce154e0173832b80fa202370e0b008dc2a44023707b1008dc1e8402370a09008dc146402370ae1008dc21bc0237029d008dc1fa402370173008dc23cc0237079d008dc20a40237057d008dc074c0237050b008dc33a4086100ff8705803fe000200ff80a1803fe1d1e00ff83d8803fe0f4200ff804f803fe141200ff828c803fe121200ff802d803fe109600ff8720803fe022a00ff8746803fe15c200ff8476803fe065200ff822e803fe0c1600ff8417803fe0c9200ff8284803fe05d600ff8453803fe042600ff817a803fe086200ff808d803fe0c3600ff8217803fe042a00ff821a803fe04f600ff8717803fe0f3a00ff839e803fe163600ff83e7803fe0a2a00ff833b803fe042e00ff85f5803fe003200ff8267803fe04c600ff8019803fe09f200ff86e6803fe0b2600ff807f80c1a042f0e0b010bc1454042f0269010bc1ec4042f07a1010bc2824042f0519010bc2b84042f0143010bc1434042f0d61010bc1f04042f07bb010bc0554042f02dd010bc0574042f0635010bc15b4042f0597010bc00b409090215870580856022a021587208085600020215802d80856013e02158570808560426021582188085605ea0215808d80856085e0215813480856028602158747808560f62021583d08085614120215828c80856121202158425808561d1a0215843780856105e0215847d8085611f202158324808560a1202158175808560f5a021584e48085607f6021580ae808560c1e0215856280856086e0215810a8085e0a1a021785f58085e1d8a0217801a8085e0062021780458085e1a0a021783ab8085e0972021783b08085e08aa0217862a8085e04a6021780658093a042b0e0b010ac1ec4042b07a1010ac2824042b0519010ac2b84042b08ed010ac0ca4042b045d010ac182c042b08fb010ac23e4042b0d43010ac1eec042b08e7010ac1454042b0aa7010ac142c042b027d010ac0854042f0593010bc129c042f0103075e4085604ca02158753808561d7e021586db8085609e20250808dc382c02370115008dc390402370001008dc016c0237009f008dc2b8402370213008dc10c402370143008dc3a3c023707b1008dc1e8402370a09008dc146402370909008dc212c02370e8d008dc21bc0237082f008dc23ec023708f9008dc23b40237029d008dc229c023707e7008dc1fa402370abd008dc2a9c02370435008dc05cc023701d3008dc1e7402370a1d008dc150c02370b1b008dc1f4c0237060f008dc2bec0237018f008dc04dc02370d77008dc2314023707f9008dc0de402370387008dc046c042b0365010ac1454042b0af5010ac3bdc042b00b5010ac02e4042b0b3b010ac009c131d01d3821a8074e028601d3828c8074e121201d383d08074e0f6201d384378074e11f201d3821b8074e0afa01d386328074e04ce01d380188074e00be01d382408074e091201d381d68074e065601d3800b8341202e70e0b00b9c1fa402e7051900b9c143402e70a6f00b9c1f0402e70b8100b9c351c02e702dd00b9c05741db9009f87058027e022a009f802d8027e0002009f83d88027e11f6009f847c8027e1d1e009f87208027e114e009f80788027e013e017380b98074e0a3201d383f98074e1a3601d385558074e108201d384a48074e150201d3828a8074e0a1601d380a58074e0a1a01d3810a8074e12ca01d385c78074e042601d380e98085e0d9a0752810ac0994042b02f5010ac10c4042b04df010ac0bc4042b05bf010ac008c042b0489010ac10dc042b0815010ac02a4042b0035010ac00cc042b008b010ac11d4042b0337010ac0cac042b0db9010ac005c042b0577010ac1a6c17810173804f805ce00020173808a805ce01e20173802d805ce10de01738417805ce1c8201738425805ce02e60215830d80856138a021581088085612ca0215853180856066a0215822480856060602158547808561c8e021584158085604260215840e8085605a602b68109c259404270a630109c0cd4042704490109c0c0c04270a8f0109c1d4404270e630182405ce1c1601738000805ce028601738484805ce00b601738425805ce013e0173808a805ce01e201738437805ce105e0173847d805ce11f2017384bc805ce1d1e01738720805ce0fce017380b98084e1036021385488084e0422021384b28084e14c60213857b8084e066a021382248084e0606021385478084e1c8e021384158084e154e021381698084e056e021383de8084e02320213827e8084e1382021380ba8084e0c3a021380948084e0a820213852c8084e02f2021381618084e05b20213830f8084e01720213805d8084e16660213818c82b7202e707e700b9c016c02e7084b00b9c027c02e7000100b9c045402e700f100b9c390402e701730109c0574042709c90109c0844042709650109c298c042703350109c1124042703030109c1d44042703050109c2a3c1cc5021180a68084605ea0211821880846085a021182c083aca02e7000100b9c050c02e7090900b9c016c02e7084b00b9c053402e7009f00b9c045402e700f100b9c25e402e702f700b9c1e8402e707b100b9c21bc02e708f900b9c3a3c02e70e4100b9c02bc02e7050d00b9c047c02e702f100b9c10b402e7043700b9c342c02e701730108c10c4042303cf0108c0a5c0281017380a6805ce0eba0173826e805ce02aa01738035805ce19060d0480a0c23b402830a6300a0c2d8c1c8d011f847d8047e11f2011f84bc8047e05ea011f818c8047e12ca011f85318047e15ee011f819a8047e1cf6011f82248047e01da011f807b8047e0ea20c488057c1f9c015f084b0057c0534015f00f10057c1ef4015f08e70057c142c015f01730057c0bd4015f04df0057c0bc4015f042d0057c10dc015f0d0b0057c00440bfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x67007fc34fc01ff0885007fc10c4013f07a705764016e1c16005b80008016e0f42005b83d88016e10de005b84178016e12f2005b814d8016e1d1e005b87208016e114e005b802d8027e022a009f804f803fe15c200ff8746803fe141200ff828c803fe109600ff807f8045e103a0117840d8045e15220117821a8045e02360117830d8045e02e6011783ce8045e153a0117839e8045e0a86011784f98045e021a0117815b8045e0c1e0117830e8045e0f6e0117808b804ee06b6013b8286804ee1092013b81c3804ee0312013b809d804fe027e021581ec8085606ca0215828a808561122021582178085605ea0215874580c6202e70e0b00b9c1ec402e707a100b9c282402e7051900b9c212c02e7) (ReplayFast.packedGroup 2 0x6ec146401bb08ed006ec0ca401bb08fb006ec23e401bb0143006ec119c01bb0d21006ec162401bb0ad7006ec2b3c01bb0317006ec259401bb0b9d006ec185401bb08b5006ec0bd401bb02f1006ec10b401bb0437006ec10d401bb0edd006ec319401bb0e01006ec037401ff0267007fc017c01ff050d007fc01f401ff))))
def a5 : List (Nat × Nat) := [(45,0x15501c80e006a02c00bc020), (79,0x5d006f02ec03c01c), (87,0x17401fc0f807203801a80ba05b82c015c09f04281840bc03e013008002200e), (110,0xba055407f03901c00d405702b01500900428180060020), (143,0x31a83f81f00e406a02e810a06101f008003e011), (160,0xcba0fe07e038010a06102f00f805e020), (233,0x17e0ba055407003501580a804802140bc05001f00ec04001f), (264,0xcb855405d02b81580a802800f8040011), (265,0x65d07f03e01a8085030817807c020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79f0024c1ebc009307eb0024c03740093084b0024c1e84009307b10024c21bc009308f90024c050c009306490024c1424009302eb0024c04140093013b0024c0124027b020f009ec10bc027b02f1009ec10b4027b00c3009ec10dc027b0435009ec3194027b0d05009ec09ec027b002d009ec013c027b005f009ec0a2c0d6d013b80ab804ee02ee013b8216804ee1b3e013b804e804ee12ca013b8181804ee089203348024c382c009308270024c1464009301670024c1e7c009307af0024c1fac009300dd0024c212c009307b10024c21bc00930a6f0024c0124027702f5009dc10c4027702f1009dc10b402770437009dc10d402770edd009dc099c02770047009dc1ca40655004987058012610de004983d88012614de0049840e80126104e0049828c8012602ce004983cf801260f5e004983f58012601ba00498425801260286004984848012612f2004984b28012614c60049819a8012608e2004982248012606060049809d8012606320049817880126085a0049821b80126086a00498632801261dba004981338012600be00498024804f600ce013d82e5804f61a7e013d826a804f60302013d86b0804f6027a0400809dc382c0277086f009dc1ec40277050d009dc27f402770a6f009dc207402770827009dc14640277084b009dc050c02770909009dc2094027707eb009dc1ebc0277079f009dc059c02770979009dc0bdc02770093009dc0c7c02770a13009dc10dc02770c65009dc19dc02770281009dc099c0277002d009dc013c027703bb009dc314402770181009dc142c02770d61009dc36640801010587058041602da0105808a804161d1e0105802d80416104e0105828c804161c82010580008041602ce010583cf804160f5e010583f58041601ba010584258041602860105848480416020a013b8286804ee1a86013b828a804ee027e013b809d805ce041e00c2809fc23b4027f0329009fc1174027f08fb009fc23e4027f02f5009fc10c4027f04df009fc0bc4027f007d009fc10dc027f0435009fc164c027f0267009fc0a14027f05d5009fc1c8c04a5013b8705804ee0002013b8747804ee0a1a013b86a1804ee00b6013b8413804ee0a32013b8720804ee02ce013b83cf804ee0f5e013b83f5804ee01ba013b8425804ee0286013b8484804ee104a013b847c804ee05f2013b84b2804ee1882013b86b7804ee1c0e013b8496804ee10520892808ac382c022b0e8f008ac016c022b0827008ac1464022b0e41008ac0004022b0167008ac1e7c022b07af008ac1fac022b00dd008ac212c022b0825008ac21bc022b082f008ac23ec022b029d008ac04540277011b009dc0bd402770965009dc298c02770213009dc0cd40277081d009dc112402770303009dc2a3c02770e47009dc14fc02770e7d009dc05cc027702ad009dc341c0277082105034046e0286011b84848046e11da011b81788046e085a011b821b8046e086a011b86328046e00d6011b856e8046e09a2011b81818046e16c6011b82248046e066a0974808ac382c022b07a7008ac3a3c022b005b008ac209c022b0519008ac3904022b0001008ac059c022b079f008ac1ebc022b07eb008ac0374022b084b008ac2094022b086f008ac20bc022b08fb008ac0a74022b016d008ac04540237081d008dc22c40237013b008dc04fc02370157008dc05cc0237011b010ac0bd4042b07450217405ce1c16017383d3805ce104a017383f5805ce0f3e01738362805ce05a60173873e805ce11a6017381cb805ce19a60173830f805ce07ce0173838b82752027f0e0b009fc1464027f086f009fc20bc027f08fb009fc1434027f092b009fc24b4027f0d07009fc030c027f0e7d009fc0bd4027f0965009fc1d4c1add013b8705804ee103a013b80b6804ee104e013b828c804ee1096013b83f5804ee0f5e013b83cf804ee02ce013b8476804ee0652013b822e804ee10de013b8417804ee11f6013b847c804ee053a013b8156804ee0a7e013b808b804ee0a1a013b808d804ee05ea013b8178804ee085a013b821b804ee086a013b8632804ee013a013b8133804ee009e013b802f804ee0166013b8253804ee0b4e013b8146804ee04a6013b825e804ee0a76013b8195804ee0fbe059e808dc212c02370979008dc0bdc023707a1008dc1ec40237086f008dc23ec023708f9008dc259402370af7008dc0cd402370753008dc112402370d6f008dc0c0c02370d05008dc027402370713008dc0c7c023700b306324045e1c16011781568045e1172011783d38045e1152011783f58045e0f3e011782588045e0c220117823e8045e020e011781f38045e05a20aee808ac382c022b016d008ac1e9c022b0e8f008ac016c022b0827008ac1464022b0e41008ac0004022b0167008ac1e7c022b07af008ac1fac022b00dd008ac212c022b0979008ac0bdc022b0105008ac1434022b0885008ac341c022b0ae7008ac027c022b0515008ac2ee4022b001f008ac02cc022b00ff008ac030c022b0ee3008ac0bd4022b0ee5008ac310412c900ff83d3803fe053600ff83f3803fe055a00ff807f82c6a020b0e0b0082c3a3c020b005b0082c209c020b05190082c3904020b00010082c059c020b079f0082c1ebc020b07eb0082c0374020b084b0082c050c020b09090082c23b4020b03290082c1174020b08fb0082c23e4020b0105008ac0bd4022b02f1008ac10b4022b0437008ac10d4022b0c65008ac0274022b0267008ac013c022b005f008ac01ac022b0593008ac160c022b0253008ac238c022b0b630399404161c16010580b6804161d1e0105802d80416104e0105828c804161c82010580008041602ce010583cf804160f5e010583f58041601ba010584258041612f20105817b8041611f60105847c8041612ca0105857b80416066a010586208041608920105818180416060a0105804e8041616d60105818f8041601660c64807fc382c01ff02ad007fc1f9c01ff08b9007fc22a401ff07eb007fc1ebc01ff0553007fc184401ff0d7d007fc04140829) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x79f0024c1ebc009307eb0024c2094009308270024c1464009309090024c03740093084b0024c0454009300490082c0844020b011b0082c2594020b0a630082c084c020b03190082c0cd4020b04710082c2074020b04490082c0c0c020b0a8f0082c391c020b082b0082c0b4c020b06230082c0adc020b061b0082c0414027b01d3009ec30b4063d0105847d8041611f20105857b8041612ca0105842580416028601058484804160f6201058437804161b66010585378041604ca0105814380416124a010585dc804160b820105837f80416005a0105800f804160656010585e1804160966069a8024c382c009301150024c3a3c0093005b0024c209c009305190024c3904009300010024c059c0093) (ReplayFast.packedGroup 2 0x4561c16011580ac804560f4e0115802d804560f9e08b08082c382c020b082705554016e0f4e005b828c8016e0ae6005b82818016e110a0ae68024c382c009300010024c25e4009302f70024c21bc0093082f0024c050c00930e8f0024c39040093005b0024c059c0093))))
def a6 : List (Nat × Nat) := [(36,0xaa80e407003500bc020), (45,0xba00d405d8260120021), (127,0x7c035017c0bb05b82c413e085), (130,0x280122085), (138,0xba00d405f02ec120021), (139,0x7c835017c0bb05b82c413e08a), (157,0x1fc0ba057021407e01f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59300e9c129c03a7044900e9c05dc03a7013f00e9c0034126101778495805de0152092c808dc1fbc0237084b008dc204402370803008dc2564023707ed008dc046c02ef013f00bbc24c402ef000d00bbc230c02ef0a0100bbc362402ef00f70322404fe1dee013f805c8148a0237084b008dc204402370803008dc24ac0237092d008dc3b8402370d3b0461403ae1c1600eb8400803ae100e00eb815c803ae103a00eb840d803ae14ba00eb81f780e0201cb09630072c204401cb08030072c292c01cb03350072c112401cb03030072c2a3c01cb0acd0072c05c401cb03050072c1d4401cb0c110072c03dc01cb0c010072c39ac17c900c18705803060a3200c1856680306172a00c183d38030612b200c1819480306100200c1840880306100600c183fe8030608ce00c18690803060b1200c1856b80306159e00c1818b80306092600c184b180306169e00c185248030604fa00c1830a80306116a00c181a380306089200c1817a80306121200c1817880306085a00c182ec80306086a00c183d680306138600c1833e80306019600c18060803960f6600e58286803961b4600e584ec803961a1600e5852d81d6a01830e0b0060c2564018303290060c0c5c018303470060c19f4018304490060c200c018308110060c2b5c018305890060c185401830acf0060c22d4018304670060c292401830d210060c2b34018301710060c2a9c018308b10060c1f4c018308c10060c1d6c01830e550060c2d9c018302990060c24b4018300eb0060c03e40183040f0060c16641735004987058012600820049828c8012600020049856680126172a004983d380126102200498401801260ffa004984ac8012605760049815c801261c82004983f3801260f5200498156801261b1a00498553801260fa60049808680126146e004980c78012602a6004983b2801260182004984258012601b20049817a80126085a00498024803960fde00e58084803960a1a00e584c780396017200e5816d803961dee00e5832280396129600e583d1803960e5a00e580558095a01b30e0d006cc063c01b30811006cc200c01b30acd006cc05c401b30963006cc292c01b309a9006cc2a3c01b30ebb006cc39ac01b300f706154030602a600c1800080306102200c184018030612b200c180b880306057200c187208030608ce00c1856b80306159e00c184608030612c600c185248030616ce00c1817a80306121200c1807680306009200c181d5803060212050c8020c382c008305190020c000400830acd0020c2e54008307a70020c2564008303290020c1174008308010020c2044008308030020c1ff400830e410020c05b40083010d0020c01040183007d0060c0bd40183042d0060c13dc0183042f0060c1fbc018303030060c2b3c01830af30060c164c018307450060c09fc018304490060c25b401830d070060c1454018300a90060c129c01830a5b0060c2a9c018307ad0106402a604ca00a9819a802a612b200a98081802a6053200a9845e802a6128200a9849c82e6a00fb0e0b003ec2b3400fb0b95003ec204400fb0803003ec05c400fb0963003ec292c00fb0b53003ec0cd400fb0467003ec112400fb0313003ec0c0c00fb0751003ec0c1400fb0c11003ec02d400fb00b9003ec030400fb007d0054c14340153009d0054c32140b1d007d8705801f612c6007d819a801f60892007d8238801f61022007d8401801f616a6007d85da801f60f4e007d8400801f60ffa007d84b6801f61a0e007d8617801f60a2a007d8180801f60506007d8051801f604ca007d841b801f60a4a007d81c9801f6089e007d8271801f60616007d80c2801f6177e007d8196801f60e4e007d843a801f6015203b68020c382c008307a70020c05b40083010d0020c1464008309590020c0ca40083045d0020c204400830acd0020c0aec008302b90020c1f9c008302ad0020c363400830aa70020c1f4c00830a370020c063c008301530020c1d9400830041003ec0bd400fb042d003ec1fbc00fb0049003ec053c00fb0109003ec333400fb050d003ec212c00fb009d003ec0ebc00fb0303003ec164c00fb04a7003ec02e400fb044905eb401260fce0049845c8012608f6004982fe80c9200830e0d0020c063c0083016d0020c2044008308030020c1ff400830acd0020c258c00830bb50020c2d4c008303350020c119c008309a90020c1124008303050020c0c0400830c110020c02d4008300e10020c010400930ed90024c252c009306cb0024c1bc4009307050024c02ac009300e50024c2efc0093027302e74010612560041872e824b200030e0b0000c390400030e8f0000c0004008301430020c23b4008308f90020c23ec0083086f0020c1ec4008307a10020c0ca4008300490020c0564008301050020c1464008309090020c35c4008309650020c25d400830d410020c0bd40083030f0020c01f40083011b0020c10c400830041006cc054401b30043006cc00f401b30039006cc15cc01b30503006cc162401b30acf006cc0c5c01b30d61006cc167401b30ac7006cc185401b308b5006cc108c01b30153006cc0364027f013f00bbc059c02ef079f00bbc1fac02ef04df00bbc1d040859013f80ac804fe020a013f828c804fe027e017780bb805ca00830d210020c01041a0901778705805de02b201778082805de0a32017780a8805de007a0177801c805de0ae6017786b0805de0f760177841b81f8202e702f500b9c0bc402e7042d00b9c03c402e70d0b00b9c271419fd013f80ac804fe020a013f828c804fe027a013f80a8804fe194e013f86d883482027b07e7009ec1464027b0573009ec140c027b07bd04734046e1c16011b80ac8046e020a011b828c8046e00b6011b80a88046e1a0e011b86d88348200fb07b1003ec1e8400fb086f003ec23e400fb0159003ec041400fb0519003ec35c400fb0965003ec0bd400fb08fb003ec05b400fb0ae1003ec10b400fb0115003ec10c400fb0d9f003ec01f40237008d008dc2b3c0237042f008dc32a40ecd) (ReplayFast.packedGroup 3 0x3870087c043c02230111008dc1564023703d9008dc051c02370365008dc1454023704650517400360a1a000d83f78003605ea000d82178003601d6000d84258003612b2000d81948003608ba000d8403800360ffa000d810b800360a2a000d86ad80036195e000d808d800360b26000d8253800360206000c808dc256402370329008dc11740237060b008dc3a9c0235021781948085e08ba021783058085e0a460217809f8085e0172021783a88085e1d4e021782248085e0b26021786a28129a03a70e0b00e9c2a9c03a502158216808560f5a021583e78085604be051480e9c382c03a707ef00e9c212c03a7095900e9c0ca403a7045d00e9c22c403a707d300e9c063c03a7011b00e9c0c0c03a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7fd0020c0ae400830e410020c229c008305190020c0104009300490060c0304021f084b0087c03ac021f03f10087c0394021f02f50087c0bc4021f042d0087c10bc021f02150087c074c021f07b30087c1434021f000d0087c20dc021f0a0f0087c296c021f0ab50087c0484021f0d0b0087c2844021f02350087c1bdc021f012b0087c2124021f) (ReplayFast.packedGroup 1 0x830e0b0020c000400830acd0020c2e54008307a70020c2004008308110020c200c008308050020c201c0083))))
def a7 : List (Nat × Nat) := [(0,0x55407203801a805e), (6,0xcb85d02aa03f81f80d505b02780c205e01f00bc040011), (32,0x5d02aa03901c00bb05802400bc020), (62,0x65d2e815501fc0f807203801aa0bb05b00fc040011), (84,0x70206a81f40f2061028008003a019), (108,0x19742020fe07e03e01aa06102f014007c020), (114,0x65d07f03e01aa0bb030817807c020), (117,0x7f03e41aa0b6), (158,0xba00b70580260120021), (159,0x6af07e03e010006102f014006e02f010007c03200e), (185,0xcb855405d02d81600ae048021407c011), (187,0xe045d006a82840fa079030814004001e), (266,0x18d0ba00fe07c02e416c0ae048018407c020), (267,0x6af07f03f01f006102f014006e02f010007c03200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x807003ec25bc00fb007d007ac145401eb09ab007ac143401eb0059007ac0c0c01eb0449007ac0cd401eb0963007ac0bd401eb0d9f0216401f602da007d802b801f612b2007d8194801f608ba007d80a8801f600fa00f5817a803d6086200f58216803d6012600f586cf803d6060600f582c9803d6094e00f58473803d6089200f580548142a00fb016d003ec015c00fb0811003ec200c00fb096f003ec2b3400fb0963003ec0cd400fb0449003ec0c0c00fb0301003ec0c1400fb0c1d003ec239c00fb050d002cc02741d6d00418705801061c82004180008010600ae004184ac8010606520041840880106100600418233801061a42004182c48010615ae0041856780106062e0041819e801060082005984b180166169e005985248016602a20059830a8016613860059817a801661212005982c08016605e200598216801661c060059821a801660cee005980358152200af0e0b002bc200400af07fd002bc0aec00af082b002bc20dc00af0a0f002bc149407bd00418705801060002004184ac8010606520041818b80106068e0041833e801061006004187208010610220041856780106067a004182338010612c60041817a80106085a004180498010605e2004185248010612120041856b801060b120041830a80106116a0041822480106169e00418690801061182004183ad8010605ce004182e28010601de0041807a801061d6a004185ba801060e16004182bf8010617d2004181fb8135200370e0b000dc000400370acd000dc390400370b95000dc006c008301670020c1e7c008307af0020c209c008309a30020c146400830cc90020c03ac00830041002bc212c00af0057002cc039400b302f5002cc030c00b30235002cc145400b30d0702864015e1c160057828c8015e159a005785ca8015e1346005786648015e0082005784258015e01d60057803e8015e05ea005782178015e0e8a005780618015e1a0e05148020c2044008308030020c119c00830d210020c258c00830b4f0020c0bd40185001b87058006e0002001b85668006e172a001b83d38006e1002001b84088006e0ffa001b84ac8006e1c82001b84538006e0082001b83f98006e0092001b80758006e021e001b808d8006e01ca001b817a8006e05e2001b82168006e085e001b80e98006e0a2a001b800d8015e031a0057841b8015e14b6005785af8015e156a005782978015e086e0057826c8015e086a005780bf8015e03020057803b8015e0956005780288015e00e60057845f8015e00ae0059802c8051e08e6014782648051e0146014780508051e1576014783388051e10160452800dc1454003700eb000dc0394003702f5000dc10bc0037042d000dc2b34003708a5000dc204400370803000dc256400370463000dc051c003707b3000dc143400370cbf000dc085c00370851000dc213400370121000dc006c04a50147828a8051e01d6014780728051e05ea014782178051e085a014781788051e159a014784528051e12b2014781948051e08ba014784088051e1006014780a3808660606021982c980866094e021982248086601460219808180866066a021985248086612860219810c808761166021d826c80876086a021d8248808760a1a021d857580876132e021d86148122a043307b9010cc21040433050b010cc19fc043300b502454074e1c1601d384528074e1a0e0d3880a3c382c028f095900a3c0ca4028f045d00a3c182c028f0ea700a3c2b34028f08a500a3c1fcc028f081100a3c200c028f046300a3c0544028f001b00a3c0c14028f030700a3c1124028f033500a3c2924028f094300a3c0484028f013f00a3c1434028f07b9063d404861022012184018048610a2012184268093a0037027d000dc256400370329000dc11740037060b000dc3a9c00370171000dc028c00370a01000dc2764003700e9000dc03dc003700f9000dc2bac00370419000dc2fdc00370ef7000dc225400370451000dc279400370651000dc006c0243084d048e4046e1c16011b87208046e0002011b80758046e0fe6011b84ac8046e0652011b84008046e1022011b84018046e0ffa011b82318046e114e011b82338046e1a42011b82c48046e15ae011b85678046e062e011b82498046e12c6011b85248046e04fa011b830a8046e116a011b81a38046e05ea011b833e8046e05e2011b82168046e0196011b84a18046e0222011b841b8046e14b6011b85af8046e0a5e011b821b8046e086a011b80c081c3a02230e0b0088c2564022303290088c0c5c022303470088c19f4022304490088c200c022308110088c2b5c022305890088c185402230acf0088c22d4022304670088c05c4022308a70088c23040223075b0088c17bc02230b670088c0a64022301810088c03e4022303c50088c103c0223036b0088c168c02230b9b0088c06140681010f87058043e01d6010f85668043e114a010f83f98043e12b2010f81948043e08ba010f80b68043e0182010f80878044605ea011182168044609ee0111821780446012e011182c9804460e8a01118575804461a0e011183dc804461502011184cb804460fc2011180a280446031e0111856880446015607308087c382c021f016d0087c03ac021f07a70087c258c021f03350087c1124021f03030087c0c14021f07510087c3044021f00b50087c02e4021f010f0088c0c04022308370088c1f84022309830088c1ee4022308410088c143402230c8f0088c02740b1d010f86088043e01a2010f84b18043e02da010f85668043e114a010f83d38043e021e011183cc804460f9e0111828a80446185e011182348044615d60111804e8163a021f08110087c200c021f07d10087c2104183900c1840880306100600c1823380306159e00c184b18030605ea04f68024c382c00930acd0024c2294009307f30024c1e9c009308a90024c200c009302bb0024c0ae4009307e70024c1ea4009302ad0024c363400930aa70024c1ee4009308410024c28dc0093064d0024c0f6c009306df0024c2a2c07c1) (ReplayFast.packedGroup 4 0x2a60a3200a9800d802a6000200a98566802a614a200a98020802a6109600a98720802a600ae00a984ac802a6065200a9822e802a60c1600a98408802a6100600a98402802a6100e00a983fe802a602e200a9803e802a601520177828a805de135601778286805de16a2017780a3805de05ea01778218805de1ab601778216805de0912017782e3805de0ba601778076805de1c12017785cd805de1026017785b1805de0cca01778396805de1d4e017780818129a028f084b00a3c2044028f080300a3c05c4028f096300a3c292c028f00d900a3c0cd4028f075300a3c2614028f044900a3c142c028f030300a3c0c04028f08a100a3c03dc16c900a98425802a600ae00a984ac802a6065200a9822e802a6102200a98401802a6159a00a980b8802a602a200a9807a802a605ea00a98218802a6085a00a98087802a6060600a982c9802a6094e00a98224802a6014600a980548051e02060147819a8051e17de014782858051e14920147805c8051e10520147858f8051e179e014780bb82c2a021f09590087c0ca4021f045d0087c182c021f08110087c200c021f01710087c3a9c021f0ef70087c03dc021f09290087c0c04021f099505e6403d6102200f58401803d602e200f584b1803d6149600f5819a803d60ea600f58646803d6089200f5807b803d6060600f585b280c0200fb0acd003ec294400fb07e7003ec201400fb))
def a8 : List (Nat × Nat) := [(13,0x1740aa80e407002ec0bc020), (32,0x15501c80e005d02dc15c0900300178040011), (36,0x7f03b81c00d505d82dc160091), (43,0x7f03f41aa0ba), (44,0x65e07202e816009e04201fc07e01f), (62,0x2e803f81f00e406a82e816e0b0030814007e020), (84,0xba055407c03901c00b705802400bc020), (96,0x3f81c00d505b02b80c003f), (122,0x19741fc0fc07003540c205e02800f8040019), (135,0x7e03e01aa07f03081780a003e01d80bc040019), (136,0x1fc0fc07c03901c00d506802c00ec06002f00f8070019), (141,0xaa80e407002d81600ae04881800bc03e), (144,0xf806a81e00c2051), (163,0xcba5d007f03f01f00e006a82c013206102f00f8040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc786188031e10520b0a805cc382c01730acd005cc2294017307f3005cc204401730803005cc229c01730b8f005cc0364017300f5005cc0d740173035b005cc145401730b2d005cc1f4401730b19005cc1a9c069d007d8705801f60fe6007d8720801f60002007d802b801f612b2007d8194801f61002007d8408801f61006007d8403801f608ce007d8690801f60b12007d856b801f6159e007d818b801f6067a007d8460801f612c6007d8524801f60c2a007d845a801f601aa007d817a801f6085a007d84a1801f600fa00b9840d802e6138600b981c0802e6126600b980c4802e615ba00b9807780b5a00fb0811003ec200c00fb033d003ec015c00fb08c1003ec0a2400fb0959003ec0ca400fb0317003ec112400fb0347003ec2b5c00fb0589003ec185400fb0acf003ec22d400fb0acd003ec19f400fb075b003ec0a6400fb0283003ec31bc00fb072f003ec044400fb0b75003ec03a400fb00f3003ec03e400fb00fb003ec031c00fb09e3003ec12dc00fb0545003ec09bc0d010059870580166159a00598528801660fce005983f98016600ae005984ac8016606520059822e80166100a005984038016602da005980508016600b2007d817a801f60862007d8216801f60126007d86cf801f6094e007d83dc801f61356007d8540801f611ce007d83f0801f6028a007d8285801f6031e007d840d801f60156007d83988164a00b30e0b002cc05b400b30811002cc200c00b3096f002cc2b3400b30b8f002cc01f400b3081b002cc30cc00b307e1002cc1ee400b30059028640286102200a184018028608ce00a1856780286067a00a184b180286012600a1817a810b2001b0e410006c0004001b001b0006c015c001b09590006c0ca4001b045d0006c2044001b08030006c201c001b07fd0006c2b34001b05190006c0284001b00eb0006c023c001b084b0006c056c001b01470006c0bd4001b04310006c0bc4001b042f0006c09a4001b000d005cc02e402ef051500bbc356c02ef0d6300bbc143402ef0b5100bbc171c02ef048900bbc174c02ef0e0900bbc021402ef008b00bbc033c02ef00ed00bbc2e6c02ef09ed00bbc204c02ef017700c6c0c0c031b059300c6c129c031b045300c6c040c0bbd017784ac805de06520177822e805de0c16017780b8805de1d4e01778361805de06020bcc805cc14640173084b005cc256401730329005cc117401730171005cc3904017300b900bbc0c0c02ef059300bbc129c02ef044900bbc040c02ef0e6904a0402e60a3200b98425802e612b200b98194802e608ba00b98305802e6102200b98401802e6159a00b980b8802e61d4e00b9877b802e601720177807b805de02ee018d84388063617960a4880bbc382c02ef051900bbc212c02ef08a700bbc2c7c02ef050d00bbc2a6402ef0b3900bbc38bc0869000d817a80036085e000d8178800360862000d828c800361096000d87208003601d6000d830d8003600ae000d8324800360a12000d8175800361002000d8408800361006000d840280036100e000d83fe80036159a000d821680036042a000d8006805de02ae017780bb806360a2a018d86ad806361256018d80aa80636050e018d84fa80636170e018d847e80636028a018d80af80636131a018d87128063609be018d821b806360a3e065c80bbc0bd402ef042d00bbc10bc02ef02f100bbc10c402ef051900bbc212c02ef00eb00bbc186c02ef005700bbc256402ef032900bbc117402ef080100bbc201402ef025f00bbc043c02ef015f00bbc263402ef059300bbc129c02ef0e2500bbc137c02ef043700bbc040c02ef0e9f06414051e10960147807a8051e028e051480adc212c02b700eb00adc015c02b7081100adc200c02b7096f00adc2b3402b7016d00adc02a402b7016500adc32f402b7094700adc02fc02b7096300adc292402b702f500adc10c402b702f100adc10bc02b70e2f021a402fe109600bf819a802fe0ea600bf8224802fe060600bf8180802fe1d0200bf8615802fe01660c648054c25bc015302f70054c0294015309630054c0cd4015304490054c0c0c015307430054c0c6409ed00a5817a80296086200a5821780296011a042c8047c3904011f00010047c03ac011f00570047c2564011f03290047c2044011f08030047c3484011f0ad70047c2b3c011f03170047c0cf4011f04930047c2304011f03470047c1124011f008f0052c0354014b067d0052c1d6c014b0c6f0052c264c014b00a505ba402861c1600a1828c802861c8200a1800080286003600a1802b80286102200a1840180286100a00a1840380286159a00a1852880286008200a1842580286015200a1840d80286138600a1805f802860142015b828a8056e1356015b84c28056e0a1a015b82858056e16a2015b808c8056e05ea015b82188056e05e2015b86398056e0912015b821a8056e00620b76808cc382c0233081b008cc200402330811008cc200c02330807008cc258c02330a4b008cc30cc02330335008cc1d4c02330a8f008cc11240233074f008cc03dc1a9d00a18705802860fce00a1840d8028611ea00a180c080286100200a1840380286070200a184e1802860a3200a1842580286159a00a1852880286102200a184018028601ea00a180508046605ea011980868046605e2011982168046618e60119808c8056e086a015b83f78056e1422015b80ad8172a017f0e0b005fc1f9c017f081b005fc23d4017f0181005fc270c017f0acd005fc2944017f0057005fc2014017f0807005fc25bc017f016d005fc0434017f07e1005fc0284017f0515005fc24ac017f09ab005fc0164017f0c33005fc0bd4017f0d9f021640286105200a18285802860f3a00a1828c80286109600a180a880286014200bf817a802fe05e200bf821a802fe0cee00bf821b802fe050206fa8050c0544014308290050c142c0143016b0050c14640143084b0050c2044014308030050c258c01430b530050c1d4c01430c8d0050c1394014300b30050c02fc01430bbf0050c02841931) (ReplayFast.packedGroup 4 0xb30e0b002cc000400b30acd002cc003400b308a5002cc1fcc00b30e41002cc006c00b30057002cc204400b30803002cc256400b30171002cc229c00b307e7002cc294400b30059003ec01f4018f00d90063c142c018f00c70088c206c022309c30088c23d4022309330088c0c9c0223061d0088c0614022301830088c03a4022302f50088c10c4022304df0088c0bc40223042d0088c0a1c022304350088c10dc022302670088c01dc022303bf0088c0194022300750088c2c3c02230dc70088c246c02230aa10088c2d8c022300470088c1a4c022308710196403a6102200e98401803a6171e01188063c382c018f00d90063c142c018f00590063c2b34018f0a510063c1f9c018f08a50063c1fcc018f00570063c2044018f00b90063c0bd4018f04310063c0bc4018f042d0063c031c01d305150074c2a8401d30b2d0074c1f4401d30b190074c008c01d304350074c24f401d304df0074c10dc01d301490074c01dc0bc100c784ac8031e065200c7822e8031e102200c784018031e018e00e98132803a6094e00e982c9803a6015600e98081803a6053200e98051803a6117a00e984cd803a612720252806cc20a401b30b05006cc2104161500c780a88031e12b200c781948031e08ba00c783058031e102200c784018031e159a00c787538031e021e00c783f68031e14f200c784288031e109a00c780908031e04a200c785cd8031e1cba00c783978031e1cb600c782858031e0e96))
def a9 : List (Nat × Nat) := [(6,0x2e815501c80e005802400bc020), (44,0x2e815501c80e005b82c00bc020), (71,0x15501c80e005d02d80c005e), (80,0x3f81c00d505d02b80c003f), (82,0x65c05d02d815c03f), (84,0x1fc0d505d02d815c03f), (92,0x1974ba00fe07e03e01c80e006a82e0160091030817807c020), (95,0x6b132f15501fc0fc07c03901c00ba05602a010806101f80b8040011), (108,0x1aa0ba05b82c013a091), (116,0x32e83f81f80f9070035416e06102f00f804001d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0b0020c0034008301590020c00040083096f0020c0bdc008302f30020c0bbc008308110020c200c00830acd0020c2564008301710020c390400830b950020c0104017300b7005cc03ac017300bf005cc02e4018302ed0060c0bc40183031f0060c0c84018302f50060c258c01830a4b0060c2d4c018303350060c119c01830b630060c1124018303030060c1d44018303050060c2f2c018300ef0060c03e401830a2b0060c0304018f0b1d0063c0c74018f00770063c0c6c018f0b150063c36ec0a6d00c187058030605da00c181788030605ea00c184b180306066a00c182248030612de00c1817b8030602b200c1805b80306064200c181798030605de00c1840080306100a00c1856680306018200c781808031e106e00c787098031e166200c783d98189a0183096f0060c0bdc018302f30060c0bbc018301590060c02fc018305290060c2044018308030060c11a4018304a90060c1284018308df0060c00ec0183099700df402e6000200b98006802e602b200b9805f802e61b8200b8805fc382c017f00b7005fc341c195d00b98705802e6001a00b980ac802e6016e00b98720802e6000200b98566802e6172a00b98020802e61a4200b9805c802fe104e011a805cc054401730519005cc15cc0173003d04b6402de1c1600b783f3833ba00830e0b0020c1e9c008301590020c25bc008302f70020c05b4008308b10020c1f3c008307e70020c030400830dc10020c0bb4008302f10020c0c7c008303210020c0bd4008300990020c258c008303030020c11240669000d8000800361022000d84018003612de000d872080036001a004181768010605e20041817a8010612c60041852580106066a00418233801060892004185c78010606060041854780106008200b7802b802de063200b783a9802de060200b78024802de05ce00b7807b802de126a00b782e682efa009302f10024c25bc009303190024c2b34009300930740401061c1600418720801060002004180068010605da004181788010605ea004184b180106066a00418224801060606004182338010612de0041817b80106159a0041845380106172a0041818f801060082004980758012606420049804c80392008307a70020c0bb4008302f10020c0bd4008309630020c119c00830cc90020c1ea4008300590020c0434008300e50020c0124008100598705801660f3e005983d78268a00830e0b0020c0bb4008302f10020c0bd4008309630020c0cd4008304490020c0c0c0083009d0020c1f9c00830cef0020c0ab4008307a90020c2044008308030020c2d4c008309430020c1e9c0083096f0020c0bdc008302f30020c0bbc008308010020c2014008302bb0020c0ae400830e610020c043400830aa70020c063c008303050020c28dc008303010020c3044008302990020c054c008300b70020c02cc008300d10020c006c00830a710020c24bc00830bc50020c16a40083007b038c4006e1c16001b83f38006e19de001b81568006e0f52001b845c8006e02a2001b82d68006e0312001b85aa8006e023a001b80848006e054203308006c382c001b00010006c200c001b08050006c201c001b0acd0006c3904001b001b0006c015c001b000d0020c059c0083079f0020c1ebc008307eb0020c209c008305190020c010400b300eb002cc023c00b300a9002cc212c00b30cff002cc258c00b300f5002cc1d4c00b30515002cc3594130d0041870580106001a00418413801060a32004183f5801060f5e004183cf8010602ce004187208010600020041800d8010600ae0041840280106100e004180208016610960059802c802e6042200b984b1802e601ea00b9819a802e60ea600b9828a802e6089200b984d5802e602c600b98181802e601720300802cc382c00b3000d002cc209c00b30519002cc006c00b307eb002cc010400b3084b002cc1f9c00b30825002cc1ebc00b3079f002cc059c00b30e41002cc000400b30057002cc2b3400b30059005fc23d4017f0181005fc02fc018f02f50063c10c4018f02f10063c10b4018f00910063c10dc018f04350063c1fbc018f0d9f0063c099c018f08d70063c172c154100bf828c802fe109600bf8402802fe100e00bf84b1802fe186600bf819a802fe0ea600bf8224802fe060200bf805c802fe013a00bf8286802fe135600bf871b8363a0173084b005cc25bc017302f7005cc204401730803005cc0c7c01730d6d005cc02cc18c90059870580166001a00598413801660a3200598425801660fd6005983d7801660f3e005987208016600020059800d8016600ae005984ac8016606520059822e801661022005984018016600b200b984b1802e605ea00b98218802e605e200b98216802e6012600b9821b802e6086a00b98632802e6094e00b982c9802e609de00b98059802e602060644802cc382c00b3000d002cc209c00b30519002cc212c00b307af002cc1e7c00b30e41002cc000400b3001b002cc015c00b3096f002cc2b3400b30335002cc1d4c00b300bf002cc112400b30303002cc0c0400b30093002cc1a8400b30319002cc02cc00b302f10631400361c82000d8000800360036000d802b80036001a0059802c802e601d600b98047802e600fa00b9805c8031e05ea00c7806380406085a010186bd804061af20101858283602018f0e0b0063c0bd4018f042f0063c0bc4018f04310063c3904018f00eb0063c2b34018f08a50063c1fcc018f00570063c2044018f00c70080c1454020307cf0080c2cb402030d390080c1f4402030b190080c10d402030a810080c36d4020304370080c05140b4900c784088031e100600c780638040610a201018426804060242010181288040604a6010180808043e01460b248063c2564018f03290063c1174018f01710063c043c018f03030063c129c018f05930063c1124018f01030063c39a4128100b98408802e6100600b985c7802e601ea00b9805c8031e0f9e0514803ec382c00fb07f3003ec2b3400fb016d003ec02a400fb0eb9003ec35e40c99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f84538023e08ce008f86908023e0b12008f856b8023e159e008f818b8023e067a008f804780286118200a184b180286149200a180a8802860c2a00a1845a80286068e00a182248028601aa00a1817a8028605e200a1805c80286014200c1821680306128600c180608031e029a00c784138031e0fe600c7858e8031e114a00c7806c8031e127a00c781b18031e0f2e00c783418031e069a00c780a48031e0f7a00c785858031e053e00c782ed8031e0fc200c7815a8031e067e00c785308031e103600c783958031e0cda00c785b38031e0cfa00c783548031e156600c7807d8031e030a04b68060c382c018305190060c15cc0183013d0060c140c0183079f071b402e61c1600b983f5829420083) (ReplayFast.packedGroup 2 0x2861c1600a180ac80286100a00a18403802860ffa00a1815d802860fce00a1805080306105200c181c58030611b200c1845880306054a0cd68050c1a14014309ab02b24023e1c16008f80008023e0576008f80208023e1c82008f802b8023e07c6008f80068023e02b2008f84ac8023e0652008f84088023e1006008f85668023e02e2))))
def a10 : List (Nat × Nat) := [(6,0x55407203800bc020), (13,0x2f00d605d82dc13608003c81d00c2019), (32,0x554072038017605e), (36,0xbf20e406a82e80fe03f), (44,0x1620a5), (62,0xfe07203801aa0ba05b02c012203f), (71,0xba055407203800c005e), (80,0x5d006a82dc0c2021), (91,0x2ec16e0a0), (92,0x7202dc15e084), (95,0x6a82ec140099)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d0054c00b40153005f0054c11bc015300110054c0a2c01530df10054c16f4015302670054c172401530adb0054c153c015302910054c0e640153068f0054c0a4c01530261022f402861c1600a180be802861a4200a183ec802861c3600a1821a80286050200a180a8802861c7200a1833b802860a3200a18050802a6015200b18286802c6013600b18220802c605ee00b184bc802c619b200b185d2802c60afa00408054c382c015307d90054c386c015304350054c05b401530e390054c1464015308cd0054c1f54015301570054c1ed40153009f0054c0e3c015303610054c307c015307e10054c18b4015302f70054c059c0153079f0054c052c015304410054c2b6c086d00a187058028602fa00a1869080286050200a18466802860fb200a183ea80286013a00a1803d802860a1a00a1804f802860f6a00a181328028606c200a1852b8028602ea00a185dd80286003e03a28047c382c011f016d0047c229c011f008f0050c0c0c014304490050c0cd4014302ff0050c0bec014302f70050c0c7c01430dd70050c1434014307b505ee4023e1c16008f80b68023e1152008f80158023e0a1a008f83da8023e1996008f860f8023e0132008f817b80c7a0057009b0015c375c0885000d8705800360f4e000d8000800361c72000d828c80036119a000d80be800361a42000d80a8800360fb2000d83ea800360fce000d86f2800360f52000d84a98003602ce000d83d7800360fd6000d8441800361dde000d8285800360a1a000d80a780036001a002b8489800ae0066002b8018800ae00e2002b862c800ae1772002b817b800ae14be002b8660800ae063e002b8509800ae050206608006c382c001b07a70006c0004001b07e70006c1f64001b07a90006c220c001b050d0006c3794001b07af0006c1e7c001b01670006c254c001b0e390006c05f4001b0d210006c0544001b000d0015c0bd4005702f10015c10d4005702810020400361c16000d8000800361c72000d828c800360f4e000d83f3800360fb2000d83d4800361106000d828680036107a000d8466800361bca000d83f5800360f5e000d83ea800361dde000d80a78003612a6000d82858003602ce000d872080036001a002b8376800ae1de2002b814d800ae053a002b85ef800ae0712002b8018800ae076a002b80a980eba001b0e0b0006c0be4001b02fd0006c0ca4001b045d0006c0004001b0e390006c1464001b07a70006c1f9c001b07d90006c1ea4001b08830006c1434001b083d0006c05f4001b0d210006c254c001b050b0006c0994001b08cd0006c3794001b07eb0006c1ebc001b07d50006c3bbc001b014f0006c1e7c001b01670006c3904001b000d0015c0274005703030015c164c005704490015c0a0c005703350015c37bc005709730015c081c005700030237400361c16000d8466800361bca000d83f5800360f5e000d83f3800360faa000d83d4800361dde000d80a7800360f4e000d83ec800361106000d82868003612a6000d8285800360f3e000d80b3800361172000d871c800360a32000d80be800361a42000d80a880036087a000d8006800ae066a002b8224800ae060a002b8141800ae0082002b818f800ae05ee002b84bc800ae0056008f80b7836f2008305190020c10dc00830677063b400ae1c16002b841e800ae02fa002b8690800ae04ca002b80b3800ae0fb2002b83ea800ae18ae002b84a6800ae005a002b800f800ae0f4a002b83b1800ae1be20b0c8006c382c001b083d0006c05f4001b0d210006c1f64001b07d50006c0bfc001b09730006c0bec001b0df10006c0bdc001b031f021b400061c1600018720800060002000d80b880036159a000d84b7800361006000d84088003605ee000d817980036001a002b80ac800ae0082002b802b800ae0056008f81768023e05e2008f817a8023e0632008f84b18023e1496008f85a98023e066a008f82338023e0ea6008f82248023e0606008f81808023e151e008f80248023e0aaa008f80778023e00fa008f840d8023e1386008f818d8023e01d6008f87058023e05da008f81798023e0fce008f805c8023e063e008f84a18023e13e6008f85a180c7200fb0811003ec200c00fb0a4b003ec258c00fb0a8f003ec05c400fb0335003ec112400fb0301003ec155400fb00fb003ec03e400fb00f3003ec035400fb0289003ec0c1400fb06a5003ec0a6400fb0c6f003ec1bf400fb00b1003ec12dc00fb0bbf003ec032400fb04ad003ec0f1400fb052d003ec09ac0d01002b8705800ae1c1a002b8720800ae0002002b8020800ae00ae002b8006800ae02b2002b8408800ae1006002b8402800ae100e002b84b7800ae159a002b8047800ae0142002b8075800ae00fa002b8054800ae104e002b83f9800ae1ba2002b858e800ae114a002b849e800ae06c6002b86bc800ae0292002b80a2800ae0182002b83e7800ae192e002b85ec800ae068a002b8335800ae0ade002b80c7800ae029e002b8285800ae12c6002b8525800ae005600c7819a8031e135200c782248031e151e00c781808031e060a00c7859f8031e12c200c7807d8031e0ae203188060c382c018300010060c2b340183000d0060c023c018300a90060c2294018307f30060c209c018301590060c0d8c018301450060c24f4018301490060c0284018300410060c374401830d790060c2c7401830e410060c01f4018300eb0060c186c018300570060c2044018308030060c05c4018306490060c118c018305150060c1594018308290060c2c54018309a30060c15bc01830a110060c258c01830a4b0060c2e3c018301690060c0cd4018304ff0060c1d4c018304490060c0c0c018303010060c0c1401830a8f0060c1554018302990060c17ac018300f90060c16b4018304ed0060c0324157100a980ac802a60ece00a983b5802a60aea00a983e7802a6193609a0803ec382c00fb00a1003ec056400fb0803003ec201400fb0807003ec2b3400fb016d003ec02a400fb0947003ec1fac00fb007d0060c261c0ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa185e28028600d60a2a804bc382c012f000d004bc0004012f0e39004bc1464012f08cd004bc05f4012f0d21004bc0544012f07d9004bc05b4012f00a9004bc386c012f00a1004bc0bd4012f042f004bc10b4012f027d004bc1d14012f00970058c1fbc016307b50058c027c0163020d0058c1e7c0fc100a98705802a602da00a983f5802a615c20cd08050c382c0143000d0050c22a4014300010050c38e4014305190050c23340143017d0050c3484014301510050c1f64014307d50050c390401430e1b0050c023c014304350050c19dc014302810050c0284015303030054c1124015303350054c2e64015309650054c25cc0153050b0054c2e9401530be30054c3194015302650054c10dc0153) (ReplayFast.packedGroup 2 0x58c0bfc01630d270058c303c016302fb0058c01ec016302f70058c0bcc084900a18705802860fde00a1845480286119a00a183ec802860a1a00a1804f802860f6a00a183d98028614ae00a183f08028617ba00a1866580286028600a1847c8028611f600a185318028602ce))))
def a11 : List (Nat × Nat) := [(0,0x2aa03901c005e), (6,0x2e815501c80d405d82dc0bc020), (21,0x17e41fc0b605701fc07e01f), (32,0x2fc17401580a804e026012003f01c00c004001f), (62,0x65d07e03e01c80d505d02000fe06102f00f8076021), (71,0xcba5f92e803f81c80e105d82d815c03f), (75,0x2e815501c80d405d817807e020), (80,0xcba5f92e815501dc0e106a02ec0dc03e017808003c011), (84,0xe4070835015e03f), (88,0xd6065d2aa04401fc0ac05401b807c02f010007c032011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9787058025e001a009780008025e1c720097828c8025e119a009780be8025e1a42009783ec8025e01f20097804b804661c7e01198286804660a160119841e80466166a0119801a8046600660119801880466021e01198088804660232011b80808046e12f2011b86748046e0632057e808cc382c02330e39008cc1464023307d9008cc1ebc023309db008cc042402330e1f008cc33a402330d0b0216404461c160111821d8044605e60111871c804460a32011180be804461a42011183ec8044605e2011180848044606320111818f8044612f20111862b80446174a0111803d8044600f204248087c382c021f017d0087c3484021f02650087c20f4021f07d50087c13cc021f00230087c16d4021f01790087c0ffc021f017503eb404261c160109871c804260a320109841e8042602fa01098690804260fb2010984ed804261522010984bc8042612ca0109818c80426066a010983588042608920109814180c12012f0e0b004bc1f9c012f07d9004bc1ef4012f00970084c254c0a1500f98705803e60fce00f98006803e6000200f9871c803e60a3200f980be803e61a4200f980a8803e60fb200f98720803e602da00f984a9803e60a1600f9804b803e60a1a00f9809d803e6174a00f984ed803e6018e00f9821a803e60afa00f9814080102018f00b10063c0bc4018f0dd9018f402c605ee00b1821d802c605f600b1804a802c605fe00b18181802c608920334804bc382c012f017d004bc3484012f0265004bc1f9c012f08b9004bc2334012f07d9004bc1f54012f07b5004bc37dc012f0883004bc0e3c012f0361004bc1f84012f02af004bc05ac012f0179004bc05d4012f062d004bc059c012f07af004bc197c012f0bdf004bc053c012f002d004bc007c012f03c9004bc11940719000d8705800360002000d871c800360a32000d84668003602fa000d86908003602a2000d83ec800360faa000d8453800361152000d83d380036001a0097804b802c6016200c783f58031e172a00c7854a8031e0f5600c7835a8031e11e600c7843f8031e153600c786678031e06b600c7814d8031e028600c7847c8031e11f600c782868031e0fc200c782e18031e056600c780b48031e0d4600c781a88031e07e600c784848031e0fb600c781a78031e058e00c781648031e0a1600c7820d8031e06de00c781328031e0c2200c780b08031e0e1200c781c88031e004200c780ba8031e075600c782fa8031e172600c780198031e0c0200c781058031e09ce02388058c382c016300970058c0034016300010058c38e4016305190058c23340163017d0058c3484016301510058c1f6401630e1b0058c02c4018f02f50063c0bc4018f042f0063c10b4018f04350063c19dc018f027d0063c1fbc018f00c7007cc006401f30695007cc09bc09e900c787058031e0a3200c782168031e0fde00c783ec8031e0a1a00c7804f8031e0f6a00c783d98031e041a00c783cf81f8201630e0b0058c0004016307d90058c003401630e1b0058c025c01630e390058c1464016308cd0058c05f401630d210058c0544016307d50058c02c4018f04350063c19dc018f02810063c031c01f300f90084c055c0213083d0084c0404021309790084c0bdc021304410084c133c021306010084c05d4021304f50084c161c021302650285404061c1601018000804061c720101828c80406107a0101821a8040602fa01018690804060fb20101866c80406174a0101828580406166a0101821b804060afa0101801a804060066010180188040600ca0101848c81d7a01f30e0b007cc233401f3017d007cc348401f307d9007cc1f5401f3050d007cc027c01f307b5007cc1ecc01f30265007cc0e3c01f30361007cc295c01f307e1007cc05d401f3062d007cc23e401f308fb007cc059c01f303a3007cc052c01f3001f05e24031e000200c780be8031e1a4200c781408031e05f200c7817e8031e1c7200c7828c8031e1c8200c783f78031e00f600c78063803e614be00f985b1803e60a9200f9802782b62018f0e0b0063c0004018f0e390063c1464018f007b0063c1fbc018f00970063c05f4018f0d210063c229c018f00c7007cc143401f300f90080c050c0203077105dd403e61c1600f983ec803e619b200f985d2803e618b604368063c382c018f007b0063c1ed4018f07b30063c295c018f0bdd0063c050c018f0a630063c2eec018f03350063c11c4018f006b02c2402c61c1600b1817c802c605fa00b18000802c60fb200b18006802c61c3600b18720802c601f200b18063802c6060600b18224802c6066a00b184b2802c612d200b185b1802c201f30e0b007cc025c01f3000d007cc000401f30e39007cc146401f3017d007cc348401f30151007cc1f6401f30443007cc0c7c01f3027d007cc0bdc01f302fb007cc25e401f309b5007cc274401f302ff007cc336401f3050b007cc099401f300d9007cc143401f30c89007cc324c01f30709007cc00d401f30167007cc131401f3028f0612403661c1600d983da803660f660c1e8063c382c018f00010063c1f64018f000d0063c386c018f00970063c38e4018f05190063c05f4018f0d210063c0544018f07d50063c3904018f08a70063c1fbc018f07ed0063c0284018f01570063c02c4018f029b0063c25e4018f08f90063c23ec018f09650063c298c018f03f30063c0fb4018f02f70063c2bdc018f03350063c11c4018f0ad50063c0bcc018f04490063c31c4018f06010063c148c018f00310063c01c4018f00850063c03b4018f0aff0063c37ac018f05570063c2c34018f04d50063c0d6c018f0c0d0063c04a40eb500b18705802c6114e00b18000802c61c7200b1828c802c6012e00b18050802c60fde00b18006802c602fa00b18690802c60fb200b18720802c619b200b185d2802c6166a00b18018802c600e200b18076802c6016200c7819a8031e089200c780608031e02ce00c7862c8031e05ee00c781798031e064200c785de8031e16460b0c8060c382c01830e910060c2ebc1bd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7d90025c025c00970e1b0025c00340097061b0025c38e4009705190025c23340097017d0025c3484009701510025c1f5400970e410025c1ed4009703610025c05d4009700f90025c046c009701430025c25e4009708f90025c23ec009709650025c298c009702f70025c2bdc009703350025c11c4009704490025c0c0c0097004b0090c22d4024304350090c19dc024302810090c047402430bbb0090c007c024300e70090c01ac024303a30090c1614024302650090c11040243050b0090c2f2c02430bad0090c2d1c0eb5011d80b3804761c3e057c8025c382c00970e410025c0c0c009700010025c05f400970d210025c05440097000d0025c186c009707d90025c386c0097011b0025c25e4009702f70025c1f54009708cd0025c1ed40097038f0025c05e400970e390025c1464009702f10025c0c64009703210025c0c7c0097004b008ec2eb4023b0b47008ec0c04023b0305008ec1d6c19b5004b813e8012e04d2004b80a18012e02a2004b83248012e0a16004b81438012e0ef2004b81958012e08ca004b82b68012e00960634808dc382c023707b5008dc2334023707d9008dc1f54023708a7008dc336402370ba5008dc0f5402370a0b008dc29dc02370a93008dc268c023703d3008dc04640237081f008dc208c056d01198705804660fb2011983ea80466114e011981ae8046619ce035a807cc382c01f308a7007cc05b401f30c3b007cc2f7401f3020f007cc0cd401f304f7007cc0c0c0891) (ReplayFast.packedGroup 0 0x970e0b0025c00040097))))
def a12 : List (Nat × Nat) := [(6,0x1740aa80e406a02ec0bc020), (37,0x65d2e815501c80d4057027c0bc020), (75,0x65d2e815501c80d405b82b80bc020), (88,0x63707f02e807e01f), (96,0x1dac2fc0fe07203841a80b004201b805e01f), (99,0xbf20fe05d02b807e01f), (108,0x65f072038417609f), (124,0xcba0fe07203501740b6057028013e03f), (128,0x32e97e0ba0554072035015008402f00f804001f), (132,0xcba6352e815502380e407083501740a901f008003e01d), (135,0x2aa04702300e106f017807c03b010007c03a011), (136,0x32e97e4ba055408e04401c80e106a02e815c03e01d008003e01d), (140,0x1c80e106a02c0140084), (141,0x7203841a80b2054027c130084), (142,0x2fc04001a80ba05702a0120031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0a80b1c1ebc1c15012f80978382a0257012b0705404a602520e0a8096c04b41c150137809b8382a026701330705404d6026a0e0a8098c04c41c15015b83cf8382a02ab0e0b00aac390402ab000100aac05f402ab0d2100aac233402ab000d00aac1f6402ab010f00aac386c02ab013b00aac0bb402ab015100aac051c02ab0cd900aac2e9402ab006700aac073c02ab01c700aac02640389014781788051e05ea0147814d8051e12f2014784b28051e07e6014781f68051e05ee0147819a8051e15aa0147818f8051e08920147804c80c0a00cf02650033c0bb400cf01470033c019c02ab043d00aac110c02ab031f00aac078c02ab054700aac09f402ab02f700aac274402ab0c5700aac00b402ab001f00aac013c02ab005f00aac1c1c0d21006780aa8019e05da006781788019e05ea0067817c8019e05fa006785c58019e00ce015b86fd8056e0132015b819a8056e060604488033c1fbc00cf02ed0033c10fc00cf03210033c079400cf01d90033c151c00cf02f70033c0a2c00cf00110033c0a0400cf00030033c24dc00cf0c570033c123c00cf094d0033c017c00cf006703024051e1c220147821e8051e087e0147804c8051e00f60147803c8081a02770e0b009dc22a4027702ed009dc0bc4027702f5009dc1f64027707d5009dc229c027707b5009dc1ecc027700d9009dc0d8402770bdd009dc332c027707e1009dc0bdc02770175009dc0cd40277046b009dc059c027702f3009dc0c7c02770449009dc0c6c02770303009dc000c027704c704874043e1c16010f83d38043e1152010f80068043e05da010f81788043e05ea010f817c8043e05fa010f80008043e119a010f80be8043e1a42010f83ec8043e0faa010f87208043e114e010f845c8043e0fce010f86f28043e0f52010f80b38043e0f3e010f83d78043e1996010f84a98043e1dde010f80a78043e0212010f86728043e0026010f84438043e021e013b80e7804ee038a013b80e1804ee0396013b83f6804ee0fde013b850c804ee00d60cc08087c382c021f0e0d0087c1ebc021f079f0087c059c021f02650087c012c021f01f10087c21f4021f09210087c007c0201004b83f38012e1716004b80258043e00d60cc08084c05440213029b0084c050c021308f90084c23ec021309650084c223c021303310084c242402130af70084c238402130bc50084c0a2c021300110084c1114021302650084c00b4021306db0084c0a4c0731001387058004e119a001383d48004e0fce001383ea8004e1bca001383d78004e1dde001380a78004e0fb2001384a98004e1152001381768004e1172001386658004e00b2001383cf8004e02ce001381568004e0f4e001380be8004e1a42001380a88004e114e001387788004e07aa001386728004e1112001384438004e030e001380848004e038a001380e68004e0386001380e08004e0396001383f78004e05060013850c8004e04ce001380018004e0026010f82478043e003e010f802f8043e073e010f80338043e04ee03bc8084c05f402130d210084c0994021301090087c10f4021f01f10087c1cd4021f01e30087c07d4021f05470087c2484021f058b0087c0a2c021f02830191404261c16010980be804261a4201098132804260fb2010983ea8042600960109801680426003e0109808080426084e010980ee8042603c2010981458042600220109836d804260f4a0109814180426073201098149804261ce20109827080e82020302810080c000c073d004b83f78012e1312004b80f48012e03ba004b8008818a2001b0e0b0006c0004001b0e390006c2334001b07d90006c1464001b000d0025c012c02030a950080c02a402030e3f0080c14340203050b0080c20f4020301010084c10c4021304890084c00d4021300330087404061c16010180008040602fa01018690804060fb2010180068040600960101854a804061c7e010182858040604ca0101871c804060a320101828680406107a01018054804060fd60101846680406166a0101801a804060066010180878040608760101809d80406028e01018084804060202015b821a8056e12f2015b83708056e0632042e8084c382c0213000d0084c000402130e390084c14640213004b0084c02a402130a950084c1434021307d90084c38fc0213050b0084c23340213017d0084c34840213083d0084c2cd4021300350084c00cc0213010f0084c04ec0213061b0084c0994021307d50084c229c021307eb0084c0d6c021307ad0084c241c021309db0084c302c021306e50084c042402b7012f00adc295402b7014300adc10bc02b7016b00adc09f402b704c503844051e1c16014781328051e1a9a014781908051e184a014783698051e0976094c809dc382c027707eb009dc1f9c02770a51009dc1fa402770a7f009dc220402770979009dc33a402770319009dc0bc40af9004b87058012e001a004b80008012e1c72004b828c8012e02fa004b86908012e0fb2004b8025804ee05ea013b8218804ee05e2013b8216804ee0222013b8685804ee086e013b8090804ee012e013b871f804ee0eba050c8090c044402430e1b0090c029419fd01118705804460f3e0e1e804bc382c012f07e7004bc22e4012f042d004bc0bc4012f0519004bc2334012f0151004bc1f64012f07d5004bc1ed4012f07bd004bc0e3c012f0361004bc1f84012f0d8b004bc27cc012f0893004bc254c012f062d004bc1ebc012f0437004bc0abc012f050b004bc197c012f0435004bc19dc012f0011004bc053c012f0281055b4012e1c16004b80068012e0002004b871c8012e0a32004b84668012e02fa004b86908012e0fb2004b87208012e012e004b870d8012e00960111871f804460a1a0111828580446107a0111809080446166a0111801a8044600660111801880446021e01118088804ee0202013b808e833a202430e0b0090c1434024305190090c0544024306d10090c3774024300b10090c031c02430ba50090c1104024306770090c0474024304370090c09f418ed) (ReplayFast.packedGroup 3 0x24f824d8382a049b090707054092e0c3a0e0a8124c23cc1c15024784778382a048b08e907054090e11ca0e0a8120c18641c15023f82018382a047b04010705408e606720e0a811bc0fdc1c15023384688382a046308cb0705408be11760e0a8116c22dc1c15022b84588382a04530e0d04564089e114e0e0a8112c0fd41c150223844c8382a0443039707054087e11160e0a810ec0e541c1502198706821f2041b0e0d043d404e602720e0a8105c20dc1c15020784138382a03eb08250705407c610360e0a80f4c1fd41c1501e183f98382a03bb07eb07054074e06da0e0a80e6c0dac1c1501cb83ec8382a037f07d507054063606be0e0a80c3c0d741c15018381ad8382a02ef07cd0705405ae0f96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9cb0705409ce13860e0a8137c38341351026d84cf8382a04c704eb0705409860d8e0e0a812ec26041c15025b84be8382a04af097b07054094e12aa0e0a8128c24cc1c15) (ReplayFast.packedGroup 0 0x29584f78382a05270543070540a4613b60e0a8146c275c1c15028584e78382a04ff))))
def a13 : List (Nat × Nat) := [(6,0xba055407203500bc020), (9,0x5d12aa03901c20d405d82dc15c08401f808003c011), (37,0x6af07f03501980bb05b82b015009e01f00c005e02000f0074032011), (51,0xba255407f02d815c0ac054027807e02000f0074032011), (75,0xc685d0070835016e0ae04f8240040019), (128,0x46005202000c8058028011), (132,0x32e955015809e04e025c10a0300100078032011), (135,0xaa80e406a02ec16e0ae02f008003c011), (136,0x10006a02e815c0ad), (144,0xcb855408003901a80ba05b02b8060011), (148,0x3e41d20e7), (149,0x3a41ce0a9), (150,0x3e41d20c9), (151,0x3a41920a9), (152,0x3b41d60ad), (153,0x3f41da0ad), (154,0x3b419a0ad), (155,0x4041da0e9), (156,0x4041d20d1), (157,0x2e883f81c80e106f02ec15c0a804f8080032011), (163,0xbf20fe05d82d815c0a804f026010a03f), (170,0xaa80e406a02ec15c05e01f808003c011), (173,0x1620ad), (177,0x1620a9), (181,0x2020ff), (187,0x1fe0ef), (193,0x10007703a01a00b0), (195,0x10007703b01a00b0), (198,0x10007603a01a00b0), (223,0x1c20d1), (229,0x2020e1), (230,0xee07603a01a00b0), (233,0x10007703b01d00d0), (238,0x1620af), (240,0x1a2091), (244,0x1de0af), (248,0x2020f9), (250,0x2020b1), (259,0x162091), (261,0x2020fd), (262,0xb104f00b005001e), (268,0xb104f00b805001e), (270,0xc905c02b4152088), (271,0x10007e83b81d00cd), (272,0x10007e83d01d60bb), (273,0x6682b415408c), (274,0x6682b415209d), (275,0x1de0e4), (276,0x3a084040fc072), (277,0x5f02f01700a0), (278,0xe406682ec15a0a9), (279,0xec07403841a00b0), (280,0x7203501a2084), (281,0x7f83b01d00e1), (283,0x7382dc15a0a9), (284,0x10007703b01a00a9), (286,0xfd07c83d81d00b8), (287,0x10007703a01a00ad), (288,0x4001dc0e406803341600a9), (289,0x3fc1c20d5), (290,0x1000740350160084), (291,0x4001ca0b0), (292,0x7c82f81780af), (293,0x3e41d40e9), (294,0x7c838415e0a9), (295,0x6482b4152099), (296,0x8003e415a091), (297,0xec07403401600af), (299,0x3fc1d8091), (301,0x7082ec15209f), (302,0x7083701b0091), (304,0x10007c83d0192099), (305,0x1fe0f907703781ae0be), (310,0xf907703b01d00af), (311,0x1ac420207e), (313,0x3e41aa0a9), (319,0x1d80e80720350160084), (322,0x5f02bc154084), (326,0xf90748350198084), (328,0x1000720350152084), (329,0x1d60bc05802b414808c), (330,0x32f84001f20b0)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f30037c004400df02ef024e4018e074e006385a18018e00aa01da8030c0c7400c301e70030c0bcc00c30c23017b4011605da004581788011605ea0045817c8011605fa004585c580116095a004586fc80116066a0045822480116060600458049801161bb60045821d801160632004580ed801160392004581338011605e6004584e88011618ae004581408011604ca0045801680116003e004580278011600be0045838381a42005f00010017c072c005f01110017c0bb4005f02f10017c0bd4005f01bf0017c3904005f02270017c058c005f02910017c101c005f09c90017c0d34005f0b290017c0904005f012f0017c050c005f09790017c2594005f0a630017c0574005f0af70017c2424005f02f70017c0c64005f03350017c0bcc005f031f0017c1124005f031d0017c0c0c005f03010017c1d6c005f0093063040056001a001581768005605e20015817a8005605f20015817e8005600020015871c8005602fa0015869080056039600158720800560c920015808780056005e001581a1800561c360015800a80116035600458251801160342004580ce80116034e004583f68011601320045817780116008a006181798018605ee006184bc8018612ee006184e88018619b2006181e7801861286006180c880186033e00618261801860e22006181328018600ee006180378018600da006180398018600ea00618383818fa002b0001000ac072c002b0e1b000ac38e4002b0343000ac1e9c002b000d000ac0bb4002b02f1000ac0bd4002b08cd000ac05f4002b0d21000ac0544002b01bf000ac3904002b0463000ac089c002b07b5000ac1ecc002b0cc3000ac2b9c002b00d9000ac0e3c002b0361000ac295c002b03f5000ac1f84002b02f7000ac18b4002b0143000ac23e4002b08fb000ac298c002b0335000ac11c4002b04ff000ac059c002b015b000ac0bcc002b031f000ac052c002b089d000ac0dec002b0449000ac26ec002b02ef000ac0c74002b02c1000ac0c0c002b0d9b000ac0a2c002b02d5000ac3814002b01b7000ac054c002b0b23000ac005400c3006f0331400be0f4e002f8454800be1c72002f8466800be02fa002f8690800be0396002f80df800be044e002f845c800be0fce002f86f2800be0f52002f84a9800be02ce002f80ad800be02c6002f8665800be0322002f8777800be0946002f80d0800be033e002f80ce800be0986002f8132800be029e002f8177800be0516002f8179800be05ee002f817d800be12f2002f817f800be1de2002f8672800be0352002f80b7800be129a002f800a800be00c6002f80178018600c2015581cc8055610aa05ae8031c0a0400c702650031c1d8c00c7039f0031c018c02ab06e902394043e001a010f81768043e05e2010f817a8043e0002010f84668043e02fa010f86908043e02a2010f80e58043e1c82010f8087805561c360155809d8055602aa04af821f812be053604af80a1812be12f204af847c812be11f604af84b2812be14c604af81f9812be07da04af8484812be05ee04af819a812be08e204af856a812be05e604af818f812be095204af84dd812be0a4204af818d812be00d60bba821fc0004087f01cb021fc386c087f000d021fc0bb4087f017d021fc3484087f0151021fc3904087f0649021fc3364087f03cf021fc10fc095f043d0257c110c095f031f0257c078c095f01d70257c0bbc095f05470257c3844095f027d0257c0bdc095f00030257c2744095f0c570257c00b4095f001f0257c017c095f06030257c0714095f02650383410fe05da043f8178810fe05ea043f817c810fe05fa043f83f7810fe1716043f821f812be095a04af86fd812be066a04af8224812be060604af8257812c6164604b1849f812c618fa04b1818d812c605ee02f28257c12b4095f07ef0257c0c74095f04270257c0bcc095f090f0257c31f405ed04ad803d812b600f20426821fc1fbc087f02ed021fc0bc4087f02f5021fc10fc095b03210256c0794095b01d90256c3844095b02f70256c31f4170904ab868f8382a09530d1d07054129e1a320e0a8250c345c1c15049b868a8382a092b0d1307054124e1a220e0a8248c34341c15048f86838382a09170d0307054121e1a020e0a8242c33f41c150481867d8382a08ff0cf90705411f619ee0e0a823dc33d41c15046186788382a08bf0cef07054117619d60e0a822ac33841c150453866f8382a08a30cdd07054113e1c1a07808225c38340ef50439863c8382a0857074d0705410a6188e0e0a8211c1cfc1c150421861f8382a083b0c3d07054106618760e0a820bc30e41c150415861b8382a08230c3507054103e184a0e0a8206c307c1c15040b86068382a080f0c0b07054100e180e0e0a8200c30141c1503ff86018382a07fb0bff070540fee17fa0e0a81fbc2fd41c1503f585ee8382a07df0bdb070540fae17aa0e0a81f4c2f441c1503e785db8382a07cb06bd070540f8e175e0e0a81f0c2eb41c1503df85d38382a07b306bf070540f3e174a0e0a81e5c2e8c1c1503c985d08382a078f0b99070540f16172e0e0a81e1c2e541c1503bf85c88382a077b0b81070540ede16d20e0a81d9c1bd41c1503ab85ae8382a072f06e7070540e560dca0e0a81c9c2d241c15038d85a38382a07170687070540e1e16320e0a81c1c2c5c1c150381858a8382a06fb0b09070540de6160e0e0a81b8c2b4c1c15036d85688382a06d706dd070540da60cda0e0a81b3c2acc1c150365832d8382a06c706cd070540d7e15520e0a81aec2a9c1c15035b854d8382a06b30a95070540d3615220e0a81a2c2a241c150341853b8382a067f0a75070540cf614e60e0a819dc29ac1c15033985348382a065f06c5070540c9e14b60e0a8192c294c1c15032385278382a060f0a4d070540ba60c820e0a8172c18ac1c1502db851c8382a05b30a2d070540b4e0c120e0a8162c28941c1502c385118382a056b0a13070540aae141a0e0a8152c28241c1502a385018382a054309f7070540a7e13e60e0a814bc27c41c15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9790037c23e400df08fb0037c259400df0a630037c0bdc00df03190037c0cd400df04710037c0bcc00df031f0037c12a400df04490037c0c6c00df03030037c2eec00df006b07014018e001a0063800a8018e0fce006380178018e0002006380e58018e0222006381768018e02fa006386908018e1c820063866c8018e1bee006380308018e087a0063818f8018e03de006380f18018e03ae006380e28018e1c22006382a38018e05ee006381408018e04ca006383498018e13a20063862b8018e003e0063802781a4200c302ed0030c0bc400c302f50030c0be400c302fd0030c1fbc00c30b8b0030c12b400c30df90030c011400c300610031c018c00df00750037c31f400df02f70037c1bcc00df) (ReplayFast.packedGroup 2 0x61800080186039600618031801861c360061800a801860c360061808880186001a006180be801861a42006180a8801861c820061866c8018602360061821f8018600c2006f80338071200c700150031c003400c702ed0031c0bc400c702f50031c390400c707e70031c00bc00c700630037c050c00df))))
def a14 : List (Nat × Nat) := [(10,0x2aa03901a80bb057017804001e), (23,0xba255407203501740b805702a40bc011), (34,0xba255407f02e81580a804f027007e02f0100078032011), (48,0x554072035015c08402f008003c011), (49,0x554072035016e0ae02f008003c011), (331,0x32f83f41c20b0), (335,0x8002e015a0a0), (336,0x8002f01520a0), (337,0x5d82e014009f), (338,0x578244118088), (341,0x32f83f41c20a0), (346,0x31b02c405c028), (353,0x7e83e819a09d), (354,0x708330190091), (361,0xe505c02c01520a6), (364,0x5b02b8152085), (365,0x7603a015e091), (370,0x2000e106f033414009d), (372,0x8003fc1f80f807203781ac0cc05f02d81600ac), (387,0x1c80e106a02bc152084), (401,0xe106f035019209d), (402,0x4001c80e106a02bc15a084), (403,0x7e83d01b80ad), (407,0x7e83e41d20bb), (412,0x1fa0e5070035019809c), (413,0xfd07c839019a0bb), (414,0x4001dc0ec06a02c0122084), (415,0x8003b81ca0d0), (416,0x3e41c80e106f0350140084), (418,0xfd07c83901b60cd), (422,0x3e41a80a9), (428,0x72038415e09f), (429,0x8003b01a00af), (430,0x7e82f81700b0), (431,0x770394160091), (433,0xfd07c83b81a00b0), (434,0x7703a81d00e406803301600ac), (435,0x76b07d03980f2075), (436,0x3b81ce0d006602c01580a9), (437,0x1d40e405b82c01520a4), (438,0x39f84040fc07c), (440,0x7f827c122060), (444,0xe406682bc15a0a004f0274128084), (446,0x1c80d40548280122084), (448,0x54828013a091), (449,0x54828013a091), (451,0xad050026412208e), (453,0x2000ff07403401600ad), (454,0x7c838413e09d), (457,0x19741a2060), (458,0x2000e4068033415e0a9), (459,0x2000ff07203781760b7), (469,0x1fa0ee072035015a084), (473,0x3f41f20ee07403901a00b7), (475,0x6b032e82bc15209f), (478,0x5b82bc15a09f), (479,0x3fc1ca0af), (481,0x7202ec15e084), (482,0xff07203781a80bb), (483,0x6b032e83841bc09d), (484,0xe405d82bc15a0a9), (485,0xf907082bc15a011), (487,0x80035015a084), (492,0xfd05802b414808c), (495,0x3901a80bb05682a4132084), (496,0xfd07203841a809d), (497,0x1fa0e40708350160084), (498,0x2000fd066828013a08c), (499,0x1ca0c80548260120084), (500,0x1f20ee0708350160084), (501,0x4001fa0f90740390132084), (503,0x5d82bc15209f), (506,0xd6065d07702f814009f), (507,0x32e8344098048), (509,0x3f41c80d404f8274132084), (510,0x31a04001a80d00570240108031), (511,0x5fa2e884001a80d004200c405e011), (512,0x65f07e83e413a099), (513,0x8003f41f20e406c035016e084), (515,0x2000fd07203841600a9), (517,0x2fd04001fa0e407082c0058028), (518,0x65f07202f814009f), (519,0x32f838416007c), (520,0xfd07c83901bc0d406802ec11c084), (522,0xe405f02bc15a084), (523,0x32f838414007c), (524,0x1c80d405f028013e084), (526,0xe406a02b4140091), (528,0x1ac41c20d405001fc0fa079032015009203c01800a4048011), (529,0xd6065d05b82b4152099), (532,0x7e83e41c80d4068026411c084), (533,0x3f41f20ee07203401760b7), (540,0x1fe0f90720350160084), (549,0x5550588260058018), (551,0x555058827805001e), (552,0x7082b813202c), (553,0x5f9072038415c099), (554,0x38415e099), (558,0x1dac2fc10104201b805e01f), (559,0x5d82e016e0a0), (560,0x1c80d40500264122084), (573,0x73f08083f81c00b603f018007c03b01b80c005e00e), (574,0x65d0bf04041c008403f81b80c003e), (575,0x4041c80e006a02ec1520a004f0274132084), (576,0x10007f83f01ea0e4070035014009e04e8264120084), (578,0xcba17e09604a01fa0e407003501740ac054028013a09904201fc0c003e01800bc05a011), (579,0x7203801a80ba04f018007e02f), (581,0x55407203801a80ae050027c13208403000c005e01c), (583,0x2ec13e099), (584,0x18d8bf20f407403901a80be05d82dc1600ae0560284132084), (585,0x7203501600af05682a4132084), (586,0x3b59ac0cba5f908082e816c06e), (589,0x1f00f407203801a80bc05902bc1580a004f0274132084), (592,0x3901980b60578264122084), (595,0x2000e1057026410a031), (596,0x31b17441a80cc06402b8062011), (597,0xbf20e106802c015e0ad04c021403e011), (598,0xba20ac05400c405e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f80e5801be1c82006f866c801be00de00758179801d605ee0075817d801d612ee0075803a8043e05fe010f85b18043e02ce010f819a8043e018204488037c0bbc00df031b0037c0c7400df04a50037c01dc0ebd00258030800960f4e0025800a80096001a002581768009600020025871c80096119a002580be800961a42002580a8800960396002580df800960fce002586f2800960f52002580b38009602b6002580b18009600b2002584a9800961dde002580a78009600de002580d780096063e002580d880096032e0025817b8009605f6002584bc80096136a002584e88009605fe002587788009607aa0025818880096150a002583ac800961112002581d78009607a6002580a980096004a010f85f9810ca00df00010037c233400df0de50037c058c00df07e70037c06fc00df07a90037c3bbc00df014f0037c072c00df09530037c056c00df01670037c0ab400df00610037c005400df01570037c003400df02ed0037c0bc400df02f50037c0be400df02fd0037c38e400df017d0037c348400df01510037c390400df00750037c043c00df029b0037c0a7400df08f90037c0e2400df03310037c01bc02ab02bd00aac0f6c0769010f87208043e0002010f871c8043e001a010f81768043e05e2010f817a8043e05f2010f817e8043e002a010f80308043e1bca010f80b38043e02b6010f80b18043e119a010f83f38043e037e010f83d48043e1dde010f80a78043e00ea010f80e58043e12a6010f802c8043e055a010f845c8043e0f4e010f80be8043e1a42010f80a88043e044e010f87788043e07aa010f86728043e1112010f84438043e00de03d2803ac20fc00eb02fb003ac25dc00eb09d1003ac0bfc00eb0b63003ac0cd400eb0471003ac112400eb0303003ac027400eb03ad003ac01c400eb044d003ac11640359006f841f801be1152006f8176801be05e2006f817b801be05e6006f8177801be0636006f818e801be094a006f8037801d6013a007583f6801d6075a0075803882ef200df02f50037c0be400df02fd0037c0c0c00df01bd0037c112400df09cd0037c203c00df0d49018740186002a006180068018605da006180008018602fa00618690801860396006187208018600c2006f870d801be00de0075821e801d608860075818f801d605ee0075817d801d612f2007584da801d613a20075817f801d6079e0075819a801d61c2200758711801d6089200758018801d6190a03028037c20f400df01570037c0bb400df02f10037c0bd400df01510037c375c00df006f003ac0f3c00eb029b003ac25e400eb0965003ac298c00eb03ed003ac0fcc00eb02f7003ac0cd400eb0471003ac2b5400eb02f3003ac31c40635006f8256801be00da006f817b801be18ae006f80188324200db083d0036c0bb400db02f30036c0c8400db031d0036c0c6c00db05230036c014c097d0061800a80186001a00618176801860002006184668018602fa00618690801860396006180df801861c8200618113801860fce006186f2801860f52006180b1801861dde006180a78018600da006184bc8018611f20061817b8018600c2031e8036c000400db08cd0036c379400db01630036c1f9c00db01bf0036c1ea400db0eef0036c053c00db01cb0036c254c00db00590036c056c00db01670036c0ab400db08b90036c1e9c00db08a90036c005400db000d0036c0bb400db017d0036c348400db01510036c390400db02270036c3bc400db03d50036c339400db08890036c05bc00db08870036c0f4c00db00610036c10f400db031f0036c0c7400db031b0036c151c00db02f70036c0bec00db09770036c315c00db094d0036c0bfc00db001f0036c017c00db03350036c11c400db01010036c0c4c00db0277039d4018602c6006180ad8018602ce0061841e8018605da006181788018605ea00618030801b61226006d8018801b61766006d8031801b618b2006d817b80bca00c709130031c01c400c700530031c20f400c701570031c0c6c00c702810031c000c00c704f50031c211400c70ad905ac4018602c6006180ad8018602ce006181768018605e20061817a8018605f20061804e8018606060061822480186066a006184b9801861ce2030c800ac0034002b02ed000ac0004002b017d000ac3484002b0151000ac072c002b00150030c044400c300610031c018c00db061b0036c386c00db006d0037c046c00df09790037c0bdc00df0e4b018f401b60002006d80e5801b61c36006d871c801b60686006d8088801b61c82006d8231801b60356006d80d0801b60346006d80ce801b6034e006d80cf801b60fda006d8725801b61332006d84bb801b613a2006d84a6801b6128605e88031c018400c700010031c072c00c700150031c044400c7000d0031c0bb400c702f10031c0bd400c70e390031c233400c7017d0031c348400c701510031c06fc00c70e410031c22e400c707e70031c018c00db01430036c25e400db09650036c298c00db02f70036c0c6400db03350036c11c400db02f30036c0c7c00db04490036c0bbc00db03030036c128c00db00930036c1ed400db07bd0036c0e3c00db03610036c224c00db07e10036c254c00db01750036c18b400db02af0036c059c00db01630036c17e400db065f0036c2d6c00db031b0036c053c00db006d0037c0a040741006380308018e0002006380e58018e002a006380888018e001a006381768018e05e20063817a8018e1c72006380be8018e1a42006380a88018e037e006387208018e044e0063866c8018e0522006386fb8018e0322006380d58018e0946006380d08018e0346006380ce8018e034e006380cf8018e0986006383f68018e198a006381778018e05020063830a8018e00ee006387378018e120a006381798018e066a006382398018e05ee006384bb8018e13a2006384dc8018e065a006380398018e008e03b88030c000400c301cb0030c005400c301110030c003400c302ed0030c018c00c300610037c25e400df02f70037c392c063d) (ReplayFast.packedGroup 3 0x6580be801961a420065800a801961c720065803080196004a006581a1801960032006580e5801961c36006583d380196001a006581768019605e20065817a8019605f20065817e801961c82006586eb80196107e0065829180196006a006580198019600ca006f8038801be01da006f8590801be00de007580ad801d6079e0075844d801d612f200758531801d602c20075817b801d616c60075823580ea200df083f0037c003400df02ed0037c0bc400df02f50037c0be400df02fd0037c390400df006f003ac25e400eb0a63003ac0bdc00eb0b63003ac0bcc00eb031b003ac13440639006f8006801be05da006f8178801be05ea006f817c801be05fa006f8000801be1c72006f80be801be1a42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0012c0bb4004b00010012c38e4004b017d0012c3484004b01cb0012c3904004b00610012c009400cb0e1b0032c019400df01af0037c0c7c00df01b50037c0bdc00df002b0037c0bec00df09790037c274400df0c910037c0bfc00df0cd90037c0f3c00df00350037c00cc00df01970037c06c400df07590037c325400df01670207401960002) (ReplayFast.packedGroup 0 0x12c0054004b))))
def a15 : List (Nat × Nat) := [(10,0x15501c80d4057017804001e), (18,0x15501c80d405d82b80bc020), (49,0xd625fa2e882b015005e01f00c005e02000f806402c011), (54,0x18d8ba20b605602a00bc02f010007c032011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7000bc2594002f0a57027440056119a001580e580056037e001581b080056071e00158113800560f5a001580b18005605220015820380056069a0015859480056048200158097800560542001581bd8005610520015815e80dd2001b00010006c38e4001b017d0006c3484001b01510006c072c001b0e410006c0034002b02ed000ac0bc4002b02f5000ac0054002f01dd000bc0d64002f00a9000bc005c004b00250028c38fc00a300630028c018400a302f70028c0c6400a302f30028c0bbc00a3031b0028c014400a70d590029c355400a705f90029c129400a701430029c1f9c00a707e90029c2df400a708810029c00d400a700330029c0c7400a704750380401460002005180be801461a42005180a880146002a00518012801461c82005180e5801461c72005180068014605da0051805480146002e005181ac801461c7e005180318014600c20051817b8014605e600518178801460632005180df80146044e005180ee801460306005180c08014600a20053825580c9200a3031b0028c000c00a3083d0028c0a0400a302ed0028c0bc400a302f50028c0be400a302fd0028c0c7400a305470028c384400a303bb0028c14d400a300510029c014c00cb08170032c003c1675006380ee8018e05e20063817a8018e0f5a006381488018e13920063853f8018e0216006384bc8018e12ca006385318018e02ba0063817b8018e1aaa0063819a8018e08e2006381908018e08920063826a8018e0032006384d28018e019a03028012c3904004b00010012c05f4004b0d210012c0034004b00150012c005c004b01bf0012c072c004b02270012c0774004b01830012c02a4004b035b0012c0594004b02ed0012c0bc4004b02f50012c22a4004b07a70012c0f0c004b07ab0012c21fc004b0ccf0012c3794004b0abf0012c050c004b09790012c23e4004b08fb0012c2594004b02490012c170c004b02b30012c2a14004b02f70012c2bdc004b03510012c0cd4004b03110012c0d3c004b0cbb0012c05fc004b04490012c106c004b00190012c2c9c004b03030012c0c14004b04330012c0eb4004b085b0012c035c004b00cb0012c03b405ad001781ac8005e05da0017871c8005e02a20017800b80096004a006380308018e05ee006380178018e05e6006381778128a00c301cb0030c0d6400c30e3f0030c077400c309790030c0a5400c302970030c0c9400c300b90030c0f5400c30cd10030c046400c303d30030c268c00c3061b0030c214c00c30833015b400be05da002f8012800be0396002f81ac800be1c7e002f80df800be044e002f80ee800be0306002f80c0800be06b6002f80b2800be05e2002f817a800be05ee002f818c800be05e6002f8177800be0636002f824e800be0502002f8001800be050e002f8013800be0f3a002f8192800be0796002f8099800be1976002f84b2800be066a002f81a3800be0892002f82c6800be18da03028013c0c6c004f031d0013c151c004f0e110013c0044004f06fb0013c21640a69002580e58009606b20025871f80096037e002581138009603ba002580c18009605e20025817a80096049a0025814880096080e002581ca8009614fe002580978009612f2002584b28009611c20025817b8009606320025819a80096050e0025819080096068e00258224800960b1a0025863680c0a002f01bf000bc072c002f035b000bc0614002f0227000bc0774002f0183000bc02a4002f0359000bc0594002f02f1000bc0bd4002f08a9000bc1e9c002f03c3000bc1eac002f087f000bc333c002f0de5000bc2afc002f0979000bc23e4002f08fb000bc2594002f0a63000bc0924002f02b3000bc170c002f02f7000bc2bdc002f0335000bc11c4002f0311000bc0d44002f034f000bc32ec002f0347000bc1124002f0313000bc0b24002f041b000bc1634002f0303000bc0c2c002f036f000bc10cc002f00cb000bc2a3c002f00d7000bc21dc002f0161000bc102405ad001580068005605da00158000800561c72001580be800561a42001580a88005603960015872080056002a001780ab8005e004a001780888005e018e0017871f8005e002e00278013800be005e0061821e80186035e006180d980186063e006180d880186032e006181778018605ee00618132801861cee006184e880186006a006180198018608ea07008017c3904005f00010017c0034005f02ed0017c0054005f00250017c005c005f00270017c072c005f01570017c38fc005f00c70017c0444005f02f10017c0bd4005f02f90017c0bf4005f0e390017c05f4005f0d210017c20fc005f002f0030c0bec00c309790030c25dc00c309d10030c324400c302ff0030c2d8c00c300710030c03b400c303350030c11c400c304490030c3b4c00c301670060400be107e002f8176800be05e2002f817b800be0632002f8179800be05de002f818d800be063a002f8252800be00aa002f803b800be0cf2002f83ac81222004f01cb0013c055c004f0e3f0013c0bc4004f02f50013c38e4004f01bf0013c089c004f07ad0013c058c004f02910013c101c004f034d0013c2ca4004f02410013c04bc004f09790013c2594004f0a630013c2d44004f089d0013c0bdc004f03190013c0cd4004f04710013c0c7c004f04490013c26ec004f075b06554005e0002001780e58005e004a001780888005e002a001780068005e02fa001786908005e1c820017800b8009e0f5a002e800bc0bb4002f00c7000bc005c004f043d0013c0c7c004f0e110013c0bdc004f0c570013c00c41921001782568005e002e0027862b8009e00620c90800bc12b4002f083d000bc0bb4002f02f1000bc0bd4002f02f9000bc0bf4002f02f7000bc0c64002f02f3000bc0c74002f0547000bc0184002f00170013c009c00c7032d0031c205c00c708710031c2d8c09950027802a8009e107a002783948009e0b56002780138018e001e006384368101200c304ad0030c20f400c302ed0030c0bc400c302f50030c120c00c300630030c00c41765) (ReplayFast.packedGroup 3 0x25815e800960606002581ba80096013200258110800960e1e002580c08185a002f0159000bc02dc002f0151000bc38e4002f005b000bc0054002f01cb000bc089c002f003d000bc005c004b02f70012c0bec004b09790012c25dc004b00d90012c0bfc004b0cd90012c0f3c004b03350012c11c4004b01c70012c0714004b01c30012c0704004b01cf0012c26ec004b0099049f4005e0012001781768005e05e20017817a8005e02b20017805b8005e0396001780df8005e05e60017818f8005e0642001781778005e0636001783f78005e08d60017803d8005e002e0025819a80096089200258181800960fda0025804c800960d120025849f8009603020025811f80c72002f0159000bc2334002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25817980096063e0025817780096063600258251800960f66002586618009615ce002581518009614ae002581fa800960fc2002583168009605660025814d8009602860025847c8009611f60025853180096066a002582388009609fe002580ad800960296002583fc8009607da002583298009606f6002585b18009608920025818980096063a) (ReplayFast.packedGroup 1 0x25871c80096016e002581a18009605da002581788009605ea0025817c8009605fa002583d380096002a00258466800960396002580df8009606c2002581c780096044e))))
def a16 : List (Nat × Nat) := [(6,0x55407203500bc020), (10,0x1c80e106a02a4140098), (11,0x1fc0e407083501760ae0108078032011), (18,0x6362e883f81c80e106a02ec15c0a004c0078024010), (19,0xbf45d105602a00d00380100074022008), (23,0x32f17441fc0e407083501740af0100078032011), (48,0x32f83901c20d405d02bc150098), (49,0x17e42000fe07203501740af054827012005e01f008003e019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40b06f440076001a001d84b78007605ee001d8179800760002001d80e5800761c82001d85a2800760fb6001d80ac800761316001d8408800761006001d84ac8007602fa001d869080076037e001d8113800760a1a001d84708007605da001d817880076063e001d817a800760fde001d85c58007612c6001d85da80076066a001d8224800760606001d8190800760132001d865c800760bb2001d80b38007600f2001d818d80076030e001d80c180076063a001d8095800760262060e8007c3794001f00590664400360002000d80be800361a42000d80a8800360396000d871c80036001a000f80ac8003e001e001d80ee8007606b2001d808c800760fc2001d84bc800760f56001d817b800761c7e001d81798007605de05388007c0034001f01590007c0004001f0e390007c05f4001f0d210007c0544001f01cb0007c3904001f000f000ec055c003b0039000ec0074005300370014c0bdc005302f30014c0bbc005305390014c38fc005300b70014c00a4068500378006800de0002003780be800de1a4200378007800de00720037801b8011e02a2004780ac8011e002a0047871c8011e0396004787208011e05f6004784bc8011e12ee004784da8011e13a20047820b8011e0f2a0047817f8011e19b2004781e78011e066a004782388011e09fe004780cd8011e0332004780cb8011e032a004780c98011e137607148014c38e4005301570014c15cc005302ed0014c0bc4005302f50014c2334005301cb0014c06fc005301590014c0d84005301750014c0e3c005302f30014c0c7c005302ef0014c375c0053083f0014c14e4005303e10014c336400530ac70014c049c005303c70014c054c005306130014c0cd4005303b10014c1124005300cf0014c0c0c005303050014c16540601000f80008003e0396000f80df8003e119a000f80068003e02b2000f81c78003e02f2000f871c8003e1c82000f80288003e001e0029828c800a605da002980148011e05f6004784bb8011e082e004781558011e0f2a0047817f8011e066a004782248011e0606004783ad8011e060a004785478011e008e0053821d8014e0ae2005382dd8014e01f6005380d08014e1ace040c8023c0034008f01590023c0004008f00290023c1e54008f0e410023c0aac008f02fb0023c0bfc008f03350023c1124008f075b0023c0c0c008f09790023c0464008f01670023c105c008f0e390023c003c008f05190023c0bb4008f02f10023c0bd4008f01cb0023c0144008f01110023c05f4008f0d210023c0544008f00150023c0bcc008f031f0023c0bbc008f0c430023c128c008f0075007c400a600020029871c800a6001e0029828c800a605da00298178800a605ea0029817c800a605fa002980e5800a600a200298088800a602fa00298690800a602a200298006800a602b20029800a800a61c820029817b800a6063200298179800a6063e00298177800a606360029818e800a61c9600298251800a600ee0029802a800a60fce0029803a800a60f7a0029850b800a602860029847c800a611f6002984b2800a614c6002984a9800a612860029844e800a6066a002985b1800a6089200298181800a6060200298049800a601aa002982dc800a6005207408007c0144001f00010007c072c001f01bf0007c2334001f000d0007c0564001f038f0007c05e4001f017d0007c3484001f0e410007c00f4001f00530007c0bb4001f000f0023c0bec008f09790023c25dc008f04170023c0aac008f07950023c0bfc008f0cd90023c0cd4008f04490023c0c0c008f075b0023c0c14008f0a8f0023c011c0183043b0060c15c4018305bb0060c03ec018301c50060c359c0819004780068011e02b2004780008011e001e004783ca8011e1c82004781558011e05f60047817f8011e066a004782248011e0eb6004781818011e12f20047808c8011e02ce004780e58011e19b20047820b8011e00a6004781768011e05e20047817a8011e0222004780be8011e1a42004780a88011e002a0047871c8011e05e60047818f8011e05de004786218011e190e0047803a803e2001f00530007c0bb4001f02f10007c0bd4001f02f90007c0bf4001f00010007c05f4001f0d210007c0034001f00090007c072c001f01110007c0544001f01590007c0054001f0e410007c0bdc001f03190007c0bcc001f031f0007c0bbc001f031b0007c0c74001f0e110007c151c001f07ef0007c392c001f02810007c01d4001f01430007c2594001f0a630007c0cd4001f04710007c2d8c001f04490007c0c0c001f00930007c380c001f05b90007c01cc001f000f0023c0ee4008f00470195401d61c72007580e5801d619b2007586fb8321a00a700010029c072c00a701110029c05f400a70d210029c054400a7000d0029c056400a700150029c233400a701bf0029c0d8400a701750029c0e3c00a701790029c38e400a70e410029c15cc00a705030029c20a400a703e10029c0c8c00a7038d0029c0b9400a70cd90029c2abc00a706210029c269c00a701430029c0bdc00a70053003ac15f400eb0065003ac048400eb03c7003ac2bdc00eb00f9003ac0cd400eb0471003ac111400eb0449003ac0c0c00eb0305003ac1d6c00eb0301003ac01bc00eb0441003ac034c1325006f8224801be0606006f8525801be134e006f817b801be05e6006f85b1801be16b6006f807782cfa00cb07bd04494014e134e0053817b8014e05e20053818f8014e05ea0053818c8014e078e005385258014e066a005385b18014e0892005381818014e060a005382dd80c0200a300010028c05f400a30d210028c054400a3000d0028c056400a300150028c38e400a301cb0028c390400a304630028c016c00a300b70028c0bb400a302f10028c0bd400a302f90028c0bf400a300170028c0d0c00a300250028c0bdc00a309790028c274400a300d90028c105c00a307950028c0f3c00a301190028c068400a3019d0028c331c00a30b8b0028c06a400a3019f0028c059c00a309430028c30841645) (ReplayFast.packedGroup 4 0x318000800c6001a00318007800c600520031800e800c61c820031815c800c601d6003181f8800c61316003180be800c61a42003180a8800c607ae00318454800c60396003185a2800c60fb6003180ac800c60ffa00318403800c604ba00318408800c61006003184ac800c600620037821a800de0cee00378140800de00f600378520800de05ea003784b1800de176a00378525800de16a60037819a800de16c600378224800de1b5e03028018c0004006301cb0018c39040063000d0018c2d14006307db0018c0bb40063050b0018c0564006307fd0018c201c0063025d0018c262c0063017d0018c3484006301bf0018c089c006301630018c101c006302390018c060c0063012b0018c183c006301310018c10dc00630d0b0018c0a2c00630031001bc0cd4006f0449001bc0c0c006f0305001bc0c04006f075b001bc317c006f09d90578400c6102200318401800c602a2003184b1800c6169e00318524800c615e20031813e81aca0053000d0014c200c005308110014c0004005307fd0014c201c0053025d0014c007400530b510014c3904005300eb0014c25bc005302f70014c0bcc005301cb0014c2d14005301590014c2b34005309590014c05f400530d210014c0bc40053031f0014c0c84005302f50014c375c005305230014c258c00530bb50014c292c00530b530014c00c4005300710014c03b4005303350014c11c400530b630014c365c005305850014c2bfc005304490014c059c0053))
def a17 : List (Nat × Nat) := [(6,0x2aa03901a805e), (7,0x7083541760b7), (14,0x15501c80b6057017803c011), (20,0x17e4aa80e405b02b80bc011), (24,0x15501c80bb057017805e011), (50,0x10005e02dc14009f), (55,0x3ab1c0cd5e65d2aa03f81980c805602a010007d01f00c005e004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31874e800c6086e00318685800c6002200318145800c60dde00318102800c612e200318232800c60f1a00318480800c60dfe09268014c23e4005308fb0014c36b4159d002380008008e10d6002380bd8008e078a002380068008e05ea002381788008e1aa6002381768008e013e002382868008e091e0023828a8008e085a002380c78008e03e2002381058008e003a002382178008e04fa002383d38008e15d2002380fa8008e0042002381818008e089200238011800a6009a002980a6800a604ca0029842b800a611ae0029874e800a6086a0029833b800a60b0200298266800a608de002982a4800a6029e00298016800a6009e0029854f800a60a7a0029813a81ae20047014d0011c0994004702ed0011c10dc00470d0b0011c0f340047028b0011c2c0c00470bb90011c1e3400470b3d0011c00b4004706eb04934008604fa002180a68008605da002180008008610d60021842e8008610ae002180bd80086013200218427800860bb20021821a80086138a0021874e8008611ae0021821b800861a160204800ec082c003b01f5000ec1ecc003b03c5000ec3634003b0005000ec08c406e5000d817c800361b86000d817e8003608ce000d81948003612d6000d818b800361216000d818181122000302270000c3904000300010006c05f4001b01bf0006c072c001b0d210006c0544001b000d000ec2b34003b0803000ec2044003b098b000ec2d14003b07db000ec0074004301dd0010c0d6c004303c30010c02e4004301830010c0614004300570010c03ac00430d810010c0604004302f90010c258c00430a4b0010c0cd4004304490010c0c0c004303010010c0c140043075b0010c2ac400430a8f0010c0a6400430ce30010c0a0c004305ef0010c14c4004300fb0010c0324004306cf0010c0fe40043059b01bf40076001a001d84b78007605ee001d81798007605de001d8000800760396001d872080076168a001d83ed8007602b2001d83fe80076100e001d812e800761316001d8408800761006001d84ac8007602e2001d80be800761a42001d800e8008611e20021828c80086113a0021825180086197e002181768008605e20021817a8008612c60021852580086066a002185b18008608920021818180086013a002180108008e00ae002386aa8008e0632002386558008e0602002383f38008e178e002383ad8008e01b6002380768008e08ae002380c480b5a004300010010c0034004307fd0010c201c0043025d0010c0074004308f10010c25bc004302f70010c0bcc004302ef0010c262c004304a30010c3904004305190010c0bb4004302f10010c0bd4004309630010c0cd4004304490010c0c0c0043009d0010c2564004308030010c204400430a4b0010c2d8c00430cbf0010c072c00430b450010c056400430acd0010c05c40043017d0010c3484004307a70010c003c004300eb0010c0d0c004303050010c148c00430be10010c032c004300ed0010c1d6c004302d70010c062c141d001d8000800760396001d872080076001a001d85a2800760fb6001d80ac800760ffa001d84038007604ba001d84c5800761022001d84018007602fa001d86908007602a2001d80df80076044e001d801080076003a002385a88008e0052002381768008e0a1600238011800c6085a00318018800ce02d2003383d6800ce0fce0033833b82902004700570011c25bc004702f50011c0c64004709630011c0a1c004700230019c0cd4006704490019c0c0c006703010019c0254006709df0019c0354006700350019c022c006700890019c09ac0d61003180e5800c6168a003183ed800c605da00318285800c6100600318408800c60ffa00318403800c604ba003185a8800c613160031815d800c607ba0031802b800c6037e00318467800c60fc6003183f2800c602b2003180b8800c602fa00318690800c600620033819a800ce089200338181800ce06020033804e800ce0fda00338019800de0862003785e3800de0bca0037806a800de01da003783ad800de05ae003780c48115a006702ed0019c142c006703010019c0a3c006703030019c1fb40067009d0019c2044006708030019c2b3400670b530019c2cd400670c130019c03b4006704350019c09cc1bd100318408800c6100600318566800c612c600318524800c60862003186cf800c6004600318244800c6006a00318045800c60b2e003181a4800c60d6200318184800c602920031819b800c602c203848014c015c0053096f0014c0bdc005302f30014c2044005308030014c2b34005309590014c05c4005302f10014c0c7c005300c70014c0bd4005303190014c258c00530bb50014c292c00530b530014c2f1c005303350014c2d8c00530da10014c03b4005304490014c059c0053007b0014c01e400530de90014c061c005301830014c09cc0053024b0014c04c40849001d872080076001a001d80108007600ae001d84b78007605ee001d8179800760002001d80e580076168a001d83ed8007602b2001d84c5800761022001d84018007612b2001d80df80076044e001d82868007611c2001d800e800a605da00298178800a6063e0029817a800a60632002983f7800a61716002984b1800a6176a00298525800a6066a00298238800a60626002981a3800a6089200298181800a6060200298024800a60bae0029818e800a602b60029811f800a6030e002980c2800a6026200298307800a6049600298185800a6046e002982c6800a60eb60029802e800a608260029818d800a601be054c8010c0004004301cb0010c39040043000d0010c2d14004307db0010c0564004308110010c200c0043017d0010c34840043000f0010c03ac0043001d0010c00a4004302ed0010c142c004302650010c00c40043058f0010c10b40043027d0010c0bd4004309630010c2d4c004303350010c1124004303030010c0c140043009b0010c3134004309fb0010c032c004307090010c00d4004300330010c021400430bbf0010c177400430021001bc123409c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31870d800c6085e00318061800c61452003180ad800c6079e003180b08226a004700010011c05ec004703c50011c0034004702f50011c10b4004702f10011c053400470d530011c0bb40047050d0011c1ecc004700210011c360c0047048f0011c1e9c004708b90011c1f9c004707d30011c056c004701630011c39e400470dad006e40086029a002180008008602f6002181e280086001a0021817a80086085a002186a98008605e20021817680086013e0021828680086091e0021828a8008604ca002183d38008615d2002184358008610ba0021842b80086031e002180fa80086003a002182178008604fa002180108008e0606002382248008e00520023846b8008e0046003182ec800c6086a) (ReplayFast.packedGroup 2 0x4702070011c35fc004707b90555400860002002180bd80086078a002180068008605ea002182168008605e200218176800861aa60021828680086091e0021828a800860f660021804f800860f4e002184358008610ba002180a6800860042002386c18008e1772002380358008e0046))))
def a18 : List (Nat × Nat) := [(0,0x15501c805e), (6,0x32e83f81c005f), (14,0x4041c80de06a02ec16e09f), (16,0x2aa03901c00d405d82b8040011), (17,0x6a02ec13e091), (20,0xfe07002140fc05f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b0010c059c0043015b0010c058c004302110010c10dc00430c650010c10d4004300930010c099c0043005f0010c00a41d25001f80a88007e0c92001f80008007e001a001f817a8007e05e2001f81768007e0a12001f81758007e085a001f80098007e0862001f80a68007e10d6001f842e8007e10ae001f80108007e0b02001f821a8007e0cee001f82a48007e009e001f80358007e0106001f80198007e003e002d80528373a003f0857000fc21ac003f0549000fc007c005b002d0018c0a04006301510018c354c0063000d0018c0bd4006302f10018c0bb40063050d0018c1f9c006307bd0018c239c00630ae50018c1964006302650018c00c40a9d00338000800ce001a0033817a800ce0b0200338178800ce05da00338009800ce1b5a00338078803720063014f0018c21ac006308570018c1704006302870018c099400630d530018c0034006302f50018c0bc4006302ed0018c14340063085d0018c05ec006308d70018c2a7c006301530018c225c0063039b0018c1b6c0063039d0018c14cc00630ca50018c0c24006300ad0018c10dc006301490018c024c006302a70018c088c04a900218000800861aa6002180068008605ea002181788008605da0021828680086085a002180a6800860026002184358008610ba0021842b80086004200318052800c6138a0031874e800c6086e00318685800c609f60031803582512004307ad0010c000400430d530010c0034004302f50010c0bc4004302ed0010c1434004300130010c1ef4004308e70010c008400630dad0018c031400510021817a8008605e200218176800860a16002180a880086085a00218009800860862002180a6800860002002184358008610ae002180bd8008611ae0021874e8008609be0021821b800861a160021800880086124a002185dc800860b7a0021802f8008602a60021869f80086153e0021813880086029e0ab68009c00040027017b0009c089c002708a90009c1e9c002703c50009c00840027017d0009c06fc002701cb0009c38e400270d210009c0544002700130018c0774006303590018c0f0c006307ab0018c21fc00630ccf0018c2afc0063035b0018c37940063010d0018c060c0063029b0018c23b4006309790018c23e4006308fb0018c1f84006302b30018c170c006303510018c1a8c006303f30018c0bdc006301590018c0d3c006302c70018c0bcc0063041b0018c0bbc006306110018c0e44006301750018c00c4006705190019c128c006702ed0019c2d84006702f50178400c6037e003180e5800c603ba003180c1800c60302003180be800c61a4200318435800c6004a00318286800c616c20031851f800c615e2003186a5800c6003e041e8012c21ac004b08570012c151c004b031b0012c38440b95001380108004e02fa001386908004e0002001380bd8004e078a001380128004e00260017801c8005a004b00210012c05f4004b0d210012c0544004b0e390012c0004004b017b0012c0f14004b04630012c1464004b02ed0012c0bc4004b02f50012c2d84004b00250018c128c006301ab0018c0bbc006308630018c219c006302f30018c26dc05ed0025871c800960a32002583da8009601b20025817b80092002700210009c05f400270d210009c38e4002701cb0009c00040027017b0009c0f140027086b0009c2174002708570009c004c006302ed0018c00c40067050d0019c2d84006702f50019c10b400670033001ac386c006b042f001ac10d4006b074502ec400ce05da003380be800ce1a42003380e5800ce037e003383f3800ce1bca003383d4800ce02ce003380ad800ce12a60033821b800ce0a16003386f9837b2006302ed0018c0544006301cb0018c06fc0063086b0018c215c0063017b0018c055c0063025b0018c1ed4006307b30018c027c006304350018c19dc006303610018c1f84006302650018c0a04006301750018c059c0a9d001380008004e02f6001381e28004e05e20013817a8004e16c2001380188004e00260033818f800ce03ee0033817b800ce10c600338433826da002700010009c05ec002703c50009c0bc4002702f50009c2d84002700310009c1434002700210009c05f400270d210009c0544002701cb0009c21ac0027085d0009c215c002700130019c386c00670033001ac0a6c006b0979001ac051c006b03f3001ac0fb4006b02f7001ac2b54006b02f3001ac1764063500338010800ce039600338009800ce1c3600338000800ce02f6003381e2800ce05e20033817a800ce16c200338018800ce0a1a003380be800ce1a42003380df800ce10d60033842e800ce10ae00338113800ce19b2003381e7800ce095a00338019800d6006e00358035800d6006a004780c08011e0306004780238012e0bb2004b86f080832008f01d90023c2e1403c9003785dc800de190601c2801ac1434006b085d001ac013c006b006b001ac18f4006b02f7001ac0bec006b0977001ac26d4006b09d1001ac0bfc006b0a3b001ac28ac03f500338286800ce00ce003380e3800ce013201ce8009c00040027017b0009c0f14002702f10009c0bd400270b610009c00c40027050d0009c0be4002702fd0009c00840027017d0009c3484002701cb0009c06fc002707a70009c21ac0027085d0009c089c002708b90009c1f9c00270de50009c1ea4002701670009c056c002701630009c254c00270eef0009c042400270ce50009c004c006708870019c33040067004b0019c01ac00670c8300e1400c60002003180bd800c6078a00318178800c605ea003185b0800c60042003180be800c61a420031842e800c6044e0031812d800c60f6a0031806c800c602760031805b800c605ee00318047800c60142031e8010c00040043017b0010c0f140043086b0010c089c00430d530010c0034004302f50010c0bc4004302ed0010c14340043048f0010c1ecc004305150010c008c004305190010c0454004300210018c2cbc006303ef0018c0774006307c10018c0b8c0063057d0018c05741db9) (ReplayFast.packedGroup 3 0x21841680ada003f014d000fc004c003f0001000fc21ac003f085d000fc215c003f017b000fc1924003f0d53000fc0034003f02f5000fc10c4003f02f1000fc10b4003f02ed000fc1424003f050d000fc0084003f001f0016c3484005b05150016c24ac005b0dad0016c1f3c005b09c70016c32a4005b08d70016c3a44005b016d0016c10bc005b02690016c00b400630e9d0018c1604006304350018c136400630cb10018c11e4006303330018c0514006302a90018c1da40c71002d817a800b605e2002d8176800b6085a002d8218800b6029a002d821b800b61a16002d827d800b60bce002d8035800b602a6002d8560824520043000d0010c0bd4004302f10010c0bb40043042d0010c10c40043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x318113800c602d6003185d8800c61c3600318009800c60222003180c1800c61c2a003180c0800c602da00318012800c605e60031821e800c605ee0031821d800c6095a003186118383a005b08f90016c23ec005b09650016c2bdc005b08c70233400860f8e00218457800861b56002181e9800861c2a0021846d800860832002181ea800861062) (ReplayFast.packedGroup 0 0xc6046200318000800c602f6))))
def a19 : List (Nat × Nat) := [(9,0x2aa03901a80bb), (11,0xfe07203841a80bb0570084032011), (15,0x2aa03f81c80e006a02b8040011), (16,0x7f83901a80b2052027c130084), (18,0x5fa2e882b015006802f8080032011), (22,0x32e838010a05f), (24,0x1744aa80ff07203501600ae0420080032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151001cc00c400730039001dc38ec007700450286400e600320039800f800e6004a00398004800e602fa00398690800e6007a003980a8800e60396003980a6800e6002600398000800e60072003b871f800ee0a72003b80e7800ee05de003b8431800ee10ce003b8179800ee136e02f6801cc00040073017b001cc00640073014d001cc007c00730025001cc002400730013001cc072c00730111001cc05f400730d21001cc054400730031001cc056400730037001cc011c007302f5001cc0bc40073042d001cc362c007302ed001cc013402410025801d8009600720d208004c0004001300130004c00940013016b0004c05ec001302270004c2ec400130e1b0004c00b4001301110004c00640013001f0004c215c0013050d0004c0bb4001300090021c34840087085f0021c21a4008709b70021c0bdc00870e4b018f400260086000980048012e03fa004b80ef8012e03d6004b80fc8012e0b4a01f28012c0064004b001f0012c0564004b014d0012c004c004b00010012c21ac004b085d0012c215c004b0d530012c0034004b02f50012c10c4004b02f10012c10b4004b02ed0012c1434004b00250025c15fc009704350025c0134009701210025c02940097042f0025c136400970d310025c063c009701f50025c07c40097020b0025c05cc00970cb10025c2434009702690025c09ec009705f70025c012c00a3048b0028c01cc00a300870028c037c00a3071f0028c348400a3047b0028c19dc00a3064b0028c1b5c00a30d2b0028c038c00a302750028c09e400a302590028c06140781004d80ac801360fce004d8654801360f7a004d8281801361052022a8012c0004004b0d530012c0034004b02f50012c0bc4004b02ed0012c1434004b00190012c007c004b00130012c058c004b004b0012c3484004b00250026c03c41d39004b86d683b3a004b014d0012c0034004b02f50012c0bc4004b042d0012c342c004b01630012c0bb4004b085d0012c215c004b01510012c010c004b013d0012c1c7c004b09c50012c386c004b00a50012c3a54004b0eb10012c218c004b08670012c37f4004b09910012c0c04004b0449018b400660026001980008006602f60019800c8009602fa002580e5800961c72002586908009602220025828c8009602a2002581768009600620025871d8009605e20025817a8009616c20025802380096006e00258251800960356002581778009610c6002584338009605e6002584db80bda00330013000cc00040033017b000cc089c00330025000cc012c0033016b000cc2ec400330111000cc01340033083b000cc2c4c003302f5000cc0294003302f1000cc10b40033042f000cc10d400330437000cc09ec00330077000cc2d5c003300190690401360002004d800980136004a004d802580136005a004d80b5801360222004d80bd80136044e004d85d8801360a1a004d817680136009a005181038014600a20053842f8014e10d2005384db8014e05ee0053872580c7a00a3050d0028c119c00a30e0f00f9401361b4a01a48016c05ac005b01110016c268c005b017b0016c089c005b0bb10016c186c005b085d0016c215c005b07c70016c0084005b03570016c00b4009b01890026c0bd4009b04310026c0294009b02f10026c10b4009b042f0026c1364009b04350026c10dc009b02690026c09ec009b007702fb4012e004a004b86a98012e001a004b817a8012e05e2004b81768012e0a32004b82868012e040e004b80f08012e0f72004b85408012e020a004b820e8012e135e004b853d8012e028a004b80a4815ba004b015f0012c058c004b0e210012c354c004b000d0012c0bd4004b02f10012c0bb4004b0d350012c1464004b07b902864007e0026001f80008007e02f6001f81138007e029a001f800f8009602fa002580e5800961a42002580888009602a20025801880096004a004b85d88012e1c76004b80228012e1c7e004b82868012e0a16004b84308012e10ca004b84db8012e1c7a0e288022c072c008b01bf0022c089c008b07c70022c1ed4008b0b730022c00dc008b03570022c26fc008b08fb0329400960002002580bd80096029a0025800f800960026002580e5800960222002580be800961a42002580a8800960062002580df8009610d6002581138009600960025871f80096004a004585b08011605ea0045821880116042200458048810b2004b086b0012c2174004b050d0012c0114004b02ef0012c0094009b031b0026c0c74009b0e110026c1274009b01810026c2ddc009b028b0026c0044009b01d30026c017c009b0185026d401160a1a0045817980116087a0045817b8011608760045825680116008a004d8611837e2009700010025c05ec0097014d0025c007c009700130025c072c009701110025c05f400970d210025c0544009700310025c21ac009700370025c011c009702f50025c00d4009702f10025c0bb4012d0047847d8011e11f2004784b28011e15ee0047819a8011e14760047818181122006f0df7001bc186c0235003180e5800c6037e00318113800c602c600318148800c6080e0031800a800c604820031811c800c605360031814e800c611f6003183da800c606d2003181a7800c6071200318166800c6103200318170800c6057a0031815f80b7a003f0013000fc0004003f086b000fc05ec003f0227000fc007c0063016b0018c2ec4006301110018c386c0063061b0018c268c006300350018c2c4c0063002d0018c00c4006f0d21001bc217c006f0869001bc26dc006f02f7001bc0084006f050d001bc0bb4006f0e4b018f400861ae60020801ac02940421003180a8800c60002003180bd800c6044e0031800f800c602d6003185d8800c61c3600318009800c60222003184d1800c60c3600318435800c6162600318016800c6004200318286800c60062003580b3800d60066003580f9800d603de003580f6800d603c60035810c800d618a600358439800d605da003584638387200670e4b0019c385c006709b50019c231c08cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x303001cc02e400730449001cc23b400730335001cc350412fd002580bd80096003e0025800c800960396002581ac800961c7e0025822a8009603ba002581838009614fe0025802383602003f01dd000fc089c003f016b000fc2ec4003f07c9000fc2eac003f0e21000fc0d5c003f0e15000fc0a6c003f029d000fc1544003f036f000fc0b74003f02d1000fc1fdc003f060f000fc0d2c003f02c701c54006603ba001986a980066001a0019817a8006605e200198176800660a1a001987608006611da0019847c8006611f6001986d68006600520019857e8242a001300130004c00040013017b0004c00640013014d0004c007c001300250004c00240073017d001cc072c00730d21001cc04440073) (ReplayFast.packedGroup 2 0x980008002602f6000980098002600120025800f800960032002580be8009603960025871c8009608aa002581ac800961a420025871f80096004a002f8030800be05ee002f8179800be05de002f801c800be0a1a002f8251800be0a72002e801cc20e400730b61001cc355c0073))))
def a20 : List (Nat × Nat) := [(4,0x15501c80d4), (12,0x1fc0e4070035015e05f), (15,0x1fe0e406f03501740af), (16,0x3fc1c80d4059029013e084), (22,0xff07203801a80ba05702a013e05f), (24,0xe407083781a80ae05602a4130090), (25,0x2e884001c80e006a02e816c0ac054017c06002f), (26,0xcb855405d02d815c0ac0540140040011), (27,0x7203841a80ba054027c130084), (38,0xba00d405b827c042011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d83f6800f608b6003d8144800f601aa003d83f7800f605f6003d8079800f605ee003d833a800f605e6003d8176800f605de003d8178800f605ea003d857c800f613ba003d84b2800f60642003d874e800f60f7a003d82af800f611ce003d82eb81c72005f020b0017c07d4005f08850017c0004005f07a70017c123c005f0ae70017c0074005f003b0017c00f4005f002f0022c144c008b05110022c37fc008b07830022c158c008b0de30022c0c04008b090f0022c02ec1141002f8000800be091e002f83d3800be110a002f8573800be003a002f80fa800be0076002f801e800be1096002f8105800be03e2002f80c7800be02ae002f80a6800be005e004580228011e05da004781788011e05ea0047817c8011e05fa0047877b8011e01ee004780688011e0086004783f78011e008e004b84bc8012e11f2004b847d8012e0282004b84b28012e14c6004b817b8012e15ee004b85658012e00d2004b83b680c82008f02ed0023c0bc4008f02f50023c0be4008f02fd0023c082c008f01f50023c055c008f0a570023c397c008f09690023c25ac008f0e590023c2d8c008f0e510023c02641cd5004584258011603e2004580c780116029a0045804f8011600120045817a8011605e200458216801160afe0045821a801160cee004583f7801161dca0045805981522005f084b0017c082c005f01f10017c063c005f014d0017c00bc008b02ed0022c0bc4008b02f50022c0be4008b02fd0022c3bdc008b00b30022c0344008b00430022c1fbc008b04ad0022c0e94008b00030022c15ac008b07850022c3af4084d004381058010e03e2004383c48010e092e0043824c8010e08860043823480c12007b020b001ec07c4007b018f001ec119c007b049f001ec143c007b0517001ec1584007b077f001ec0bfc007b02fb001ec0bdc007b02f3001ec0bbc007b071d001ec11dc007b090f001ec03bc1401003b83d9800ee091e003b8442800ee044e003b84e2800ee1d3a003b8118800ee11ae003b801d800f61012003d8724800f61032003d8333800f6153e003d8083800f60a0a003d83f881842007707ad001dc1e9c007708a9001dc089c00770887001dc04bc00770369001dc0d94007701cd001dc135c007702cf001dc0b2c007702b10092400be03e2002f80c7800be013e002f8004800be05ea002f8178800be0476042c8004c18cc0013020b0004c07c40013018f0004c0be4001302fd0004c18c4001303050004c313c0601000180008002602f600098004800be02e2002f84ac800be159a002f8401800be1022002f801c800be0026002f8017800ee1c56003b80ee800ee14a20e2c801cc06fc007301cb0467400be0012002f8408800be1006002f84ac800be02e2002f8000800be0026002f80b5800be0072002f83e3800be007e002f8017800ee0076003d828c800f611d6003d8176800f612c6003d817a80bc2005f00010017c0024005f01710017c2564005f08030017c2044005f00130017c05ac005f00390017c1f1c005f003f0017c2b34005f08d70017c21ac005f08570017c05ec005f002f001ec0564007b07e1001ec0d4c007b0167001ec056c007b0163001ec054c007b09a1001ec34f40079003f8103800fe0f7207e08017c0004005f00090017c05c4005f09590017c200c005f08110017c004c005f016b0017c089c005f017b0017c00e4005f07c70017c0d54005f002f001fc2c44007f0801001fc1ff4007f0acd001fc0aec007f086b001fc0534007f0043001fc23ac007f0963001fc0bd4007f02f1001fc10b4007f02ed001fc360c007f003f0022c34f4008b05150022c38d4008b015b0719400fe0012003f84b1800fe05ea003f8178800fe05da003f83e3800fe02d6003f80b1800fe007e0045849581f820087014d0021c0004008700090021c05c4008709590021c200c008708110021c004c0087016b0021c089c0087017b0021c00e4008707c70021c0d540087002f0021c2c44008708010021c1ff4008702bb0021c21ac008704670021c348400870a670021c0544008702f50021c0bc40087042d0021c0bb400870d830021c00fc00870e350021c056c1c65003f80a6800fe0f8e003f8004800fe159a003f846b800fe02d6003f8000800fe02f6003f83d6800fe02c6003f8473800fe1c6209b08017c0024005f0acd0017c0004005f00390017c235c005f01710017c2564005f08030017c2044005f00130017c05ac005f086b0017c215c005f017b0017c089c005f07a70017c0e5c005f07c50017c1aec005f048f0017c2b9c005f002f001fc0564007f07e1001fc0d4c007f0167001fc056c007f0207001fc054c007f003d001fc00ec007f089d001fc00fc129d003d84b7800f605ee003d8179800f605de003d8281800f61b52003d818e800f61a42003d82de823da005f07a70017c05ec005f00390017c2b9c005f048f0017c05c4005f09590017c200c005f08110017c004c005f00250017c29b4005f0b110017c21ac005f002f001ec00ec007b08eb001ec2404007b0963001ec1124007b02f5001ec0c14007b0301001ec0bc4007b042f001ec040c007b02ed001ec10d4007b009f001ec1454007b0c29001ec028c0d5d003b8408800ee1006003b81b8800ee0376003b8406806e200730171001cc256400730b11001cc204400730803001cc28cc007301ff001cc20340401002f80b8800be12b2002f8401800be1022002f8009800be004a002f80bd800be14da002f83d3800be1622002f8435800be10ae002f8247800be15ce002f8017800e611d600398480800e612c600398224800e605ea00398182800e6060200398178800e6085e00398081800e605da0039821a800e6013e0039828a800e618520039805181aba005f014d0017c2564005f03290017c2044005f08030017c3484005f08c10017c0c5c005f0a670017c23dc005f03470017c0bd4005f02650017c19f4005f02f10017c1604005f04d30017c10d4005f05d505ba400960f5a002580b1838620027090b0009c26f4159d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53002ac25e400ab08f9002ac23ec00ab0141002ac0c6400ab009305654014e0fde005384258014e031e005380f88014e04160053817a8014e05f20053817e8014e1dee005380708014e01a2005380598014e03ea005380ab8014e00020053853d8014e00a20053828d8014e0f0e005380258014e00f20053850c8014e0632005384ae8253200a302f50028c082c00a301f10028c07d400a30e9b0028c3b4400a303190025c024c1d51004780f88011e031e004782858011e00120047817a8011e05e20047811d810b2008b00f1074e400f60f5a003d8017800f60416003d80f8800f603ea003d80c7800f60002003d8233800f60a1e003d82b4800f61b2a003d82b0800f60efe003d817f800f60126) (ReplayFast.packedGroup 2 0x5583d68015603ea005583de8015611ce0055801780156008a0055801e801560416005580f880156031e005580a6801560002005580238015605da005581788015600a60055818f80156092e0055824c8015605ee0055821d8015601aa0e7e8029c0bd400a7020b0029c000400a7))))
def a21 : List (Nat × Nat) := [(0,0xaa80e4), (4,0x32e9740aaa101030808003a019), (9,0x1abc1fc0e006603200be054), (18,0x3fc1760a9), (23,0x4041fc0e407003501760ae04f8178040011), (28,0x3841bc0d5), (29,0x7203501760b605802b815209f), (30,0x8083f81c80e006a02b815209f0300178040011), (31,0x8002f813e091), (33,0xbf25550bc04041fc0b6057018405c019), (34,0x7203501740b005702b415209f), (35,0x1740aaa10105702b01380900308178040019), (37,0x32e84041c80d405802100fe06102f00ec05e020), (40,0x18d42f817808083f81c80d405d02100c205e017808003a019), (41,0x63508083f81c80e006a02e816e0ac04f82700c205e0178080032011), (42,0x10107f03901c00d405b82b815209f02f0080032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4990003c159c000f00730003c0c14000f02990003c0a04000f00a30003c28d4000f03d10003c02d4000f00d10003c032c000f06d50003c010c000f02030003c156c000f02ed0003c142405d5000380178000e008e0003830d8000e00020003801e8000e00aa000381058000e03e2000381e98000e03ea000384428000e044e000380018001e00a600078003800461052001183e18004600a20011846e8004604620011846b80046009e0011841a800460a2a0011815480046056e00118755800460ed200118404800461bbe00118346800460ffe09f88003c000c000f00010003c00bc000f003d0003c0154000f01f10003c07d4000f00070008c03c400230d4300084001e008e000780018001e00a6000780008001e005e0007801e8001e00aa000780278001a00a701f10029c063c00a700010029c0bec00a70c150029c0bfc00a7016d0029c09bc00a700610029c02641bc5004f81768013e05e2004f817a8013e03ea004f817b8013e0632004f81798013e0642004f80258013e011a004f813783a0a000f002f0003c0004000f003d0003c0154000f00030003c011c000f00710003c1e74000f07ef0003c212c000f020b0003c07c4000f01f50003c063c000f05150003c142c000f000b0003c3bcc000f006b0003c10d4000f007b0003c18dc000f00530003c10bc000f046d0003c0174000f04310003c017c000f0d870003c249c000f01350003c22ac000f00070027c09fc009f004f0033c060406ed005f81438017e1706005f805e81b0200bb01f1002ec063c00bb02f9002ec2fec00bb02fd002ec0c140c610053803d8014e0fde005380f88014e03ea005380c78014e00020053817a8014e0632005385fd8014e009606aa8001c011c000700010001c00bc0007003d0001c01540007020b0001c07d40007014d0001c000c00a707c30029c014400a708db0029c05b400a70ed50029c0bdc00a700090029c0bcc00a702ed0029c0bc400a703210029c0bd400a703190029c390c1d050051843783352001301f10004c07d4001300010004c097c001302f50004c0c64001302f90004c012c001302fd0004c0c0c0c61000380a88000e0fde000380008000e00aa000384258000e0416000380f88000e031e000380048000e05da000381788000e05ea0003817c8000e05fa0003877b8000e0166000380688000e01c2000380298000e00a2000383c28000e000605488029c0bd400a7020f00a04011e0002004780178011e007a0047802a8011e03e2004780fa8011e031e004783f38011e0f7a004784738011e00c2004780238014e087a005383c48014e0ace005382898014e05de005381828014e0502005380018014e01460053851a8014e016a0053836a8014e0746005382ad8014e04ca0053818a8014e03a205068023c07c4008f07bd0023c0184008f07e70023c07d4008f08e70023c0004008f002f0023c00f4008f00550023c212c008f020b0023c011c00a7005f0029c144400a70dff0029c1e0c00a700110029c0bb400a703010029c03c400a702f10029c228400a70a3d0029c034400a700e10029c3b440631004783f78011e03e2004783de8011e00c2004783f38011e03ea004784738011e0002004780178011e007a0047802a8011e1096004781058011e031e004780238014e01e2005380048014e05da005381788014e05ea0053817c8014e05fa0053877b8014e0166005380688014e01c2005380288014e0f0a0053800181522001307ef0004c212c001301f10004c063c0013014d0004c142c001300090029c0bd400a702f10029c15fc00a704350029c19dc00a70ee50029c02cc0a91004783f38011e03ea004783de8011e11ce004780008011e005e0047801e8011e00aa004780a68011e00a6004780238017605e202ec802ac082c00ab01f1002ac063c00ab050f002ac15a400ab0d95002ac145c00ab0561002ac1dfc00ab07ed002ac024c00ab007b002ac1fbc00ab05c5002ac0b9c00ab00e7002ac03bc00ab00fb002ac22ac00ab03a7002ac281400ab0917002ac249c00ab005d02a2400f6005e003d8105800f603e2003d81e9800f603ea003d8442800f6029a003d8113800f60f5a003d801e801561096005580228015600aa0067830d8019e138a006781188019e11ae006780348019e103200678033801d600e600758038801d61052007583e1801d617a600758154801d61d5602b68039c082c00e700010039c10b400e704970039c144c00e702f50039c1efc00e700f90039c3b5400e702f70039c0c6400e70ec30220401c611ae00718105801c603ea00718442801c6000200718008801c61546007180b6801c61daa0071817b801c605e600718038801ce05da0073818e801ce05e200738190801ce06320073873283a0a00e3020b0038c221400e308d70038c004400e30aa30038c05b400e30ed50038c1fbc00e3084b0038c063c00e3014d0038c142c00e3006b0038c10dc00e30d0b0038c2c0c00e306370038c1dd400e30a350038c2e0c00e307dd0493401ae0c66006b8178801ae1c9e006b817a801ae0c62006b817e80be200cf08d70033c082c00cf01f10033c063c00cf08850033c000400cf01510033c199c00cf0a9f0033c2c0400cf00470033c019c00d702ed0035c0c7c00d707890035c125c00d704990035c0bdc00d70e4d0182401a6046200698113801a61c9200698404801a606d200698097801a60c1e006981668073200cf020b0033c07c400cf01f50033c063c00cf00010033c011c00cf02ed0033c0bc400cf02f50033c0be400cf02fd0033c3bdc00cf00f70033c034400cf00e10033c014400cf051b0033c1df400cf004b0033c280403a9005580fa80156005e0055802280156007a005583d68015603e200558000801560f7a005584738015600aa006780308019e002205128030c350c00c307bf04e3400460fde00118425800460416001180c7800461bfe001183c1800460f16001181808004601560011803c8004600220446802fc055c00bf0a97002fc350c0a29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f817a800be0a36002f8105800be03e2002f817b800be0632002f8179800be0642002f8177800be1d0a002f865981c6a002300010008c089c002304670008c143c002305690008c3654002305610008c1dfc002302ff0008c1fb4002300930008c0354002302890008c0bec0023045b0008c0bdc002300f30008c19d4002302ed0008c0bc4002302f50008c0fd4002309dd0008c1ef40641000780ac8001e110a000780008001e0f4e000782478001e15ce000783d98001e14ae000782068001e11f20007847d8001e05ee000785a58001e05e600078177836a20007020b0001c07c40007018f0001c00040007002f0001c00f4000700550001c212c000700470001c000c000f07890003c125c000f) (ReplayFast.packedGroup 2 0x5f01590017c082c005f01f10017c07d4005f018f0017c0004005f076b0017c146c005f077d0017c1e0c005f02ed0017c1fb4005f0d430017c32a4005f0d930017c00bc007b02fb001ec0bfc007b0335001ec19a4007b0449001ec0bbc007b0301001ec0bcc007b0e67021d400be05e2))))
def a22 : List (Nat × Nat) := [(1,0x2020fe07203801a80ae04f8178040011), (3,0x3901c00d405d827c042011), (4,0xcbc5d008083f81c80d405d02d815c0a804802100c205e01f00bc040019), (8,0x7f03f01f00e407002e815c0a004f82000c005e), (23,0x4041fc0e4070035017409f04e02400c205e0178084038018), (39,0x65e2e884041fc0e406a02e816c084030817805e020), (40,0x1f80e006a028013a085), (42,0x15542020fe07002e815c0a80300178040011), (47,0x1abcba055507f03f01c00ba01f00ec03a011), (48,0x1f00e006a02f813e099), (52,0x3901a80cb05802b0152084)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2310023c20a4008f0b0b0023c2214008f02270023c0aa4008f02b70023c3aac008f07690023c2024008f0ddf0023c1a34008f07ff04fc4010e05ee004381798010e05de004386ff8010e0d5a0e4e801ec20a4007b0b0b001ec186c007b08d7001ec08c4007b0885001ec089c007b0045001ec01a4007b0819001ec2f4c007b02a9001ec3aac056d) (ReplayFast.packedGroup 0 0x5384878014e01de0dc88023c235c008f))
def a23 : List (Nat × Nat) := [(30,0x7a03901a80ba05c02c015c0a9050027c13a084), (33,0xcbc5f92aa84041fc0d405d027c130084030817805e018), (35,0x7a03901a80b805902c015c0a004f8274132084), (41,0x65f2aa82e816c08003f81b80bc03e01b80bc052011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1920 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1920 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1920 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1920 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1920 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1920 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1920 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1920 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1920 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1920 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1920 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1920 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1920 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1920 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1920 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1920 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1920 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1920 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1920 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1920 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1920 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1920 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1920 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1920 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1920 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1920 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1920 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 54, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1920 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1782) : outRef i%2≠0 → outRef i/2<1920 ∧ newAt (outRef i/2)=i := by
  by_cases he0_14 : i<896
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := routePg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := routePg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := routePg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := routePg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := routePg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := routePg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := routePg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1782 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1782 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1782 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1782 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1782 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1782 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1782 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1782 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1782 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1782 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1782 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1782 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1782 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1782 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1782 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1782 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1782 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1782 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1782 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1782 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1782 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1782 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1782 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<1782 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<1782 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<1782 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<1782 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<1782 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<1782 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<1782 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1920) : newAt i<1782 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
