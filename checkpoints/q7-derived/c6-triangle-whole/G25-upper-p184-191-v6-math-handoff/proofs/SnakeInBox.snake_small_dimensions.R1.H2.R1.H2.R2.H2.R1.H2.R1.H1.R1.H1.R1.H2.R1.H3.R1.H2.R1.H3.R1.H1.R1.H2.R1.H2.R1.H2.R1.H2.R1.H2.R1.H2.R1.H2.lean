import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x54496b15428ea33ac540a4a74c84a8369f0a7789e6280d122545c866204482d20eaa0ca7753fca82e9dc10fd28da82a9db085511444469fca76a9d931dc377a7602f328c42050810a242880592160457715d81e0077834c0d2c34a110042b109042304e833f0cec2ec0b9c2e604bc12d else (if page < 2 then 0x494da194976a6ba94ea42a8eaa30a88ea13a8169e43b5db0536f8dcc36f4dca3030c1d683dba02230890223c88a22608956bbc88e6972a12a78daec159c56915c05a96c29af76bb8445664d99168403050625995a906a37a8b6a20a83ea02a7ca9e03c68f1b3d64f1d54796b7542d826 else 0x8f9a4fa8ef61288c6e1278c6a458915245d825a4598252455806234e8d2df728d65f6e8d41f6c84aa1297a8dea281aa0698065e997a5df4363dd8f8640d8f9a95ea7fa9e6a6aa95a9e76f59770a9faa78a9569e658f964a593aa77a9b2a54a8eea06a79543250cd435a97135b69d5c8a)) else (if page < 4 then 0x6abdab86c9e8a084ca0b882de0b4a3968e47e41f8f7e328b1a2c19a8669d9b366c99b07c02894659596e65c196465b65229bd277394a26f79e167e691057165c297845e257815e317888ce565b598263c9aba6e899d26af84b212f82c267682ba67382b263d807a5a47e265d47e15f84 else (if page < 5 then 0x29109bb16b04490e5830b089018ea62a87ca20298ba20a98ea6fa884a6429c0a71a984a5ea9c3a722801a036800a03280fa71279ca56679ba56a9a89d06744a4ca73f9d1a7079c369299b62910a6be65599768dfa47e4d2936e4cfa40a4e1937a4d0a41643590a2916a33e8f78661ad0 else 0x4bfd2fc4b5919f463ce3037e4d2e2bd06b71abc6ae1aa46a81a9c6a61a906991a6068d1a2866b195065218958d8a22d98274e9d3674a9d0f742dced73a5cd57295c97723dc8571e5c6070d1bee6f65bce6ef1ba96e2db5a686d8625b0956e556136b4a9126344c10cb3bccdce3248c22))) else (if page < 9 then (if page < 7 then 0x8c5606d81ae0637dc1f5a7cf9eed7b1dea67a91e9a7a45f4a7a6de8c7161ce555b1a3044b59c371c19a168b8a4124d49340470db35ad4c0249055f226e90ca26b96c126cd0bc05d90b840a5020407c9a626908e40d041e204c2ac2aaed9f467b99d467256d35b455914ee93a14e7d389 else (if page < 8 then 0x3cdc9cc96fe8cd8c149ce3ed2947a51a9c299fa8eda6c28bf96ce8aca2ae8aaa66a996a3aa46ba3a696ba2ee8baa546324a2a2326a5128a7a29a954a50693d7a0597c65f597ea0aa7da92e66b19f663f99f22410991e40598fe7658c1232796da31d9f2a5b19d39eec7bae5a88c71ec6 else 0x8641d6500e06ce06927133e163ea6c4aab300392ea7b90e7393b605600488df26395e24f5130d472d71a7099b666b94d437135a59722006a67f5cfc74228556b3a7d75c7676357add357496abeaae2ab1aac2aafaab6aacaaaeaaaaaa6aa8aa9eaa400fa4027cda7a6900690fa37a708)) else (if page < 11 then (if page < 10 then 0x7f5e10b843a888875a1d37fba10a8449bcfa11a8285b782b791d6154970692b7fc5fb19cbe7339cc5d3ca12df387f2dd3b876e1dc9a2e0f37591d66a5ce7a37c1e33e6d6465b029173faaf164907e17b0422e59b599866802b5ac99d596aa141d6e59b30ae0995d84daad59b4704a5c7 else 0x9c5a8a39b29f82a4227f040b96a77f5a1883d9d24fa07e79d9f24ad690ea75e77e1b3da0195033bd54da05b41eb999e8fc92fe1535a7d7b1148906e0fdc2ae0ffd69910684b9135851a53d853508c03a30f0c96708f9ee3a02e3108be20ce95b61bfa15a859a0921c07c49e8d7f35fdd) else (if page < 12 then 0xaae80a70ee9c39a24808b0295b5b1181e858451066051893eaaf46df6a967a22035ef870d5b609eb5afc08f67969eda7b71c3df0d718cd7a3b413836969a5b4c3d1cd5c715e44f599ff6d9d15b68f029939fe4bea021b5f9fa1b69964d7b3a0427fe7c2666d65dd0d60f1968b0e85356 else 0x34f8cac29c13d272e91ca41a8532142521b21a836413244ff39b4f6f05483634d30bfc593133d76dc7d11c85afd266e7f4732a0f92f88b8370e9a71aad906724fdc6d3f11126449529e1af1adb4b05c240b4d4d81d807966db0853035c75f0b4a3ec44ed9e2678d13c6c4485924f23e9)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x57458449fadf0b611984396727176bcc3e56e38da516ae37714762f2064e9493b50d7402c9ad34214407611d23344c9c3f0e9d4f91c394c00a853db0fd057b06cc0da5dea0b30d8822a201907941e06d358e575e2565fc1371dfd87b6cee2947a71fa48a6b32cb9d221acc5fa185c5e1 else (if page < 15 then 0x1dd408fa68215721b58eb19a543094a9b6850c490624145061394c103eee7893cadcbd054d83b60e4d3f1af4e5146f4b292b25b5e399278d351501d4078dcf752259f94b1fd5941895c7380476844e95b949048d2420f6c3e94ed336fd7a04a7e94b3c609eb7185af822869a206467a7 else 0x3f6419c0f9152e54c921c9881fce36156ff3e05e49a4d97173984f3b397ca8e6afd3c84f09ac55661db07ff08e276c9d4063654bca1226010930d7c7c9c250a4f266a6ba90cc6fc553b143d41e075d61e99a25960b1cf0da055ccc9cc05711c7c1fa1e9a5b712315b8991658b4fc4d6e)) else (if page < 18 then (if page < 17 then 0x6b8d4b69966ab46fe299578a808116c807c77dc0502d90fb725e86ec58cdad1399c0f0931cd7513082bf0d781b059f096e59f67793a095b4366016025a26b01ea963711e4db85a558da0dcc816839035ca1d62f9554c1f563ce0a537247f41c09d0472ce50870288b7033d0da134c7e0 else 0x55665f55beac092be59a83e09401e8676d37087419e012c207cd7db82366633ac0a6b82fa00590a67d8537583752fc10f75b1541a342988329d93e6529aad96459415aec6a082988a028f9b96383023a5425531546951954b5ad9840d648732681754ad4c76b91b8c73e85c0817051e) else (if page < 19 then 0xd7dc7caa885104592aa136c81f6a182164035533e02b14556aa00ae1ae86a12a3e7e0a075e5c72d660a6ae678879666169ba88b4a0da38fa0d0e6922ce3b36ad1d9f9bd69bd841e0e6925a5996aaa38800cdd9a79fa9399c2a5d39866925735e993a46a539a49a7bfa576532a4d6992 else 0x1f5456d15bde4464e970e5c349071cfdacc6b364ef73850651aec1292e51d1e9e5e1997d3e76b823a4c40640f35717de3b52ddc0508e1ae932443f53c7da9252b8e68954686264ed8fc654680a7ed5945a1aa7194269a7c550d14654c1ef47a21ae254cd5397f427ed3b8284a32d4823))) else (if page < 23 then (if page < 21 then 0x75ec109482ddbd59fe4745264a886cc9f0a490199e60ba77e745a7e11d607c45bf88f83835cdf1b0c914655475a60684731bac4726e3440c6b1276e91b979c68e01ac5e6d4918cce62298da44a57a951b7951ccd5c652a94af56ee451cba451211485a79c2e3b9c4fa089435a02e8145 else (if page < 22 then 0x2c0e695063d4d603403161d186600af4fc62df23231f096be6d40ef954bd47763c16440c3233f80f644da2256a964fd53487321d915e8f0996307c00c8086b73dc6aaa67e4257089e6791a075e1ef0f4435cda0403167ea031050402298347455d191210b256b2078f56b5cf548620a4 else 0x5341cf30b314b23d1d8dc53968359d9132952bc10a9e2de312db1520767a7de6121e6e308d47b2fa551403825260db8ece8dac4ca1500eee9dc4eda3a1453650e124d9dd4fe27084d9f538d62e538931177d811b226e8ad63b96639fa5ff5031c0807e0cb9f41f65ad36ddfec59199dd)) else (if page < 25 then (if page < 24 then 0x9cd5ef58181940eed13d45949980e6195d2f2cbca81ba5f57ede7707ba98ef59353e75ed26e274c166c66a5af273f811876844ac3a84c8b51e64e916b8b6535fcd863570da403b4d53365c0660c780e879a277673753e83c58c0759c5cc65a14e99910cda979c0e783550e9853a54de else 0x8fcd93987428619bfd4a76530b2a8749e126560b23650d95e5295e66213e4158fba3ed9aa486f91c994e8ed2520615cd829818b2622b876835a47698fc0d768fbc4d013988711d5ce62526c78e148077a55026f168e884e1e188725e44790206c81c1ac920c3d2480b1fc481d5c91044) else (if page < 26 then 0x13c05ff51c41131800da75c604771d847621dd80c211f1e151bf4785161046e7a298f11614db1988c75d785c7741d487810288d95676877e36b594864de58954f514254759df94759341a2d9e1aa8eaa573219ae638e639648d92438b886435dc5fc17f8da335f949a369990b74b641f else 0xab0cda81df4db61dfde4e1e2479e1decdb91e2a7e300007561e0c7841df15d59f6d4956ba0daa1e1c47d11ec89c87215d32d3c78253a07648f256f2577614f8f1878d1e227dc9f7476b1e3007b79844d11af86f236e8861140c78055ed6dc78fc5411d4447a549447815d006f03a85fd)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6a246082307c01efea7ca9f08011fe07a5537e464971880903147740330829919d036780c3b798418d9960aa7c9ea92e219316af1f59a75626dd701cb00c3775c7c15f4c74c3305fff908a6b3413c82da9f18f4204809900007811e3666243d9fad1f88d7c1fe43b21fd946020b8811 else (if page < 2 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f0e69a9f2a7c50d2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c3c0ea7c183d2d297eaa7c191c60e3c0903518954ab56ac7821f507e4928c0d0a9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c1e12a7ca9f2a7c918dd75 else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c3526a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c3996a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c351ea7ca9f2a7c)) else (if page < 4 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else (if page < 5 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c))) else (if page < 9 then (if page < 7 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else (if page < 8 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c37c2a7ca9f2a7ca9f2a7ca9f2a7c)) else (if page < 11 then (if page < 10 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f1e1fa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f16c8a9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c) else (if page < 12 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else (if page < 15 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c)) else (if page < 18 then (if page < 17 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c) else (if page < 19 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c))) else (if page < 23 then (if page < 21 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else (if page < 22 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c)) else (if page < 25 then (if page < 24 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c) else (if page < 26 then 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c else 0xa9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7ca9f2a7c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x18204101f80c70408203f01cc101f80e40630407e02f00fc101f80dc03f0407e037017dd81ec07602bbb01d80ac0373708fcdc23337088cd80ec03e01c00dc06402600b4d816c07601f00e006e03200b5b81dc06e027810388104063c4082031008c101880a40230406202d008c101880bc0232f08fcbc2230407e031017cb423f2d088ed01880b401bd80bc05a02b94847e52111dc05e027003e701b80a404fb80bc0520278f84763e1118e8446d807c03a01bf807403600b8c8447201700a8026b80dc03e017ae01f00b801f700f805c00f5c06e01900bee01f00c805e780bc03e00f9e02f008803e7807c02200fbc03e011007cf008803c00ff008803c00f3c02200f005de011007802fe011007802f6813405a00d9a02d00880366807402200db403a011006cd008803400b6807401a00bb402200d005c9014804401324032011004d2019008802648044012005c8044012005,0xaa50a760a470a1909eb09bd098f09600931091b090508ef088b082707f807c9079b076d073f071106fb06e506b706a1068b065d0630061a060405d705a9057c05660550053a050c04e004ca049e04700442041503e703ba038c035e0330030302d502a9027b024e022201f401c60198016b013d011000e300b50087005a002c0000) else (if page < 2 then (0xf206902480a7c81c40d2049f206903380a6c214fb08506c2137b084bec212db084a6c211fb08476c2111c205f027807f0817c0b604ffa05d0268077e81840ba01dc205d0268077081740b601df20590248067c81840b2019f206102c8127c81840b2057c205102480478814409a011c2051026804688134092011e205102780470814409e011e2061028813e8813c09a011c205102781369e11fa784470817c0a204fa701b80bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ecf037813c01f9e06f02f813f3c0de051027e7817c0a204fda04d02280376814409a045da04d0258117c81a40b2049b20490228027140aa045002e2815409a045a084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070020a0030010004101e00e0060020c104081040638208102080e704082039018e0820408203f,0xb3c0b0e0ae00ab20a9c0a860a700a5a0a440a2e0a180a0209ec09be099009620934090608d808aa087c084e082007f207c407960768073a070c06de06b00682066c0656062805c4056004fc04cd049e046f0440041203e403b60388035a032b02fc02e602d002ba02a4028e02780262024c01e80184012000bc008d005e002f0000) else (0x1c20c10508267841820a104ff0828413e099dd050827411bba0a104e82577413a09b046ee8274136095dd05082741374209f04e826f6c17609f04ddd827c13608bdb05d82741377609d04d822eec13e09d04dec8284132089d9050826412f4209f04c825f5c16e097043eb82dc13e097b704f825c10fae0b704c825edc132097043ee833413a08dcd056827411b9a09d0468216b413a08d042e6827411a08bad04e8234117920a904c822724152089042e48264112085a904c822410f020710308106040f2061020c081e40e20418103e81840837f0a0df42e37d0b0df429b7d0a0df42230207d0368177f81ec0d603bbc85c6f2161bc8506f2111fe07702b80dfc81dc0ce037fe07903b80dee2161b8853ee2141b884bee211db884477819c09e02fde06b02780bf881bc09e02fb68517e81b409a02dfa0710368137e81c40da06b,0xa0d09de09af09800951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a00371035b0345032f0319030302ed02be0290027a0264024e0238020a01dc01ae01980182016c01560140012a00fc00ce00a0008a005c002e0000))) else (if page < 4 then (0x1dc0d0067832818c08e0277703781a00cf065023809da20cf047813fb41ba0cd062e6832c18a08deb067832c117b60cf065822f3c19a0cb045f5833c19a0cbdb0678334197ce0cf063821f5c19e0c7043e7832418e087e7067832418fae0cf064831f9418a085022ea831410a045e506a831408baa0cd0628117541920c5022e6832418a085d5066832418b0106082840830106082c40830106082e4083820bf05081070417e0b1020ff82fc17609fff05f82ec15ffe0bf05d82dffc1820bf04fff830417e0afff06082fc16ffe0c105f82efe817c0bc05d82c815409afa05f02f01760b205500ebe817c0bc05d82c813403afb05d826c077f60bb05580eeec15609b01dfd82fc17603bbf05d82ac077ec0be05c02dc1640a604b5b829c12e037bf05b829c06fe20c105882a7c41820b1056f883041620afef05882bc157e20ed05882b6c415a0a5046d882b415608deb05d82ac117d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117e20e905882a6c41520a5044d882a414e0a5e705b829c10fce0b7054829edc1520a7043d782a414e087,0xcad0c570c010bd20ba30b740b450b160ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e208b308840855082507f507c5079607670738070906da06ab067c064d061e05c80572051c04ed04be048f0460043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x12e0179500ac7803e3401b1600b89004c3801e1400b0107e83c41c30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f3fe0fb07b837e020fd07a8376020fd07d83d6020ff07e83effc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582effc1fa0fb05dc041fe0f907bff83dc1ce0b7ff07b839c1aff20f707382dffc1f20f706bff83e41ee0e78083c41a20b18083c41d20b18083c41d20d1f107683441630107883b4163fe0ef06782bffc1e20ef057ff83c41de0cffd07883b415be20ed0758337f41e20ed075f883a41920a9f1074839c153e20e90738327fc1c20df067fe837419a09dfd06e835413bba0d50668277f41ba0d5066fe83841ba09dfd06e836c13bba0db0668277f41ba0db066fc83841b2099d906b8324133e20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca063023bb81bc0d0067832818c04e,0xb510b3c0b270b120afd0ae80ad30abe0aa90a790a490a1909e909b909890959092908f908c90899086a083a080a07da07ab077c074d071e06ef06bf069006610632060305d405a405740544051504e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0x7802b00e60700167f038015807e03000b3c01740ac03800e8059980c80540130090028f005d02a00e003a01466032013c04c024007be015809e03c00b003dfc0e004e01f80c001ccc064026009804800c7e03e012007c03c0043e01e009003c01c0021e009003981c0021fc0e004801f80c0010fc07002400f80600087c03801200780300043801200730300043c01c00900380180021f80cc04801f0098010f806602400f004c00867032012004e0240043301900900260120021900ba0480120074010ce057024009c02e0086402b81200480170043c012007001180433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae88147240937e03fb901cd980cec40635a02dab015d480a69c04f4a0259f00fce80766c03732019,0xa570a1b09d20989094008f708ae0865081c07d3078a0741070506bc0673062a05ee05a5055c051304ca0481043803ef03a6036a0321030b02f502df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x274132095cb046822eac11a08b8f046822e9c12e087a7047821e3c112087c505282171412a085c504682169411a085c50448216341120858b043c582161c10be40ea065fa07903af3019ef035812f7819c04fa40ce047de069033ed0328117d816c097640ae017b6013ae013a201900a804c02401140090407a01df204101cc101c8066080e405304072037ea015ea0259402bd4073c8057280b404b6809400b94052025ac0473808e5011d500c8057a01900adc027580340177007801ea009002f6a3abf16381fe03c019007c0380123e01c00c803c0180091f00cc06401e0098048e006603200c004c02467032017404e02400eb301900ba0260120075980c805b0130090036f007002b80e006001770032015c06002400bb301900ae026012005de00ba05701c007402e,0x95a0938091608f408d208b0088e086c084a0828080607e407c207a0078b077607610740071f070b06ea06c906a80687066606450624061005fc05a50584056305420521050004ec04d804c504b1049e047d045d043c04290416040303e203c303b1039103720353033b032302da0291024801ff01b6016d012400db009200490000) else (if page < 8 then (0x50018008002080f80600208f013c07c02000f806802dea0e805802a414dc50668327d01820bb05b82901291e02f00f804001f00d005ac008003081780b80500107e83d41abf20f506afe83e41ebda0eb055f683ac197f60ed075fb839c18fca0c5052fa839418bda0e5062f4839418bd60e5e7072ef836c197ba0db04dee836c197be0dd06def835c18fb20d7063ef83641afaa0c504afa835418bba0d504afa83741abba0d5062ec835418bb60d7db06aeb8357901a80cc0640314109c80cc0640314108044e406a032018a0840227203501980c50420113f41820bdfd05e82eef417609dbd05d82b70417a0bbb90548267e41820b9c105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052d28257d4173720a5bb05b82ceb414a085a90528216b41520a5d504e82567412a085,0x9d70980092908ed08ca0881082a07d307b1078f076d074b0729070706e506c306a1067f065d06480633061105ef05cd05ab0589056705450523050104df04bd049b04790464044f043a03f103a8035f031602f402d202b0028e026c024a0228020601e401c201a0017e01350120010b00f600e100cc00aa00880066004400220000) else (0x7702f81600af055023b3013809004682281095500140060024600c204901c0064028011aa8085005001bc41d80e807083401820b0b002000c205e02e012408a020fd06a82f01700b20520267ab1c0c0e206f032013f761abfc81c80d4069014808802400a0030012d807003681a80c804c0166e033417809d04d0216800c00400104078037010007f801be0da06b033813dd40da066032c115c80b405602a008802400a0030012f607202d01580a8012a081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf8270039cb0e060e40326b03438330099d58e5a0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e38a0ce06071418004ee202eb8803ae202db88036ed60fe03f76b07e01f39f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060024001c20c105f02f0160099e606b032018e0868003e41ca0d806282e3c41c20c105f02f0160099e2839419bc50728326000f107603a01a00af,0xd3f0cf60cad0c7b0c240bf20b9c0b380ae20a960a7e0a0209ab096208fe08b50879080a07c007690737070506d306a1066f063d05f105bf058d055b052904f704b804860447042203ff03dc03c603b0039a0384035f033a0322030a02f202da02c202aa0292027a0262024a0232021a020201c3016c013000e60090006d004a0000))) else (if page < 11 then (if page < 10 then (0x3a01700b00548290111d80d0066832818808cec06e034019a0c40467603701a00cd0650313c01800b105602a0121800b105702b0150090e8068032418c0c40446e034019a0ca0620233b01b80d006683281197c04001f40f406c02e7f83e81ec0ee06f02fa000fd07d03d01d80bcbd01f80f606a02d00ea5006801800a404c008e006e83681a80cc04e6f02f813e09a04b023bb817c0b005782a814d0007883b81d80e80687403601a00c906202236017009904b02501110007883b01d00d00584001e20ee07603401610007883b81d00d00586402601200890430212000ff07d03d81bc0bec6053025811c088043dc02c01520a60520222a01300900448218109c00d10670330190090f006883381980c80487e03b41d40e406602b3b01780ad05502901195809c0480234114084cc056024011a08a0424001fa0fa0760372000f9074035418a0b8e2832410bc507f839c17c0b805b82c812dc507803801aa090028f141aa0ae04800b802155003e0110078012fc08003f81d80c205b01f00efa01c0ef008003c81d00e206701bcb807c03701800bc054011003df010007d03981700792c02680f006002d0150093c41d60bb05802b4149c505b80ded8120036008554017807c01e004e282c414204ee202cef008003e81e40ec06801c60010407c03c01c00c005e02a013008001dc00cc06402e80c003a8003f41e80f106e02b7301900ba04c00e80310007883b81d80d0054f1008203fe046b1e2031408bc507e03801980c803e0183b81d00e706b833c16e0a6,0x11a6115d111410cb108210390ff00fa70f5e0f150ecb0e820e380dee0da40d5b0d120cc90c7f0c360bed0ba30b590b0f0ac60a7c0a3309ea09a10958090f08c6087d083407eb07ae0764074106dd06930649060a05a6058e053704d30489043203e903c6039703580328031202bb023101e8019e0155010b00e800d000ad00560000) else (0x100078839419e0c50587f83c41c20d50678316000f107703a01a00ade805c02c01520a4043fe83c41dc0e80708336000fd07d035418a0bb9601b0078030016808ef008003c81cc0d0038e705c02c01520a40447702f815e0aa054823a800bb0400104076020bc01f40f206102480a7fc1fa0f4070836c179fe0fd07c83a016f0007e83e81d80b9e505b026006c018fd06a828013a09af807b83981ac0b6d404e026012a084e2033c09f0007f83f41e80dc05dc001e20ee07403401800ae05402400618006c02080ec07002f01680900417006782000e206c02f813c0611c03e818408a02000e8016300370100064028011003ff83b01d60cf06502ec1550007e83c41dc0e80678336000fd07a03b01c20bb04eff833c17c09f04d025811d7804001e40ec07402c00e2f808003e81e80e805c01e4b80dc03e01800bc04c00e9401a007003001480980492c01e00c005a02a01200325006801c00c00520240044b00d803c01800b404800cbc02000f207403401600714c03601700a004d02500323c05e01f008003e0160074780bc03e010007c03400e9701b806002f015009801d7004001c40dc06c02800c25c06e01f00c005e02a007440060020008803801800888014006002000880380191c01e008003a01a00a00323805c01e008003a01a00a4400a00300100044018008dc06282f013a09a042c001fa0f407883ac177e80dc06c0354188094dc05e028013a09a04a6e02f013a09a04a0232000e106f03701a00a0e006002841380980484041f80f807803801810107f03f01f00e00604001fa0f40760370179c00c00508278130090ae04f024011e08a04362029012808c0440217a01700a90530290111d00b805802a414c088,0x13ad1363131a12d01287123e11f411aa1160111710ce1084103a0ff10fb50f780f3c0f000ec40e880e650e1b0d9d0d2d0cc90c720c1b0bc50b6e0b170ac10a6a0a1309bc0965090e08b70860080907b2075b070406ad065605ff05a8055104fa04a3044c040303b90370032702de0294024b020101b7016d012400db009200490000)) else (if page < 12 then (0x39f1bb6aa013c02200f0025540880140092030017808002200ced46af03501980c9c407203501980c8062f56381955025c06e03200f806002f016803800955005e01100780135783800c005a02b01522004f02480c0040019008803b880e406a032018a084f1075837019e0cd04676a357808e20050018008002200e002f02357804fb51c0e3c05e02780f804001f00b0047b81bc0d0067832810e04ef907b03a01aa0c505c4a00ce04901b80c0052011ec06282f015a0aa042f6a35781c80d40660326b102d01580a9f20f607403541920b8e046af030817c0a804f88013c0600200088030011fe0fd07c836016ff20f607a03c41c20d805c7e83e41ec0e106c02e38811e02d80bc03e019008eae0e282175707140cbac42c00d404001840a804f026808003babc1c00d402f815009e01fc6c0b605700d805da2419804cd5c0cc0265f805600b2fc02a005197017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c014687067033009c04ce046af08c01840b40370100064011c40bf047810007f02b808003f0007e83d01b60bb04eff83f41f20dc05df0235781680ac054fd07d03e01e80f107003701800bbe046af06b81680a9f80f007503901780b005682a81497c04001f40f407902e00f3f81fa0fa07c03d01c00dc06002f2000fd07a03841b60bbe2833410b960ae05602af880c1020ca00d006501c00c00520268e017007801f00e80500197804001e40ec07402480e220049018008002200e0065f010007d03a018409a02d,0x11a2118a114b10d81099104f0fb50f760f2a0ec60e7c0e330e0e0db70d920d7a0d160cc00c770c200bd70b8b0b590b100ac40a6d0a3109db0992093b091608f10871081807d907b4078f076a0745072006fb06d606b10672063305f40581051d04d30497045803e803a9033902e202720228020501d601b3015c010500ae00570000) else (0x2bf83f013807c00e5d204f027003c01cba409c04c00700315541fc0ae03f00bb9f83f01e007c03855507f02a00fc028e06023c004001b808203e01e00e006002f015003b0010006e02080f806002f013008001d7809402dc10007903280dc060029bf00ec05e02b411804101880465c03e01d80c005e026008802e3c05702780f804001f00c803a5c06e01b80c005e02900f803a80080038810406e02d010007fe81d00e206102f01340780209400e0060029013004400b2c01d80c005a024008802ef808003e81d00d603b016de010007d03c815c06e019bc02000fe07903a01a006f7004001f40e206802780c005bb80cc05e02b014009d04a02401096004001840bc058024808002310027812406002f0100064023ac40c205f02a013e8206903280f007003200a7e83d01d60dc06682ef5883c00e1c407e83d01b80cd0568290119da8d5e14103501980b405601e00e006402d00cd540e2010405e02d00f80675881a80cc064d6207d036819809bd5cd63ac4047ac4027d58e0607d03881b40cdc403f81f40418d015c0a801b809f1b174415c0a801b809f1a02b815803b015d7e0480043b81ce0de06b834019e0ca02763406082c405c02cd620e00305540148044014009eac7170b803a81cc08003e81c40d005002780c2000fa071037013406002000e8046aa04400a004901800b404001f008f0235781fc0c205f02a75638185c010007d03881b80c80490180047901900b405602a01300900450090012aa044009e049018008003a011aa80190088028013c407c835c17c0a604ce362e883b017602e01600a358197438a04c0246ae0e281300918d01d80bb01700b0051da8d5e071037819009f7004001f40e206e02680c0023550027f20c905802a4148099,0x141e13df13a01361132212e312a4128c12021185111410ae104a0fe60f820f1e0ebc0e650e0e0db70d600d090ca50c350bd10b6d0b2e0ad70a8e0a690a05096b091208e008a1088908710859080d07dd079e0752071306ee068b064c062705e8054e04de046b041f0392031602b00271022701ce018f015d011100c5006100490000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x3fc1ae0be05c02dc16409901b6a82d815c04101fff83f41e80dc06082ef58197438a085c6c5f905b02b808203fba05b02b808203fcd06583141780b00568293c41dc0e50680314161ac0cba1c5030814409f1c02e008003a01a0066b032e87140ab40040018408203e01c00c003bc5060014401ff00e006c83201312e01f00ec06002f016809801dae0c905c02dc14009904a6ae0e2801758197438a0d5d6205f02a013c03fac42c0080030815009e049022808003b55009e02f0078013b81cc0de06b034019e0ca064013a5006f03380e00600290124b00d803c01800b405200cc680b6057010407fd58e0617004001f40e206e02800c00538d016c0ae054009fab1c0c1cc0e40330192f017007c03c010007c03a01a0070033ab1c0c2e00e403e81e40e206e02800c2d80ec05e02780f806e02900f8064023da8d5e17004001f40e204f02480c38817808c02000f206101000640116e08003f81ac08203b01b80c005f0004101d80e005e02d012008001955022004f02280c0040011007d5407082a413209600e805400dc80b405602a00700300150027603701760b0056827411803bfd07703ac19e0bb056822e5803c01780b4048011005c4005e02d01000440160089401a009203701780a40232803400dc06002f01480925004901b80c005e0290124700fa04d0100074028011bc02000fa07902c015c06f7c04001f40e806102d80ee3005802b80dc04001900a7403601520a604c82581117c04001f40d805500efc83c41600a90520223d01780b2054826410babc1c007f02f815003ff20d7067832416e09ff907883b81c20c90587f83c41d80e8070833ffc1d60cf06682ec15b1c02e010403a01a00cf3f07f03f00fc07ce820f004801c002174813809000e0042e9027812001e0085d204c0240030010,0x14aa1447140b13c213901344130812b21269121d11d311a1113d110d10d1106d10170ff20fc00f810f010ec20e520dfb0da40d650ce50ca60c5a0bde0b5e0ae10a6e09fd098d091d08b7085107ef078c073606df0688063105da0583052c04d5047e042703d10387033e02f502a90260021701ce0185013b00fc00bd007e003f0000) else (if page < 15 then (0x25804101680a805201d008f56381955025c06e03200f806e0300178038009ac0cba1c5072f101bc09f04d025811d7e81580a802080c4023800bf0308154083dacc6c0ff078833c16c04101c8043b51abc0de06402780bf880bf04feb107c01840b405902a75638181bc0c804f017e0020009e04101f00f007002000f804f0009e04101f00f0070030010007c0278004101f00f0070030017808c04000ed6211e02b015009e03e010007c03a00ee0617807e03e01e007202480672e87142c00e004001780aa020ff07c83d01b00c105bd000f206102080f80780300106b108083040fc0709600f005e02d015004400b8d016c09e02080ff1a02b813c04101fd5507f02700fc01cba009000855507002780c001eaaa0e00540180051740130018aaa0ae04c00b8031da8b4e05a02b0152e8027803d0007c83c41d00d8067833416f74013801cba05a70115d22d4808ae9169c13c02200f5d827c1360860426c83541780b80590293841aa0c104ffc03c01c80c805c02c01520a40447883841820bb054827e000fa07902b80dc04001900a6b1039c4009e04d018008003a0110077e83b01b60d00678334119fa0f907b03d01e20e806c7e83781b80db06502ec13f10030813406002d010004401d1e02f00f804001f009d00180079030810407c03c01058010006102e016009e020e046af02f815009e01fbe02000fa074036013403b7c04001f40ca05c02280f2f808003e81d00e206b01e00af5707141ab40060010407c03c01b80c00413605b01d807c037013005b58197438a065d6065d0e281c40a204fd6065d0e2814409e011d5c1c5072eb032e871400bf20f6072838418a0b8,0x130e12b7121d11eb11a11155111910a6105a10370feb0f9f0f220ea50e280da80d420cdc0c930c2f0bf00b990b5a0b1b0adc0ab70a780a390a1409d509960971090d08e808c3089e085f082307da07ab073b06f2068f0677061305bd0567051104ad046303ff03a8035c030502ae024a022501c1016a013800ec00a0007b00490000) else (0xed61c407f03f004174005a025009002800d0006102f01700a002000e80680197e015809002080c71a02b8120041018de025008003c819c06e030014f101e20ad054f882e01520a605202235885801f008003081780a002000ef5836c17c0bb04580eb2f871412004101077033c17c0b00578298109f60df06b0353b818a0be05d82c015e0ad01d5d004f021003df80f9078030408203001055507e02780f801eba00c10508078031dc0ec06f03701b60d0067833412004ec6c55507802b80e002eaaa0e0057018005ddc0de06e034019e0cd05f02ec13e09d0276362aa833016c04c01b67827c11e084c905482281135f8aaa012cf057823c109140860425e00fa0790388160092041eac7030b802000fa071032013c092030ff07d03e41dc0de05f4001f80f1077039c1a20c505802b01531002800bc0520200088038011f40f2071030817809a02000ee482e016c0b005702b41520990436002000a004101e00e00600200088038011b0838a0d4fa07703b01d60cf06682ab8a0ff07c813afd17441580a8012eaf07001a80cc0640306362e882b8150041018cb807c030017808c01d97016604101f80be800dc05a0290088038018007bf01fc0f4079030817807c037fd07703b01d60ca05d82abb01820b005682a8149c40a082000f204901800a4011f40f206102f013c09a02d0104001fa0e506e0314179c0c1e0070fd07883b81d00d00586b10a703380dc06402f01500a004f026803aaa07102f012c08c02000f206101800b4040019008f1025c04101780b4022007aa81c402080bc05a01f008e483141700b005682a414d10028013406002d010004401d7c0b805b82c81600a9052021c06df20f106a83141820b8054f4030416e0af0548292e008003c81c409e04901800bfe81e40e206102480e004001d,0x14b01471142513b51376133712d312a3125a11e7119e115f110910da107710450fef0fb00f710ef40ea80e690ddf0d930d640d350d100ce10cbf0c680be80b9f0b210abd0a5b09eb0961093c08e608b60877082b07df0795075606f40690063a05f1058d052b04e104bc047303e6033f02e8028f023901d50165010f00c600620000))) else (if page < 18 then (if page < 17 then (0xcba1c5072833809d7004001c40ca04f02280c3e41ec0f40740360153da8e826afcba1c507001a80cc060e2c6b032e87141c9a80cf05d82dc14009f04255408f0178076037010007c01c004b505550480048021d0023c07202f015007c037010007c03a00e0027141ec0f407203041760b805b82bc15809404255402f00f807001f00c805002200e005001358197438a07d03c81840bc05001e0074033c08cba1c50b002000fa06102f01400416104001f40e8061026811404001d00a4f024811406002d014808003a019008fc01f40f206102f01700ae05001bf7039c1bc0d7068033c1980c60275d008003fc1f20ee072035017c01eaa81c40a080f006002f010007c009fc0fd07d03e01e80e0066830013b7c08e02000fa051026811404001db0057027810407c01f00e806401d80080034010407603701780a4011b80a003e01800bc05a020008802eaa071025c12801780a4022006d6214103e81e40c205502080e3e81e409a041016808003a014d6214103e81e40b805802080e35884001fe0ee07203781760b7e205f823c08003f816c04001fbe05b82c815209904380da5806c02680c005a02900ec6006e029010007c0320058e01f40c202000e8068029c507f83ac17c0bb05902b6dc0bc04101b80bc03e011bc02000fe079030815406f10028010405a01d008803af807d03a01c409a04100ede00fa079038819c0ae038be01f40e807102e0134083c408f00bc04001f00c802ee007903881b00c2029008f101fa0ec06e02b413608ce2047803e019008802ffc1fa0f4076036c183b80cd0568274134094f006002b8150090018ca00d002f014804400f7c03e81e40d805c020e682ec1600ad052022f4383300fa05d02b00778814101780b40520118e01f409a01d00c80479f83f81f007e03c73f07c03c00f0070e203f41b60aa04feaf07001cc0c10107c83c4023d58e0655409701b80c803e01780a4022004c004001e40ec06802080f8078030014809a3c05e01b808003e01a0074a00f204901800a4048011,0x173416f5169e1655163015e415a5154f14dc149d1403136b12de125111d1115310d710670ff70f840f110ea10e300dc10d510ce20c7c0c160bb40b4e0ae80a840a2e09d70980092908d2087c082507ce0777072006c90672061b05c4057a053104e8049f0455040b03c20376032c02e202a30264022701f501c5013800ae00570000) else (0xaa812c03600ec06002d0088017e41d40e9054f10067da0e7fc407e83341600ad04efe83981c80bb05802b4149d80c105802b414808cdd80139700f806002f011807c023fe0eb072035c19e0be05d82df5783800fa05d02b015003b740aa811e08c027813003e01b808003e01a008c001fe0fa070835c17c0b7c6c5d10e203c405c02c88014009a0300168080022007e200f7701780bb056827412808bfd07503981780b005682aafc07f03d01e40c203e01b807ee9035412a01c00c6002f013c09d04d02601280900467101f40f405f02f01700a40478227681b20c904cff83f41e80ec06e02f0177ac4cba170066032010007903881b80c804f01865e31b02e815c09e02080fee008003c81c40dc04f02480c358955025c06e032013c07c03701800bc009bc0cf05f02dc13e09a0450213fc1de0cf02080c6000ff07e83e41c80e106783278a10007f83f41f20e5070dd006a033c17c0a00420078039bb41f00f00700204083cfc1f80f80780204083dc0e406e835019e0cd062823809dee0e705c02c01520a4ed46ed0780380102041f805b0260082039e283c01c0090038014409e010cb05e02c015a0a4045e5d0e283c00a204f008dd004f026006e017e0465d0e281680ad8d815c09e048010406201eba009e04c020008203e01e00c005e02000880300118d816c0ae048010406c031c6c1c5078035415c09002080c71b02b812007102080c6fd02b012007102080c71b02b815809002080c7c41ce0e406f034019e0ca064813b9418a0bc05802b4119ac42f00f804001d00e206a03200dfb51abc1e00708003f41f40e506282f2fc02a0120041018dc00f20710370184092030d601c5072833809d97438a0e502af6b0e203c40f8078ba409c04c024002a010dc05e02ec13a094046022ed80ec06e01f00e006e03201800bc04c00e,0x14f4148e145f1449143113e713911348133012d91276121d1183112c10e0107c106610100fba0f560f170ea70e360e070db10d170cbe0c5a0bcd0b6a0b2e0aca0a730a0d09c10975090508bc0870083407d00787073b06fc06bd066405bd056404fe04b20466041a03aa036102ee02bc0272023301dc019d016b012c00e0008a0000)) else (if page < 19 then (0x22005001800bc05a020008802f5881e40e206a034eb12e815578812e01800bc04600ebf45d10e203c4058028ed46af2e81556f807d03d01e40c203c00eca00d003701800a4022007f9078839c1aa0c5060f141fe0f807003501820a004f826411d74025c072037019009e03e01b80c005e02d00900135805c01980c804001e40e206e02780c005b6a012004f017804801e004ed465d0e283380de02ff807703a41c80da068033c1980c8054023811a04eaa804f00f803c009ac4ba455504800438a0e006a82400a204f0085d006f03601820be05b80780310007f83d81c20d606a02f81770007e83d01be0d906a02f2000f107703501a00c506082a4109cfc3880fe07c83000fc07c0387e83e41c80af05682a7b81c80de06a034019e0cd047013b8a0ff07c83901bc0d406082de000f107703501a00c505802a4109e20e405d82dc15a0a98003e41e20ef07403141700b6057f101f20f10600047fc1f40f6072035019e0bee2027c13a099ff07c83901c20d406782fae803fc1be0d400f7101f20e10600047880e104e8267b81c80de06a034019e0c9047013bb81c80be05d82c015e08e0424001fe0f906a033c1760afe203f41f20f1e203f41cc0b005682335819a0bb0500274119c4070827c13bcc0e406682ec1600ad05277035019e0cd064827c11c04ef905d82dc13e09d04ceaf03901a80cc064011002800c004f107202f815e0a90470212000f1074035019e0c50580213fc1c20df06a7f83bc1c80afea07202dc1520a7f1072033c19a0bb05682a7c41de0e4067f570397f83c41de0e4ff06f835019ffe0df06a027ffc1de0e4067ff83e41ec0e106f82e3e41c20da06cef835019e09fda06b0353a81cc0e4,0x1386132212e312be1274122811f6119f114810ff10810fda0f4d0ef40ea80e040dc50d860d2f0cc90c650c0e0b9d0b370aee0a7e0a1a09a9096008ef08b2085c082c07d60797075a072a06ba0657060005d00586053d050d04b70454040b0398034202de02af0280024401ee01bf01a701780149011a00eb00a20073004400220000) else (0xb002000c205e02c013c040011ed46af0a703380dc06402f01500a004f024803b2e871429c0e006701b80c005e028013c09200e8003e41e20e407083781a80c505002139f83f01e00c104081078a10007f83f41c00c105f02ec13c09c01d7d037c17c0bc05d82c813c09c01d71428011e02080f8078038010007c0270006102f014009a02000e8068023f20b90277e82f409dfc0e006f835413dbb00e7550047da8aaa09000846006e01f00c8044010005e205e023008003c818404a02000cf6b08083040fc07cfd07b83d41d40da05bf101dc0de068033c18c08ecf0648298132096047021ffc1ce0e406d835019e0be05d82df7019a0bc05d827412808b8003f41f40d505e02775807141980c8002c001f40f206c02e010407c03001065d0e28330190065ee07202f81760b0057827c109ac4cba170066032010007903881b809e0450187141e00e006603200e00608800c005e02000f8044018008e283fc1fa0e10275d004f02700b601bba009c04c02000b804101f00c004000cc680b60540278138098048020008203e01c00c0041c5040813a000f907383541900c506081040617402000ff07e83b81c80d4060807a000fd07883841bc0c90628282000f9072835c18a0c1dda1c507f83f01f00ec074033c1980c80408107f01f00f00720380102064020f6b07e03e01020418003f41f20f107482efe01c00d406402e014009904a02235883e01c0081020f142000fd078838419c0cd060c001fe0f1076034018a0b09601bc0d603c01800b4049c5067033019005502771409c031cc064030409804802080b0051820ae04801040638a0b805b82c015e0a9042f203841a80d1067831410997438a0d5067013afc0304120041018dfa2e882b0150041018f383041600af0548290111c507f83f41bc0c105deb1030817c0a801fff07d03d81e20de05f5d00e2038403c01ce806ed2aa071025c12c01800bc05a011,0x15e8158414ea145013d2138612fb128b120d119d117b1159111d110510ed10bb10640ff30fb40f6b0f140ebe0e4e0df80dae0d6f0cff0cc00c5d0bc30b6c0b080acb0a8c0a0c0965094208d1085e07fa07b0071606b30674062a05ba057b051704c00469041f03fc0399035d030702b10272023301e701910147010800bf00800000)))) else (if page < 23 then (if page < 21 then (0xcc065827012008d04255409b04b82500b603700f807003701800bc052004c6813609704a016c0ae05401b808a03e01c00c005e029e506403141820b00548260120084bc02000f206802a8114071c507f83f41ca0e006a0304139dac1fe0f0072835018a0c104e01e0082030ba00d80640304150094048021003c018fa07703b01d60cf05f02bc1540a9027f141aa085bc02000fa07903b01c4070029cba0cc06403140aa045c1057821408203f8003fc1dc0e406f035017c0b7ed61c507703501820be05d81f80f90007f83b81c80de06a02f81777402c20500278114078030016808003a011aa816106702100dc05e028013c08a03001000478a0fa05f02f01760b204580ea3805c01e008003a013bf40c104f024008203100f75635781cf8802d009804757871010007f03200e006002f015004ffc1dc0d406082f815e0a004f82100830007d03c8134082030016808003a011cb80ff06a033c1820af042013808203f80030813408203e018008003a0110074d022810406002d014808003a019008c0014009a04101f00e006002000e804401dac038a0e502acb00d803b01800bc05a00ce283fc1fa0c105f02ec13c09c0274001fe0ee06f035017c0bb05bf141fe0fd070030417c0bb04f0272f808003e81e40d605c02080f3381980c10270132aa04700c805c02a013809804802280f004001f00e806801e006eac6b10be04001fe0e406f02f810007d03c81c40d604502080f3ab1ac42820fc078039010007d03c81c40a004502080c3fc1a80c1050027c1340968003fc1f40f1072035019c0c105f02e016c0b005782a6000ff07c83c41dc0e4070035019c0c105c02c0153c507d03041760b704d6362fc84001fe0f907703901a80c105f00dafd174418207102080c6000f107203841a80c506082bc152084ed473f07801c3b818a0c105d82bc15a03ac6c5d107f83901820bb04200e805c02cc680ec06082ec15a0a401700b3b587141a80c105f02ec13807e03e00eafd174418204101600a28008002080f807803001000675887141f206f03200befc030408202c0145e01000790398160071d00e046af0e205f02f008003e81e40c3c08d5e0e002f815003fc508f03f01c80da06082ec1700b702f00f804001f0075d02aa801e3804100f8074032011005d54066032017404f01e00e807003000f807403201100244008a030010004401c005,0x1b281adf1a381984191418bd185917cc174c16cf16ac164815fc15c0155c14e9148513f8135e12fa12b012571232120211821105108810080f8b0f0f0e850e530dfc0d8b0d270cb60c520c160b480a7a09c6097008be081907cf074206f60678064605f00570050a048a043e03da038e034f03050285023901870162010b00570000) else (if page < 22 then (0x5550660260098018e283fc1dc0bb05802bc15b97438a0cc0640017ab1c0c2e00cc06402b010007d03881b80c805002780c2aa87101f00ae04001fc0f004101480440097e0ba012808c02a013003801b80c004c020008802be016e09c03c010407c01c008f101f00f104801e008202f0084a00ca03801b80c005e0290047101f20f103e80838817804001fc0f2061010007c033c4072033018a095a0833c100071030814009e04d02280c0040011c6c0b60540104073f20cc04801840a3da8c6c5d10e205f825c0f103f81c809a04101800a00418d8ba20f107202ec16e0ae04801040630007d03a01c40d806802e0140078030bf01c409404601500980480160083dac2f00fe07c02000e805801bdf80540260120009fd07b03d41d40e905f02dc164096fd06d03301960be05d82c813408ae203f41da0eb05f026bf41d60dc068033c19a0c4ed61c40bc03f41c208003c81d00d0038dda0fc0780380102041c680fd07c8390120041018f141ca0cc06082bc15a09c0484001e20ee07603401800ae056024381155038a0c1030013c070030010004401fc4036019408202f0168083c41d40e405c02dc1600a90525d02aa071023c11c08c04401c209d01f00e0060020008d540e204a023003801800a404001900563605702a01200410188047b59ac0cba1c508003f41f20ef06081f00f1748aaa0e00480180021da8d605550e28396000f9072838418a099d5e5d02aa83800c10007f83c41c80d406783141600ad0426e835818a09bcba5d00e2844019804f02480c004001d008e002000e204f026811408203e01800bc040011ba011004f027012004f02680c0041c08d5e16003c81840bc050020808003bc50270126aa04440dc05e02080f806002f010007c0220048003fc1c80d4067830417755022005002480c005202000f8044009bb0ba055408f03901a80c102f010407c01f00776a357955025c06e03200f806002f01680380098d816c0ae04f010407fdac38a0e406a033c1820be05d81f80f9dac1e80dc06082ec0fc07cfa071028012408203e014808002200eed46af2e91554130018e2827c09dc5030813809a03e00e8047781a80c105f02dc15209f04c821006ddac1be0d406082e00f80789b04a016c06f03380f807003701800a7b01780bb05802b414808b,0x1a3b19fc19a5196618b21825177e171b16b71653161615a5156814d01491145513a1132112a4123111cb118c111c10ac1062100c0f8c0f400ee70e830e120d850d2e0ccb0c170b970b3e0ab10a650a2609dc099d091f08f0086307cc075906d906b6061c05c5054504ab041103c5034502ec02700224020101aa012d00d400560000) else (0xb802000fa071037013c09a030ed60e106f034014007c03c5d008c02701300580208023e41e00d50608104061ac0cba1c50a082000e206e03081780a00300106b10e285041fe0e106a03401820a003c8138083ac0cba1c50b803f01f008003881b809e030ff07e83901c20d406782fb8a0df06a02f81780bb05c02df969ac42f80ff07e03e01c80d4067830017c0bb05b82000fa074038813c08a04101c00c005bf20f0072838418a0c102080c39f155038a12e037013c07c03001780a40090007f83e41ca0c505bff835019e0bb050027c109abc23c0e006a015009e03e01b80bc04001f00cdf8072033c17c0af0470210082031ff07202f816e0b005782381090007f83901a80cf05f02ef2f17e41740ae02080fffc1c80cf05b82c015e084aa814102f013c08a03e01e008003e01d00d702357830010006102f813c08a04101f00c3811ac0cba1c506002000c204f02080f005e019dda1c507803801800ae05682a41020700308104063550180080037013c08203e01800bc03a0190024001fe0e406a033c17609f8e00f005602000e806401797438a078030817c09c01fe283941780b80590270131974ba01c508f02700bc03e010007c03200ec6c5f909703501820be05d81b807c03601800bc01d97438a0f007001c00be01fe284001fe0ee06f02f81760b7cba1c5070017c09e01fcba1c509b02d80b403e01c00dc04601fcba5540e284b80dc03e01b80c005e02d00765d0e283c00de04f017eb10e283c018008102080a6000ff072035019e0bb05bc1010e5d0e283c41a20cf0305fa2e882b015007d03c8134082030016807758997438a17004282000f2071037013c061ac42f817804001f40f207102d810406fac0cba1c50b802000fa07903881b809e030d5e1c40a0838010006d03301900c004101800bc05bc406e03601aa0cc06402f014a0940426603200e406402d01580a804c0240114009ac01980c8028813c023c407403901b00d406803301920c6e205e00fe07903a0160083e20e706783241720b701bc041fc0fa07c03d01e20e006e0300177d00d5068032418c088aa81c408f01fc0c202000f804400974038814101f00c005e02000f8038009c4073835c17c0b8053021f8808003c812405202000cca009204101b80bc0520248003f41cc0bb0568296f808003e81e40d604d02080779c1b00d00678324152088ba011804f027013005801bd550660320098048,0x1b901b2c1ad31a7a1a31199718fd1870181a17b6168d162a159d155314fd146313f0138d133612ea12941207117a10e010390f9f0f480ef10e980e410db40d0d0cb40c500c040b840af70aab0a5209fb09e7099b090e08810801077406cd064f05c50579050804b1045b03dd0394032102a1024a01f3019c015200ee0098003f0000))) else (if page < 25 then (if page < 24 then (0x17e02500ad05280dc05e01100470235785e010007903a01840b405401c00defc08003f81e40c205b01d80dee8155400b55022006102480c005e02000880331b07101e202e01600a2fc07101e202c0146af0e205f825c0e004001fc0f206002080ec06002f00a5d02aa802e44083a1838814107883a415208003c8080033a20cba1c40a083c41d20a904001e4040019fa07703b01d608d045fc03ac1d20c80546d03501920b704c82501110007f83c41c80de05f02ec16ffa0db06282ec13a085ed617807e03e00ec058020f6b0bc03f81f008003a01a006fabc3880fe07e02000f2061024810406002fed617c07e03e010007a02e00f3fc1e20e506283041600afcba1c508003e41e80d505b81fb2e974038a141070035013c09c04c021010004f02080f80780388003e41ca0e00640314182098022e5d06603200c2051027e5d0e283c41aa0b805481f80f1ac4c685fa09702b81580a8032013c07c0300027703901820bb05802bc11c084d5e141070035009e04501f00e004001f00c805801dabccba1c5070030010007d03c810407c02f00feb10be038010007d03c81580a803c00df6b3581974bf45d10e285041f80f805602a010003c0184001ec0ee06f030017e0b6057027a000fa079030813c09804502080c404401d00c80480217e02300e806082900f2049020807403397438a160070033019008003c813c04001dd6216007c038010005e028008003bac0cba1c50b0030010006102080b405201f00ee5d0e2838018008003c81bc08203e01800bc03b55019e0c0040013c08203e01c00dc06002f016807c03a004cba5540e2847810a04f01f008003e01daa812c09404001e20ee06802c007803801800b405201daa811e02f013c07c037010007c014004cba57e0e2816806e01f00b802aaa071417c0bb05b82b410801f00e806c009fe0f1072038419e0c505802b4109c507f83c41c20cf05d82dee815540e7da8d5e1c404001fc0c804101800bf5785041f008003c81c40c204901c00dc060020e046af0e2050410007902d0104033d58e0614107f83b81c80de05f02dc10007d03c81c40cc03c01c6af2e815541e0070bc02000f206802a812407197438a1410700278100071037013c08203e01800bc03fc505f02f01760b7055026afc87142820ff07703901c00d406002f810007103081780ba04c02080c003bfe0e406782ec1600af0426b132e974038a11e04e021409e03e010007ec0080030813c09a02000f80772e87142820f007002000e2061027810407c030017807fb5197438a17007e03e010007102780c3ab1c0ccba170066032010007d038819009e030,0x1df11d8b1cfe1c9a1c751c021bb61b771ac31a9e1a891a09197c193318f718a1183d17f4179b173516a8164215ec158614b8144713fb139512fb129811f1115710d710230fb20f010e810df40d810ce70c4d0b8c0b0c0a5809d8097208e50875081e07f9078606ec067905ab056c05150461040a031502bf023201ce011a009a0000) else (0x1ac0cba1c507f83c41c80cf05802b4152099cba1c50780354182081020f142000f107203801aa0ce06082bc13e0908003f41f20d50628306000ff07e83901c20d406082bf8a0f907803841a80ce0608280082030d5e5d02aa83e01e0081020dd00e283781a80c105b827c132018e284001e00e106a83381820a00486f03501820af04f82641090007f83f41f20e406f035018a0c105f021008374038a0ff06a030416e0ae054027c108018dda0fc07c0380102041e284001fe0f107003501820af04f8264083c508003fc1f80f907883901c20c104c81040610007f83c41c80d406803141820b00568213b51abcbf0110070030413804f02281040600118003fc1fa0f107203841980c506082fc133c507e833c1600af05682a4133ac0cba1c507c83b81bc0d006782c015e0ad054826758197438a10007f83c419e0b0056eb032e87142000ff078833c15e04101880478a10007e83941c00bc04e6b107e03c01020418003fc1fa0f907803b81c80e106f03201800ba05702781330007f83b81c80de06a02dc13fc507883941820af04e02400fc03fb002000fa06102c014004001df1067831416e0b005782b4153ac4ba455504c00639f83f81f80c003f01e0023ac4cba1c50b003f01c0080027808003a011d5e5d02aa84701c007d01e008804001de046b032e87142c00e0040013c04001d008eb032e87141e20cf05782b4152099d6216007e0380100050027811404001dcf06282dc15e0ad05482672e955038a14107883001600ad01f00f004001f00e806801d97438a11e078833c1600ad02f813c07c02000f807401d7e8ba20c102080c402355022005002781140600290100074023da8d5e5d22aa827803d97438a0f006a83040f004101876b3811abc1fa0fa06002f0100071030813c08a04101f00740232e038813c07c030017809801d9e0c004001840a004f026810407c03000e804758197438a0ff07e83c4182041018c001fe0e406f035016e0afcba1c5067030409c04cbf055408803041380500278114082030008eb032e955038a110027810406001d008f141fa0f1070833c082031008df80a002000f206102080f8079c08d5e16004001e40c204f022810403a011ed45fa2e8955438817809704a013c08003c81c006002f0160047b517e8ba25550e204b825011e07e8340132080038018008202f0160046e915541e009003800435787102f817809403f81f8079030810406002f014f6b3811abc2fc1780b003f81fa0c005e02000f206102a00f807603801b8082aa071015a04101e00ec05e029008f6a2e8955038812e09601c0060028008f1025c12807c03800f007003000c0058011d5e5d02aa87100f006102d010407803bd5e1c40a082000c205a0280104078023,0x1f3d1eb01e571dcc1d821d1e1ca01c471bd41b631b0d1a7519e8199c1911187917ee175416c9166515be154b14be14671428136913051294123011cd118e113510a810280f9b0f280ea80e520d910cdd0c910c110bc50b5f0a910a2d0996092308cc088007f30773070f06a9061c054e0466041a0373027e020b018b010000800000)) else (if page < 26 then (0xc6c5f90e284781c80c105e02ec15205e01f00d804001f0076b10b003501980c804001840a804f0208074021dacd605fa2e885041f80f807883b81c80be05d82bc11c08001e00e8061d58e065fa2e8955025c0f105881b80c804f02080f806002f0025801f80e006a820009e04100e80438119741c00c0040010407c03000ef883b817c0bb05782b4075974aa8110066032009e030010007402200ed6265d2e807141ca080030817809e0300100074023974aa81c5088021409e0300100074023550180080028010406002900e8046e8155013c09802800f007003000e8044009da8cba110060813c08203000e804401dc20d406782f817609f04c821358197438a14104001f40f202000e8064023ac02200f1072838418204f02080c003a011ba00e106a0304176084027804401f55438a110072813c060029010007402200ef107203841a80d10628212fc046015009c04c01600838d8bf20f10720304176084027804401fac42f80fc07c02000f405602280f003b9e0c505f02dc1600af054eb02aa04401980c8027811406002000e8047c41c80d406783141760ad05482641097e02c20c1028013c08203001400740237e02200c1027812408203000f8074023ac0cba110070030413c060027810406001d008dd204f00bc044012008803c0099701e20e4067810406202e01600a003bac038a08502601232e05041c00d406782f816c0ae04f821008203e01800740230407601dd621c507f83c01ca0e104081075883fc1e00e4070833c17c081020c001fe0f9070832416c0b005702a41498d8ba20f107683a41c80ae02080c6fc07141fe0cf057827c06202c01465d0e283fc1e00e105d02bc138098040810406397438a0d5026012358197438a10007f83f41c20d806082dc13fdac1dc0e406f03501820be04081078a0d50480130090010aaa1c50728130091cf8aabcf8b4fd04d5e0f00384001fe0fd07c83c41dc0de06282f808bdac38a10007f83e41e20e006082700f80780278106000f9078833c18a0b0054f6b37683fc1c80e006a030413e081020f6b07f83c41c80d4060827c102041dda5d00e283fc1c00c1057827c138081020807b5807141c00c005702040c20410188046c0080030815409e04501000778a160070035410006102f013c09004100e80435887142c008504001840a804f0208074021ac0ba21c5070030017c08e04001e40e204101f00c005c01dd6065d0e2858010007903881840bc04f0100077b5997438a0f007083381820a003c0104061ac41f00e0040014009e04502080f806001ded61c508003f41e20e106a830413207e020f6b0e284001fa0f1070830413e09904801fb58197438a0f10708378182099,0x1eb41df31d591c711ba31b321abf1a6919dc193518b5184217b5173516d2164515b8154514b8146214091389130912b3122611a9112910a9100f0fa90f290eea0e290e080da20d2f0cb10c3e0bcb0b310af20a6509f209a80969095109390907088907e2078b070b069805fe057e051a048203f50334029a020d018000f300660000) else (0x1c508803c41c80c002080e806002000e80475897401e20e407083501800b704f021010204101f00c003bac4cba63407703801bc0c0040810407c03000e8047901a80cf05d020408203f00eeb0072030008203e01800740230007883b81c80d4067831415a0a904272030017604101800740231e02b813c07c037010007c0238d01800b6057027809e04101f00c003a011d620f707002ec10204100ef2035418004101800740230007f83e41dc0e406f02f8177c808002080c003a011d625540a083500fa079030810407c01f00e80475897e01f80e0060820009e0410180074023ac0bf011006a830413c04f02080c003a011c6811106082f817608002080f806001d008e340e283fc1a80c105f02ec13e036ff07883901bc0d406082f8177ac4bf017006082000f207103701900a004101865d0e283fc1e20e106a813b5883e01e00e407002000fa050027810406001dbf05d02aa04401a80cf06082f81760a0042014008203000e8046fc15502200c1028010406001d008803b2e97442200d5060827809e041018007402200ecba1c506a814409e011e283c41c20d506082f81780990487141fe0d406082f81760b704f80db58197438a17c0bc047023008003e81e407802000e8067ab1c0ccb85540a082ec152080038813c08203000e80472e87142e00ff06a82ec10007102780c358997438a0ff07d838017608003a013c07802000e8047841800be05b827c133fe0f007203801a80c005f02ec15e0ad04f827012008401d7f83e41dc0e406f02f81760b705480da020ff07c83781b40d406302f817609f04c825811dc507f835c17c0bb05b827c133dacc680f106782f808203900e8046c20c004001f40e006102080c003a011ff07883901c20cf06282f8177fe0fd078839019e0c505f02ef58997438a16007f83c41c80c005d827c10002000e8047b583c41dc0e406f02f817604101c8074023ac4aa8141067831410804f02280f807803701800bc04001f00e8038009c507f839019e0be05d82dc15e0ad042702357847823807d02780f804001f00e806801d8d0aaa12e09604701fe0f107702ec07c03c01d00c004001f00e8048023550220050027811406002000e8064023fc04100ef8039408203a0188047761b0cba055408f03901a80c1027810407c01f0076b12fc0440182050027810406001d008e082f81760b705782a413208401d00db581978c6a0e406082c015e04e01d7083501820bb057827c109744aa81c509b04b82500c1037010407c03801b80c005e00ebf055406082000a004101f00e006001f00e8046fc1550182080028010407c038018007402200ed601c505d82bc10a041018eae2aa071422004f018008003a0110076362d387142580f606f03501800bb05702a410803c01b00c003a011007da808f017809e04101f00dc03e01d008003800955028205e027811407c03c01b808003e01d0025550be05802380fc07c038010005e026810403a010,0x218920fe203d1f961f331ecd1e4f1df91d951d081caf1c591bf51bac1b121a8519f8196b18f8189517fb17a21708163a15ba152014d4146313f2133e128a120a1156110d104f0fd20f2d0ec90e560dd80d750d120c5e0bd10ae90a6b09d108e90869084707fe075706d7065a05e7059104d00436039c034302c301db014100a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1728 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10947 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000100000002001000000001000000000000000000000000000000020401000120020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10948 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10948 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10948 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10948 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10948 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10948 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10948 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10948 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10948 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10948 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10948 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10948 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10948 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10948 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10948 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10948 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10948 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10948 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10948 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10948 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10948 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10948 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10948 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10948 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10948 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10948 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10948 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1728) : refAt i<10948 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10948, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1728) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10948, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1728
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd090028c105c00a305af0028c00fc00a300570028c104c00a30d1b0028c2da400a307e30028c284400a3096b06ae40046041a00118046800461ace00118163800461a3e0011865f800460866001181428004616620011825c80046002200518565801460fc200518236801460b8609ac8008c0a1400230cbf0008c347c00230d670008c0b1c0023008d0008c0834002304b90008c06f4002300850008c0204002304330008c0d1400230b310008c244400230d5b0008c04ac0023090d0008c00f4002300910008c00fc002300510008c015c00230011026fc103c09bf09f1026fc137c0b3b0d2302cec104c0b3b041b02cec0dd40b3b0423020f4137e1a3e04df80de8137e1ab604df81548137e122204df81428137e197e04df81638137e097204df80408137e086604df84dc8137e058a04df85f68137e166204df83f58137e083a04df820b8137e083604df820f8137e0df204df83758137e084604df866b8137e08da04df86338137e144e04df82978137e1ae204df801d8137e115204df82f88137e0bc604df809c82862081f074d0207c04e40fbd0375868f80dd6037a0375816280dd6197e0375821980dd6050a037584ba80dd6155e0375809c828620023012b0008c00fc0023020d0008c347c0023008d0008c06f400230d5b0008c2434002302a90008c0a1400230cbf0008c359c002302c70008c12e4002303a70008c0204002304330008c26e4002302c50008c0b2c002302c90008c2cc40023001101bac104c06eb093d01bac009406eb053101bac14bc06eb0a9901bac00e406eb09bf01bac319c06eb03a301bac2dbc06eb03750207c106c081f05b10207c1734081f0d710207c1b7c081f00a30207c1674081f05f10207c178c081f0139050c40dd61a3e037580de80dd6058a0375865f80dd608660375814280dd6083e0375838180dd60dd60375821180dd608f60375801880dd61152037582f880dd60bc60375809c828620023012b0008c01440023003f0008c083400230d1f0008c0234002301bd0008c356c0023090d0008c0aa4002309110008c0a1400230cbf0008c359c002302c70008c12e4002304330008c26e4002302c90008c0b2c002302cd0008c020400230bed0008c2cc4002307eb0008c1074002304190008c105c0023041b0008c107c002306f90008c1c0c002307070008c108c00230cd70008c11b400230c670008c0e8c00230a270008c1734002307e30008c173c002304570008c2874002301a10008c004406eb0bc701bac28ac06eb045301bac1dfc06eb07a701bac0a3c06eb040f01bac0dd409bd05cf80358173e00ae05cf80248173e1a3e05cf80de8173e197e05cf82198173e137205cf81648173e059605cf81668173e010a05cf80408173e058a05cf81428173e1a2205cf84b28173e021a05cf80858173e143205cf809c821da0b9b052f02e6c00e4175104b980de812e6086604b984fa812e6121a09888095c12e40257041b0095c105c025704130095c347c0257008d0095c06f40257020d0095c359c025700810095c32fc025704330095c26e4025702c70095c0b14025702cb0095c0b24025703450095c0a1402570bed0095c2cc4025709110095c356c025702a90095c24340257093d0095c2a94025700250095c332c02570cc30095c182c02570c5f0095c2864025701390095c2abc02570d510095c0a74025709550095c16d4025704e50095c16dc025700110095c173c025706230095c00e40257052f0095c1b1c025700530095c04ac0da104e580d18318209730d1f025cc0234097301bd025cc083409730d67025cc107c09730423025cc11b4097304b90272c243409cb0c9b0272c356c116904b9865f812e6086604b984dc812e6183604b9868f812e6037a04b98142812e6147604b98664812e6027204b98215812e60fbe04b980128339a041b0d670106c0234041b00850106c0204041b0cbf0106c10cc041b09b90106c347c041b02cb0106c0b24041b03450106c2fb4041b0b310106c1c44041b03c10106c076c041b01d90106c0f1c041b06dd0106c11b4041b0b1f0106c273c041b041b0106c16cc041b05ff0106c105c041b01bd0106c0e9c041b06fb0106c104c041b09f70106c2444041b020d025cc1ccc09730d4b025cc358409730743025cc33a40973003d025cc02440973003f025cc014409730057025cc27c41a45020d868f80836011a020d86b380836197e020d8219808360e22020d8236808360bfe020d816580836078e020d81e0808360df6020d84fb808361222020d820b808360826020d80de808360792020d81648083603b2020d81df8083603be020d81dd808360772020d84dc80836059a020d816380836050a020d85f6808361662020d8633808360746020d83c3808360eba020d86b4808360972020d82da8083608c6020d815880836050e020d864b8083614e2020d82d7808360d96020d800280836004e020d827280836009207be8046c32fc011b04330046c359c011b09b90046c0b1c011b0d1f0046c2fb4011b0b310046c1fac011b03450046c0a14011b04390046c242c011b0d6b0046c243c011b0d730046c16cc011b04510046c105c011b04130046c35e4011b0d770046c121c011b05e30046c35ec011b08c30046c0244011b003f0046c1c3c011b008d0106c16c4041b03430106c0d04041b0c4d0106c10ec041b07490106c1d0c041b020d02e6c2e240b9b05cd04a8c35f418a108c386b38230e1a3e08c3865f8230e086608c3821c8230e121608c386b58230e121e08c386b98230e0b6608c385f68230e166208c383f58230e08a208c386bc8230e1aee08c386bd8230e090e08c382f18230e082e08c382098230e12f608c384dc8230e058e08c381658230e059208c3835c8230e19da08c384c98230e1afe08c384568230e18a208c3859a8230e0c8e08c384198230e1a4208c381618230e0b6a08c3809d8230e0b6e08c383a48230e16fa08c3821d8230e12a208c380bd8230e11860c4e86bfc2cc41aff0cbf06bfc35fc0865) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c70018c0d14006302850018c306c006305fd0018c00fc00630ce90018c14c40063052f0018c1734006303a10018c00e4006309bf0018c16c40063047b0018c06fc00630a650018c00c4025708a90095c17c4025705e30095c04e40257013d054240146058e005181438014603860051842d80146136a0c668008c32fc002304330008c0834002307b70008c359c0023008d0008c0214002300810008c26e4002302c70008c347c00230b310008c06f4002300110028c0aac00a3091d0028c356c00a30a610028c262400a309f70028c0adc00a3091b0028c10a400a305ff0028c329c00a303170028c21d400a3046d0028c23c400a309e70028c2b0c00a3041b0028c170c00a306df0028c171400a3) (ReplayFast.packedGroup 2 0x630cbf0018c10cc00630d670018c26e4006300110018c16cc00630bed0018c2cc4006307eb0018c1144006304170018c104c00630d1f0018c02340063020d0018c107c006304230018c11b4006300510018c1d0c00630b3d0018c1c1c006306eb0018c1c0c006300850018c02040063))))
def a0 : List (Nat × Nat) := [(8,0x1ac01c80bb02080c003a011), (24,0x6b02aa03b81c80e002080c003a011), (40,0x1bb4ba00ff07703901c00d4060827c102041), (70,0x1c80c002080c003a011), (262,0x1ac01c80d502080c003a011), (442,0xd5e5d02aa83801a80c105d820408201d), (519,0x15541f80e004f020408201e), (604,0x10007f83f41c00d406082ec13803a), (626,0x2000ff07883901a80d0062830415a084), (742,0x155023c05e02780f806e02000f807401c004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b821d805ae0686016b8044805ae0276016b822b805ae038e016b83e5833ea0277041f009dc108c0277007905e1404ae197e012b8219804ae17da012b8008804ae0e9e012b8209804ae082e012b820d804ae0df2012b821c804ae083e012b8211804ae08da012b8598804ae0fd6012b8228804ae1a3e012b820e804ae0832012b81a2804ae19ea012b8227804ae0532012b803c804ae00ee012b822b804ae093a012b8693804ae0f96012b8490804ae08aa012b8229804ae067e012b85d9804ae01ee0088806ec2fb401bb0b31006ec32fc01bb0433006ec1fac01bb041d006ec106401bb0415006ec279401bb073b006ec180c01bb0d1f006ec098c01bb025d006ec004401bb074f006ec104c01bb0417006ec106c01bb06eb006ec1c0c01bb06f9006ec1b7401bb0439006ec242c01bb0437006ec107c01bb0423006ec114401bb062b006ec104401bb0345006ec0a1401bb01c9006ec1f4401bb0b65006ec144401bb015f006ec151401bb0283006ec05b401bb016b006ec240c01bb0441006ec0a8401bb0d37006ec127401bb033d006ec022401bb0095006ec03dc01bb008d006ec10ac01bb043b006ec33ec01bb08eb006ec115c01bb06f7006ec1bb401bb0967006ec2ec401bb031f0338402360dd6008d820f802360846008d8236802360bc6008d83a280236089e008d82e88023601ba008d837780fca00230d1f0008c32fc002304330008c0b2c00230d670008c0b1c0023008d0008c0044025704870095c178c025700310095c04ac02770c51009dc191c027703af009dc04ec037f043b00dfc0e8c037f0c7900dfc0fb4037f056700dfc241c037f090300dfc08fc0b91012b86b3804ae011a012b8008804ae0062012b8243804ae0bc6012b865f804ae0866012b84dc804ae0592012b8165804ae059a012b8042804ae058e012b868f804ae17da012b8598804ae0fd6012b81a2804ae1222012b8095806fe123a01bf864c806fe195a01bf80e5806fe039a01bf80de806fe08a201bf820b806fe082601bf84bd806fe0e8601bf80df8070e135601c386318070e13f201c383488070e0e9201c381388070e0b1e0a0280dfc06f4037f05b300dfc10cc037f02cb00dfc268c037f09b300dfc3174037f0afb00dfc280c0919012b8008804ae011a012b86b3804ae025601bf80e1806fe12f601be80e1c359c0387008d00e1c00440387003100e1c1ccc03870cbf00e1c10cc038702cb00e1c0f1c038702c900e1c0764038701db00e1c0f04038701df00e1c0a7c03870d1f00e1c24440387048700e1c178c0387063b00e1c26e4038702cd00e1c02140387008100e1c0b1c038702c500e1c2fb403870b3100e1c1fac0387041d00e1c10640387041300e1c105c0387041b00e1c114403870d4d00e1c272c038701bd00e1c1bec03870cd700e1c26ac03870d4f00e1c0e8c0387096f00e1c1e1c03870bd300e1c35a40387004900e1c01ac038700bf00e1c1b240387045300e1c1164038702a900e1c176c03870a8300e1c1e54196101bf8018806fe0e6601bf865f806fe086601bf8165806fe078e01bf81df806fe078201bf814f806fe090e01bf82f1806fe010a01bf8040806fe137201bf868f806fe068a01bf83a1806fe0e9201bf836d806fe037e01c3820d8070e0b6601c3820b8070e0df601c384d58070e074601c383c38070e0eba01c382e58070e0b6a01c382d88070e057a06c280dfc0b24037f02cb00dfc0764037f01db00dfc3534037f0afb0674404ae1ace012b8046804ae0022012b8018804ae090e012b82f1804ae058e012b868f804ae058a012b865f804ae0866012b8642804ae18c609aa8018c121c006305e30018c32fc006304330018c26e4006302c70018c347c006302850018c2694006306250018c0afc0063013f0018c04e40063003f032340046197e00118219800461ace001184dc8004605920011816580046011a0011816680046058e0011868f8004617da00118598800460fd600118106800460022003182d9800c608a20031820f800c60df20031843a800c6082e00318211800c6085200318209800c60062012b848e804ae025601bf84fb806fe18ee01bf80df8070e18e601c3863a8070e039a0c6a80dfc32fc037f043300dfc26e4037f05af00dfc2cdc037f002700dfc105c037f041300dfc107c037f042300dfc1c1c037f06eb00dfc1c0c037f02c900dfc0b2c037f02cd00dfc0214037f008100dfc0b1c037f034500dfc2cc4037f0c1b00dfc00dc037f004900dfc015c037f006b00dfc070c037f01bf0140c1d0c05030ce90140c2a7c0503017f0140c1c64050305e30140c1e640503013b0644406fe1a3e01bf80df80a06197e0281821980a06093e0281848e80a0608260281837c80a06050a0281859880a06195e0281815180a0605020287814680a1e150e0287850880a1e0e92028785bd80a1e109e06128140c104c05030d1f0140c32fc050304330140c0a1405030c690140c0a0419b101c3820b8070e0b6201c3853e8070e16720a108095c347c0257020d0095c00c40257091d0095c32fc02570bed0095c2cc4025704330095c1fac025700110095c1144025704170095c104c025705b30095c1be40257008d0095c359c025709b90095c0b1c025702cb0095c0b24025709110095c336c02570c810095c2554025704e50095c1d24025705b50095c16dc025708610095c291c0c190031865f800c60022003182d9800c6083e00318211800c608da003185f6800c6166200318219800c60fd600318228800c6082e00318209800c610ea00318214800c6011a003186b3800c6058e00318095800c613ee0031845e800c6116a00318161800c6057e0031855b800c6006201c385578070e027e0b948095c32fc02570bed0095c2cc4025704330095c1fac025700110095c1144025704170095c104c025705b30095c107c025704230095c023402570d670095c26e4025702c70095c347c025702850095c2444025700310095c25d402570aaf0095c04e40257013d001fc327c0875) (ReplayFast.packedGroup 3 0x7eb006ec114401bb0d1f006ec0b1401bb041d006ec106401bb0415006ec0d1401bb0285006ec097401bb0263006ec04ac01bb0683006ec072401bb07d1006ec2d9401bb00dd0072c144401cb015f0072c278c01cb0ab50072c151401cb042b0072c10ec01cb06ef0072c038401cb016d0072c0d0c01cb09030072c022401cb02a10072c025401cb00f70072c04bc01cb0a590072c0fcc01cb09730072c28e401cb04a50072c039402d7045d0273404ae1a3e012b8131804ae04ba012b865f804ae0866012b85f6804ae0022012b83a7804ae0826012b820b804ae0836012b837c804ae0872012b8485804ae1662012b83f5804ae08a2012b820e804ae0832012b81a2804ae0256016b82f1805ae0856))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdd820a8037601ba00e5853080396169a00e5859980396053200e580e3803960d0600e5824e8039607fe00e5867a8039608ae00e5859e80396012e00e5833980396005200e5839d8341201bb0bed006ec004401bb074f006ec104c01bb0417006ec106c01bb0cbf006ec10cc01bb06eb006ec1be401bb06dd006ec10e401bb0437006ec2cc401bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdd85f680376002200dd83a780376082600dd820b80376083600dd836e80376121e00dd838180376121600dd821b80376166200dd83f58037608a200dd820e803760832) (ReplayFast.packedGroup 0 0xdd868f80376197e00dd8219803760872))))))
def a1 : List (Nat × Nat) := [(8,0xe402080c003a011), (24,0xd620e0060820408201d), (31,0x3b587142000ff078838018209c03e01e009e041), (70,0x3b51ac0cba5a70e285801c008002b013c04001d), (110,0x6b007883901c00c0040010406001d), (157,0xcba1c5070030010007d03c810405e01f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d006fc2e1c01bf0b8d01f9402b6022a00ad807b802b6012a00ad868f802b6197e00ad8219802b6087200ad85f6802b60e9e00ad8209802b6082e00ad820d802b60dba00ad8487802b60df200ad821b802b6083e00ad8211802b6166200ad83f5802b608a200ad8164802b6050a00ad83e8802b616ca00ad8288802b602be00ad82a2802b6050600ad80b6802b60e6e00ad8481802b603d200ad869b802b61a7200ad824e802b6087600ad819e802b6191600ad85cd802b60aa200ad8306802b6015a00df806f81bb2011b0bed0046c0044011b074f0046c104c011b04170046c106c011b0cbf0046c10cc011b07030046c10dc011b0b310046c1fac011b04510046c347c011b041d0046c1064011b04150046c0b24011b03450046c023401cb06830072c2cf401cb00e50083c0a64020f01c50083c0ffc020f0d03024e4039617da00e5859880396197e00e58219803960fd600e5820e80396083200e5820a80396002200e58046803960d0600e583a780396082600e5820b80396083600e5837c803961a3e00e5821c80396121600e5822880396068a00e580728041e07fe010780448041e08ca0107803c8041e067e010781a08041e093a0107822b8041e08a6010783408041e0716010783e58041e0ada010784208041e032607c88072c32fc01cb04330072c10dc01cb0bed0072c004401cb074f0072c104c01cb04170072c106c01cb0b310072c1fac01cb041d0072c106401cb04150072c023401cb06830072c2cf401cb06030072c347c01cb04390072c1b7401cb090f0072c1bac01cb07030072c1c2c01cb000d0072c242c01cb041f0072c108c01cb04510072c0b2401cb03450072c025401cb00f70072c04bc01cb00c30072c0394020f042b0083c143c020f07c30083c0b04020f02510083c240c020f02a10083c23ac020f04a50083c1504020f04ed0083c0cec020f05210083c161c020f003b0083c02b4020f05f10083c11cc0c2d00e585f6803960e9e00e5820980396082e00e5820d80396197e00e58219803960e0600e5836e80396087200e5821b80396166200e583f58039608a200e5868f80396083a00e581d68039604a600e584a18039601ba00e5803c8039600ee00e5822b80396093a00e581c580396048a00e580dc80396032a0900806ec32fc01bb0bed006ec2cc401bb0433006ec1fac01bb074f006ec104c01bb0417006ec114401bb02c9006ec0d1401bb0d03006ec2d5c01bb049d006ec0a0c01bb038b00db4030e0e1600c3820f8030e084600c382368030e0bc600c384498030e0c0e00c382278030e0e120b768046c347c011b0cbf0046c10cc011b04390046c2fb4011b00110046c1d3c011b04130046c105c011b041b0046c1b74011b090f0046c1be4011b000d0046c242c011b04370046c2cc4011b07eb0046c1144011b062b0046c1044011b041d0046c0d14011b02850046c0724011b07d10046c2d94011b05110046c057c011b05450046c05b4011b07370046c240c011b01e90046c0a84011b0d370046c34e4011b049d0046c143c011b033d0046c094c011b00890046c250c011b009d0046c03dc011b01150046c090c011b008d0061c24040187043b0061c030c01bb06f7006ec2e2c01bb0d3d006ec065401bb056d027b4030e082600c3820b8030e083600c3865f8030e086600c383818030e084a00c3821c8030e086e00c3867a8030e0f3200c386468030e0f0600c3836b8030e087e00c386138030e051609d68006c32fc001b04330006c10e4001b04370006c2fb4001b0b310006c1fac001b00110006c1d3c001b04130006c105c001b04510006c106c001b0d1f0006c1074001b04190006c1054001b02cb0006c0b24001b03450006c0374001b095f0006c00340187057d0061c34c401870ba10061c09a401870b4d0061c0a64018701c70061c1274018706830061c0ffc018704570061c025c018700290061c2eb401870d290061c028c018706db0061c1d8c0187003302984003601ba000d868f80036197e000d8219800360872000d848580036086e000d85f6800361662000d83f5800360022000d83a7800360826000d820b8003608a2000d820e800360832000d820a800360c4a000d80068030e018600e584878039614c200e585a680396166600e5814c80396038e00e583ba803960d0600e5824e8039607fe00e5822b803960c9a00e5804b80396005200e5829880396006607628061c32fc018704330061c10dc01870bed0061c2cc4018707eb0061c1d3c018704130061c105c018704510061c106c01870d1f0061c0b140187041d0061c1064018702cb0061c0b24018703450061c0f04018703c70061c2574018705570061c30e4018700f70061c0224018702970061c0d0c0187033f0061c2f2c08a5000d806e800360c4a000d8243800360bc6000d85f6800361662000d865f800360866000d83f580036083a000d820c80036082a000d80088003612be000d831d800360572000d821c80036086e000d83a7800360826000d820b8003608a2000d868f800360592000d81a28003604ba000d8131800360856000d821d8003601c2000d81a1800360112000d804a8003601ee000d8097800361096000d8423800360a9e000d861c800360db2000d851c800361036000d838a80036191e000d806a800360186000d81a380036056a000d8223800361782000d8083800360886000d83768003608d2000d800680396088200e580fa80396032e054a806ec347c01bb0cbf006ec10cc01bb0439006ec242c01bb0437006ec2fb401bb0b31006ec1fac01bb0011006ec1d3c01bb0413006ec105c01bb0451006ec106c01bb041d006ec106401bb0415006ec0b2c01bb0345006ec1b7401bb06f9006ec1c0c01bb00dd0072c34c401cb0ba10072c09a401cb02990072c072401cb01c70072c127401cb03ff0072c1a0c01cb04570072c0cf401cb00970072c00a401cb07650072c1da401cb073b0072c21bc01cb0d050072c2ebc01cb00b30072c115401cb066f0072c35d40c5d) (ReplayFast.packedGroup 3 0xad006fc0a6401bf01c9006fc071c01bf03ff006fc1a0c01bf0b85022b402b6002200ad85f6802b6011a00ad84f1802b61a3e00ad865f802b6086600ad821c802b60e9e00ad8209802b6082e00ad820d802b60dba00ad8487802b6121600ad8598802b60fd600ad8228802b6083a00ad820c802b6068a00ad80568037e011200df819e8037e068600df819f8037e093a00df821d8037e1a7604528056c32fc015b04330056c10dc015b0bed0056c0044015b074f0056c104c015b04170056c106c015b000d0056c2cc4015b07eb0056c1074015b04190056c1054015b008d0056c303c015b07090056c2ad4015b09e30056c1b74015b0d1f0056c10e4015b090b0056c03dc015b00ad006fc1a0c01bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d8046802b614c200ad85a6802b6053200ad80e3802b60d0600ad81ff802b619ea00ad822b802b60f3200ad859b82e42011b000d0046c32fc011b04330046c10dc011b0bed0046c2cc4011b07eb0046c0044011b074f0046c104c011b04170046c1144011b041b0046c347c011b041d0046c1064011b04150046c0234015b0c0f0056c2ad4015b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d8008802360e9e008d820980236082e008d820d802360dba008d848780236001a008d848580236086e008d8598802360fd6008d822880236083a008d820c80236082a) (ReplayFast.packedGroup 0 0x2361a3e008d865f802360866008d821c8023617da))))))
def a2 : List (Nat × Nat) := [(6,0x3c41c80c0040010406001d), (70,0x35803901c00c0040010406001d), (97,0x3b51ac0cba1c50a083c01c008002f013c060020), (110,0x5540a083e817c0bc02f013c08203e00f8074020004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b0023c1c0c008f06eb0023c243c008f0a610023c2d34008f0b330023c0a64008f01c70023c2ef4008f06830023c1274008f070f0023c115c008f02bd0023c0cf4008f00950023c025c008f009d0023c027c008f00290023c1eac008f07670023c1cec008f086f0023c3414008f05bf0023c02cc008f07190023c1994008f053f0023c14a4008f077d0023c114c008f00470046c244c011b047b0046c0d6c011b00390046c2d2c011b031f0046c019c011b06810046c148c011b027f035b400361a3e000d865f800360866000d821c800361216000d821b8003617da000d8598800360fd6000d8008800360e9e000d820980036082e000d8228800360836000d820e800360832000d820a800360596000d816480036068a000d800680236011a00af84af802be0c8e00af8095802be02d600af810f802be015e00b18422802c6093a00b1819e802c6011200b1804b802c6022a00b186a1802c614c200b185a6802c6053200b180e3802c60d0600b1822b802c6175a00b18014802c61a5200b18051802c60ec600b1836d802c6006605308057c2cc4015f0cbf0057c10cc015f02c90057c347c015f0bed0057c1fac015f00110057c1d3c015f04130057c105c015f04510057c10dc015f008d0057c0034015f06470057c04ac015f016b0057c121c015f05e30057c18ec015f04390057c1074015f03450057c097c015f02650057c10ac015f043b0057c0d0c015f035d0057c0224015f009d0057c0454015f01230057c04bc015f0a310057c21f4015f06e70057c02c4015f00af00b6c0a6402db01c700b6c071402db045700b6c127402db052900b6c1c4c112900af8046802be197e00af8219802be068a00af8598802be090e00af82f1802be1a3e00af8164802be17da00af83f5802be002200af83a7802be082600af820b802be08a200af821b802be001a00af8323802be025600af80b5802be04ca00af821d802be068600af8044802be022a00af820d802be087200af812f802be085600af831d802be146200af8058802be165600af8057805b60dce016d86a1805b6025e016d8091805b6012e016d81ae805b6083a016d820c805b6082a016d80b68065e093a019782548065e16520197831a8065e0d36019782ea8065e0cb2019783518065e069a019783408065e19ca019783418065e00ee053080b6c023402db048700b6c32fc02db043300b6c10dc02db02c900b6c003402db064700b6c0d1402db0b3100b6c178c02db0d1f00b6c2fb402db07eb00b6c004402db074f00b6c104c02db041700b6c114402db012b00b6c05ac02db026500b6c10ec02db034300b6c022402db011500b6c21f402db044700b6c106c02db0d4300b6c04bc02db025f00b6c10ac02db035d00b6c10e402db021f00b6c18ec02db090b00b6c107402db041900b6c0e2c02db0b6d00b6c2e5c02db045500b6c0abc02db08390480405ae0c4a016b8063805ae1926016b861c805ae0c9a016b83f7805ae07e6016b81538167a0257008d0095c121c025705e30095c0034025706470095c347c02570cbf0095c10cc025704390095c242c025704370095c2fb402570b310095c1fac025700110095c1d3c025704130095c105c025704510095c106c0257041d0095c1064025703450095c03dc025701190095c0ffc025700890095c350c025702990095c0cf4025703430095c0cfc0257090f0095c12740257043b0095c34ec08a5010783128041e19260107861c8041e0c9a0107812d81fba011b000d0046c347c011b0cbf0046c10cc011b04390046c242c011b04370046c2fb4011b0b310046c1fac011b00110046c1d3c011b04130046c105c011b04510046c106c011b041d0046c1064011b04150046c0d14011b06dd0046c1c0c011b090f0046c0234020f01070095c298402570b4d0095c2ccc025702990095c071c025706830095c1274025703ff0095c115c0257033d0095c0254025700970095c0274025700290095c2cdc025707ab0095c19940257066f0095c14a4025707690095c1cec025704530095c011c0257086f0095c11ec02570b4f0095c00e40257031f0095c1a04025703fd0095c148c0257027f035b4041e011a010785f68041e0022010783a78041e08260107820b8041e08360107865f8041e0866010783818041e001a0107821b8041e1662010783f58041e08a20107868f8041e083a0107820c8041e082a0107812f8041e04ca01078083804ae0532012b80e4804ae038e012b80e2804ae07fe012b8341804ae08ae012b824e804ae012e012b804e804ae022a012b8072804ae0052012b83d5804ae0e760d048083c32fc020f04330083c2fb4020f00110083c1d3c020f04130083c105c020f041b0083c1be4020f06dd0083c10e4020f0b310083c1fac020f04510083c347c020f041d0083c1064020f04150083c0d14020f01070095c0224025702970095c0cf40257033f0095c0d040257049d0095c114c025706810095c0e2c025708410095c1bfc025707c90095c240c025707ed0095c275412010107868f8041e011a010781328041e04be010785f68041e0022010783a78041e08260107820b8041e08360107865f8041e0866010783818041e0df20107836e8041e001a0107821c8041e086e010785988041e0fd6010782288041e083a0107820c8041e082a010781648041e068a0107804a8041e01260107804b8041e013e0107808a8041e0246010780978041e015a010782158041e0876010786a38041e0686010783408041e19ca010783418041e01be0107824e8041e00ee010780728041e0ed2010786818041e181e010784378041e16e60107839d8041e016a0107859d8041e007608028072c1bac01cb04390072c10dc01cb041f0072c108c01cb00b30072c1c6401cb0b7303cc4037e086600df82098037e082e00df820d8037e0df200df836e8037e093e00df81c58037e073a00df837f8037e120600df84ea8037e120200df83f68037e107200df83e48037e10820bbe8056c107c015b04230056c2e0c1125) (ReplayFast.packedGroup 3 0xcbf0057c10cc015f02cb0057c34c41975008d8243802360bc6008d825580236058e008d868f80236197e008d8219802360872008d84858023617da008d8598802360fd6008d83a7802360826008d820b8023608a2008d816580236134a008d8312802361ada008d809f802360272008d8343802360856008d84d480236075a008d8697802360492008d81f6802360e4a008d82b2802360392008d80e380236177a008d82ba8255a008f000d0023c0b1c008f0d1f0023c32fc008f04330023c10e4008f090b0023c10dc008f0bed0023c0044008f074f0023c104c008f04170023c106c008f041f0023c108c008f0b310023c1fac008f04510023c1074008f04190023c1054008f03450023c1b74008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd820a800360596000d816480036068a000d821b800360872000d848580036001a00338163800ce008e003384af800ce011a0033810f800ce108a0033824e800ce015e0033814c800ce0392003380e3800ce0e1e00338341800ce08ae0033804b800ce175a00338014800ce1a5200338051800ce0db6003383b1800ce006605308057c347c015f) (ReplayFast.packedGroup 1 0xd865f8003617da000d8598800360866000d83f5800360022000d83a7800360826000d820b8003608a2000d820d800361a3e000d820e800360832))))
def a3 : List (Nat × Nat) := [(6,0xe4060010406001d), (70,0x35883901c00c0040810403a010), (86,0xed465d0e285c01f80f8078020009e030), (87,0x6b1072038419e0be05d820408201d), (111,0xed66b02fd17442820ff07e03e01c80cf05f02ec16e09904000f0074030), (114,0x358197438a17007e03e01e00c0040017c06001f), (131,0x1ac42c010107f8380100050027811404001d), (181,0x1ac42c00ff07002ec100071027811404001d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa610058c1f84016302b70058c246c016304570058c1bdc0163008f0058c02640163009d0058c027c016301150058c2dcc01630c0f0058c1b5c1a2100a385f68028e002200a380198028e093a00a3819e8028e0e9e00a382098028e082e00a3820d8028e083e00a3865f8028e166200a382198028e0fd600a382288028e001a00a3868f8028e0dba00a380178028e153a00a382258028e0e0600a380de8028e058a00a3820e8028e083200a3820a8028e059200a381a28028e050a00a381548028e121a00a383418028e00ee00a380478028e01ee00a386818028e13c600a3855a8028e143200a383778028e01c203f28019c2fb4006700110019c1d3c006704130019c105c0067041b0019c107c00670cbf0019c2cc4006704330019c1fac006704510019c003400670d1f0019c1b740067002f0019c2a740067044b0019c0a14006704b90019c0e9c006701bd0019c1074006704190019c1054006703450019c127c006703990019c352400670b6f0019c28f400670c210019c2534006706830019c356c006702b70019c115c00670b3d0019c00a4006700790019c011c00670b430019c0d0c0067009d0047400be197e002f8219800be17da002f8008800be0e9e002f8209800be082e002f820d800be0df2002f836e800be1a3e002f8598800be0fd6002f8228800be001a002f80de800be083a002f820c800be082a002f81a2800be03a6002f8019800be005e00a3824e8028e067a00a380478028e0dee00a3803b8028e123600a3852781a0a005f00330017c00bc01470d1f0051c0034014702610051c07440147026b0051c099c01470cbf0051c10cc01470bed0051c00440147074f0051c104c014704170051c106c014706f90051c1b7401470b310051c1fac014704510051c06f40147041d0051c1064014704150051c0d140147049f0051c3524014706830051c2cf4014700470051c0d0c0147008f0051c01e4014704570051c287401470b5f0051c09ec014700a30058c02c4022f01170095c1ef40257078103064045e06ba011785f68045e0022011783a78045e08260117820b8045e08360117865f8045e0866011783848045e001a011781648045e0596011781668045e0e160117820f8045e0846011782368045e05c2011782278045e1226011782378045e0d8a0117808b804ae026a012b84fd804ae1062060c8059c107c016704230059c11b4016705e30059c02b40167044f0059c046410c900b1865f802c6086600b18023802c617da00b183a7802c6082600b1820b802c6083600b18598802c605ca00b18215802c6191600b1808c802b201470cbf0051c10cc01470bed0051c1d3c014704130051c105c0147041b0051c2cc4014707eb0051c1074014704190051c105401470d1f0051c1144014701bd0051c1b740147049f0051c3524014706830051c2cf4014706f90051c18ac014704110051c3294014703450051c1e64014706770051c22c4014702df0051c1e74014708650051c219c0147060d0051c0494014706810051c15a401470d1702294011e17da004783a78011e08260047820b8011e0836004785988011e0876004781718011e05da004782f18011e015a004783778011e023208648019c00bc00670d1f0019c0034006702610019c073c0067026b0019c099c00670bed0019c00440067074f0019c104c006704170019c106c00670cbf0019c10cc006707030019c2cc4006707eb0019c1144006703a70019c06f4006702c50019c1074006704190019c1054006702c90019c0d14006700950019c024c006700f70019c0454006701230019c04bc006700ad0019c27740067043b0019c351c006706810019c00cc008f049d0023c011c014706830051c2cf4014700770051c340c01470c0f0051c322c1569004785f68011e0022004781a28011e197e004785988011e0866004783f58011e083a0047820c8011e1a3e004783a78011e08260047820b8011e08a2004780068011e037a004781d38011e04ce004780e78011e04c20047820d8011e005e004781358011e022a004780568011e082a0047821d8011e025e0047804a8011e0126004780918011e058a004784ee8011e1a8e004783408011e00660047824e8011e06860047804f8011e013a0047804c8011e03a60047837c8011e0dba004784868011e12da004786368011e04f60047822b8011e0dee0047859b8011e164e0047860783442006704330019c104c006704170019c106c006706f90019c1b740067049f0019c0e2c006706ff0019c240c006702510019c296c006707c90019c0554006708410019c12d400670bbf0019c20e41201002f868f800be001a002f8130800be03a2002f8135800be04ce002f85f6800be0022002f83a7800be0826002f820b800be0836002f8598800be197e002f8219800be0fd6002f820e800be0832002f820a800be068a002f8545800be1542002f868a800be0d06002f8306800be08ae002f803c800be005e00338047800ce066a003381a1800ce05c600338175800ce05da003385a481982005f0bed0017c2cc4005f0cbf0017c10cc005f07eb0017c1074005f04190017c1054005f0a8b0017c1a0c005f074f0017c104c005f01d10017c105c005f0d150017c115c005f00790017c106c005f0aa10017c1834005f041f0017c112c005f0d1f0017c0984005f02670017c1c0c005f04510017c0254005f00970017c03dc005f012f0017c011c005f0d010017c00cc005f049b0017c1274005f05310017c200c005f002f0051c00e408f50047868f8011e04d6004781338011e197e004782198011e0dd60047836e8011e037a0047820f8011e0846004781628011e1416004785a08011e0bc6004785498011e0876004781ae820c20067012f0019c03dc006700970019c0254006700790019c347c006702610019c073c006702670019c32fc00670bed0019c2cc4006704330019c1fac0067074f0019c104c006704170019c114400670d010019c126c00670a090019c14bc006702510019c0a0c1451) (ReplayFast.packedGroup 4 0x14c2fb4005300110014c1d3c005304130014c105c0053041b0014c32fc005304330014c1c0c005306dd0014c347c00530b310014c1fac005304510014c0034005301bd0014c107c0053041d0014c1064005304150014c0d140053002f0014c09b40053091d0014c2a74005309890014c356c00530a610014c112c005307e10014c0adc0053091b0014c115c005300290019c1274006706f70019c0cf40067008f0019c02640067009d0019c027c006701150019c2dcc00670c0f0019c1b5c1a21002985f6800a616620029865f800a60866002983f5800a6083a00298008800a60e9e00298209800a61a3e0029820b800a608a200298006800a6037a00298017800a604da0029820d800a60dba0029848e800a614c20029848d800a608ae0029815b800a61312002986ad800a60fc20029820f800a6153a00298225800a60c5600298208800a6194a0029820c800a6082a002981a2800a6093e002986a4800a60d0600298014800ce00f2003385a1800ce013a00338089800ce011e003385b9800ce0686080e8017c2fb4005f00110017c1d3c005f04130017c105c005f041b0017c32fc005f04330017c1c0c005f06dd0017c347c005f0b310017c1fac005f04510017c0034005f01bd0017c107c005f041d0017c1064005f04150017c0d14005f02850017c00bc00670a9d0019c12e40067044b0019c00cc0147049d0051c0cf4014700a30058c356c0163))
def a4 : List (Nat × Nat) := [(20,0xd600e4040010406001d), (35,0x6b00e283f01f00f007002000f005e0278104060010), (89,0xed465d0e283f01f00f007002000fa05e028013c060020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b82f18012e17da004b85988012e0fd6004b820e8012e0832004b820a8012e0022004b84af8012e1a3e004b83a78012e0826004b820b8012e08a2004b80de8012e068a004b81428012e1222004b80258014e057e005386b48014e007e005381548014e00a600b78341802de014600b78513802de067a00b78047802de012a00b782a78340a014703b90051c0eec08c5005381428014e197e005382198014e005e005380148014e090e005382f18014e0066005380068014e1a3e005384888014e00960053815f8014e007e005381618014e17da005385988014e0fd6005380088014e0e9e005382098014e082e005382288014e037a005386b48014e0746005381648014e0596005381668014e083a0053820c8014e082a0053831c8014e0e76005384af8014e0c6e0053820d8014e058a005384868014e18f6005380ed8014e03b2005381e38014e19ee005383c38014e17a6005382588014e13960053857d8014e01de005380798014e01ea005385728014e093a005385098014e12ce0d108025c00cc0097002f0025c00a4009706250025c121c009705e30025c2fb400970b310025c32fc009704330025c1fac0097041d0025c1064009704150025c00440097095f0025c1d3c009704130025c105c009704510025c0034009703a70025c347c009701bd0025c0b14009702c90025c0d14009702850025c10ec00970c870025c1d6c0097095d0025c02f4009700950025c04bc00970a190025c29840097054f0025c25cc0097090d0025c0b04009700dd0341400ce005e00338014800ce0c4a00338243800ce0bc600338006800ce1a3e00338162800ce04ce00338135800ce0eb2003384ee800ce018e0d548017c32fc005f0bed0017c2cc4005f04330017c1fac005f00110017c1d3c005f04130017c105c005f04510017c0034005f03a70017c347c005f01bd0017c1074005f04190017c1054005f02cb0017c0a14005f0a8b0017c1a0c005f002f0019c00cc009700770025c01e40097049d0025c115c009703990025c0e2c0097091b0025c299c00970a1f0025c2cfc00970b6f0025c27cc009703c70025c0f24009702590435400ce005200338243800ce0bc60033865f800ce08660033868f800ce0f660033821d800ce068600338312800ce17da00338598800ce0fd600338008800ce0e9e00338209800ce082e00338228800ce001a003380de800ce050a00338545800ce147e00338215800ce01c20033820e800ce08320033820a800ce0d0600338550800ce12be00338164800ce068a003383ad800ce139a0033804a800ce012e0033807b800ce025e00338425800ce108e003381a8800ce130e003383b6800ce176a0033801d800ce10aa00338297800ce07ea0033818e828d2005f00290017c121c005f05e30017c32fc005f04330017c347c005f07b30017c10ec005f0bed0017c2cc4005f07eb0017c0044005f074f0017c104c005f04170017c1144005f000d0017c06f4005f02850017c2a2c005f0a3f0017c10ac005f035d0017c1074005f04190017c1054005f06830017c1894005f041b0017c0b14005f02cb0017c0b24005f03450017c0744005f07590017c00bc006700790019c115c00670a670019c2e2c00670c1f0019c0284006709870330400be001a002f8014800be1a3e002f8162800be0eb2002f8135800be090e002f82f1800be197e002f8219800be0f66002f821d800be0686002f8312800be17da002f8598800be0fd6002f8008800be0e9e002f8209800be082e002f8228800be037a002f8142800be1516002f851f800be0856002f8070800be06ba002f831d800be0836002f8164800be068a002f83ad800be139a002f8091800be1096002f8423800be1462002f81a8800be0202002f8081800be01aa002f8259800be088e002f844a800be0886002f860f800be0b56002f84768127200530d1f0014c32fc00530bed0014c2cc4005304330014c1fac005300110014c1d3c005304130014c105c005304510014c0034005301bd0014c106c0053062b0014c104400530ca50014c1b74005300290017c00bc0067091d0019c262400670d5b04fb400be197e002f85f6800be1662002f8219800be0fd6002f8008800be0e9e002f8209800be082e002f8228800be001a002f868f800be0836002f836e800be0052002f8163800be153a002f8042800be0102002f84dc800be0e06002f837c800be037a002f820f800be0846002f8236800be0c56002f8208800be194a002f8162800be083a002f820c800be082a002f8165800be068a002f8142800be0972002f84fb800be18ce002f8488800be1ab6002f81d1800be144e002f8154800be121a002f8341800be005e003384b0800ce0b9a00338025800ce00a600338060800ce006600a3822b8028e143a00a3850f8028e034200a385158028e08a600a383d88028e175600a3814e8028e014600b7850c802de027200b78058802de13f600b78306802de020a083e8058c267c016306d3043b4028e0dd600a383858028e083e00a382118028e059200a3802c8028e016e00a384fe8028e0c1a00a38054820fa00b3099f002cc1b4c0bf100338598800ce197e00338219800ce0052003384dc800ce17da00338008800ce0e9e00338209800ce082e0033820d800ce0e060033868f800ce001a003383f5800ce08a20033836e800ce037a00338315800ce082200338652800ce050a00338163800ce0972003384fb800ce1ab600338154800ce010200338017800ce083a00338488800ce083e00338211800ce08da00338633800ce144e0033820c800ce082a00338486800ce0d06003384b0800ce0b9a00338037800ce00b200338025800ce153a00338042800ce058a00338688800ce12ca00338086800ce02160033850c800ce027208768017c347c005f0cbf0017c2fb4005f0b310017c10cc005f07eb0017c1d3c005f04130017c105c005f04510017c06f4005f02c50017c1074005f04190017c1054005f02850017c278c005f0ab50017c04e41431) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5382198014e0592005381658014e059a005381628014e068a005385f68014e1662005381e08014e03b6005380ec8014e078e005385488014e098e005384e58014e176e005380708014e088e005380998014e10360053851c8014e056a005382218014e09ba0053824582f92009700330025c00bc009700290025c18940097000d0025c32fc00970bed0025c2cc4009704330025c1fac009700110025c1d3c009704130025c105c009704510025c106c00970d1f0025c0b24009702850025c012c00a706470029c05ac00a700c70029c046400a70c870029c350c00a704b903f04012e0066004b80068012e197e004b82198012e0592004b81658012e005e004b81668012e0052004b83128012e090e) (ReplayFast.packedGroup 2 0x16f0cbf005bc2fb4016f0b31005bc10cc016f07eb005bc1d3c016f0413005bc105c016f0451005bc0e9c016f0d1f005bc06f4016f041d005bc1064016f0415005bc356c016f090d005bc1a0c016f0077005bc1274016f039905b74014e0bc60053821d8014e1a3e005384888014e197e))))
def a5 : List (Nat × Nat) := [(20,0x6b0072010406001d), (23,0x3901c0080027010406001d), (25,0x4041c80e0040010406001d), (37,0x3901c008002080f806001d), (41,0x3ab1c0ccba10007c03c41c80e006a8304176080030813c08201d), (44,0x3b51abc258128037819007803801800b4052024), (81,0xe006f835419c09e), (88,0x65d0e284b02500e0037818007803801800b4052024), (91,0x7883901a80c102080fc03a010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f814c800be0052002f8015800be0ce6002f82f1800be1a6a002f8044800be012a002f8048800be187e0cd08015c32fc005704330015c0034005704030015c10dc005704050015c2fb40057077b0015c106c005704170015c104c0057074f0015c2c7c00570a430015c1c140057046d0015c2cc40057044f0015c174400570d330015c038407e5002985f6800a6001a0029865f800a60866002983bd800a608360029820b800a60826002983a7800a60e0a00298236800a60bfe0029847c800a6080600298202800a6059200298598800a608560029821e800a60906002982f1800a615660029860a800a601d20cd08008c32fc002304330008c0034002304030008c10dc002304050008c2fb40023077b0008c106c002304170008c104c0023074f0008c2c7c002304390008c1c14002302c90008c2cc4002303ff0008c0244002300f70008c334400230ab30008c2abc0023042b0008c10ec00230c250008c3124002300d70580400361a3e000d81628003617da000d859880036197e000d8219800360fd6000d8142800360022000d83a7800360826000d820b8003608a2000d8006800a6037a00298014800ae090e002b82f1800ae005e002b8018800ae00560033850c800ce123a00338161800ce1ab60c508015c00a40057000d0015c00bc005700310015c020400570cbf0015c10cc005709b90015c0b1c005704870015c178c00570bed0015c2cc4005707eb0015c1074005704190015c1054005700110015c257c0057063b0015c1d3c005704130015c105c005704510015c0e9c00570d1f0015c06f40057041b0015c0b14005702cb0015c0b240057029f0015c0f04005701db0015c0764005703c70015c1ccc00570c7d0015c272c00570afb0015c1bec005706830015c244400570d4b0015c2584005709ab0015c1b6c005706810015c0e8c00570d690015c26dc005707870015c2f4c005709090015c1b24005704530015c1274005702bd0015c0114005705cd0015c00ac0067006f0386400be0052002f8243800be0bc6002f868f800be197e002f85f6800be1662002f8219800be0fd6002f8008800be0e9e002f8209800be082e002f8228800be001a002f80de800be058a002f820e800be0832002f820a800be068a002f8142800be005e00338136800ce00960033850c800ce123a00338161800ce1ab600338530800ce0fc20033848d800ce08760033822b800ce068600338019802de011e00b7803c802de0dee00b7803a802de1a9206828019c32fc006704330019c0a1400670d1f0019c2fb400670b310019c1fac006700110019c1d3c006704130019c105c006704510019c0034006701bd0019c0b14006700290019c121c006705e30019c012c00670a190019c0b0c0067002f0019c247400670d5b0019c1f840067043b0019c0d74006703430019c191c00670033005bc09b4016f063b005bc0b24016f0345005bc0454016f0123005bc04bc016f087d005bc28cc016f0447005bc18fc016f0443005bc2254016f097d005bc20bc016f024f005bc1274016f0a77005bc239c0b55004b80068012e197e004b82198012e0592004b81658012e0066004b81668012e1a3e004b80178012e04da004b80148012e090e004b82f18012e0e56004b85f68012e1662004b83f58012e0022004b83a78012e0826004b820b8012e08a2004b820d8012e058a004b820e8012e0832004b820a8012e0782004b81e38012e1522004b837d8012e009600b78323802de16f200b78615802de18de00b786a1802de06ba00b780bf802de024e00b7809a802de0d0200b783b0802de10620cb08025c00cc00970bed0025c2cc400970cbf0025c10cc009707eb0025c1074009704190025c1054009700110025c00bc0097000d0025c1ccc009706830025c00a40097095f0025c1d3c009704130025c105c0097041b0025c0b24009702cb0025c076c009701d90025c2bec009709610025c0f24009703c70025c077c0097029f0025c347c0097026d0025c1144009703a70025c06f4009702850025c244400970d4b0025c1a040097004b005bc01dc016f0079005bc1274016f0457005bc0e64016f038b005bc2f84016f0a1f005bc27cc016f025904354012e0682004b81a28012e1662004b80478012e012e004b833381d8a0067000d0019c347c0067002f0019c09b4006700290019c121c006705e30019c32fc00670bed0019c2cc4006704330019c1fac006700110019c1d3c006704130019c105c006704510019c06f40067041b0019c1074006704190019c1054006702850019c2a2c00670a3f0019c1ecc006706830019c10ac0067043b0019c00cc009706470025c012c016f0a9d005bc2474016f0c1f005bc2984016f00e3005bc040c016f091b005bc2734016f007901694012e0052004b865f8012e0866004b868f8012e17da004b80088012e0e9e004b82098012e082e004b820d8012e1662004b83f58012e08a2004b80068012e037a004b80178012e04da004b80198012e0c8e004b82438012e0bc6004b83d98012e0876004b81428012e1516004b851f8012e0856004b820e8012e0832004b820a8012e0d06004b85508012e1322004b86588012e1216004b810f8012e01c6004b80818012e108a004b84e68012e00ee049c8019c244400670d570019c247414c1002f8014800be090e002f82f1800be0c76002f868f800be197e002f85f6800be1662002f8219800be0fd6002f8008800be0e9e002f8209800be082e002f8228800be001a002f80de800be0836002f8162800be0592002f8142800be0c4a002f8017800ce0066004b8025802de016e00bd8323802f602d600bd8063802f6023200bd86a1802f6143200bd825c802f60fc20d54805bc32fc016f0433005bc0b24016f02cb005bc0b34016f0d1f005bc2fb4016f0b31005bc1fac016f074f005bc104c016f0417005bc1144016f01bd005bc106c016f041d005bc2444016f00b7005ec0efc017b03c7005ec014c017b075d005ec35a4017b06f7005ec31ec0145) (ReplayFast.packedGroup 3 0x2f81de800be005e0033814c800ce036e003383d4800ce0716003382d7800ce0aba00338118813aa005f0cbf0017c10cc005f000d0017c100c005f04370017c1014005f0bed0017c1dec005f041b0017c105c005f04130017c1d3c005f0b1f0017c10e4005f07050017c0ab4005f02c90017c2cc4005f03ff0017c0244005f01150017c3344005f0ab30017c2e7c005f0aaf0017c2e54005f043b0017c30a4005f09130017c2b9c005f046f0017c22341601001185f680046001a0011865f800460866001183bd8004608360011820b800460826001183a78004608720011821b80046080600118202800460e0a0011868f800460592001181a28004616620011815c8004604ba00118404800460022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf70019c334400670ab30019c2abc0067042b0019c0384006703f30019c30fc0067067305aa400be0022002f8006800be197e002f8219800be0ef6002f820d800be1a3e002f8164800be0596002f80ee800be0872002f8487800be07c2002f81ef800be080a002f81ec800be050a002f8287800be075a002f8129800be11a2002f8271800be07aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4370019c101400670bed0019c1dec0067041b0019c105c006704130019c1d3c00670b1f0019c1c14006702c90019c0d1400670b310019c0ffc006700950019c02440067) (ReplayFast.packedGroup 0 0x670cbf0019c10cc0067000d0019c100c0067))))))
def a6 : List (Nat × Nat) := [(6,0x72010406001d), (8,0x6b008083c41c00c0040010406001d), (20,0xd600fc07c038010007c027810406001d), (21,0xe046b0070030010007d038010406001d), (23,0xd6010107c03801800bb040010406001d), (25,0x6b007e038018008002080f806001d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b005ec31b40d9d00b785f6802de082e00b78209802de0e9e00b7865f802de086600b78165802de001a00b781f1802de07be00b78164802de068a00b78142802de166200b78074802de199a00b7852f802de183a00b7866e802de0b6e00b780138286a00df0d1f0037c004400df0cbf0037c10cc00df02c90037c0b2c00df000d0037c077400df02850037c09ac00df0b310037c011400df0bed0037c1dec00df041b0037c105c00df04130037c1d3c00df0a750037c099c00df00290037c012c00df0a730037c0d0c00df04030037c101400df0b1f0037c16cc00df01bd0037c1c1400df03450037c1ba400df0d5f0037c025400df00f70037c307400df0c150037c19cc187d004585f680116001a0045865f801160866004583bd8011608360045820b801160826004583a7801161a3e00458008801160b66004580de8011608060045820280116139e00458142801160592004581658011603ba0045853a8011603c20045838280116166200458545801161542004583d9801161116004583a1801160b5a0045822280116002600458019801161512004586af80116155e004582418011606260045807180116095e004584e680116015605248019c106c00670a4b03a940046197e0011821980046001a0011820180046080a001185f6800461662001183f580046086e00118008800ce0b6600338228800ce0922003383bd800ce11120033820b800ce0c9a00338209800ce19de074e8008c32fc002304330008c10e4002304370008c0b24002302cb0008c0034002301dd0008c100c002304050008c347c00230bed0008c2cc4002307eb0008c1074002303450008c0a14002300110019c121c006706250019c178c006700330022c00ac008b042b0022c011400df043b0037c2d9c00df09330037c2b8c00df0c390037c03dc00df00e90037c0ffc00df00890037c1b3c00df06f70037c0ccc00df03350037c0cf400df041b0037c104c00df08630037c0c2400df0aa9024e40116002200458243801160bc60045814280116197e0045821980116001a0045801980116005600458215801160c4a0045821b801160592004581658011603ba0045820180116080a004581a2801161662004581a18011601120045807b8011610960045861c8011601920cfc8019c0044006704870019c178c006706250019c18ec00670cbf0019c10cc006704370019c0034006704030019c1014006702ad0019c347c006703450019c2fb400670b310019c00bc006700eb0019c03dc006701190019c04cc006703ff0019c0224006702990019c0ccc006703350019c0cf4006703430019c10ec006702630019c096c00670ae30019c191c0067042b0019c20c40067046f0019c1f14006700e10019c20ec00670af90019c0c24006705410019c0a0c006703a90019c0e2c006702c100db400be0c4a002f865f800be0866002f8164800be0596002f80ee800be0806002f8202800be1a3e002f8598800be1926002f8083800be01920cfc8008c32fc002304330008c10e4002302c90008c0b2c0023000d0008c077400230d1f0008c0a140023077b0008c106c002300110017c00ac005f00330017c00bc008b0b670022c24cc0d9d002f85f6800be001a002f865f800be0866002f83bd800be0836002f820b800be0826002f83a7800be086e002f8201800be080a002f8382800be0592002f81a2800be1662002f8014800be0096002f821d800be0686002f8044800be012a002f8048800be01ee002f8668800be155e002f861f800be0ce60c148015c0eb418a5001185f680046001a0011865f800460866001183bd8004608360011820b800460826001183a780046086e001183828004608da0011820180046080a00118156800461a3e0011816480046166200118008800ae005e002b812d800ae048e002b8022800ae0056006f8405801be155e006f8227801be138a006f8489801be19a2006f8237801be021e006f8302801be0c32030e8015c00bc00570d1f0015c096c005702470015c0114005700110015c2fb40057000d0015c32fc005704330015c1dec0057041b0015c105c005704130015c1d3c005704030015c1014005709cf0015c290c005704370015c1c14005702ad0015c0b24005703450015c2cc4005700e10015c00ac00df06730037c1e6400df073d0037c104400df006f005bc2e7c016f0c3f005bc1f34016f0913005bc0444016f0349005bc0d2c016f046f005bc1f14016f06050590401be197e006f8219801be001a006f8201801be086e006f8202801be17da006f83bd801be0836006f820b801be0826006f83a7801be163e006f8165801be07c2006f81ee801be0592006f8598801be19a2006f8675801be01d2006f82da801be0e36006f8151821ea0057002f0015c347c0057025b0015c091c005700450015c038400570cbf0015c10cc0057000d0015c100c005704370015c101400570bed0015c1dec0057041b0015c105c005704130015c1d3c00570b1f0015c290c005702c90015c0b2c005701dd0015c10e40057090f0015c0f7c005701e10015c1c1400570b310015c1fac0057041d0015c0d14005705e50015c17440057002b0037c0fcc00df00eb0037c03dc00df00e90037c03c400df00f30037c297c00df00890037c334400df05b70037c0cf400df033f0037c0d0400df0c3f0037c1f3400df05b10037c16d400df06090037c1d2400df03290037c0cac00df04110037c30dc00df0d070037c04240a59004b82018012e080a004b858f8012e1486004b83828012e08da004b81648012e0bc6004b85598012e089e004b82e88012e19a2004b80708012e01d203f28022c32fc008b04330022c0034008b04030022c10dc008b04050022c2fb4008b077b0022c106c008b04170022c104c008b074f0022c2c7c008b0a430022c0b2c008b03e10022c0f74008b07050022c0b24008b0b310022c10ac008b04830022c178c008b0ab30022c1744008b0cd10022c33ac008b00e90022c16d4008b09ff0022c0a8c10f5) (ReplayFast.packedGroup 3 0x6f868f801be0022006f853a801be0e0a006f8236801be0806006f8202801be055a006f8598801be04ce006f8135801be0052006f8037802f6101600bd8557802f6089e00bd84e2802f6122600bd8668802f608de00bd8087802f60c0a00bd830c80c3a00df0d1f0037c004400df0cbf0037c10cc00df02c90037c0b2c00df000d0037c077400df02850037c09ac00df0b310037c011400df0bed0037c1dec00df041b0037c105c00df04130037c1d3c00df0a750037c099c00df00290037c012c00df0a730037c16cc00df04030037c101400df0b1f0037c02dc00df01bd0037c078400df00e10037c01bc017b0c49005ec0fcc017b02a3005ec0364017b02a9005ec039c017b0749005ec1f8c017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2850014c0b24005302cb0014c077400530a750014c100c005307050014c0b1400530b310014c286400530029005ec317c017b0b67005ec2f3c017b07e1005ec357c017b0755005ec31940d9d006f8022801be17da006f8006801be197e006f8219801be0ef6006f820d801be082e006f8209801be0e9e006f8142801be0592006f8165801be03ba) (ReplayFast.packedGroup 1 0x14c01bc005300450014c2fb40053000d0014c32fc005304330014c1dec0053041b0014c105c005304130014c1d3c00530d1f0014c0044005305b30014c06f40053))))
def a7 : List (Nat × Nat) := [(8,0x1c00c0040010406001d), (20,0x1ac01c008003e010406001d), (21,0x7142000fd072838017609c), (23,0x6b10b004041ca0e0040013c08201d), (25,0xcb80ff06a033c18209e042013808203f), (34,0x1ac01c0080027010406001d), (37,0x3b51ac038a0e507002000fa04f018008003a011), (55,0x1ac02020e0040010406001d), (91,0x6340b08304176050027810406001d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430037c16c400df0b67021e4012e075a004b81248224200530bed0014c003400530cbf0014c10cc0053077b0014c106c005304170014c104c0053074f0014c0044005302cb0014c0f74005303df0014c347c005304390014c1a3c005304370014c1c140053046d0014c17fc005304030014c1014005302ad0014c0b2400530b310014c0994005300290025c01140097043b0025c203c00970ab30025c181c00970cd10025c187c0097010f0025c1b0406210045865f801160866004580068011608060045821b80116080a004585f6801160ef60045820d80116082e00458209801160e9e0045858f801160022004581658011607ba004581ef801161a3e0045821c801160d1e00458382801160592004581a2801161662004581a18011606ba004580448011601220045808a801160246004580978011619a2004585ca80116106200458654801161196004583e380116014a0045805a81ee200530d1f0014c0044005302650014c097c00530bed0014c003400530cbf0014c10cc0053077b0014c106c005304170014c104c0053074f0014c10dc005307050014c11b4005305ff0014c23e4005304030014c1014005302c90014c0d1400530b310014c10ac0053043d0014c2acc005303430014c334400530091004440046197e00118219800460596001180068004607ba001181ef800460592001180ee8004608060011820280046055a0011868f80046058a001185f6800461662001183f580046083a0011820c80046082a001181428004600220029853a800a6005200458243801160c7600458312801160bc60045821580116008a004b81668012e098e004b8025801be0e9e006f84af801be0826006f820b801be0836006f8228801be1112006f857d801be037a006f867e801be0232006f8079801be1702006f8323801be0eb2006f826e801be0802006f826b801be056e006f822b801be19f2006f803c801be0dee006f803a801be1a9206828025c2fb400970cbf0025c10cc0097000d0025c1014009704030025c0044009702c90025c0b2c009700450025c0b34009704c70025c0a14009701dd0025c347c00970a750025c00a4009704870025c178c0097042b0025c18940097063b0025c0f74009703df0025c0784009702ad0025c0b1400970b310025c1fac0097041d0025c106400970d630025c0324009704170025c30e40097041b0025c03a4009701190025c222400970b810025c1934009706470025c1d6400970cef0025c1374009704010025c135c009702b70025c115c009701a50025c2974009700270025c337408a50045814280116197e004582198011605920045816580116001a004580ee801161a3e004580088011614ea0045801480116090e004582f1801160856004583128011607ba004580f08011608060045820280116058a004585f6801161662004583f580116083a0045820c80116082a00458545801161542004583d9801160876004580228012e0e9e004b816b8012e05b2004b83418012e0142004b84c38012e0f7a004b83238012e0eb2004b848f8012e034a004b80d18012e165a04548022c32fc008b04330022c2a2c008b00290022c0044008b02c90022c0b2c008b000d0022c0774008b0d1f0022c0b14008b0bed0022c2cc4008b07eb0022c1074008b02850022c01140097004b0037c0a6400df06470037c1d6400df0c4b0037c233400df07530037c2a5400df03a70037c106c00df03990037c2dbc00df0a3d0037c08b410fd004b80228012e050a004b865f8012e0866004b81648012e0596004b80068012e03ba004b868f8012e0022004b853a8012e0052004b82438012e0bc6004b82158012e0f66004b821d8012e06ba004b85508012e1516004b83128012e03c2004b82018012e080a004b85f68012e1662004b83f58012e083a004b820c8012e0096006f83f1801be05ea006f8526801be1062006f8081801be142e006f809a820a2009704870025c178c00970cbf0025c10cc00970d1f0025c1ecc0097043b0025c0d74009704030025c2a84009705ad0025c2a2c009702cb0025c0b24009701e10025c0774009704050025c0d1400970b310025c012c00df00330037c169c00df099d0037c261c0cc1004b82018012e080a004b84448012e087e004b84c38012e0f7a05ba8022c00a4008b04870022c178c008b0cbf0022c10cc008b0d1f0022c1ecc008b043b0022c0d0c008b0aa10022c2a2c008b02850022c0b24008b02cb0022c0034008b01dd0022c0044008b0a750022c10ac008b06250022c100c008b04050022c2a24008b06e90022c32a4008b0d65017a400a600220029865f800a6086600298006800a60e0a00298236800a6059200298165800a603ba00298201800a6080a00298156800a61a3e00298162800a6050a002985f6800a61662002983bd800a60836002982d9800a6082e002980de800a60826002983a7800a6008a002980148012e0096006f8037802f6101600bd8557802f6089e00bd8489802f619a200bd8087802f61abe00bd805b802f6158e00bd8625802f60b6e00bd83cc802f608de00bd84b4829ca016f0d1f005bc06f4016f0cbf005bc10cc016f06cf005bc1d4c016f049f06a4401be0052006f8037802de002200b78006802de197e00b78219802de0ef600b7820d802de0b6600b78022802de080600b785f6802de082e00b78209802de0e9e00b78202802de163e00b7805b802f6059600bd8598802f6189200bd8151802f6017a00c181d181022017b0cbf005ec10cc017b0d1f005ec0044017b000d005ec1dec017b05b3005ec06f4017b041b005ec0b24017b02cb005ec0774017b0417005ec104c017b01e1005ec0114017b0403005ec2fb4017b074f005ec1014017b0b1f005ec2cc4017b00b7005ec00a4017b00e1005ec0fcc017b00e7005ec1f8c017b0d5d005ec127c017b02a9005ec3124017b004b005ec10ec017b00d7005ec0364017b05ad005ec1d24017b07dd005ec1114017b096d005ec31b4017b027b005ec1b3c1491) (ReplayFast.packedGroup 3 0x6cf0050c1d24014300270050c2a9c014305ef0654401d6005200758006801d6197e00758219801d60ef60075820d801d6082e00758209801d60b660075821c801d61a3e00758164801d60596007580ee801d600220075848e801d6068a00758598801d607fe00758044801d605320075819e801d60682007582d8801d60e920075869f801d6147a0075811881d4a00df0cbf0037c10cc00df02cb0037c347c00df000d0037c1dec00df05b30037c00a400df004b0037c2fb400df041b0037c105c00df04130037c1d3c00df04370037c1c1400df046d0037c17fc00df08f90037c100c00df04050037c0b2400df03450037c2cc400df042b0037c2acc00df0cd10037c024400df00890037c0cf400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3dd0014c0f7c00530d1f0014c10e40053068f0014c10dc005302c90014c0774005304030014c1014005307050014c2fb400530b310014c1dec0053041b0014c16cc005304170014c104c0053074f0014c00a4008b006f0022c011400eb00750050c024401430cd10050c2acc01430b950050c10ec01430b670050c24cc01430ab10050c16bc0143) (ReplayFast.packedGroup 0 0x14c004400530cbf0014c10cc005302cb0014c00340053))))
def a8 : List (Nat × Nat) := [(8,0xe0040010406001d), (20,0xd600c0040010406001d), (37,0x2000ff07e839418a0bb), (91,0x31a03501820bb057010407e01d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45847c801160592004580ee8011608060045820280116055a0045816280116050a004585f6801161662004582158011615660045866880116021e004586af80116016e00458563801161896004582db8011616d60045833b80116087a00458303825a2002700110009c347c002700290009c09b400270cbf0009c10cc002702c90009c0b2c0027000d0009c07740027091d0009c0f74002703df0009c100c002704050009c2fb400270b310009c1fac0027041d0009c1064002704150009c2a2c00270aa10009c1ecc002709c10009c0114002704870009c178c0027043b0009c10ac002700130037c0b6400df06830037c0b5400df02d70037c1a3c00df01bd0037c038c00df06470037c040c00df09cd0037c01e400df00770037c0b4400df049d0037c08c414790013865f8004e0866001385508004e001a00138009801be195200748009c01140027006f0009c191c00270d1f0009c32fc002704330009c0044002709c10009c121c002705e30009c10ac002707b30009c10ec0027035d0009c0d1400270b310009c038c002700130044c03440113061f0044c040c0113082d0044c2b74011301310044c25f4011303590299401d6197e00758219801d61a3e007583d9801d6008a00758243801d60bc60075821d801d6068600758550801d6151600758014801d6002200758165801d6001a007581f1801d607c200758164801d603c2007580ee801d6080600758202801d6068a00758142801d617da00758598801d6146e007582dd801d605ea00758185801d6087e0075820d801d600660075820b801d6011e00758687801d6053a007585ba801d60932007580bf801d614f2007582ad801d607ee09ba8037c347c00df0cbf0037c10cc00df00110037c270400df00450037c121c00df05e30037c10ac00df07b30037c10ec00df000d0037c100c00df0aa10037c16b400df00290037c0b2c00df03e30037c0f7400df03df0037c0b2400df01e10037c101400df02850037c2fb400df0b310037c1a3c00df087f0037c0c3400df05a70037c106c00df03a70037c293400df04170037c16dc00df01a30037c23cc00df0a81023e40116197e0045821980116001a00458201801161542004582d6801161a3e004583d98011615160045800880116005200458136801160e0a00458236801160bfe004581658011607ba004581ef801160592004580f08011603ba0045820280116050a004585f6801161662004583bd80116111600458222801160836004582d98011600660045834780116082e004580de80116074e00458209801160e9e004583a1801160026004586af80116008a006f8071801be137a006f80bf801be081a006f8037801d614e600758407801d61566007580688354a00df00e30037c2fb400df04170037c104c00df074f0037c00a400df0cbf0037c10cc00df02c90037c2cc400df03430037c293400df09cd0037c189c00df00ab0037c008c14890045865f8011608660045854580116001a004583bd8011608360045820b801160826004583a18011617da004583a7801160022004581658011607ba004581ef801161a3e00458445801160d1e004581648011603ba004580f08011600520045801980116080a00458201801161542004582d680116088a004584e0801160f66004583828011608da004582ff8011611f20045821580116062a0045821e801161566004580688011606860d0e8014c004400530cbf0014c10cc005302cb0014c0034005303dd0014c0f7c005304030014c1014005302ad0014c347c005303450014c2fb400530b310014c10dc005304390014c1a3c005300290022c121c008b063b0022c191c008b05e30022c011400df006f003ac10ac00eb00750044c1d3c011304130044c105c0113041b0044c2e04011301150044c02240143033d0050c0d0c0143049d0050c2d9c087500758014801d6090e007582f1801d600de00758215801d6008a00758008801d6197e00758219801d6059600758006801d607ba007581ef801d61a3e0075821c801d60d1e00758323801d6055a0075831d801d6086e00758237801d6080600758202801d607b6007581ec801d617da00758598801d60fd60075820e801d6068a00758065801d60c3e0075803a80286087600a185b380286014200a58580802960fa600a583e280296067a00a5808a80222014300110050c32fc014304330050c0b2c0143000d0050c0114014300290050c121c014305e30050c0d14014303d90050c0f6c014304370050c0f74014303df0050c347c014304390050c1a3c014306470050c0ab40143063b0050c11bc0143006f0050c10ac014300cb0050c01d40143043b0050c2ac401430b310050c187c014304030050c1014014300a10052c0bbc014b06150052c043c0f8900a1865f80286086600a1821b80286002200a1816580286001a00a181ee8028607be00a1868f80286087200a1834780286005200a1832380286019600a1816480286068a00a1859880286068200a186908028601220088803ac121c00eb0317003ac18ec00eb0b31003ac0d0c00eb0089003ac045400eb0621003ac14ac00eb010104be401be008a006f8008801be197e006f8219801be0596006f8006801be07ba006f81ef801be1a3e006f821c801be0d1e006f8014801be0c8e006f8156801be0c76006f821b801be090e006f8237801be0bc6006f8201801be080a006f8164801be068a006f8598801be1182006f8025801be0876006f82d9801be0686006f84e3801be022a00888022c0044008b0cbf0022c10cc008b02cb0022c0034008b03dd0022c0f7c008b0d1f0022c10e4008b068f0022c00a4008b06470022c0ab4008b063b0022c10dc008b04870022c11bc008b05e30022c100c008b04050022c0d14008b0bed0022c2cc4008b025f0022c0994008b042b0022c10ec008b03430022c0224008b01150022c2e04008b07c50022c2dfc008b041b0022c16cc008b0ca90022c0b5c008b04170022c3514008b00cb0022c1b340b69) (ReplayFast.packedGroup 3 0x2c90037c0b2c00df000d0037c077400df00130037c004400df01e10037c1dec00df05b30037c00a400df041b0037c105c00df04130037c337c00df03a70037c347c00df01bd0037c100c00df04050037c2c7c00df09cf0037c0b3400df026d0037c247400df02c50037c0d1400df02850037c2fb400df0d0d0037c02dc00df0c4b0037c344c00df04c50037c1d0c00df07550037c33a400df00770037c0e6400df038b0037c28f400df017f0037c103400df06ff0037c067c00df05130037c2aac171d0045865f80116086600458165801161a3e00458006801160022004580148011604da004583bd801160b660045802580116037a0045820d80116082e00458009801160e0a00458236801160bfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1f003bc06f400ef0403003bc101400ef0b1f003bc2cc400ef0d5f003bc2a3c00ef08330508401d61a3e00758014801d6197e00758006801d60866007583bd801d60b66007580de801d6083600758009801d6002200758164801d60596007580ee801d6058a00758142801d617da00758670801d61abe00758625802da00df0cbf0037c10cc00df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcbf003bc10cc00ef02c9003bc0b2c00ef000d003bc077400ef0013003bc004400ef01e1003bc1dec00ef05b3003bc00a400ef041b003bc105c00ef0413003bc337c00ef) (ReplayFast.packedGroup 0 0x3bc011400ef))))))
def a9 : List (Nat × Nat) := [(9,0x80027010406001d), (20,0xc0040010406001d), (34,0x1ac010007c02080c003a011), (55,0x358155010004101c00c003a011), (58,0x1ac01e208002080c003a011), (59,0x6b004001c409204101f00c003a011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8563801be1896006f8689801be08aa006f8456801be0e72006f8012820ca00430d1f0010c32fc00430bed0010c2cc4004304330010c1fac004304170010c1144004301bd0010c1074004304190010c1054004306f70010c115c0043049f0010c01e400430d49039c40076197e001d821980076050a001d802280076090e001d82f1800760052001d85f6800761662001d83f580076007a001d84bd800760826001d820b8007608a2001d868f80076058a001d8164800760596001d80068007603ba001d80de800761432001d81ae800760686001d815f800760022001d8136800760096001d820180076080a001d820d8007615f6001d8395800760c72001d831b800760026001d820e800760832001d81a2800760246001d80978007600ee001d815e800760b0a001d824a800761602001d8526800760e52001d858380076142e001d800e800860042046a801ec0114007b0487001ec178c007b0011001ec347c007b0029001ec09b4007b0cbf001ec10cc007b02c9001ec0b2c007b000d001ec0774007b02c5001ec2fb4007b0b31001ec1fac007b041d001ec0d14007b0285001ec00f400df0a730037c10ec00df0b670037c0e8c00df0ab10037c102400df02a30037c01bc00eb0091003ac00dc00eb0075003ec312c00fb06f5003ec2a5400fb06f7003ec1cbc19b100758598801d6011e0075850a801d6067a05608037c32fc00df04330037c0b2400df02cb0037c003400df01dd0037c004400df0d1f0037c00a400df026d0037c011400df04870037c178c00df003d0037c10ec00df09b10037c240c00df03a30037c2d9c00df02850037c29cc00df00130037c247400df03dd0037c100c00df04050037c2cc400df06150037c1ae400df0cf10037c1ca400df041b0037c16cc00df03090037c06f400df02510037c0cf400df07c30037c01d400df0947005b400f6008a003d8243800f60bc6003d8037800f60856003d831d800f60026003d8014800f6197e003d8219800f6001a003d8201800f6080a003d8156800f6007a007d8323801f60196007d8237801f600fa00898087802261702008986ac8022608360416803ec2cc400fb0045003ec121c00fb05e3003ec01bc00fb042b003ec003400fb02ad003ec18ec00fb0013003ec11bc00fb061f003ec032c00fb0029003ec32fc00fb0433003ec100c00fb0405003ec0b2400fb0615003ec1ae400fb0c2f003ec20cc1331003d81a1800f6008a003d8243800f60bc6003d8037800f60856003d8009800f60052003d868f800f6197e003d8219800f60592003d8165800f6001a003d80ee800f60022003d848e800f607c6003d81ee800f60806003d8202800f6058a003d85f6800f61662003d83f5800f6083a003d8142800f600ea003d8625800f600fa003d8466800f60dea003d85ad800f60b66003d8209800f615f6003d82fe800f619e2003d801e80226006e0089804480286102600a185dc80c2a011304330044c0b24011302cb0044c0774011304030044c101401130c710246401f617da007d8142801f6197e007d8219801f61a3e007d8162801f6001a007d8014801f60686007d803a801f61896007d8022801f6090e007d82f1801f600de007d8215801f606ba007d815f801f60592007d8165801f60026007d8166801f60022007d8136801f603ba007d8201801f6080a007d81a2801f61662007d80de801f6016e007d820d801f615f6007d82fe801f619e2007d805f801f60242007d8096801f600ee007d815e801f6092a007d82c2801f6087e007d82dd801f6018a007d838b801f60c7a007d8054801f606a6007d81aa802e200ef091d003bc256400ef04cf003bc0a8400ef02c1066a401d6008a00758009801d600220075868f801d6005200758136801d6197e00758219801d6059600758006801d607ba007581ef801d6080600758202801d6055a007585f6801d61662007583f5801d6083a0075820c801d60592007581a2801d6011e00758048801d6013a0075835c801d619e200758500801d608360075820b801d61a320075814e801d608ea00758200801d6034a007580d182f2200df00450037c121c00df05e30037c18ec00df00130037c004400df0d1f0037c00a400df026d0037c32fc00df04330037c0b2400df02cb0037c003400df01dd0037c247400df04030037c101400df02ad0037c0d1400df0b310037c230400df09890037c10ec00df05b30037c0d0c00df0afb0037c17f400df0cf10037c00f400df00910037c043c00df008f0037c01bc00eb0647003ac11bc119d006f865f801be17da006f8598801be0866006f83f5801be1a3e006f8164801be0596006f80ee801be123a006f84c4801be08a2006f820b801be0826006f8136801be075e006f83cd801be054e006f81ef801be07c2006f8411801be1206006f8162801be083a006f8142801be1896006f8466801be0dea006f80be801be1906006f80ad801be0e92006f8517801be0506068a8022c004c008b00290022c32fc008b04330022c0b24008b02cb0022c0034008b01dd0022c100c008b04050022c347c008b02850022c2cc4008b077b0022c106c008b05b30022c06f4008b00750022c011400df0a730037c2acc00df0cd10037c01bc00ef007d06af4011600ea00458022801de197e00778219801de059200778165801de001a007780ee801de002600778008801de03c2007783bd801de0b6600778014801de08360077820b801de08260077866f801de080600778202801de0e0a00778598801de0686007781ae801de00de007785ca801de00ee00898580802260e5200898096820c200ef000d003bc32fc00ef0433003bc1dec00ef041b003bc105c00ef0413003bc1c1400ef0343003bc01bc00ef0075003bc2e5400ef0045003bc0b2400ef02cb003bc077400ef0013003bc004400ef01e1003bc16cc00ef0029003bc337c00ef0403003bc101400ef0b1f003bc0a1400ef0bed003bc03f400ef00770044c02dc01130ac70044c16dc011308330044c043c0ca9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d85f6800761662001d83f580076083a001d820c80076082a001d814280076008a001d8243800760c6e001d831c800760bc6001d801e8007612f6001d83e6800760826001d820880076082e001d820d8007608a2001d844480076037a001d81d380076003a006f8539801be0876006f85b3801be1362006f81d1801be1562006f8380801be0812006f822c801be1206006f82d5801be188a006f85a3801be057a006f8151801be067a006f8128801be005a006f8191801be0d3e006f814a801be0f86006f8036801be00ce006f84a380082003b0cbf000ec10cc003b0285000ec0114003b0487000ec178c003b0029000ec2fb4003b0b31000ec1fac003b003d000ec25ec003b0413000ec105c003b0451000ec347c003b02c5000ec0b24003b02cb000ec0034003b01dd000ec06f4003b0a19000ec106c003b0637000ec1f34003b0411000ec18ec003b0639000ec004c003b0403000ec1014003b02ad000ec0d14003b0343000ec007400df00910037c043c00df008f0037c2e0400df00210037c312c0c8d001d81a180076197e001d85f6800761662001d8219800760fd6001d802280076007a001d84bd800760826001d820b8007608a2001d820d800760c6e001d83e6800760822001d831c800760026001d8014800760022001d8165800760592001d80068007603c2001d80ee80076080a001d868f80076058a001d820e800760832001d820a80076068a001d814280076003a006f8047801be0042) (ReplayFast.packedGroup 1 0x1d8008800761a3e001d80148007604da001d865f800760866001d8164800760596001d80068007603ba001d848e8007607ba))))
def a10 : List (Nat × Nat) := [(14,0x8002080c003a011), (16,0x5f92d383501820ae02080fc04401d), (59,0x1ac42f810007f83f01f00f6070835017c0bb040011407801d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf10022c015c008b08070022c17d414210037865f800de086600378165800de1a3e00378006800de002600378016800de002200378018800de197a00378014800de0592003780ee800de123a00378243800de0bc600378042800de0102003784dc800de058e003780f0800de0806003785f6800de1662003783f5800de083a0037820c800de050a003780de800de074e00378025800de1356003785b3800de1362003781d1800de156200378481800de12b2003785a3800de04a20037815e800de052a003783e1800de056e0037801e800de006e004584bd801160826004582298011608b20045822b8011600860045801382202006f0bed001bc32fc006f0433001bc0b2c006f000d001bc100c006f02c9001bc0784006f0013001bc00b4006f0011001bc347c006f0031001bc32f4006f02c7001bc121c006f05e3001bc012c006f09ab001bc2ac4006f003d001bc0774006f091d001bc06f4006f09b1001bc240c006f0251001bc1f0c006f02b7001bc0a14006f03a7001bc0e8c006f0b47001bc0a54006f0409001bc0a8c006f0959001bc0af4006f0b67001bc00a4006f0085001bc0204006f09b9001bc1014006f02ad001bc2cc4006f07eb001bc1074006f0045001bc00dc009300570024c3364009304170024c1164009304570024c106c00930afb0464401160c2a0045835c801160e52004581818011605f2004581848011600860880801ec069414f1002d8009800b6197e002d8219800b60022002d84dc800b6058e002d8006800b60e0a002d8236800b60bfe002d868f800b60596002d8142800b60ef6002d820d800b60b66002d820b800b60096002d8209800b613ee002d8016800f616ce003d81d1800f60b62003d8204800f60546003d801e8011615620045867080116006e00458581801160e5e0cd8801ec0034007b0011001ec0b1c007b0d1f001ec32fc007b0433001ec0b2c007b002d001ec2d9c007b077b001ec106c007b0013001ec1c14007b046d001ec17fc007b05b3001ec012c007b09f7001ec00a4007b05af001ec105c007b0413001ec26e4007b02c9001ec0b34007b0085001ec0204007b03dd001ec0f7c007b01dd001ec100c007b0405001ec2fb4007b0b31001ec131c007b0375001ec1374007b04d7001ec3344007b02b7001ec0694007b0049001ec015c007b006b001ec29ec0b69002d865f800b60866002d8008800b61372002d8006800b60ef6002d820d800b60596002d868f800b60026002d8382800b608da002d82ff800b6058e002d82d9800b60096002d84fb800b60052002d82d7800b6004e002d820b800b60806002d8202800b6139e002d8040800b607c6002d81ef800b6055a002d8633800b61356002d8670800b61566002d802b80072005301a105ea400760ee2001d829480076152e001d8147800760b6e001d80d181e82002700110009c0b1c00270cbf0009c10cc002702cb0009c0034002703dd0009c0f7c002702c90009c077400270d1f0009c2fb400270b310009c1fac002704390009c243c00270013000ec0074005304870014c178c0053043b0014c0084005308c10014c012c005306250014c16cc005304510014c04fc005307990014c08b400530ca10014c0a641af500218243800860bc600218628800860856002183478008602720624800ec32fc003b0433000ec10e4003b0011000ec26e4003b02c7000ec0034003b0705000ec11b4003b02cb000ec0f74003b03df000ec0b24003b01e1000ec0774003b0403000ec1014003b0d1f000ec0d14003b0b31000ec1dec003b041b000ec16cc003b004b000ec26bc003b0b67000ec24cc003b05b1000ec1b3c003b05af000ec35bc003b070f000ec009c003b01c9000ec2d94003b0cc1000ec0244003b0729000ec05ec003b0cd1000ec32a4003b064f057f4004e0022001381638004e197e001382198004e001a001383828004e08da001381658004e07ba001381ef8004e0806001382028004e1a3e0013815f8004e027a001384d78004e0096001382d98004e0922001383bd8004e0d1e0cbc8008c32fc002304330008c0b2c0023000d0008c0f74002302c90008c077400230d1f0008c2fb400230b310008c1fac0023041d0008c1064002304150008c0a14002300110009c2474002700290009c09b40027001d0009c18ac0027074f0009c1044002704130009c105c0027041b0009c11440027077b0009c2224002701bd0009c0e9c002704870009c18e4002705e30009c004c00430a730010c10ec00430b670010c26c4004303a30010c2ac4004307010010c10240043049d0010c240c004305ab0010c1a04004308850010c2d1c004302bd0010c0a8c0043033d0010c09440043002d0010c1a7c004302950010c1f0c0043006d0010c019c0043094700104004e197e001382198004e050a0013868f8004e0052001385f68004e1662001383f58004e003a001383a78004e08260013820b8004e08a2001380de8004e058a001381648004e0596001380068004e03ba0013820d8004e0ef6001382438004e0bc60013850c8004e0c760013831c8004e0022001381368004e0096001383158004e082200138009800f607c6003d81ee800f603c2003d8201800f6080a003d8156800f6083a003d820c800f6082a003d81a2800f6057e003d81a1800f6007a0045804780116004200458563801161896004586898011608aa00458323801160e72004585c0801160cc60045809380116026a0045824e8011600ee004583c280116057a004585358114a007b0cbf001ec10cc007b0285001ec347c007b0bed001ec2cc4007b07eb001ec1d3c007b0413001ec105c007b0451001ec06f4007b02c5001ec0b24007b02cb001ec0774007b041b001ec1dec007b0487001ec178c007b0a19001ec0d74007b0343001ec0afc007b026d001ec012c007b0403001ec1014007b041d001ec1064007b0345001ec048c007b012f001ec01dc007b02bd001ec1614007b0495001ec0b5c007b0717001ec18f4007b0105001ec03ec142d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27857d8009e0096002782438009e0c6e0027831c8009e0c76002786288009e0042002782f18009e0e760027821c8009e1356002780408009e010a002780de8009e074e002780188009e0052002785b38009e1362002781d18009e15620027822b8009e093a002784ac8009e168e0027801e8009e12ce002783b58009e0c5e0027815e8009e052a08808009c32fc002704330009c0044002709b90009c0034002704030009c1014002702ad0009c347c00270bed0009c2cc4002707eb0009c0b2c002700130013c0204004f002d0013c121c004f063b0013c00c4004f0cbd0013c00a4004f00370013c16cc004f04510013c2bec004f04170013c16bc004f04130013c009c008b076b0022c25ec008b) (ReplayFast.packedGroup 2 0xd868f8003617da000d859880036197e000d8219800360fd6000d820e800360832000d820a800360596000d816480036050a000d800680046055a00118202800460806001180ee8004603c2001181ef8004607ba001180088004e058e001384dc8004e0026002783a78009e08260027820b8009e0836002782288009e0ef6))))
def a11 : List (Nat × Nat) := [(6,0x10406001d), (14,0x3b51abcbf055409703c41d80c1052019009e03e01800bc01c004), (16,0x35883fc1f80ec074033c102041), (20,0x1fe0f107283141820af), (30,0xf1072832018a0c10548260120084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d0024c31040093090f0024c03dc00930d2b0045400de001a0037802f800de00ba0037802d800de00c200378008800de0c8e0037865f800de08660037821c800de198a003784cd800de05260037868f800de17da00378598800de0fd60037820e800de0596003781a2800de050a0037844d800de15720037822b800de129200378209800de1146003784bd800de067a00378045800de012e0037807b800de1a5a00378453800de004a003785d6800de186600378401800de1ae2003785d1800de0ebe003784df8175200230cbf0008c10cc002304390008c00340023005f0008c01740023005b0008c2fb400230b310008c1fac002300130008c0044006f0299001bc00dc009305b30024c1144009306f90024c105c009307f70024c1f2c16c10037865f800de001a0037802d800de00ba0037802f800de002600378008800de05320037868f800de08660037821c800de118a00378030800de0526003785f6800de1662003783f5800de083a00378165800de004e003783fb800de11360037855c800de08ae0037820d800de0752003781c2800de08260037820f800de0dba0037837c800de0dd60037843a800de084600378487800de08520037801b801260f3200498213801260092006784c98019e16e20067849f8019e0cee006784078019e00ae006784518019e152a006783e88019e19ca006783a48019e0646006783968019e1152006782268019e054a00678033801ae076e006b840c801ae1252006b8379801ae0f92006b80f58080a00cf000d0033c347c00cf08c50033c0a4c00cf0cbf0033c10cc00cf02850033c2fb400cf03f90033c078c00cf02030033c22bc00cf0a7f0033c118400cf03e903354015e070a005781d48015e093e005781c58015e0736005783c48015e1072005783e48015e031e05968024c0034009300610024c32fc0093005b0024c01740093005f0024c004c009300110024c2fb400930b310024c10cc009307eb0024c1074009304390024c009c00930ab90024c00dc009307990024c347c009302990024c1fdc0093041b0024c1b7400930b5d0024c243c0093041f0024c108c009306eb0024c1be40093099b0024c1c1c0093089b0024c0e14009303a90024c2314009302930024c0a14009303070024c1744009300450024c2a54009307d10024c2d94009305110024c057c009303a50024c1514009302830024c1cdc009309ef0024c0504009304450024c15bc12510045821980116093e004581c5801161a76004581cd801160f1200458287801160f92004581298296a006f0cbf001bc10cc006f000d001bc2fb4006f0439001bc009c006f07f7001bc106c006f06f9001bc1b74006f0b31001bc1fac006f041d001bc226c006f0299001bc0a4c006f0d1f001bc0b2c006f0285001bc34c4006f0949001bc31fc006f0a95001bc144416c9001382198004e0596001381ef8004e0ef60013820d8004e0c1205b28008c32fc002304330008c10e40023000d0008c017c0023005d0008c016c002300610008c266c002302930008c347c00230bed0008c2cc4002307eb0008c0b24002303450008c0044002707990009c004c006f05b3001bc1144006f0301001bc107c006f06f9001bc1c0c006f06eb001bc105c006f0b59001bc108c006f0413001bc32d4006f05b1001bc2e54006f0743001bc1194006f071906814004e001a001380308004e0022001383cc8004e197e001382198004e08720013802d8004e13360013868f8004e17da001385988004e0fd60013820e8004e0592001381a28004e004e001383fb8004e1142001383ec8004e08360013820f8004e0e06001383758004e084600138009800de169a00378599800de114e00378451800de0e32003786818119200270cbf0009c10cc0027000d0009c2fb4002704390009c009c002707f70009c106c002708750009c10a4002700610009c016c002700110009c2cc4002707eb0009c1074002707d90009c266c002707030009c17f4002706f90009c115c002704130009c207c0027089b0009c0e1400270013001bc2284006f0799001bc0a4c006f0d1f001bc0b2c006f0345001bc097c006f0265001bc19dc006f080f001bc0d0c006f008b001bc0254006f0097001bc338c006f0749001bc0e94006f002d001bc00c4006f03b7001bc1cc4006f0819001bc05040f91003181d2800c605960031814d800c60f76003183c6800c60c1a00318139800c606ee0031835b81a92005b000d0016c2fb4005b07f70016c106c005b041f0016c108c005b0b310016c32fc005b04330016c1fac005b041d0016c226c005b099b0016c347c005b01c50016c34fc005b08a70016c2e941a49002780068009e05260027868f8009e197e002782198009e1a160b8a8009c0034002700610009c0044002707990009c347c00270cbf0009c10cc002704390009c23140027005b0009c266c00270bed0009c2cc4002707eb0009c1074002703450009c1fdc002708a10009c207c002704570009c0c1c0027041b0009c243c002708750009c30f4002704290009c03dc0027008b0009c305c0027033d0009c203c002705bd0009c07141a750011865f8004608660011821c80046001a0011802f8004600ba0011802d80046133600118149800461a3e001185f6800461662001183f58004605960011816480046068a0011866280046083e0011836e800460df200118211800460022001382288004e082e001383fb8004e0826001383fc8004e111e001385ac8004e196a0013862a8004e17460013861d8004e0b62001383a18004e1156001384048004e1166001383a48004e004a001385e2811920023000d0008c017c0023005d0008c016c00230cbf0008c10cc002304390008c33140023099b0008c0a4c00230d1f0008c2fb400230b310008c1fac0023041d0008c0b2c002303450008c0a1400230b8b0008c226c00230ab90008c115c00230aad0008c2e8c002309490008c333c002304130008c2024002305110008c22cc00230b650008c2f440115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25865f8009608660025821c8009600be0025802e8009600b6002584cd8009605260025868f8009617da00258598800960fd60025816580096068a0025814280096198a0025801b8009608a20025820b800960fee00258209800960ff20025844780096196a002584bd800960e7a00258623800960e8600258208800960b6200258012800e608ca0039861a800e6012e003984df800e600720049861980126174e05e0801bc0034006f005f001bc0174006f005b001bc0184006f0011001bc191c006f0cbf001bc10cc006f0439001bc3314006f0487001bc178c006f0d1f001bc2314006f099b001bc0a4c006f02cb001bc0d14006f0b31001bc00dc009301c70024c2e2c00930d310024c34bc0093) (ReplayFast.packedGroup 2 0x4b00110012c121c004b05e30012c0034004b00610012c191c004b0cbf0012c10cc004b04390012c266c004b02930012c347c004b02cb0012c0d14004b0b310012c0094006f03df001bc0f74006f057f001bc1a3c006f002f001bc2024006f0625001bc03dc006f071d021d40096001a0025803080096002200258323800960c72))))
def a12 : List (Nat × Nat) := [(8,0xd600c0040010403a011), (9,0xd600e501d00b8058028), (18,0x18008002080f803a011), (19,0x1ac01c80cf05d82bc08201d), (22,0x7022aa04782380e106002ec16e0ae04c82100fa04101f007401c004), (24,0x6b032e955038a11c070832416c0b005702b415209903e808003a011), (34,0x10107f83c01dc0e407003781800be05e02ec16e0b0054829010803a), (43,0xe283fc1f80f007202f81760b705802b4152084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3982f1800e6001a00398030800e60c8e0039865f800e6086600398008800e6010e0039821c800e613560039860c82692006f000d001bc347c006f0cbf001bc10cc006f0011001bc021c006f0439001bc2314006f005f001bc0174006f0061001bc0a4c006f0bed001bc2cc4006f07eb001bc0b2c006f0285001bc00dc007300390036c009c00db05b30036c114400db02fb0036c0bdc00db041f0036c1b7400db06f90036c108c00db090f0036c11b400db08930036c01ac00db09930036c32cc00db0c590036c316c1355006b85f6801ae1596006b8564822f200730037001cc003400730d1f001cc32fc00730433001cc004400730087001cc10e4007308c5001cc0b1c0073005b001cc018400730293001cc2fb400730b31001cc1fac0073041d001cc0b2c007307f7001cc226c00730ab9001cc0c04007308a1001cc106c00730385001cc2ccc0073090f001cc2d7400730b4d001cc1be400730875001cc2ef400730429001cc00e400d700670035c22ec00d70cb90035c08f400d7092901db4019e070a0067847a8019e116e006781218019e071e006782c88240a0073000d001cc004400730087001cc016c00730061001cc32fc00730433001cc3254060d0037865f800de086600378006800de002200378043800de087200378163800de00be0037802e800de00b600378149800de1a3e003785f6800de1662003783f5800de083a00378662800de18ae0037862a8226a0023000d0008c0a4c00230d1f0008c32fc002304330008c0b2c00230bed0008c0044006f0997001bc00dc00730bd5068e400de00220037865f800de17da00378598800de0866003783f5800de001a003784c7800de082e00378228800de074e0037820d800de1a3e003784cb800de0382003784cd800de059200378165800de059a0037820e800de083200378618800de01060037803f800de00c200378149800de058a00378142800de12360037850f800de0eee0037801b800e60eb200398323800e612f600398024800e613920039866b800e600720067852b8019e080e006785118019e0e920067814f8019e03b6006780ec8019e06460067836d8019e15f6006785a28019e10d200678020828120093039f0024c0704009302cb0024c29b4009303710024c0da4009309950024c262c00930a2d0024c093c12010039801b800e60c4a00398243800e60bc6003985f6800e616620039865f800e60866003983f5800e6083a0039820c800e6001a00398008800e61862003984bd800e600c200398323800e61a3e00398162800e60eb2003984c7800e6082e00398228800e60596003984cb800e612360039850f800e60eee003981d3800e60836003980e0800e600fe003984cd800e6052600398164800e6050a003984e4800e619ae0039852b800e613ea0039859e800e6085600398620800e601d600398076800e60a9e003982e6833fa006f000d001bc2fb4006f0b31001bc32fc006f0433001bc1fac006f041d001bc1064006f0011001bc263c006f0417001bc1144006f02cb001bc265c006f0d1f001bc246c006f0a1f001bc1ddc006f041b001bc107c006f0423001bc0704006f007f001bc0174006f0061001bc266c006f0293001bc342c006f06dd001bc1c0c006f06eb001bc2724006f0bc7001bc295c006f027b001bc0094006f0799001bc328c006f02ff001bc1c64006f002f001bc03b4006f0c3d001bc2474006f026d0530400be074e002f8436833fa004b0cbf0012c10cc004b000d0012c2fb4004b098f0012c105c004b041b0012c1b74004b0b310012c1fac004b04510012c265c004b0d0b0012c0e7c004b02cb0012c347c004b091b0012c287c004b03a70012c0704004b099b0012c0b24004b02cd0012c0a4c004b026b0012c308c004b0d5b0012c252c004b0b6f0012c1f04004b0a2d0012c093c1201001180068004600be0011802e8004600b60011803080046197e0011821980046133600118149800461a3e001185f6800461662001183f580046083a00118165800460592001181a28004608720011846280046002200258243800960c8e002582f180096004a002f814c800be00f6002f801c800be0836002f8228800be006e002f8156800be080a002f8201800be03ba002f81ef800be07ba002f82bf800be0de2002f8444800be15f6002f8487800be0d1e002f8307800be005e0049812e8012610120049814e80126165e004983268012612f60049807c80126024a004980998012608560049821d8012601c2004982fe8012606ba004982ca801261472004986a0801260c7e004984c280126057a004985ee80126092a004983b68012606a6004981aa80126069e00ba801cc00340073005f001cc017400730293001cc347c00730cbf001cc10cc007302cb001cc2fb400730417001cc1fdc007307f9001cc223c00730cb5001cc311c0ea900378006800de00be0037802e800de00b600378030800de002200378323800de197e00378219800de087200378662800de004a0037814c800de090e003782f1800de0c760037868f800de118a003784cd800de0526003785f6800de1662003783f5800de083a0037820c800de059600378164800de068a00378698800de1a5e00378312800de188200378215800de01c200378099800de0e2a00378223800de006e003985c5800e60fca003981b8800e606d2003983bb800e60d320039821d800e617ae0039851c800e6103600398160800e608860039815a800e6032a0a6e801bc0044006f0487001bc0d14006f0cbf001bc10cc006f02c9001bc178c006f02cb001bc347c006f0439001bc0094006f0299001bc0034006f0061001bc191c006f0d2f001bc10ac006f0b31001bc017c006f005d001bc016c006f0cc5001bc266c006f0d31001bc3104006f0133001bc1894006f00e1001bc1c54006f0447001bc18ec006f0293001bc2fb4006f07eb001bc1074006f089b001bc2ae4006f0385001bc2524006f04a1001bc1bf4006f0443001bc2d74006f0a39001bc20240875) (ReplayFast.packedGroup 3 0x37820c800de082a00378165800de068a00378142800de132e0037844d800de08ae003783d6800de15be0037821c800de18fe003785d1800de00aa00378451800de0d0200378288800de067a003785b2800de011600378453800de012e0b628008c0034002302930008c32fc002304330008c0b2c002300610008c0044006f02c7001bc021c006f0439001bc01b4006f0037001cc191c00730c9d001c400de001a0037802f800de00ba0037802d800de197e00378009800da00db000d0036c347c00db0cbf0036c10cc00db00110036c021c00db04390036c231400db02930036c2fb400db0b310036c1fac00db041d0036c106400db0ab90036c1ddc00db088f0036c2bf400db0451020b400e6090e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2930012c347c004b041d0012c1064004b09110012c00dc004b00270012c2bf4004b04390012c00941319003785f6800de0022003783a7800de08260037820b800de08360037865f800de086600378375800de0df20037836e800de0ef60037820f800de084600378598800de0fd600378228800de001a003784cd800de05260037868f800de083a) (ReplayFast.packedGroup 1 0x12c2fb4004b00110012c1d3c004b04130012c105c004b041b0012c32fc004b04330012c1dec004b0b310012c1fac004b04510012c0034004b))))
def a13 : List (Nat × Nat) := [(8,0x10403a011), (18,0x6b0078820008201d), (23,0xe806362fc871423c0e406082ec15207202f015007c02000f807401c004), (36,0xe284001fe0f107203381820bb05802bc152085), (51,0x4001fe0fd07b83901c20d405d82c015a0a9), (53,0x37698d01e00e40700204082031)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2d001bc093c1201002f8012800be0c4a002f85f6800be1662002f865f800be0866002f83f5800be083a002f820c800be001a002f8008800be0e9e002f8013800be1a3e002f8117800be0826002f820b800be08a2002f80e3800be19e6002f84c6800be005a002f821c800be073e002f8135800be0c76002f8243800be0836002f84cd800be0596002f83c38014a005b0bed0016c0044005b074f0016c2cc4005b0cbf0016c10cc005b07eb0016c1074005b04190016c009c005b0d1f0016c08bc005b04130016c105c005b04510016c071c005b0cf30016c1154005b000d0016c2634005b00250016c121c005b05e30016c106c005b099b0016c0a4c005b02cb0016c0b24005b03450016c2e2c005b0d2f0016c334c005b0d310016c163c005b04b70016c29b4005b03710016c0da4005b042b0016c1274005b06250016c29a4005b06990016c0384005b0cfd0016c2f34005b064d0016c10ec005b01330016c217c005b081b0016c2f04005b004f03fd4009e197e002785f68009e1662002782198009e0fd6002780088009e0e9e002782098009e082e002782288009e001a002781498009e083a002781658009e0592002781428009e1136002783d68009e070a002781d48009e004e002d8202800b603c2002d81ef800b6112e002d8540811f2004f000d0013c0a4c004f0bed0013c2cc4004f0cbf0013c10cc004f07eb0013c1074004f089b0013c0044004f074f0013c104c004f04170013c1144004f07ad0013c0e14004f04a10013c347c004f09970013c10e4004f08c50013c2404004f02230013c009c005b02090016c09a409a5002781a28009e17da002780068009e132e002785988009e197e002782198009e0fd60027820e8009e0022002783a78009e08260027822b8009e00aa0027868f8009e0872002780128009e090e002782f18009e082e002782288009e15be002783b98009e01160027807b8009e1136002783d68009e122e0027831c8009e0c6e002784cd8009e05260027820c8009e082a002781658009e0592002783128009e1926002786478009e0c9a0027836c8009e1922002785568009e199e002782e08009e04ba002781318009e0d020027816e8009e177602da8012c32fc004b0bed0012c2cc4004b04330012c1fac004b00110012c1d3c004b04130012c105c004b04510012c106c004b062b0012c1044004b0ca50012c0034004b02930012c347c004b041d0012c0b2c004b077b0012c1b74004b06f90012c0094004f02c70013c021c004f04390013c2314004f00270016c243c005b0b330016c2d74005b0b4d0016c226c005b07ad0016c2ef4005b03850016c2ab4005b002d0017c019c005f08bb0017c32e4005f023d0017c24a4076d002d868f800b6001a002d8149800b6197e002d8219800b617da002d8008800b60e9e002d8209800b6082e002d820d800b60df2002d836e800b6004a002d8163800b60ef6002d8043800b60872002d8165800b61662002d83f5800b6083a002d8228800b6004e002d844d800b6155a002d83d6800b600c6002d820f800b60846002d8236800b616a202de8012c2fb4004b00110012c1d3c004b04130012c105c004b041b0012c32fc004b04330012c1bac004b07030012c1be4004b06dd0012c1dec004b041f0012c108c004b0b310012c1fac004b04510012c18ac004b04110012c3294004b000d0012c266c004b02930012c347c004b02c50012c1074004b04190012c0b2c004b00250016c00b4005f00270017c071c005f091b0017c10e4005f07e50017c2724005f09350017c01fc005f0a250017c2634005f0a570017c09ec005f06870017c1e64005f02e90017c2884005f07190017c298c005f002f001bc03b4006f0037001cc09b40073091d0530400de0f32003785f6800de0022003783a7800de08260037820b800de08360037865f800de086600378006800de133600378598800de05be0037845882192005b00250016c2fb4005b00110016c1d3c005b04130016c105c005b041b0016c32fc005b04330016c1bac005b07030016c1b74005b077b0016c107c005b04230016c2cc4005b07eb0016c1144005b000d0016c266c005b0d1f0016c1074005b04190016c1054005b02c90016c0d14005b09970016c227c005b04570016c10e4005b0c0f0016c1e64005b00550016c00b4006f0b33001bc2d34006f08a3001bc229c006f0719001bc340c08c9002d801b800b617da002d8598800b6197e002d8219800b60fd6002d820e800b60832002d820a800b6004a002d8008800b6001a002d844f800b6059e002d839d800b60e9e002d8209800b6082e002d820d800b60e06002d84cd800b608ae002d8607800b60dae002d802a800b60f32002d84cb800b60872002d837c800b60dba002d8228800b60c56002d8208800b6194a002d868f800b6068a002d8132800b604be002d8407800b60cee002d81a1800b60116002d804a800b60126002d804b800b60246002d8097800b61a8e002d8340800b6005a00398451800e60072005b84538016e03920ce4801cc2fb400730011001cc1d3c00730413001cc105c0073041b001cc32fc00730433001cc1bac00730703001cc107c00730423001cc00340073099b001cc1c641a0900378006800de17da00378598800de197e00378219800de0fd60037820e800de0022003783a7800de08260037822b800de00aa003784cb800de004a0037840f800de1136003781c2800de113e003783cc800de08720037820b800de083600378375800de0df20037836e800de0ef60037820f800de084600378228800de0c5600378208800de194a003784cd800de05260037868f800de08320037820a800de0596003781a2800de05be00378458800de0ba2003785a9800de0d02003781d2800de006e00398407800e60c02003981db800e60d1a0039840c800e611fa003982bc81f22006f0bed001bc0044006f074f001bc104c006f0417001bc106c006f041f001bc108c006f0345001bc2cc4006f071d001bc03dc1545) (ReplayFast.packedGroup 3 0x2f81d3800be04d6002f81cf800be0092002f84e4800be126a002f852b800be04f6002f8017800de080e00378511800de0d0200378442800de053e003781e0800de03b6003781e3800de179600378548800de109200378655800de01b600378429800de0baa003783b1800de102e0037801d800de0082068a8017c347c005f00270017c08bc005f000d0017c0a4c005f0cbf0017c2fb4005f0b310017c10cc005f07eb0017c0044005f074f0017c104c005f04170017c1144005f01c70017c00b4005f04390017c1074005f04190017c33cc005f098d0017c09ac005f00490017c2724005f039f0017c0e9c005f02cb0017c0a14005f0a3b0017c00bc006f0d5b001bc2554006f0b6f001bc1f04006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8598800b6197e002d8219800b60fd6002d820e800b60832002d8013800b61a3e002d8117800b60826002d820b800b608a2002d80e3800b619e6002d822a800b6001a002d84c6800b6004a002d8243800b60bc6002d820d800b6083e002d84cd800b60526002d8162800b6082a002d8165800b60592002d8142800b6005a002f821c800be00fe) (ReplayFast.packedGroup 0 0xb617da002d8008800b60e9e))))
def a14 : List (Nat × Nat) := [(18,0x1ac008201d), (19,0xf1057020008201d), (22,0xf1072020008201d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d84ba801b617de006d85cf801b6140e006d8557801b61086006d82d1801b60876006d83fe801b6106a006d8575801b60d6a045a8031c12bc10e1006182ac80186126e006184ec80186087e00618205801860b060061806680186079a00618257801860a3e0061826c80186000e0746802fc005400bf09eb002fc059400bf0905002fc06ec00bf04e1002fc163400bf027b002fc080400bf0723002fc160c00bf0721002fc240c00bf01e301824017604ea005d80a2801760a3e005d8066810fa00b70431002dc0e6c00b7058b002dc10d400b70bed002dc2cc400b70037002dc194c00b70509002dc015400b70503002dc060c00b70919002dc1f2400b70be704414015604ea005580a3801560a3e00558066810fa00a704350029c10c400a7024b0029c2464009d0041810e8010609f200418567801060082005381eb8014e12020053848c8014e090209028024c294c0093000d0024c1cfc009305590024c162c009309450024c1434009309eb0024c08ec009302330024c10c40093039b0024c0634009309150024c1224009308e10024c125c009304350024c10cc0093042f0024c2fb400930b310024c0e44009303930024c0a24009303870024c062c009301890024c00dc009307430024c012400a704450029c128c00a7028f0029c0cac00a700710029c1cf400a704110029c1f3400a708e90029c013c00a70b170029c06ec00a702130029c05c400a70be304d34013e086a004f82188013e0496004f81268013e1202004f82408240a0093021d0024c2b3c009300410024c215c009309010024c12040fcd00398006800e60e7e003982ac800e60b1600398286800e613d600398218800e6073600398217800e6067a00398244800e611c20039824b800e6086a00398598800e600720049801d801260e86004980b280126120a0049801b801260702004981cb8012604aa0049812b8012603760049828a80126051e004982c68012606ce004980fe801260a060049813d8012605160492801dc00340077073f001dc108c00770559001dc10cc00770b31001dc10d40077056b001dc024400770489001dc10c40077042f001dc2fb400770023001dc20dc00770b11001dc0aa400770bf9001dc179c0077078f001dc010400770445001dc003c007700cf001dc270c0077031b001d40106043a00418567801060fb600418480801061232004182408240a0073000d001cc1cfc00730423001cc10c40073039b001cc10cc00730b31001cc10d40073056b001cc024400730489001cc10bc00730bed001cc0e4400730393001cc0e1c00730189001cc00dc00730743001cc008c00730837001cc2c44007302a9001cc2fe4007305e7001cc00e4008304450020c003c008300cf0020c270c0083031b0020c1e3c00770433001dc2cc400770435001dc15ac00770137001dc027400770099001dc301400770bf1017e400e60ab2003984f5800e6086a0039810e800e613a600398324800e60fb6003983e4800e61202003985878240a006f0559001bc10d4006f0431001bc0594006f0905001bc1f44006f04e1001bc231c006f01fd001bc056c006f01f30481400960ab2002582c580096128a002582868009613d6002582188009607360025814680096084a0025821080096083a0025820c8009608660025859880096086a002582b58009601360025847080096092e002580068009607e2002580178009608360025820f80096004a003780d7800de162e0037810b800de0436003781e2800de088a0037839f800de072e00378209800de12ee00378144800de08ae00378026800de002a053a8017c1434005f03f10017c10c4005f039b0017c1fcc005f028d0017c2384005f04970017c10d4005f04330017c105c005f062d0017c104c005f0bf30017c1cfc005f021b0017c0e0c005f0b170017c0e5c005f01b50017c0a24005f05150017c09e40a75002582c580096128a002582868009607e2002582ac8009613d60025811d800960466002582188009607360025814680096084a0025821080096083a0025820c80096082a002582198009616620025821a800960ad60025809180096013600258049800960122002582448009611c20025824b80096001a0025820f80096084600258012800be0e7e002f8579800be0826002f84bb800be08ae002f8026800be004e002f8144800be066e002f81cb800be005a002f84ef82362005b04330016c2cc4005b04350016c15ac005b01370016c0274005b000d0016c2fc405e10027829d8009e09460027813c8009e088a0027810b813ea004b09450012c1434004b03f10012c1564004b09eb0012c08ec004b04310012c0e6c004b018d0012c2454004b04970012c10d4004b04330012c086c004b03830012c2c5c004b05190012c0e5c004b01b50012c092c004b018b0012c0624004b055f0012c1454004b09010012c09e4004b00110012c10fc004b06e50012c160c004b09410012c0584004b027b0012c27a4004b01ab0012c0f9413b1001180f282c52001b0bed0006c2cc4001b0cbf0006c10cc001b02cb0006c1fac001b041d0006c347c001b000d0008c0a4c002300110012c1d3c004b04130012c105c004b04510012c0094004f002d0013c191c004f00270017c0b1c005f00870017c10e4005f08c50017c15fc005f008d0017c02bc005f02090017c071c005f04d30017c32dc1341002d865f800b617da002d8598800b60866002d83f5800b60022002d83a7800b60826002d820b800b608a2002d8006800b60526002d868f800b6083a002d820c800b6144a002d844f800b6113a002d821c800b6118a0afc8013c32fc004f0bed0013c2cc4004f04330013c1fac004f00110013c1d3c004f04130013c105c004f04510013c0034004f099b0013c0a4c004f0d1f0013c1074004f04190013c0b2c004f02c90013c009c005b01c70016c08bc005b0cf30016c2634005b002d0017c0784005f0bd50017c1bc4005f04390017c07ec005f07e90017c11fc005f01810017c064c0f91) (ReplayFast.packedGroup 3 0x27d002fc0e0400bf0177002fc0dfc00bf0173002fc22fc00bf0749002fc06ec00bf0825002fc153400bf028f002fc1ff40945005b82108016e083a005b81468016e17ea005b800a8016e14a6005b80068016e0e7e005b820f8016e0846005b848a8016e0b16005b84a28016e0a1a005b80298016e0ab2005b84f58016e0862005b81cd8016e0fe6005b82198016e1662005b821a8016e0ad6005b809b8016e0246005b804b8016e0122005b82178016e067a005b847d8016e11c2005b824b8016e17da005b858b8016e072a005b815d8016e00b6005f81b08017e06c6005f81388017e00ba005f82818017e030a005f80d48017e00be006183a1801860a0e00618030801b60552006d8031801b60cf2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23b001cc08cc00730431001cc0e6c007307f3001cc0a3400730425001cc10840073041d001cc10cc00730b31001cc10d40073056b001cc026c00730097001cc024c007308e1001cc125c0073042f001cc0ae40073000d001cc2fb40073073f001cc00e400930bf50024c294c00930049002fc010400bf0445002fc016c00bf0257002fc0e5c00bf) (ReplayFast.packedGroup 1 0x73041f001cc24540073018d001cc162c00730945001cc143400730025001cc014c00730559001cc27ac0073))))
def a15 : List (Nat × Nat) := [(6,0x8201d), (8,0x3a01ce0d5068033c192088), (18,0x6b00e204041fc0f107203801aa0cf06202c415c0a90400104060011), (19,0x6b034384b01fa0ec06a834018803c01800b4054024), (22,0x35787101fc0e004e02000f206002080c005e014), (23,0x18d038812c08083f81f00f107003541800bc05702a406001c), (27,0x1c407703501a00cf05f027c13a084), (28,0x1ac0cba5d00e204041fc0f1072038019e0c405f02c415c0a90400104060011), (29,0x6b034397403880fe07e83e01dc0ec07403901c00d4068033c1880ac05482000e004101800bc03e011), (32,0x3f41dc0ec07403901a80d006783341880b7054827412004e), (39,0x1c407e83ec1dc0e8072035019e0a6), (41,0x1c407e83ec1dc0e8072035019e0a9), (42,0x1a20cba110054826411204d018008002200c), (45,0xd1065d2e807102020fe07883b01d00e407003701a80d0067833017c0ae054829010004d02080c005c011), (46,0x1a20cba110054822410a04d018008002200c), (49,0x55408f0178076037010007c022004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d81cd80176031a005d8146801760b16005d84a2801760842005d820e801760866005d821a801760ad6005d8097801760246005d8049801760122005d85fa8017617e6005d820b801760836005d820f801760846005d82368017612ea005d82278017600c2005d83a1801761282005d80b2801760e92005d8036801760ede005c8036c107c00db04230036c11b400db05ff0036c23e400db03830036c10d400db03ab0036c125c00db04330036c10bc00db07350036c0e5c00db02bb0036c0f0c00db05150036c09e400db0bf70036c10fc00db04db0036c09d400db06bf0036c169400db06a1021e401860862006182178018614160836802ec0a3400bb0bf3002ec105c00bb041b002ec108400bb041d002ec2fd400bb0435002ec0eac00bb018d002ec1fcc00bb0915002ec156400bb0497002ec0e4c00bb0387002ec062c00bb005d0030c130c00c303e70030c0fa400c303eb0030c06ec00c301650030c059c00c309e90030c177c0f91005d8598801760ffe005d82f180176083e005d82118017608da005d8227801760bfe005d81c180176053e005d82c580176128a005d821980176086a005d82b58017601ee005d8114801760432005d8480801760a32005d8008801760546005d821f801760dca005d85ec801760ca2005d84a0801761886005d834a80bca005b07f30016c2454005b0bed0016c162c005b0ac50016c0ad4005b018d0016c0a34005b09450016c1094005b04210016c1074005b04190016c10cc005b000d0016c1524005b02270016c2404005b002d002ec1cfc00bb0413002ec25dc00bb0417002ec115c00bb041b002ec290400bb041f002ec00540889002d81f8800b60ab2002d84f5800b60862002d81cd800b6092e002d821a800b60866002d84e8800b60436002d81c1800b6036a002d828c800b60a2a002d81cb800b606d6002d825e800b60316002d81be800b606f2002d8008800b603fa002d8372800b6128209e88012c0634004b07f30012c0a34004b058b0012c2514004b09150012c1094004b04210012c1074004b04190012c1054004b04330012c2cc4004b04350012c15ac004b009d0012c026c004b04890012c2384004b000d0012c08ec004b050d0012c0094005b00530016c00b400bb041b002ec105c00bb05af002ec18b400bb0413002ec2fcc00bb0757002ec1cfc00bb0039002ec1d0c0093076f0024c2414009304350024c0594009305590024c27ac009304310024c0e6c009304970024c00dc009301bb0024c0e1c009303810024c1634009303970024c07f4009302570024c09ec009305150024c25e4009303670024c017c0a050039801182c42005b00250016c162c005b09450016c1434005b023b0016c08cc005b04310016c0e6c005b018d0016c0a34005b09150016c1564005b04250016c1084005b041d0016c1064005b04150016c10cc005b0b310016c10d4005b056b0016c0274005b009b0016c0244005b04890016c2384005b042f0016c0034005b0bed0016c107c005b002d001cc1dbc007301a7001cc00e4009304130024c25dc009304570024c294c0093004d0024c1e4400930049002ec1d5c00bb07f1002ec09d400bb06ad002ec11ec00bb07cd002ec104400bb003b002ec010400bb0445002ec005400bb04a3002ec270c00bb0327039c400ee0cfa003b8224800ee11de073a801cc107c00730423001cc24540073018d001cc162c00730945001cc143400730053001cc08ec00730233001cc10c40073039b001cc1fcc0073028d001cc156400730425001cc10840073041d001cc10cc00730b31001cc10d40073056b001cc026c00730097001cc024c00730091001cc1224007308e1001cc10bc007302b9001cc003400730bed001cc1cfc00730743001cc01040073003b001cc111400730bf5001cc005400730a53001cc00e400bb07f1002ec09d400bb0055002ec149c00bb051f002ec1d2400bb001f002ec006400bb00cf002ec278400bb0aaf023d400e60e8600398286800e60722003981c9800e60512003980c5800e6162e00398251800e6042600398195800e600e20039839e800e60822003983e6800e611d2003985f1800e6087e0039806681872005b041f0016c0094005b058b0016c2514005b050d0016c08ec005b02330016c10c4005b039b0016c0634005b028d0016c2454005b05590016c1094005b04210016c1074005b04190016c1054005b04330016c2cc4005b04350016c15ac005b009d0016c026c005b00910016c1224005b08e10016c2fb4005b00390016c104c005b09770016c115c005b0a530016c0134005b07570016c0124005b002d002ec010400bb0445002ec005400bb04a3002ec0c9c00bb005f002ec1fc400bb0275002ec017400c305270030c00dc198d005f85298017e086a005f82198017e0862005f82178017e0516005f80d48017e0dc6005f813d8017e198e005f80b28017e120a07788016c2384005b04330016c2cc4005b04350016c15ac005b009b0016c0134005b07570016c294c005b04230016c162c005b09450016c1434005b04250016c1084005b041d0016c1064005b04150016c0274005b00910016c1224005b04310016c0034005b0af30016c017c005b04450016c128c005b03370016c0c9c005b002d0030c1cec00c307210030c112400c307cd02f94017e122a005f80298017e0ab2005f84f58017e0866005f82188017e00be0061812b80186041e006184818018600c2006d8145801b61232006d8371801b603de006d813d801b60046006d80fe801b6120a067c8030c10c400c3039b0030c245400c305590030c1fc400c304810030c235400c309010030c253c00c301ef0030c0f3c03fd005f827c8017e159e005f80f68017e1202005f848c8017e090209028024c10cc0093004d0024c2cc4009304350024c15ac0093009b0024c10bc0093033d0024c2384009304310024c0a24009301890024c1aec009304a30024c09e4009304450024c1c9c009304fd0024c240c009301ef0024c12041201) (ReplayFast.packedGroup 3 0x6f80b78145200bb0b31002ec1ffc00bb05e3002ec0ad400bb058b002ec251400bb0433002ec10d400bb056b002ec04bc00bb0123002ec027400bb009b002ec025c00bb0093002ec238400bb000d002ec1cfc00bb005d0037c294c00df05730037c1cf400df04110037c1f3400df08ff0037c002c00df05af0037c106c00df041f0037c108c00df046d0037c21e400df05ff0037c113c00df006d0037c283400df07930037c1a2400df07490037c2c4c00df094103a1401b611f2006d8621801b60c66043c8005c294c0017042f0005c0cf40017058b0005c10cc00170b310005c2904001705530005c1e440017000b03fe40176001a005d839f801761662005d83ff801760bc6005d814f801760862))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8006800b617da002d8562800b6056a002d8016801760ffe005d82f18017600ba006f8209801be12ee006f8603801be082e006f822b801be14a6006f82b9801be0f9a006f820d801be1482006f839d801be0822006f820f801be04f2006f800a801be0892006f8211801be088a006f81d5801be0706006f8030801be0432006f8496801be0e72) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d8146800b6122a002d8212800b60842002d820e800b60832002d820a800b60866002d8598800b6086a002d82b5800b6013a002d804d800b60b16002d8470800b60572) (ReplayFast.packedGroup 0 0x2d814f800b60772002d8012800b60fe6))))))
def a16 : List (Nat × Nat) := [(5,0xba01c409704b00d804101800bc05a011), (18,0x35807102020fe07883901c00cf06202c415c0a90400104060011), (22,0x6b00e203f81e20e407003541a00cf06202c415c0a90400104060011), (28,0xba01c40a080f806002f010007c022004), (29,0xba457f097027813803e01800bc038011), (36,0xba41c409704041fa0fa07703a01a80d006782b81580a904f827407c03001780b4022004), (47,0xba41c4097035019e0a704e80f806002f0168088022004), (48,0x70235787101c005402080bc03e011), (54,0x73f0e203f81f80f806001e0040011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18d0016c0a34005b058b0016c2514005b05590016c1084005b041d0016c1064005b04150016c10cc005b0b310016c10d4005b056b0016c0274005b009b0016c0244005b042f0016c0cf4005b04890016c2384005b000d0016c08cc005b023b0016c00bc005b00110016c106c005b0b230016c10fc005b002d003dc1cfc00f70413003dc25dc00f70457003dc294c00f706af003dc013400f70791003dc1aec00f70757003dc09e400f7047b003dc13bc00f707cd003dc07c400f7003b003dc1f2400f707d1003dc056400f701eb0266400b60792002d81e0800b60a2a002d84e9800b604f2002d80fb800b60f92002d82c1800b603d6002d813d807fa004b028d0012c162c004b09450012c2454004b04250012c1084004b041d0012c10cc004b0b310012c10d4004b056b0012c0274004b009b0012c0244004b02b90012c0094005b002d003dc007c00f707ff003dc178c00f70077003dc01e400f702b5003dc122c00f7029d003dc081c00f70205003dc01c400f70413003dc301c00f70417003dc115c00f70ca7003dc106c00f7006d003dc107c00f7043f003dc108c00f70bd9003dc113c08d900798598801e60ffe007982f1801e608660079821a801e60ad600798097801e602460079804e801e60136007982c5801e600f2007b8209801ee180e007b820b801ee08ae007b8653801ee0836007b8560801ee00da007b820f801ee0846007b8236801ee10f2007b85ce801ee089e007b850681a2200f30433003cc2cc400f30435003cc15ac00f3009b003cc238400f30573003cc294c00f307ff003cc178c00f3012f003cc048c00f3009d003cc025c00f30093003cc162c00f3000d003cc1cfc00f3000b003cc1cf400f305af003cc104400f3041b003cc1f3400f3041f003cc23fc00f30423003cc11b400f30879003cc17fc00f3044f003cc01b400f30a0d003cc1e4c00f30689003cc1d2400f30b13003cc25040e8500778598801de0ffe007782f1801de0b16007784a2801de08660077821a801de0ad60077809b801de025e00778091801de085e0077819e801de17ea007785f9801de082e0077820d801de083e00778211801de08da0077843c801de0bfe00778227801de00da00778506801de0d12007785ce801de106a007785fd801de06be0bfc800fc10c4003f039b000fc0634003f028d000fc2454003f0559000fc1094003f0421000fc1074003f0419000fc1054003f0433000fc2cc4003f0435000fc15ac003f009d000fc026c003f0097000fc0244003f0489000fc2384003f000d000fc27ac003f0549000fc014c003f001f003bc0a7400ef0235003bc12ec00ef04e9003bc0e4c00ef02bb003bc006c00ef0413003bc25dc00ef0417003bc115c00ef0a53003bc106c00ef004d003bc1e4400ef097f003bc107c00ef0757003bc111400ef047b003bc005400ef04a3003bc1f3400ef051f003bc0c9c00ef0275003bc1cec00ef0503003bc017c0891001b81038006e053a001b82c58006e128a001b82128006e0866001b85988006e086a001b82b58006e0246001b804e8006e0136001b80488006e085e001b819e8006e001a001b839f8006e0426001b84818006e00ea001b85298006e00e2001b856c8006e17b6001b821d8006e014e001b82d68006e087e001b82228006e0836001b800a8006e0f16001b84718006e0b5e001b835d8006e003607fc803ac081c00eb029d003ac108400eb041d003ac10cc00eb0b31003ac10d400eb056b003ac024400eb0489003ac2fd400eb0bf3003ac105c00eb041b003ac10fc00eb005d003ac1d0c00eb0023003ac179c0071005d8006801760e7e005d821780176067a005d82c58017611c2005d821a801760862005d8598801761282005d80b280176120a005d80ad801760e92005d83bc80176000e005d813d81ee2003f0915000fc1524003f07f3000fc0a34003f0425000fc1084003f041d000fc1064003f058b000fc10cc003f0431000fc2fb4003f0ac5000fc0ad4003f0227000fc2404003f0919000fc1204003f0903000fc007c00bb0413002ec25dc00bb0417002ec115c00bb041b002ec290400bb041f002ec00540889001f82ac8007e13d6001f82188007e0736001f83f98007e051a001f82448007e11c2001f821a8007e001a001f85f68007e1662001f839f8007e0b42001f81098007e02d2001f81c98007e072a001f828a8007e0fe2001f813c8007e04ea001f81b38007e0a4e001f825e8007e04f6001f813b8007e06fa001f81bd8007e03fa001f84068007e0552001f83a18007e0e3e001f80118007e003e005d85fa801760ffa05368016c0094005b028d0016c162c005b09450016c1564005b04250016c1084005b041d0016c10cc005b0b310016c10d4005b056b0016c0274005b009b0016c0244005b02b90016c00b400bb029d002ec081c00bb0205002ec08d400bb0017002ec1ffc00bb05e3002ec017400eb0071003ac104c00eb0c07003ac105c00eb0457003ac329c00eb041b003ac01b400eb041f003ac10fc00eb0423003ac11b400eb0bd90227401c6084a00718006801c616620071839f801c600de007182d7801c608360071820f801c6087e00718211801c6088a007184ba801c6002a0071830e801c60a3e007183a1801c6000e007184a081d2200df0a530037c238400df04330037c2cc400df004d0037c1e4400df097f0037c1d5c00df07fd0037c11ec00df04a30037c25d40b71005d8598801760ffe005d82f1801760b16005d84a2801760842005d820e8017617ea005d85f980176082e005d820d80176083e005d821f801760846005d8236801760bfe005d82278017617b2006c800bc10c4002f039b000bc0a34002f0425000bc1084002f041d000bc1064002f042f000bc0cf4002f058b000bc125c002f0433000bc0034002f0b31000bc27ac002f03f1000bc142c002f021b000bc0f14002f073f000bc0e5c002f0413000bc25dc002f0289000bc105c002f0457000bc106c002f0553000bc1aec002f041f000bc005c0889) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c9000bc005c005b07ff0016c1434005b00770016c294c005b00790016c0ad4005b048b0016c0a74005b02070016c0814005b03b50016c01c4005b03710016c301c005b03970016c1f34005b03ab0016c19fc005b063303a84005e004a001781e48005e078e001781df8005e0782001782428005e0862001781cd8005e031a001782c58005e128a0017848a8005e0ab2001782128005e092e0017821a8005e0866001784f58005e0b26001781cb8005e036a001781258005e070e001780c58005e1202001780168005e0a920017800b801ee076a007b811a82c12005b04970016c0f1c005b04310016c0e6c005b03c90016c0e5c005b01890016c062c005b03870016c0a24005b03bf0016c0f04005b) (ReplayFast.packedGroup 2 0x2d81cd800b60f9e002d80eb800b60a06002d80c181f22002f0025000bc1214002f0431000bc0e6c002f028d000bc162c002f0945000bc2454002f0425000bc1084002f041d000bc10cc002f0b31000bc10d4002f056b000bc0274002f009b000bc0244002f0497000bc0ae4002f000d000bc0f1c002f))))
def a17 : List (Nat × Nat) := [(11,0x1ac03880fe07883901c00d506782c415c0a90400104060011), (13,0xd605d00e203f81fa0f106e83501a20cf06602b810007402080c0050011), (15,0x35807102000fe07e83c41c80d406782c415c0a90400104060011), (18,0x1ac03880fe07883901c00cf06202c415c0a90400104060011), (22,0x7403341920c505b82a414808a), (46,0x2e807101ae0d4067827c1000500248104060011), (55,0x76a2e8071025c12c08803300a004101800bc05a011), (56,0x1da8d605d00e204b8258110066032015c05002080c005a011), (58,0xd105d00e203c41ae0d4068833c10004101800b0050011), (59,0x31b07101fc0fc078838010004101800b0050011), (60,0x18d83880fe07e03e01c00ae04001c00d804101800b4050011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41b0044c0224011b02570046c084c011b09030046c0204011b007f0046c0e04011b014d0046c0e5c011b04c10046c2c64011b0191048040226001a0089839f80226033a00898044802360702008d80a6801ea0113019d0044c00340113073f0044c08ec0113005b0044c08e40113058b0044c2514011309150044c10d401130bed0044c0214011300870044c166c011303950044c01ec011302790044c06640111008b804e8022e0132008b80498022e0866008b82178022e082e008b83188022e17e6008b83348022e0cbe008b857a8022e0072008b84a081d0a011304250044c10cc01130b310044c10d40113056b0044c02440113043f0044c0204011305830044c240c011300230044c20340e850087821a8021e0752008782198021e0862008780d98021e0496008780278021e0982008784808021e0292008780c381f22010b019d0042c08ec010b005b0042c08e4010b04350042c0ea4010b09150042c01fc010b09030042c0934010b01690042c166c010b03950042c237c010b007b0042c145c010b07c90042c0664010b01e70042c2034010b04f30042c2c74010b016302844020e17da008382c58020e09ea008380ce8020e001a0083839f8020e04760083802d8020e0472008381488020e122a008382198020e16620083821a8020e0ad60083804c8020e085e0083819e8020e0912008381c88020e0712008380cd8020e00f6008381098020e12060083803f8020e01020083820d8020e082e008383188020e17e6008385ff8020e0cbe0083856b8020e0072008384a081d0a010304250040c10cc01030b310040c10d40103056b0040c0244010304890040c107c0103043f0040c1114010300cd0040c0174010307430040c008c010305e7001c401fe0ab2007f80f1801fe09e6007f858e801fe0796007f8105801fe126e007f81b98132200f70435003dc0ea400f70827028a4016e02a2005b810e813ea009304350024c2fb40093058b0024c13d4009303a90024c2514009304970024c10cc009304310024c10bc0093029f0024c0fc4009300250024c086c009303830024c007c009305930024c1214009301b50024c092c009308210024c14540093051d0024c24040093019b0024c0ed400930b1901cb40096086a002581d4800960522002582c580096128a0025820c80096082a00258219800961662002582b580096026e002580918009601ee0025804f8009601320025821780096067a002582448009611f60025847080096086200258006800960e7e00258579800960826002584bb800960c5e00258472800960cda0025820b800960fea00258604800960836002583a880096083e0025808d800960d7a002582118009600d2002583d7800960bf200258190800961816002583e6800960ce60025839d81122003f03f1000fc0ea4003f021b000fc0e0c003f0519000fc164c003f01b5000fc092c003f0515000fc2404003f019b000fc1cd4003f0b19000fc0e740dc9001782c58005e128a0017848a8005e084a001782108005e083a0017815c8005e051a001780128005e002e001f800f801260a1a0049803b8012600f20049815a8012609160049810380126040a05f6800fc005c003f0025000fc1214003f0431000fc0e6c003f018d000fc162c003f0945000fc2454003f0559000fc1094003f0421000fc1074003f0419000fc1054003f0433000fc2cc4003f0435000fc15ac003f009d000fc026c003f0489000fc2384003f000d000fc27ac003f0053000fc007c009302330024c08ec0093007b0024c012400b70413002dc105c00b70457002dc106c00b7004d002dc1e4400b7041f002dc1d5c00b7005b003fc01f400ff03b1003fc111400ff0371003fc0da400ff04a3003fc140c00ff0327002f4016e0866005b80268016e14a6005b82428016e0862005b81cd8016e084a005b82108016e083a005b820c8016e082a005b84708016e00b6007f81d8801fe088a007f81b8801fe06d2007f8251801fe0a06007f8193801fe0516007f839d801fe0cd2007f8224801fe0f9a0476802dc238400b70433002dc013400b70757002dc294c00b70915002dc014c00b70559002dc27ac00b70431002dc0e6c00b70945002dc125c00b70435002dc016c00ff007f0040c095c010308b90040c083c010303970040c09ec010309030040c0dbc0103055b0040c1b8c010301570040c17b4010301470040c234c0103028b034e401fe0862007f81cd801fe122a007f82ac801fe00fe008182f68020606da008181b4802060bd60081848c8140a00ff002d003fc09dc00ff01f1003fc11ec00ff04ef003fc1f3400ff0379003fc249c0075005b848a8016e0726005b81448016e070e005b82cd8016e0d5e005b845c8016e08f6005b83e88016e007607cc8024c10cc00930b310024c10d40093056b0024c1094009304210024c1074009305590024c27ac009309150024c014c0093007b0024c1214009304310024c0e6c009307f30024c162c009309450024c1064009304150024c1224009304970024c10bc0093000d0024c1cfc00930049002dc16bc00b7041b002dc107c00b7007d002dc0ec400b70ae9002dc111400b70371002dc0da400b70397002dc140c00b70257002dc069c00b5007d848a801f600a6007d82ac801f613d6007d8218801f60736007d821a801f610ae007d810e801f60726007d81ca801f613a6007d8016801f60bda007d81b6801f606d2007d82f5801f6123205028024c02740093009b0024c2384009304330024c0134009307570024c00e40093004903a1401ee090a007b8218801ee0736007b8146801ee0b16007b84a2801ee0832007b8244801ee092e007b821a801ee001a007b8598801ee12ee007b85fa801ee0e7e007b803d801f60762007d8574801f604e2007d81b8801f60072007d81cb801f60e86007d812b801f602ca051c803dc10d400f70431003dc215c00f7021d003dc0e4c00f70395003dc274c00f7002d003dc17b400f70271003dc119c00f70039003dc05940e85) (ReplayFast.packedGroup 3 0x2890047c0e24011f007f0047c10fc011f00cd0047c0024011f08010047c147c011f005d0047c221c011f0c050047c2044011f000f0047c1d0c011f0975058940236033a008d80468023e0702008f80a6801ea011b019d0046c0224011b02390046c162c011b09450046c2454011b04350046c2fb4011b0b310046c0214011b00870046c10fc011b059b0046c0334011b00090046c0e54011b051f0046c09e400f5008981c8802260336007a8041c2fb40107058b0041c13d40107019d0041c00340107073f0041c08ec0107005b0041c08e4010704350041c0ea4010702910041c2454010704330041c2cc40107056b0041c10bc0107033d0041c1224010704970041c10c4010700830044c022c0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf85988003e086a000f82b58003e0122000f80668003e0012000f828f8003e00ba000f83cf8003e001e00a183a180286110e00a184ba82a6a011f041f0047c108c011f046d0047c17fc011f02910047c162c011f09450047c2454011f04330047c2cc4011f04350047c15ac011f009d0047c0264011f00970047c0244011f02b90047c2fb4011f) (ReplayFast.packedGroup 0 0x3e0866))))
def a18 : List (Nat × Nat) := [(7,0x1abcba01c4078835c1a80cf04001f009a04902080c0052011), (11,0xd601c407f03c41c80e006782c415c0a90400104060011), (15,0x1fc0fd07c03c41c80e006a833c1880c005d82dc1640b10568274076037), (18,0x18d83880fe07e83c41c00ae05682a013808002a0104060011), (36,0x31b07101fc0fd07883901c00d506782c415c0a80400104060011), (45,0x3f41d80d0066831015a09d), (61,0xe203f41d80dc056827412808c), (62,0x7101fc0fd07c03c41d00e4070035019e0cd062830015209d), (63,0x3880ee07403901ae0d4068033c1980c906202a0120084), (64,0xd6065d2e807101ae0d4067833019008002080c005e011), (65,0x1ac0ba01c408083f41e20e4070035019e0c405882b815008002080c005e011), (66,0x7102020fd07c03c41c80e006e035019e0c906203001620ad0540274120084), (67,0x1c407e83ec1dc0ec07403901a80cf056829013a084), (68,0xe203f41d80dc05882b414a09d), (69,0x18d0ba01c40a083c415c0a804e80f807003001780b0040011), (70,0xd1065d0e204402020fd07883901c00dc06a033c1880b105682a013a04d02080c0052011), (71,0x68832e97403880fe07883a01c80e006b83501a00cf066031015a0a805282000f804d02080c0052011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb58193802d6066200b58197802d60e7600b58057802d610b200b58341802d6128200b58340802d613be00b585f880b9a015f074f0057c104c015f04170057c106c015f041f0057c108c015f09e30057c21bc015f0a510216402ae141e00ab82a1802ae15b200ab808e8175a009304350024c0eac0093042f0024c0cf40093058b0024c125c009304330024c2cc4009303f10024c086c009303830024c164c009303970024c06d4009302890024c145400930279035d4005e084a001782108005e083a001782198005e16620017821a8005e0ad60017809b8005e025e001780918005e0132001782c58005e0912001785f68005e128a0017800b8012609ea0049814880126009200ab83ff802ae00ee00ab8054802ae084600ab820f802ae083600ab820b802ae0b5e00ab82098029a015307ff0054c178c015304330054c10c40153042f0054c11b4015308790054c17fc0153044f0054c01b401530a0d0054c19b4015307f50054c1a24015305f90054c20d40153061b0054c04a40f4900a780068029e0e7e00a781488029e085e00a7819e8029e091200a784708029e086600a785988029e011600a786048029e083600a784ba8029e0846041e802dc054400b70205002dc086409f5004985f6801260b160049800b8012609ea004982128012608420049820e80126001a004980248016e00b600a780468029e004a073e8046c1214011b04350046c0ea4011b019d0046c2454011b05590046c125c011b04330046c10c4011b00830046c17dc011b03b10046c2ba4011b02070046c0d8c011b036d0046c0da4011b0bdf0046c1764011b0be30046c240c011b01b10046c06b4011b01910046c235c011b0ad30046c2404011b090503144020e02a20083810e8020e00f6008380448020e072a0644802dc109400b70421002dc107400b70017002dc012400b70bed002dc162c00b704f5002dc067400b70291002dc251400b70915002dc106400b70433002dc2cc400b70435002dc15ac00b70123002dc027400b70099002dc024400b7042f002dc0cf400b70489002dc238400b70431002dc016c010704130041c25dc0107062f0041c2394010704170041c3024010706690041c197c0107041b0041c107c010704230041c0094010700830046c1114011b008d0053c084c014f09030053c0284014f066d0053c1fd4014f00a50053c10fc014f007f0053c081c014f057b0053c0ac4014f02210053c2074014f06a90053c15c4014f09010053c0c9c014f02b30491401fe03c6007f821a801fe0752007f80ce801fe122a007f82ac801fe0472007f811d801fe00fe00a7858e8029e071200a780a68029e079600a782608029e10ba00a780c882402014b000903cf40286194e00a1857b82042011b008d00474009608260025820b8009608360025820f80096084600258470800960866002581488009611ca0025820c8009612ee00258604800960b16002584a28009616620025821a800960ad600258091800960132002582448009608620025821780096001a0025857980096004a00a183a8802860cda00a183fa802860d7a00a1841a81eba00b70425002dc108400b7041d002dc005c00b70049002dc0b0c00b70435002dc2fb400b7058b002dc13d400b703a9002dc067400b70291002dc245400b70497002dc10cc00b7000d002dc1cfc00b7005b0050c020c0143008f0050c084c014309030050c0284014b03630052c09c4014b03890052c0534014b04c10052c06c4014b01ad0052c0644014b0ad30052c2404014b00a50053c2fd4014f05af0053c106c014f041f0053c108c014f04450053c003c014f043f0053c081c014f022102bd40296001a00a5839f802960ab200a5821980296166200a5821a802960ad600a5821780296067a00a5824480296011600a5801c80296083600a583a180296010200a5848280296040e08988050c00340143073f0050c084c014309030050c0b0c014304350050c0ea4014302910050c162c014309450050c2454014304250050c10840143041d0050c10cc01430b310050c15ac014301230050c025c014300930050c125c014304310050c10bc014300a10052c2fd4014b05af0052c106c014b041f0052c108c014b04450052c11b4014b000f0052c10fc014b02070052c15ec014b02b10052c0884014b09010052c2c24014b024b0052c1ac4014b051b0052c0644014b07a30052c158c014b03950052c0aec014b04c10052c2f6c014b01790052c05d4014b05e30052c25d4014b08730052c1b84014b0ad30052c113c014b07430052c1d24014b07750052c20f4014b0a0b003140286001a00a1839f80286042600a1848180286086a00a181d480286052200a182c580286128a00a1848a80286086600a18598802860ad600a1809180286085e00a1819e80286091200a1824b80286086200a1804580286083600a1820f80286010200a1821180286040e00a18236802860af600a1815880286044200a1848080286161200a18358802860a3600a180c8802860f4600a1815d80286098200a185ed8028602f200a180ba802860bc600a184398028615a600a18227802860e8600a183ba80182011f04350047c0ea4011f019d0047c2454011f04970047c10cc011f04310047c123c011f04bb0047c0224011f03950047c06bc011f024b0047c0934011f08df0047c01ec011f09db0047c240c011f014d0047c021c011f07c90047c057415a9008380a88020e040a0083810e813ea00b7000d002dc1cfc00b70425002dc108400b7041d002dc005c00b70049002dc0b0c00b70bed002dc162c00b704f5002dc067400b70291002dc245400b70433002dc2cc400b70435002dc15ac00b70099002dc024c00b70091002dc08e400b7023b002dc016c010700830047c2fd4011f04570047c16bc011f041b0047c107c011f04230047c1114011f008d0047c084c011f09030047c023c0143000f0050c10fc0143007f0050c078c014303810050c0534014305050050c2c74014301430050c0a8c15b5) (ReplayFast.packedGroup 3 0xb9814480e5a016f0433005bc1094016f0421005bc1074016f0419005bc2fb4016f074f005bc0a34016f0977005bc0134016f0431005bc0e6c016f0413005bc105c016f041b005bc107c016f000d005bc1054016f0685005bc2cc4016f0435005bc15ac016f009b005bc10bc016f033d005bc162c016f08e1005bc24c4016f0af1005bc0124016f00b5005bc1aec016f0553005bc128c016f0279005bc0ad4016f0445005bc0814016f021d005bc01f409f500b58219802d6009a00b585f6802d60e9e00b58209802d6082e00b5820d802d6083e00b58211802d6001a00b58342802d6166200b5821a802d60ad600b5809b802d6024600b5804e802d6012600b58217802d6067a00b58470802d6066e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x685005cc0eac0173042f005cc0cf40173058b005cc125c01730433005cc10c401730b31005cc0e0c01730219005cc02e4017702b5005dc08cc01770553005dc0a24017700b5005dc1cd4017707410578402e6085e00b9819e802e60b1600b9824b802e6086600b985f6802e6166200b98562802e609f600b98286802e604f200b981f7802e60d76) (ReplayFast.packedGroup 0 0x1730205005cc10d40173000d005cc2fb40173))))
def a19 : List (Nat × Nat) := [(11,0x6b00e203f81e20e4070033c1620ae0400104060011), (18,0x18d8ba21c407f03f41e20e005702b415009c0400104060011), (36,0xe203f81fa0f8070035417009d040010405e02d), (45,0x7883b01aa0cf066831015a09d), (63,0x7102020f1072035c1a80cf06603241880b105682a013a090), (65,0x7101fa0ec06682c415a09d), (70,0xe203f41e20e406a033c18a0c005882b413a090), (71,0x7102000fd07883901b80d406782c415a09d), (80,0x15543880fe07c02b810007802080a4022004), (82,0xe2050410007902480c0052011), (83,0x76a2e807102820f105702b415004101800bc052011), (84,0x6af0e205f82f817809403f81f80f8070030010003e01800a4040011), (85,0x35785e01fc0f804001e40e806a0320160070037), (87,0x2d415543880fe04802000c803801800bc054010), (90,0x2e907101fc0e004001e408203001780b404a010), (91,0x1ac03880fe07e83c41d00e4070033c15208002080c005e010), (92,0xba41c407f03f01e20ee07403801aa0cf06683101700b105702b010004101800bc05a010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5820c80016082a000582198001616620005821a800160ad60005809180016013a0005804c80016012e0005821780016067a000584708001605720005800f800160826000584bb800160c5e0005820b80016181200058428800160d520005832f8001608360005805080016000a0065819c80196083e006585668019608460065860882a32006b026f001ac1094006b0421001ac1074006b009b001ac025c006b0093001ac0244006b0095001ac10bc006b033d001ac1224006b08e1001ac0034006b0b31001ac0a34006b018d001ac122c006b0577001ac0ad4006b00350032c2fd400cb04570032c294c00cb05730032c104c00cb073d0032c1cfc00cb04110032c1f34157900358212800d608420035820e800d608320035804d800d608660035800f800d60826003584bb800d6082e00358520800d608360035800a800d6088a041e800fc025c003f0093000fc0244003f0095000fc10bc003f033d000fc1224003f000d000fc2cc4003f0983000fc1cfc003f0039000fc2fe41579001782ac8005e084a001782108005e083a0017820c8005e082a001782198005e16620017821a8005e0ad6001780978005e02460017804f8005e0132001782178005e067a001782c58005e09120017847d8005e11c2001782188005e0572001780068005e17da0017800b8007e0c56001f83a78007e0d0a001f82088007e0826001f86528007e082e001f822b8007e0836001f820f8007e0846001f82368007e00ca001f827a8007e08a6001f83178007e003e003583ff800d60bc6003584f1800d6084e00358227800d6181a00358578800d615da003584f6800d612a6003585ce800d6065a00358577800d60b1200358585800d6056200358325800d6087e0035818d800d610b200358341800d6124a00358349800d60d0200358192800d6006a00698034801fe057a007f808f801fe0ba6044c800fc0674003f0435000fc0034003f0bed000fc1084003f041d000fc1064003f0415000fc1a14003f03ab000fc162c003f0497000fc10c4003f042f000fc24c4003f0083000fc007c00ff0485003fc023400ff0ae9003fc0fc400ff021b003fc01ec00ff059b003fc022400ff036d003fc092c00ff0397003fc0ed400ff0b1904804007e0866001f85988007e086a001f82b58007e0132001f82178007e0246001f82108007e083a001f820c8007e17da001f83a78007e08a6001f84988007e15e2001f83fa8007e0862001f83368007e033a001f80068007e082a001f83428007e0106001f82098007e082e001f820d8007e083e001f82118007e122a001f819e8007e0b16001f82448007e11c2001f824b8007e003e007f8042801fe0426007f8481801fe010e007f821f801fe040e007f803f802e60af600b98158802e6044200b98402802e6120200b9808d802e6056600b98216817e2010f000d0043c2fb4010f06850043c10cc010f0b310043c10d4010f056b0043c048c010f00990043c10bc010f033d0043c10c4010f06a70043c1e7c010f0b0d0043c03fc010f03390043c09d4010f06810043c14d4010f039d0043c0dfc010f01570043c0a8c09b1008580ce80216010a008781c08021e029a007a8042c10bc010b04310042c10cc010b04350042c125c010b09310042c007c010b008f0042c08e4010b019d0042c0224010b04210042c1074010b04190042c1d3c010b04530042c104c010b04170042c106c010b09150042c021c010b0085005cc166c0173043f005cc0aec01730585005cc03fc0173011b005cc14d4017300d701734019617da0065800b801960e9e0065820980196082e0065820d80196083e006582118019608da006582128019608420065820e8019608ae006583158019608220065865280196001a0065820c80196082a0065834280196122a006582ac8019608660065859880196086a006582b580196026e0065804e80196085e0065819e801960b16006582448019611f6006584708019608620065815c80196051a006583f980196031a006581cd8019612ee0065802680196016e006583ff801960bc60065822780196017e0065822280196040a0065805c8019601820065805d80196018a00658063801961172006580fc8019604220065813d80196158a00658481801960dc600658294801960a1a00658150801960516006581ab8019600ca00c985768032612a600c9835e80326095a00c98321803260b3200c98340803260eea06108063c0814018f0b310063c1ffc018f03190063c2954018f04330063c10d4018f056b0063c04bc018f042f0063c0cf4018f058b0063c17ac018f04ef0063c2404018f02b50063c0abc018f05530063c2b04018f05d70063c0ce4018f0b9d0063c196c0d1100c5821780316067a00c5821980316086200c585988031604f200c581b680316029600c5835d803160bda00c58144800b201830bed0060c1d3c018304130060c105c0183041b0060c107c018304230060c10d40183000d0060c10840183041d0060c1064018304150060c1a14018303ab0060c10bc0183033d0060c125c018304330060c10c401830b310060c0e0c018302190060c0f1c018301d50060c0e5c0183043f0060c0a2401830bd90060c1aec01830af10060c09e4018305dd0060c17ac018302410480402fe17da00bf83a7802fe082600bf820b802fe083600bf820f802fe084600bf8598802fe0ffe00bf818c802fe14aa00bf820c802fe12ee00bf8315802fe082200bf8652802fe086600bf821a802fe0ad600bf809b802fe025e00bf804e802fe013600bf8470802fe094600bf8570802fe067200bf82c081a2201730431005cc0e6c0173018d005cc1fcc0173000d005cc2fb401730685005cc245401730433005cc2cc401730435005cc15ac0173009b005cc0814017300b9005fc02ec017f00bd005fc054c017f0211005fc13f4017f0903005fc08a4017f0901005fc2464090100bd827c802f609e200bd815a802f604f20a40805dc07b4017701ef005dc240c01770901005dc24640901) (ReplayFast.packedGroup 4 0x16002e000582128001608420005820e800160832000582198001616620005821a800160ad60005809180016013a0005804c80016012e000580498001601220005804a80016085e0005819e800160b16000584708001608620005815c80016001a000585f6800161276000580028010e0ffe004380328010e003e0043801a8010e0826004381468010e102a00438021801a6082e0069827a801a60cbe0069820d801a6181200698050801a6083e00698336801a6182600698211801a6173a0069849581d4200cb042f0032c0cf400cb04890032c003400cb0b310032c115c00cb05af0032c104c00cb041b0032c1cfc00cb041f0032c2af400cb09750211400d61662003583ff800d60bc6003582c5800d612760035820a800d608660035821a800d60ad60035804e800d601360035804b800d6057200358006800d6003e00358209800d612ee00358603800d6082e00358529800d6194e0035820d800d60f9a00358036800d6083e00358211800d60bd20035839d800d608920035849c800d6125600358546800d6185a003582e382e62000b00170002c0824000b09150002c1094000b04210002c1074000b04330002c2cc4000b04350002c15ac000b058b0002c0034000b0bed0002c09bc000b00350002c13d4000b05550002c0a44000b019d0002c0ac4000b00050032c239400cb073f0032c085400cb05470032c0fc4011d00058148800160b160005849d800160556))
def a20 : List (Nat × Nat) := [(2,0x35807101fc0f1072033c1620ae0400104060011), (11,0x35807101fc0f1072038019e0b10570200082030), (15,0x2e807102820e102080c005e011), (26,0x2fd07101fc0fc078838410004101800bc050011), (50,0x76a31b071023c11c08c04401c20ae02080c005c011), (93,0xee07403901a80cf066832c16e0a9), (94,0x2580dc06803341940c401d80c005e02d), (95,0x6360e203f81f80f1040018409a04101800a8050010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382178008e0046004385298010e009a004383c88010e0016004383ab8010e00fe0043801c8010e0f2e004383a18010e0562004383b78010e1282004380b28010e0e9200438021801d6120a007583ea801d6088a00758251801d60672007583fe801d617b6007585f7801d610f209808021c107c008704230021c162c008709450021c10cc00870b310021c10d40087056b0021c024c0087042f0021c0cf4008703f10021c0e0c0087059b0021c14540087024b0021c09e4008709010021c1aec008702af0021c0884008703370021c0cc40087043f0021c11e416490023820f8008e0846002380068008e0e7e002382ac8008e13d6002382c58008e128a002382128008e0866002385988008e086a002382b58008e02460023804e8008e0132002380488008e11c2002380118010e00860075814e801d6040e00758102801d6087e00758040801d6120600758152801d6049a007580b4801d60b36007581ca801d605760075828a801d604f20075828f801d60bf600758004801d60cea007583a5801d618060075806b82c6a0087041f0021c108c008709450021c2454008704210021c1074008704190021c10bc008707970021c0ac400870043003ac16a400eb0971003ac1aa400eb084d003ac0ce400eb0bdb04ba4010e122a004383cb8010e05620043820f8010e0846004382368010e128a0043821a8010e0866004382178010e0456004383598010e04f200438021801d60b36007581c9801d605760075847a801d617b600758110801d60bc6007584ba801d6087e007585fb8113a008705590021c27ac008704350021c10cc008701b30021c092c0087024d0021c010c11b9002382ac8008e13d6002384a28008e086a002382198008e0776002381f88008e0706002382cd8008e036a002381258008e0a2a002384808008e04f2002380218008e053a002381038008e0a3e002382928008e087e002380038008e0046007583a4801d6128207428021c09e4008709150021c1564008704210021c1074008704190021c10bc008707970021c0ac4008702210021c10fc008706ab0021c160c008705a90021c09ec008708f704b14006e001a001b839f8006e0ab2001b84f58006e0b16001b84a28006e000a001b848a8006e084a001b82108006e083a001b820c8006e082a001b82198006e1662001b821a8006e0ad6001b804e8006e0136001b82448006e11c2001b824b8006e0862001b81468006e0fe6001b81cd8006e0086001b820d8006e082e001b83168006e17e6001b83ab8006e0016001b80248006e0072001b815a8006e0e86001b80b28006e010a001b81c38006e0702001b803a8006e072e001b810e8006e0576001b812b8006e0036048a8042c0034010b073f0042c2cc4010b04890042c10cc010b04350042c15ac010b08e10042c026c010b07570042c00e4010b07430042c2504010b07490042c2414010b01650042c1dbc010b0a530042c0274010b042f0042c129c010b04310042c0e6c010b058b0042c2514010b00910042c2fb4010b00370042c231c010b07d10042c0a74010b02070042c0814010b007f0042c0d94010b07790042c01c4010b04d10042c06a4010b043b0042c2fac0a0100758218801d6073600758219801d616620075821a801d60ad60075804e801d6085e0075819e801d60912007581c3801d607020075828a801d604f2007581b3801d60d7600758265801d6064e005e8021c10c40087039b0021c00340087073f0021c1564008709eb0021c162c008709450021c2454008704330021c2cc4008704350021c15ac0087009d0021c026c008700910021c1224008708e10021c125c0087041f0021c01d400870a530021c0134008707910021c002c008700490021c1d5c008702b50021c00e4008707430021c1dbc0087007f0021c1e5c008704d50021c00dc008700430042c095c010b03870042c0e04072d007f814e801fe040a007f84bf801fe088a007f83fe8128a00eb028d003ac003400eb073f003ac245400eb0425003ac01fc00eb021b003ac087400eb0213003ac240c00eb0081003ac01d4010b022503cb401fe0862007f81cd801fe0fe6007f8146801fe001a007f839f801fe0ab2007f84f5801fe0b16007f84a2801fe122a007f8212801fe0866007f8598801fe086a007f82b5801fe0122007f8217801fe17da007f800b801fe0086007f83cb801fe00a6007f8102801fe00ea007f82cd801fe1206007f81c9801fe072a007f81fd801fe02d2007f855f801fe09fe007f80d3801fe15a2007f828a801fe06ce007f85f3812f20087041f0021c108c0087046d0021c00340087073f0021c1564008709eb0021c162c008709450021c1094008704330021c2cc4008704350021c15ac008701230021c02440087042f0021c0ac4008702250021c088c0087043f0021c24040087024b0021c166c008703950021c0aec00870bdb0021c178c008709750021c113c00870bf70021c09e4008705eb0021c1454008700810021c05a41205001781cd8005e07e2001781c18005e0b36001780da8005e04960017828a8005e12020017848c8005e04f2001781118005e0a02001783cb8005e04ea0017814e8147a000b04250002c1084000b041d0002c1064000b04150002c10cc000b0b310002c10d4000b056b0002c0264000b00970002c024c000b042f0002c0cf4000b000d0002c2fb4000b00170002c00140087074f0021c1a14008704130021c24e40087092b0021c115c008706810021c1a0c0087082b0021c010c00ff07ff003fc278c00ff0641003fc2aec12ed0043820a8010e17da004380068010e0d0a004384958010e0d060043849c8010e0d02004381048010e122a004382c58010e04de0043810a8010e0086007f827a801a6011e006981f88123a00870bed0021c1d3c008704150021c10cc00870b310021c10d40087056b0021c026c0087042f0021c0cf4008708e10021c0a340087048b0021c25dc008702b50021c0134008706410021c2b04008705730021c1cec015d) (ReplayFast.packedGroup 3 0x43003ac16a400eb0a53003ac013400eb0791003ac128c00eb0339003ac1ff400eb0bdb003ac2fbc00eb087904c04010e085e004384b88010e0d52004384268010e0672004385ed825d20003000d0000c1cfc0003021b0000c084c000309030000c10cc00030b310000c10d40003056b0000c1224000308e10000c10c4000304a10000c24bc0003038d0000c0e44000303890000c09e4000301790000c21cc000306e10000c1d0c000308a50000c1d2400030001001c4008e083e002382118008e08da002380068008e0e7e002382ac8008e13d6002382c58008e128a0023848a8008e084a002382198008e16620023821a8008e0ad6002380918008e013a0023804d8008e0122002382448008e11c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9450000c2454000304250000c10840003041d0000c1064000304330000c2cc4000304350000c15ac000301230000c02740003009b0000c0264000308e10000c10bc0003041f0000c108c0003046d0000c008c0003021b0000c0874000302130000c1114000309030000c0204000302070000c1e5c000302b10000c0884000309010000c000400eb) (ReplayFast.packedGroup 0 0xc00340003073f0000c162c0003))))
def a21 : List (Nat × Nat) := [(0,0x6b032e97403880fe07e83c41c80e006782c015008002080c005e011), (2,0x1ac03880fe078839019e0b10570200082030), (11,0x8803f41f00f107703901c00dc06a83001780bb05b82c015209d01d80c0040011), (13,0x35817403880fe07e83c41c80e006782b815208002080c005e011), (33,0xd5e5d00e205e025c12807f03e010006801800bc052011), (52,0x38810007e83c41c80dc06782c415a09d), (63,0x6b03439740258110078834419e03c01800bc05a02a0100048022006)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x17000dc0a3400370bf5000dc16bc0037041b000dc107c00370423000dc11b400370123000dc02740037009b000dc10bc00370797000dc0ac400370225000dc088c0037043f000dc24040037024b000dc166c003702bb000dc2f6c003705e3000dc113c003700d3000dc01c400370acf000dc17ac0037014f000dc12140765000182c580006128a0001800280006122a000182128000608420001820e800060832000182198000616620001821a800060ad60001804c80006085e0001819e8000611c2000180008006e0826001b820b8006e0836001b800d8008e0c5e002382298008e0cbe0023840a8008e08aa002386048008e0142002380528008e087e002381038008e0f2e002381588008e04420023829e8008e051208f4800dc104c00370417000dc106c0037041f000dc162c00370945000dc245400370425000dc10840037041d000dc106400370415000dc10cc00370b31000dc10d40037056b000dc048c0037009d000dc026c00370091000dc1224003708e1000dc10c40037028d000dc0e6c00370977000dc013400370757000dc008c003702b1000dc089400370223000dc10fc00370901000dc006c00eb0049003ac01d4010b021d0042c1114010b00150042c128c010b00cd0042c147c010b02890042c0c9c010b02750042c017c09950075821a801d6049600758218801d6073600758211801d608da007584a2801d6084a00758210801d6083a0075820c801d6082a00758217801d60b36007581c9801d60576007585ed801d60bc6007582f4801d6089e0075802f801d601a600758265801d604ea0075828f801d604f20075800a801d60bd60444800dc2cc4003708e1000dc10cc00370435000dc15ac00370091000dc026c00370915000dc107c00370431000dc0e6c0037004d000dc008c00370223000dc240400370225000dc0ac400370757000dc027400370791000dc162c00370945000dc109400370421000dc107400370419000dc105400370123000dc10bc0037033d000dc12240037000d000dc2fb400370af3000dc2fa40037001b003ac19ec00eb00750042c0a74010b02370042c25fc010b051b0042c11ec010b02bb0042c195c0ea100758480801d6044e0075821a801d6049600758218801d60736007583f9801d60ab2007584f5801d6122a00758470801d6092e0075826a801d604ae0075834b801d600ea008582f68021601020085827180216077a008581e88021607a606d48040c07bc010307b50040c13f40103037b025f401d6078200758238801d6051200268011c1e5c0047029d0011c0814004704450011c0054004704a30011c147c004702890011c09d409fd001b81588006e044a001b81118006e087e001b84808006e0496001b82cd8006e0576001b829a8006e0cae001b806b80bc2000300050000c10cc00030b310000c10d40003056b0000c10bc0003033d0000c12240003000d0000c1cfc0003001b0000c00040047041b0011c105c0047008b0011c20540b69) (ReplayFast.packedGroup 4 0x4230001c0034000704250001c10840007041d0001c115c000704130001c1cfc0007058b0001c2514000700050001c2454000704330001c2cc4000704350001c15ac000701370001c048c0007009d0001c026c000700970001c02440007042f0001c0cf4000708e10001c0a3400070bf50001c294c000700070001c1e5c0007001b0001c0ac4000702250001c086c0007021d0001c084c0007043f0001c1114000709030001c0054000700cd0001c238c0007078b0001c0a840007005d0001c147c000700710001c1d0c00070003000cc10b40033043b000cc1874003300190011c210c00470b930011c15c4004707d70011c300408bd000782d78001e08360007820f8001e001a000782128001e08420007820e8001e08ae000782098001e0e7e000782c58001e128a000782198001e16620007821a8001e0ad60007809b8001e02460007804e8001e0136000780488001e085e0007819e8001e0912000784708001e053a000781038001e040a0007821f8001e088a000780388001e002a000784718001e085a0007821d8001e0a3e0007808d8001e0006000780038008e0b0a002383a48008e0672002384a08008e0cba002382518008e0e860023823d8008e00e60023846d81f5a00370b31000dc10c400370433000dc10d40037058b000dc15ac00370091000dc245400370005000dc251400370559000dc27ac0037000d000dc109400370421000dc107400370001000dc115c00370413000dc1cfc0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19800480066087e0019810380066044207968004c0024003300cd028f4005612020015847a800560496001581c98166a000700010001c16bc0007041b0001c107c0007) (ReplayFast.packedGroup 0 0x370ad7029c4006604560019848a800660d660019813c80066002a))))
def a22 : List (Nat × Nat) := [(0,0xd601c407f03f41e20e4070033c15c08002080c005e011), (1,0xd601c407f03f41e20e4070033c15c0a90400104060011), (3,0xd601c407f03c41c00d106782b810004101800b805a011), (4,0x880134092030014808002200c), (10,0x3f41f00f107303901c00dc06002ec1600ad), (12,0x68832e84401fa0f807883901c00dc06783001760b0056827409a03b01800a4040011), (13,0xbf0128054026012006801c00c0052024), (64,0x7d03b81d80eb068033c19a0c40560270120084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1728 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1728 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1728 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1728 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1728 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1728 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1728 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1728 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1728 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1728 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1728 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1728 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1728 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1728 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1728 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1728 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1728 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1728 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1728 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1728 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1728 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1728 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1728 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1728 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1728 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1728 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1728 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1728 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1728 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1728 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1728 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1728 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1728 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1728 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1728 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1728 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1728 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1728 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1728 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1728 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1728 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1728 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1728 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1728 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1728 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1728 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1728 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1728 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1728 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1728 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1728 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1728 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1728 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1728 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1728 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1728 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1728 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1728 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1728 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1728 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1728 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1728 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1728 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1728 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1728 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1728 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1728 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1728 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1728 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1728 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1728 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1728 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1728 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1728 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1728 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1728 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1728 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1728 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1728 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1728 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1728 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1728 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1728 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1728 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1728 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1728 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1728 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1728 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1728 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1728 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1728 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1728 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1728 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1728 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1728 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1728 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1728 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1728 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1728 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1728 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1728 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1728 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1728 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1728 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1728 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1728 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1728 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1728 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1728 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1728 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1728 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1728 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1728 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1728 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1728 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1728 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1728 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1728 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1728 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1728 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1728 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1728 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1728 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1728 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1728 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1728 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1728 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1728 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1728 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1728 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1728 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1728 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1728 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1728 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1728 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1728 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1728 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1728 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1728 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1728 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1728 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1728 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1728 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1728 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1728 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1728 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1728 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1728 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1728 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1728 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1728 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1728 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1728 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1728 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1728 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1728 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1728 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1728 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1728 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1728 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1728 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1728 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1728 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1728 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1728 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1728 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1728 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1728 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1728 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 60, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1728 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10876) : outRef i%2≠0 → outRef i/2<1728 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
    · by_cases he0_21 : i<1344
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
        · by_cases he52_57 : i<3648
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
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
          · by_cases he57_60 : i<3840
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
            · by_cases he60_61 : i<3904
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
      · by_cases he63_74 : i<4736
        · by_cases he63_68 : i<4352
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
          · by_cases he68_71 : i<4544
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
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
        · by_cases he74_79 : i<5056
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
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
          · by_cases he79_82 : i<5248
            · by_cases he79_80 : i<5120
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
  · by_cases he85_127 : i<8128
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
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
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
        · by_cases he95_100 : i<6400
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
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
          · by_cases he100_103 : i<6592
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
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
      · by_cases he106_116 : i<7424
        · by_cases he106_111 : i<7104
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
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
        · by_cases he116_121 : i<7744
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
          · by_cases he121_124 : i<7936
            · by_cases he121_122 : i<7808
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
            · by_cases he124_125 : i<8000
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
    · by_cases he127_148 : i<9472
      · by_cases he127_137 : i<8768
        · by_cases he127_132 : i<8448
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
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
          · by_cases he142_145 : i<9280
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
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
      · by_cases he148_159 : i<10176
        · by_cases he148_153 : i<9792
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
          · by_cases he153_156 : i<9984
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
        · by_cases he159_164 : i<10496
          · by_cases he159_161 : i<10304
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
          · by_cases he164_167 : i<10688
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10876 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10876 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10876 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10876 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10876 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10876 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10876 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10876 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10876 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10876 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10876 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10876 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10876 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10876 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10876 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10876 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10876 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10876 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10876 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10876 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10876 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10876 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10876 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10876 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10876 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10876 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10876 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1728) : newAt i<10876 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
