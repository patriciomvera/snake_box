import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3f10fe44f607fe209a43790ae4209052404150c359446835790a641e90490c83f841f43f68fd83f5c6701a1c6de907640114e241090003480d14bd70d0c3422f503418ffc1e326941e1268884c14c42ba14d4540071431c0c6453414ac1280fd4125048c30a0c182c50b0011e06dc1b4 else (if page < 2 then 0x58357d443690ee570d7a25efa45b913e43c90c64249060e2538e8e243464d2234a8d18581cd29345d6032decb8a56ecb8321c485c56d485f57f486359395b457e6430149452859343600d7d5c9551c2da0b581755550dff4994e1049b0dfe4ed644c90894962f08be44480bdf525d3d7 else 0x69fda7b606581c91ee47a91e246e917e459914e44090d6428907240e91e647791d246a917a45290fe434909d4a752d54a652d14b891da473917645190fa433909a41a90313f64f993f54fe56f491ca46c91a645c915a450911e43d90ca425906640b4c8927f4a6167b4a557d6583d7a4)) else (if page < 5 then (if page < 4 then 0x7bf54c253214bf77c5406500140575ee0d172adc4084b61316f1212f6f0e12e6b09ac182b1ac06afa0a27409d2e751de7e7d19f1770d9dd47c69bae7c49dd0783daa5781daa3780daa272a5c9b7269c3170e99e970cdc2e70b59e4678db886e15b836e09b3d6cd5b3167619d66a09a80 else 0x805a01a80760158da601b8d4a3578e123518d55fba8ea63547bc1edf8cce3818ca9eed8e4a32c766e3247672326766a34a725562d5a396915a4d68c8c0dc467109bce6f2e33b6b21ac78c55ac58c4230f5579566691d5656919a4555922fc690e2f98be1ff47ff218e7fc200387c5ffa) else (if page < 6 then 0x60e18345fa97e05f657cf5f157ae5e057305c717135c1d6d95ac5610575957654dd4354cd929f44a10f23fb4fa43c60e4034b4bec270094a221455410303610b701798f1a3c88f2a3ec89ba27989b627c8ebe215885e21f885a39888861a885c216c85da35a845a1138476114816639d else 0x890a1d88209a3081f1a086819a05773dbc96ec1b876e11aa76a49a916a0da7e681d9ea67959dd677d9d25ea16d65e9d83144917d555d57bf3e8555b55649bd5555552344d47d3434b764348b5f4ec4b6a432cfa353c134505a014d053093704ac11f04741bc92b62f154f988a6159854))) else (if page < 10 then (if page < 8 then 0x925802a43e0bb2721235b8cd92538c952523b00fba3af52ff77adf608e263d58e223d48fc613984f23428f9e3e482ce3de8c623da821e30d8c3230b8f463ce7ca63aa8cf9ddd777e3868c223828c1e3948e0e37f672a1657e1e2507e4a15f8421eb287b1ebd8405dbd778208a775ddda else (if page < 9 then 0x235509877d24e42f988e2ed04ec929d077320ca8572098aa3b881bf0090cb906393b652bdea14a348394b7083859c129a5f9e10c6780b7d25bcbb150360646dce39024b13a6490917941b4c822a1179e5b397d201495ac614624d51e61e94eb187b61be4a2928649f927249b926a499 else 0x4c0c4ff09742570e449090e6021868edc6185fe18177ee04a8dcdcb68ae9e258aee2be860e291674dcca6bfdc2370962ee82d5b1a8ab22940a4d6f87cd1f357181c816c79ae46b2dbd381120487301c6671758a369cdafd816e31f7041c0a81a23b0692027e0e7d3f48bb140917edb8e)) else (if page < 12 then (if page < 11 then 0xd6da4a3dc94d83ebc9070e50b6f52cd3a13f48bce4434bd144309350bf090f384e1117c3a04952c1c196c29ab1747e28c69a624c8e9e24b64ba37d5a54cda343090123914284bbceb90730d0f0d4c3340e69c5f5c8552253a84ea3af0f6050843e90fa821154555184bf969b4c51301 else 0x5364b2b23ec248534e0622d6149a41e0fe73f986385d982ab4b8606685a083d686d8ff71f48354b297960aa9aa13fd9f597a81c6a7d4489d49c408a4e6408992bd6b7085c4c252a4e9f81160470a7dcdf5afccd756b564957d917b41bd70b4ea12445af1011576c33b2e8206789ac1fd) else (if page < 13 then 0x3aa14fd43ecf6a0edc3214c0033a505d4a223f4b9f348d6087ab1bbf6ee220f4e6d9e13490b956c05c1c858210f165457d223d40b139c4e92480e760a88fac3dcc22c33f53d01934b0f24602054fdd63559f46a75969d9f5c762656049c133efd78738c8ca20aba4a83d648df52a17ba else 0x61cd2fd4aa182d70a426254b50c4762968a2cc884e503941f25d52d920e82251921a4d8f6238c508a07081683b415497b00770b8976fc0ea5eb09326754e21701d54202492c24318fef81760ba5e301504b313055bdcbbb25cc2fa0af448219e08f2081097a43e4ccc327d0ae09cd2ad)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x5541dea6b5809353dd2c651ae2ae087ccd96d2a1285ed8b150970fb475e890d7c05f023c25c725b8d4dc23e8f5f4f3e28075423cb822ce1c1228cca8a1027b867538b09c9c635b7488d1814eb880322b88c714e72df9d5288986392a18db3321088e3cb0d2f625e0746c1d9001f00900 else (if page < 16 then 0x4f7d264635197911107f36fe414f737606b5815c0b2aa133076d946a81b1bbd6ae067d0c910b37f9c07b522849b13f4ee849dcded05ac3b375c18b342ddc0c20b0b482111a9e8a192674f2148e62b8b8c6b740486c98f017149fea63c98ee63cdc4b6c9da5963c18dc63d58904f2817e else 0x5e6d97c000410d71793374c9d8b25e64915852e39b8195c685849bbe835e0d821b09ba5250b704fc95363c2e34877212d05b6855e6c3611a7060265503df8b7a4189f240d33c262450b2bc8745200941942ec3c514743721b994895e70725497d3fb1480b160938fb60c592c7242e2a2)) else (if page < 19 then (if page < 18 then 0x75f9d26707ddad8f25f6381b5c787a261d77dbd98081018de76d59c1658a0188d920a485b6365806636f8e3a39c86963788f30bc9404e2184d30ea644fe1713748b496a82293742e06e660e1632e40dee40b14f43fe59638359ba48489755771dd7108223ee73bdede52ba24e8912255 else 0x257da3f4c4e21b7259d75247ce2c5eb565e0bc8beb812e09f6740e2e302c4b95f224942b7c34038f806c44741025b1dc98629408c5ea8bc60dfdd1a5e60ef966059aa662e3f53fcd8d55885cf58d31b9183556378a818937a51e7a8a7488c79d597a85e1df47f65c208f1dbfc8d4dfb9) else (if page < 20 then 0x54cdc246c90231711cf113c50f0469a8f024d060ea05ee1fe4c08cfa3399eb7805de910e4d0ce0b8c5b47a4cddf2774f1072982dd8cc9a428bbe1795ece32e7ef9f627b619947ae4079607dd186d7c1c36ef18ba504065e692d5578a04e197e51b674a9d7562c9d25162a22bd4ada1d3 else 0x2a0d9557f7c4e88814ecf7a01e3471b8ff8829999b0b99aea23a592b63b596074919fd78a40dc2f04ade4929d514915866744d2a173c80fa30bdd594b6d83c648a29e4bce20d65fd98a2e6e007788449375f1d6d74652da6f49e984ec9c7b6d2de1888314ad01241606d908432c8d9d4))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x6c45b633985a6503b04f8194d3827ffdea73dbde79192a00b7a3132d43c1a8a770cbc07db95206f046e94e620e77599fda8bcdc308c2a3c47aa53e07a19ab26bed6a87d6dd1d7ce0eab32158dd7711e4d42e22617a2885556200867c34ffa49252e08848eda7f75fdc2b0403a8648cdd else 0x7e3524884240ef00c13592c2843f0a1410a394ced5540d2bf4ba98c37fc405053e468f38013b314192fc20894fa00e129119fc50c32fe05e53ed0b466450af1434ffb667cacb0bd0b3834403a73274b555b306ea2f14e54498968807e96387fe5c774cb887b4ff930649a128475698c1) else (if page < 24 then 0x23b5256598215768f809d15a47c260687843b48ac633893070608ed37a0996d68b5c8c373e20e7eadf477d312578ca1edb7a11eda4bacddd7dddf5a7b654277ed1c0d4be1f897dd9f80624590554916274aeca0c39c60b17d7d96920dde667d79f405a254bb7df1fe6402d00c7d6100a else 0x458915d4558a652978c3048795963184c5c5769369485cd8b413d0533080592187460417c85ac185c611175457a56305e428a8d57403cd6444e4c3e4098a365ba4db52b359de2714ca52b1c56b2ae496e2a3c83442adef54394479654587d1e7d8815df45b916f128866c05ba801861e)) else (if page < 27 then (if page < 26 then 0x5b00fc63613da1a980df0e8841852605091290b6d2db8e1b51f95251d49508656005a17606348ae45ee3100940172817a31f863556ad06c49055f431fcdb12a0454a29fd24041ae3618b0a2c18b0d64b51d147528750354524a4047f115040f4a4b4d8d208277cc033521211360ca1b else 0x8659e280e31956331cf06724d52c65cd310527d6cb5e3506a03d17924c5888b6075d4074f981e31b4cbe010c9632b956fc2abd25b3758c9e1d685f538fd7e15e461064a7929239622bf7b959f61b5c45f028054132cdea3148465116dc808195488748f8861121d91a655c88168704bb) else (if page < 28 then 0x6564a0474e5996381e15b55455194b152fa85acaf362202a36681fbf4c5d526012931854a4d1b5e4cae22dd12be2a704cf215c83c1b6484620c884920f8bbc4951bcf64a985317d92d2381913d7d992aa4b752c47e3964773f18174bd92de47b80bc543987c2aac0e103f610e4cc950a else 0x24b589885f724d199217e130b20900842104840211c84221f99887520b6764d575d7de1dc2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x625e45f917e45f917e45f917e45f917e45f917d91141ee45f846d2a636b645f6461e3531cd872917c6652a7986d31140da6ed858527818bb630e45f4bb0cd4917cc001820d9b4be5e3a2b703872e1464d51dd2601d48c9e2b85d001b39de9000080b1875ee1204c80a375c817187d716 else (if page < 2 then 0x917e45f917e45f917e45f813e45f917e45f917e45f917e45f917e45f917d873917e45f917d8940cca45f917e45f917d943917e45f917e45f917e45f917e45f917e45f917e45f917d22e917e45f917e45f615d9b967f245f48b645f917e45f917e45f917e45f917e45f917e45f917c8cc else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917c344917e45f917e45f917e45f834645f917d991625645f917cade917e45f917e45f917e45f917e45f6161d3b917e45f917dfad917e45f917e45f917e45f917e45f917e45f917e45f624a45f917e45f6e28b40917e45f)) else (if page < 5 then (if page < 4 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917d3847e29f98917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f031a45f917e45f2b9245f else 0x917e45f917e45f917e45f917e45f917c6ef917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917d9464b7245f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 6 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f4c7a45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f23fa45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f))) else (if page < 10 then (if page < 8 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else (if page < 9 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)) else (if page < 12 then (if page < 11 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f5e5a45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f202645f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 13 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else (if page < 16 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)) else (if page < 19 then (if page < 18 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 20 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 24 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)) else (if page < 27 then (if page < 26 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 28 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x245f917d93e917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9b02d80ec03e01c00dc064026b703b80dc04f6e07701f80df880c4052011e203101780465e12997847e5e11d9784665e111bc056027007eb01d80ac017ac07602f015f602f015802e5211f94847652119e206901880a7380dc05e027dc05e027003e701b80a404f9c05e029013ee02f014809e100e80640230807c0320118403e01d008c7c23b1f088c201f00b803e3a1198e8446d80ec03600bb601f00d802ed80ec03a01bb601d00d802fb00e806c017d807c03a01bf807403600b8c8447700f805c00f5c06e01900bee01900b801f700f806402fc40a2031008d1010804401f4402200f004d1027804401f3c05e01f007de01f007801e780bc01e00bbc03e00f005cf017804401f7807c02200f9a01d00680166807402200d9a0110068017a01100680166807401a00b9a011006802e480a4022009a4032011004d20190048016900c802400f48044012007,0xa680a0409d509a60978094a0934091e090808f208dc08af088108530826081007fa07e407b60788075b072d06ff06d206a50678064b0635061f05f205dc05c60598056a053c050e04e104b4048804720445041703ea03bd038f03610333030502d702aa027c024f022101f401c60198016a013e011000e200b40087005a002d0000) else (if page < 2 then (0xe206d0358137e81c40da06be206902480a7c81c40d2029f20710348127c81c40d2065f2071034819ec213bb084bec2129b0847ec211db08467f817c09e01ffe06102f807f0817c09e01ffa05d0268077e81740aa01dfa06102e80770817409a01dfa06102e8137e81740b601dba05b0268077e81740b604df20590248067c81840b2019f206102c8127c81640aa019e2061028804788144092011e206102881278814409a011e206102881378814409e011e2061028813f8814409e049e205102781369e11fa701b80bc050027812808c00ea703380dc05e028013c09400ecf02f814409fac09e04b005db027812c0176c09e04d025e902c812408b44092047004c902381140138a0550228017140ca055022ff01f80bc03ffc07e037017ff01f80ec03ffc07e03b017fe03b017807ff80fc0760379d84be7611dfe07b01f80ee740ba03d00f807803b019006aec0f603b00ddd81ec07602bbb01d80ac0377607b01f80eff81dc07e037,0xb500b220af40ac60a980a6a0a3c0a0e09f809e209cc09b609a0098a095c092e090008d208a408760848081a07ec07be079007620734070606d806aa067c064e062005f205c405960568053a052404c0045c042d03ff03d103a303750347031902ea02bb028d025f0231020301d601a80192017c014e00ea00bb008c005d002e0000) else (0xa904c822410f32091044821e040fe079038c081fc0fa071bf85f6fe179bf85c6fe14fbf84eefe137bf84befe129bf847efe11dbf8466fe111be85e6fa171be8586fa14dbe84eefa12fbe84a6fa11fbe8477f81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bbc85c6f2161bc84eef212fbc84a6f211fbc8476f2119bc8447f81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057b88586e214fb88536e213bb884dee212fb884b6e2129b8847ee211db88466e2111e206d03480c7881bc09e02ffe07103780bff81c40de04fe206f03580bff81c40de06bfa0710368137e81c40da065,0x79407650736070706d806c206ac06960680066a0654063e0628061205fc05e605d005ba05a4058e05780562054c05360520050a04dc04ae048004520424040e03f803e203cc03b603a0038a0374035e0330030202d402a602780262024c02360220020a01f401de01c801b2019c018601700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x3e817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfb02f81700b7059029812dee0b705380dedc14e09701bdc82dc14e037b105782b4123620af05682a6c415e0a7047d882b415608db105782b4157d60bb05682aeec15a0ab045f582bc15a0abaf05682ac117760af05682af9c16e0a7043f382bc14e087e705b82bc14f6e0af053821edc1520a7043f382bc1520a7e10508264123c20a104e82478414209f048f0828413e099e1050827c13b7e0a104f826e8413a095046ee8274136095db05d827c1377609f04d822eec13e09d04dec8284132095d705b827c12f6e09f04b821f5c16e09904bdb826412e087b704f826412f3e09904b821f3c15e09f047e7827c12208faf04f824411f620ad04882373415a09d046e682b411a085cd056824411b9a09d0488236b413a091046e6824411a085ad048823410b9a0ad046822eb413a08d045e6824411a08bad0488234117920a904c822724152091044e48264122089c9048822410b32091044821724152089043e48264112087,0xc0e0bb80b890b5a0b2b0ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3fc1be0cf04fff837c1ae09fff070837c13fc20df067827ffc1c20df067f0837c1b609ffd06e835419bfa0e106e8337f41c20dd06af083741aa0cdfd06e836c19bc20dd06d8277f41c20dd06df083741b60cdf90708364133c20d90648267e41c20d9064fc83841b20d5e106c8354193c20d906b8267e41c20d906bf083641ae0c9e10688334123c20d10668327841a20cf048f0834419e0c9d10678334123c20d10678337b81bc0d0067832818c08ede068033c1940c6047013bbc19e0c7027f7833c19604fef068833c09fa20cf063813fb41ba0cd062ee833419608dcd065831411bd60cf065822f3c19a0cb045f5833c19a0cbe7067831c10fae0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831f9418a085022f2835418a045e5066831410baa0cd06281175419a0c5042f2832418a085d5064831408bca0d50648317341920c5042f283341920c5d5066832418bfe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d827ffc17e0bb05bdf82ec16e09f,0xc0e0bdf0bb00b810b520b230af40ac50a960a670a380a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea0694063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x3dc0efea075ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3aa055d1028e681372c0978e047bf01fdc80e6c40635e02fab015d480a69c04f4a025a1010cf807e7403b3601b9700bca8056440231e00f8d006c5802e240130a0058083f41f20e18083fc1f20e18083fc1fa0e18083fc1ee0efff07d836c177fe0fb07582eff41f60db05dff83f41f60bbff07e83ec1b7ee0e706b82dffc1ee0d705bff83dc1ce0b7f907b835c16ff20f7073835ffc1f20f705bff83bc19e0affd076833415bda0e506682b7f41da0e5056fe83b41ca0cdf90748324153d20e506482a7e41d20e5054f4839c1920a98083841b20a18083841ba0d9,0x7ea07d507c007ab07960781076c07570742072d0718070306ee06d906c406af069a06850670065b06460631061c060705f205dd05c805b3059e05890574055f054a05350520050b04f604e104cc049c046c043c040c03dd03ae037f0350032102f202c3029402650236020701d801a9017a014b011c00ed00be008f006000300000) else (0x2f4173760b7059f282b414b5a0a5042d682a414baa095042ce825410b32095042ce826412b960ab045d5826c1175608d045cd82341174e097043e3823c10f4e08f043e3822410f2e089043e2825410b8a08d042ca823410b8a089042c582161c10bf40ea065f207502af903a8197e81e40ebb40d602bf606d035f7033811fb81a40cf9408a025ea065022e90328116c815c02fd40aa045b2055022fd01e8077e80f4077e80ec03be4072019f2039014f202900cf901c80df901b8067901b80a7a8097a80f7b01b80ce90128017a015002e402a005e806402b1401a00594012005a802400b6007e2c703e283138a044808207ec0f7f2079,0x7b607a1077f075d073b071906f706d506b30691066f064d062b060905e705c505a30581055f053d051b04f904d704c204ad048c046b044a0429040803e703c603a50384036303420321030002df02be029d027d025c023b021b01fa01da01ba01a60192017201520133011400f500d400b400950084006c00560040002a00150000)))) else (if page < 10 then (if page < 8 then (0x1698aff55010c0840030012e20b703c81d00e206e02c00f806e03001780aa7407a01f00f007602a00d7702f81600af053023b8a0e5066f141ca0c9b802000e206c030813c06002fe283341937004001c40d006102780c005f6004001840bc05c02800825c06e01f00c005e02a0135800f207103081780b00500105c010007103601a00a0030de05f028013e09a04b7e83841ae0cf064827c13bfa0f506afe83d41cbf20f506afc83d41cbfa0f907af5832c157de0eb055f783ac197f60ef075f783b41d7de0e7053fb83bc1cfd20e7063f783a41cfca0c5052fa839418bda0e5062f4839418bd60e5e7072ee836c137f60dd06dee836c197aa0c504aee835412bea0dd06aee835418bea0d906aec835418bb60d7db06aeb8357901a80cc0640314109fa0bd056de82b413bfa0bd05dde82ec13b7a0bb056fc82e4153720a904cfc82e416f720b704cdc82dc153e80bc05c02c8148094f504afa82969412b72095,0xb010ae90aaa0a1209bb0972094f092c08c808a5084107ea0793072f06d8068f0639061705f505d305b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503c003ab0389036703450323030102df02bd029b02790264024f023a01f101cf01ad018b016901470125010300e100bf009d0054003f002a00150000) else (if page < 9 then (0x2aa00bc03e00f0024001fc0f407103701b00d005e02800fb880b3eac7030b802000e206c028011406002feac7030b802000e20640278134060029c805402601120860424e817407a01f00ec05401a9700f806e03001780a805200ee046b19701b807c03701800bc054029b4c09c00e5a604c0063b817c0af055029811d9809c0480234114084e006f030017c09f04e02681300960104b807c03701800bc05400e003d5400500180091c030815407601f00ed54042802800dfc0fa0790278134076037be02000fa07a0388194077fa0d505e02e01640a404cf5638181c40de064017dc010007103701ac09a030008dc010007103701a009a030b802000e20680328134060011eac70303881bc0c804feac71707281c40de02feac71707281fc0e206ff407603941920c4054e683241480990460216f007d03c81c40920198003f81e80ec06e01f00e006e032013005a000fe07a03b01b807c03c01d80a8035f40f407903b01c40d805801e00e39c18e0b805802a4149d40da067032c115fc0f807b83981ad7903a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a2d415fc13801cb5057f04c0063961c0c1c8064db46b106a0153ab1cb41d406aaa808a0420028009a20cba0c802476b07c01e3880bae200eb880b6e200dbb583f80fddac1f807cd5c687d1065fd0c65dc6c5fbc685f9bf45d3bf05d1,0x101a0fdb0f5e0f480ec80e480dff0da80d440d2c0cc80ca30c7e0c350bec0b6f0b0b0ad90a8f0a5d0a0809b1095b090f08ab085407f007a40758070c06c3067a063005a6052904ba0471043503f903a20370033e030c02da02a802760244021201e001a1016f014a0134011e010800f200cd00a80090007800600048003000180000) else (0xb802000e206e03601400612e03700f806002f015003a3005801c008003201400446007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008c505e02c015a0aa042f082f813e09a04b023bf81800bf05d02d815de00ef075039819c0aef606f03601ae0c604b4001c20de06e03401410007083781b80d806870030014209c04c0242020fc07c03c01c00c0f806002e416c0a804c4041fc0f807803801810107f03f01f00f00607f03c01de0ea07302ba000fd07a03b01b80bcc40520250118088042f803001620ae0540243a01700a90530290111d80d0066832818808cec06e034019a0c40467603701a00cd0650313c01800b105702b0151b00d00648318188088ff07d03d81dc0de05f4001fa0fa07a03b01792803400c00520260045e010007903b01a00b1c00dd06d035019809cfc06e83681a80cc04e6f02f813e09a04b023bb81600af055029811dd00d80680324188088d805c026412c09404468028012208e0460223401600a00488238119c20de06e03601a00a08003841bc0d80680283801800a104f0270121bc0be050027c12c08ede050027c1340960476402a013009004482131814c096047022010f700b00548298148088e805c02c01520a60527c03c01d20e60720323b01780b00568290119d80bc05682a814808cec05e02c015a0aa0524001fa0fa07603738a0c9042c600ea05801000640111c01d807c03a0190065e010007903a01c40ce037e806c03401920c606271416e037b604800d8021940bb056827411c08b,0x1258120111aa115310fc10a5104e0ff70fa00f570f0e0ec50e7c0e330de90d9f0d560d0c0cc30c790c2f0be60b9c0b530b0a0ac10a780a2f09e6099d0954090b08c10877082d07e4079b0752070906c00677062e05e5059c0552050904c00477042e03e5039c0353030a02c10278022f01f201cf0185013b00e4009b007800490000))) else (if page < 12 then (if page < 11 then (0x13a05d01fc0d603e01e00ec06400be2833410b28038819c06e0300148092f808003e81b00c205501e4a00e206501c00c00520268e013407802000e80680291c02e00f003e01d00a0032f007f03c81c409203700cdf010007d03a01c40d603bf607382f816e0b205480daf207603701a00ce0460134ec0f405e02e016c09401abf81e80dc06c03581280557f03d01780b805b025006afa07a03701b00d604a0155f40e805c02c01540880148e812805401a00700300171c02e00ec04001f00e8052fc07f03e81c409e03b00fc001f20f406c0324153f40e106d833c19a09af907083781b80d00505f00fe07d0388194077ca0cd05e02b415408ce706482dc1520a40445b82c01520a404c821f8419a0bc04e8268123fe0fd07a03841b60bce605702a014e086fe07e03ec1b40bafe07e03ec1d40dafe07d83a81b40bad404e026012a084fc07c03d41c80d4e2033c09f6004001c40c205e026808003b3a05d01fc0b603e01d80c803b18034812408a03801000640291802480e004001900b0052f008003c81d80e206501c5c010007103601a009e030b002000c205c02b81400411801b8080032014008801ef808003e81d00b603b00ecb80dc03e01800bc04c00b8e017007802000e80500171c03e818404001d00a0033fc19e0be04f826812c08ebf02000fe07a03b01b80bd7e04001fc0f407603700faf808003e81e80e806c01e4b80dc03e01800bc04c00eb002000c205c02c01400412803400e00600290130092f008003c81d00d005801c5300d805c028013408800ca601b00b805002681280191002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030,0x1479140813e5138e133712e01289123211db1184112e10d7108010290fd20f7b0f240ecd0e760e1f0dd50d8c0d430cf90cb00c670c1e0bd50b8c0b500b140ad80a9c0a600a240a01099d093908d5087e082707d00779072206cb0674061d05c60570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x17c04001f40f406102a80f2000fa06c03081540a003c0100066000c205e02b814006e02000c8052aa04400a0030017808003a0110045f010007d036015409a03cf907382dc1600a905271026c06702b80f804c019be02000fa07102d81340772e03881b807c03701780a80538d015c0a801b809f1b174415c0a801b809ebf0240021ac41c0060aa80290088028013d58e2e170075039810007d03881a00a004f0186682f01600ad0550293e41ca0cd06482b6e008003f81c40d804f0180047341920ad04c8217e41ce0c805802a41480980480213b81760b005782b413e08eeac7030b802000fa0710370190092030008f5638185c00fe07d03881900a004901875638181fc0e206f03255400c8044014009f907382f816e0b204b021f1a03b017602e01600a3f81f80f0070833c19a0c004f8277e41920b00548290133bc0bb05b827c13409904770833c1760af04f8277c01c80c005a02c81580a80480095f810007f03e81b80bc03b017d54027804401e004f605d82e016e0a604f80daaa00bc02200f00276a381eb102d01580a91002780c004001100600223c06102d80f807602000f803af808003e81c40d605c01dd8010007d03081540a00490107f83841b80d80680283f41c20de06c034014128038819407003001480238419e0be04f8258123ac41ae05a02a6b10b0035010006102a013c09a02000ee5f064012344833809da2419804cbf00ac0165f805400a36d83680b58d016c036c680ae0176b106b03500ac054bf40ac05400b0051a1c19c0cc02701338803001780a404001f00c802e3c06102b80f806e02000f806bf01e00ea07202f01600ad0550292000fd07a03841b60bb9b02d80ec03e01c00dc064007,0x139d134612d6126611f3119c115310fc10a5104110020fb60f910f6c0f2d0e930e4a0e0e0daa0d6e0cfe0ca80c1b0b9b0b4f0b100aba0a6e09fe09b5095f091608a70843080407ae076f0757072506ce066a061305af0566051d04c6047d044b03cb03a60381035c0337031202ed02c802a30264022501e60182011e00ae00640000)) else (if page < 13 then (0x2c007d03881840ae04d0105f80fe07d038816c09e03e9701fc0ce03701800bc0552803400dc06002f01480923805c01d808003e01d00647007602000e805002200bb801f40e206e03401400611c02680ec04001d00c802ef007903a01c40c204901c5f010007d03601840b603b8c01600ae03701000640291e03f813c05e02000f806af808003e81b00aa01dbe01f40f40710308137880f906482b4152099eb06682c015a0a4045dd82c015a0a404e822fe41e80e706c032416ff20d705d82dc13e036bb050027c13a08c042df010007d03d015403b1c03e815404001d00d7c83241520a60520223ac19a0bb05802b4119fe0eb06783341760adfd07283341920a9ba409c048007002174813009000c0042f008003c81d00d006002d015009003800c004bab1c0c2f817803e81e40ec07101d80e2000e206e034013407c030017809801d0007103701b00a003e01800bc04c00ee806801e00e006403001480980480148003c81d00d006102f01600a00380105e025008003c81d80d00300148022000e20650280134070030014809a000fa07903380dc0600290124400e2061018008002200e0044001f40e805b01f00ec05401dbf01fc0f2071037017807c0378e016c09a02000e8068028011bf82000f207603080dc03e0198003e81d00b603b010007402910028008003a011007002c0117804001fc0f207403400df9c1bc0d0067832811c04eeac71707503980e206f027c4009e04901800bc040019008eb1030817c0a804fe203e4123d58e061c40bf02000fe071032017bf41e80eb06e0334177ac41e0070e203f41e80dc06682b414808c9701c40d603e01d80c005e026d6206a03301935881fc0be05400fc7c10007d036017007602000f8076aa00a403200a004f57358eb1011eb1009f5638185f010007d03881980b803beac70303e81c40da066,0x152e14d71480142913d2137b132412cd1276121f11c81171111a10d01086103c0ff30faa0f610f180ecf0e850e3b0df20da90d600d240ce50ca60c0e0b8e0b110a940a18099b092a08ba085707f30790072c06c806640601059d054604f00497043303f403d1035e031502f0028c022801f601b70146010700ef00d700bf004c0000) else (0x6b10e203f81f00f003edc010007103701940a00308003c81d80e206e0328140070030d62073fd076036c1a00cf066823230079030808003201600463405b02b80fe03fb802000f20710370140060029ff06f034019e0ca06302bc12300070835419e0c5050013ec0080030817009e0490100066fd02b01500710188046000fa07a03c81d80d806801e00e2f008003e81e40d005701c4d816c07601f00dc04c016eac7030b8039010007903881b809e04d01875638185c01c808003c81c40dc04d018004620050018007402200e0047f03c81c40920370100064028011cbe1c5042e5f0e283972f87141ab7804001f40f206802c00e3341960c505e02c015a0a4c906282e01600a905302923805c010007403400ce283000a200fcbe1c5032c600b00380100064028007d6207902d0164033e80bc05b82c815a0a904a5540e2047805e02b010007c0093e0910478196dc10007903280f006e03201800a40296e0a004f8264110085d6205f02a013c03f760b005682a814808ccbe0c5026012008b55009e02f0078012e008003881b80ca04501875638185c010007d03881b80a0030014e3405b02b8150027e807302e016c0b005702a41490007c83d01e00d806403141700a8eac70307303900cc064e806c03401940780380190080032016002f5638185c010007d03881b80a004901875638185c01c807d03c81c40dc05001875638185e01c807f03c81c40d406402c5b82000fe06b01e00ec06e030017806a000f207603a01a007c037019009802de80bc05c02d812805401a00700300175500a004f01d80c003a0190088026e00f807803700f807403401900755403e81c409a03000e80640230006102b814006e01f00c8052aa04600b00370100064014008e202000f207403380f80520169701c40ce03e01b80c005e02abe047010007d02d80ec04001d8003e81b00aa03b010007c03b7607f03c81c407603701780a78817d03400c005202000c8023e81d00e206e0308134078030,0x16bf1673161c15ac1594153e14e714a8144413e1138a132612da126a121311bc112f10a2104b0fdc0fb70f920f6d0f160ec00e6a0e200df00dcb0d740d350cdf0c790c4a0bcd0b840b450afc0abd0a7e0a2709a7096809050894084807bf073f06bf063f05c2054504c9045603e70381031e02b8025401f0018c012900c600620000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x197c18a071028813c08bec0de06b833c19209904b7803401800ae054028012208e0446b12e8027810804f00780135885f81c80d404001fc0f206402a013c07dd58e0617004001f40e20640278124061fa0db05f02ec16409f01d7f83e81f20ee06f02fac014007003001000640280110070023e81e40e206102f013404001dbc05d02c015c0ad0520230115f40ee07603ac19e0cd05565f0e281a80cdc408f01840b601f00cf10100079034016005202000c80500117104001e40ec06801800a404dfe0cf05f02c015e0aa048c7009a03b010007c03a014e283e817c0bc05d82a8135c407d02bc15a09aba409e04e0260120021de05b828013e09a04765f0e281680ad7c04001f40e206502e00f2fa0b704001e40e805801e00dc06402000c8052000e206e034014007003001480980490007f03c81d00dc06802f00f806f0007e83941b80c505e4001c20d8067827c123ac43880ff07e83872418a0b805802b41520a6e200fc03f1e02f00dc05e02000f806401df40f2071030812407002000ec001fa0f4075832c1791104001e40e20490100064011c405f82bfd817c0b7053025806dc40bc81a00600290100064011c406f027c13409604765f0e28157f81f20f50600046e9047013c09c04801840aa03b00858010006102f01540a0020e202fc13fc407f82ff2f87141980c8eac7030be02000fa07a03a01c40cc03ce0617807e03e01e007202480678a0e106a827c1230007c83941ae0c505c5d00480042e8026003174013c01eba009c00e7f03f01f20c0008dd22d4808ae9169c13c02200f5d827c1360860426c83541780b80590293e01e00e406402e01600a90520223a01900b805802b41520980480212e80270130021008c001f40f205701b8080032014,0x141513c91373130312aa121d119d114710fe108210200fbd0f670f350eeb0e6d0e090db30d5c0d050cc80c7c0c330c010baa0b120a950a2509db0991095208fc08d90875081307c90765074206f90695064b062605ea0577052004fd04da04a8042803c20385033b031602f102cc02a7026b0246020701cb0182011200a200630000) else (if page < 16 then (0x17804001fc0f205802a80df8a13a03e81ac076037017ef02ec16e0a004f8238109bc0cf05d82dc14009f0424400c204d018007402200e9701fc09e03701780a4023c407e83b01b80ad04d82330014809804001900b00178419e0bb04f8258123d80bb05802bc15a0a4be02000fa06b02d8137f419a0ad05502901191c02e00ec03e01d00cf8030015c0a804800c7f41b60a004f8274129fe0db05d82a813e03afd07582c015e0ad0526682ec1600ad052022f880f605c02a413e0878e01f409a01d00c80463803b00e806402200be204b80e206b01780a7880fd06d82a813fd58e0655409701b80c803e01d80c005e00e00275638185f810007f03e81900bc04f01f00ee3c05e01b808003e01a0074b80fe04f01f00c005e02a00776b0e203f81f8020e200fc05f3a035816c07c03c01d80a803f7e0aa81c4048809400b0006102f01700a002000e8068019fa0cd05682a4123d00d8068033c1920a90450212f012804001e40ce03701800a6ec1600af05682901197004001c40d806803080bc023c40bc04601000790340184040019b802000e206c0340184060011e10648280132096043fe83e81ca0dc06682f2fc08003f81e40bc04f01b80befc07f03c81c40bc04f01f00df2f87142fc08003f813c07c03bde06b828013e09c0470228109ac41fa0d4068033c14007902c8067401600ad050027c122088ba009801b808802e00a002648244114089ba009c04c0184043a00ad054828012208ee283e41d60d405d82dc15a09faf04f823c1093e09104782133c13e08f0426803341600a004c824411d920a904502273415a08d04367824411e084ee05f02bc15a0a904702133c15e08f042450218109ac42fc08003f81b80c805e02a00f806f97c38a005,0x13f913a2134b12f5129f124811f1119a114610fd10b4106a10210fd70f8e0f450efc0eb30e6a0e200dd60d8c0d420d050c6b0bde0b870b230ae40ac10a5d0a1109a109650902089e085507f10780071c06d3068a062605c2055c04f90486043003d703a80369032002bc028d025e022f01d901aa017b014c00f600c700a500250000) else (0xd621c409781f40f20710327f835019e0b7050027c1097004001e40e206e0278124061ac4aa812e037019009e03e01b80c005e004ff06f02ec13e09a04b023bfc1de0cf018e3405702a00e2031de06782f816e09f04d0228109ac438811903e81e40e2064f2071030816c0b005001d808003a014fd07603941740b005702b6000f907b03a01b1ee0e705c02c01520a4f606f03601a80c605f02ec13e096047687078038019c0cc028813b2c1780b00568290117c507282f01700b005682a72418e0c505c02c015a0a9cba1c5078014409e011ba009e04c00dc02f7e04001fc0ec07103580f80777804001fc0f205501b80675885e01f008003a01c40d406401bf101fc0c004f00ff2f030013c0980480087f01e00ef0768390199ca0c505e02e0164094b801e40e206e030812406197438a0e502add204e02601200150087402c01520a60447c83d81e80e806c02a7b01600ad0550232e8046013809801c008002c008ed60fe07e02000f207603701a00bc03e01c7e834019a0ca0568277f41c20de068032413e099de06b03401980b6050027c13809804882201097808c02000f2074024811404001900a5e026c0b604001f40f206701f00dc0656c07f03c81c40dc05e01f00dc064016eac70309701c40c803b01b80c005e00e8003f81e409e037017808003e019aa81c40b0814006002f010007c0230007903a01c40dc05802800a4023f40f207603881b80d004f02680e3e81e80f207103701b0078030014df023808003e81b009a02000e8032000f6071035814007c030017803af017007c03b010007c03a00e0065540b0817807c03b00f80740237e04001fc0e205b02780f8077ac438817c0bc01f40f207103255408e81b00c204d01800740233605b01fc0ce03801b80c805fc20bb05b82bc14e09f04200deaa071025c08503700c005e00ed625540e205fc0fe06100f80678813c07c02f0150080022008bf82000f207603880c00520268e00ec04001d00a003c0177004001c40ce04f02480c23807d030808003a01a00a4001fe0fd072035019e0be,0x179c174316ed168915fc15a61577153814d5147c140013aa136d132412a7124e120511ae1158110c10cd106910120f9f0f620f160ecd0e840e2d0dfb0daf0d730d2a0cee0c880bfb0bb20b5c0ac50a4709c9094c08cc085c07e90779070a069b062a05ba054b04e50481041b03b5035102ee0288022201c0015c010500ae00570000))) else (if page < 19 then (if page < 18 then (0x3880af05682478809f04e8247880ec07302c015a08cf906d035016e0a004c8253880ff07c8387880e104f8277981c80cd05d82c015a0a4e106a02f817609f04e823b841b00bb05b827c133740b6059c001c20de06a03401920a004efe03741a80cf06602f814009f0424001f20e106f034019a0a0ee07202f81600af0548238109c80d606a032018a0bc050027c13a094e406f034019e0ca06302bc109a80cf05f028013e09d04270837c1a809fe106f835019fd40e405b82a414fda0e606682b7fc1be0d4067ff837c1a809fff077839019ffa0e106e835be41c20da06cf7839019e0afda06b0353a81cc0e4e204e80da06b01f006afd17443880af01600a3fc1f20f4074036016fc4019d8010007903081540a004d0107100e20310167101fe0fd07a833c15bac42c007903881840b0054028008003fc408f82000f20680308080033c407b02f8152096043fe83e81e80ec07082f38419e0b00568264123fa0e607202ec1600ad0527101fe0cf050027c109fa0fa07a037019a0bc056c780c205701f00dc03e01d00d4e80fa05b01f00ec05401fcbc1c40a0030015003001471007b8d038802e01600a3880fa07b02f015a0a904f8274109c405782b4153b80bc05d82b413a094045fe83a81cc0bc05802b4155ac43880f903e0183e41ca0bc05c02c815a094e202b4152091ba009c04c01400700160088038018008d621c407f03f01f00f0e20274132091da06c8324133c0c0fa07b0330190077fe0fd07a03b01b80bc05dff83e01de0cf06002e7fc1fa0f6070837817c0bb,0x11d211a21172112810d210a21072101c0fc60f7d0f5b0ef70e870e300dcd0d500ced0c970c680c390bfd0bce0b9f0b700b410b120ae30ab40a920a700a2609da0991097b091708e7089d081d07b9076f072606dd0687063d05e70583052c04d304bd047e040d03dd0387033102f2029c026c01ec01a00170014100f5009f00560000) else (0x10006102f01700a003e01d807c03a016f406a82f01700b205682175887100fa07903881b80ca030fd07b83d41d40da05bf101dc0de068033c18c08ee202bc152091ba011c04f027009a03b0100052c008003081700b005000fe5d0e28330190065d6207f02f815009f55025011801b80c0052026010006401574013c09c02d806ff41f20e106f03401418e0b6054029f901c20d4068833c18a084d6206102f815003f7403880e100f00738812e08f01ec06002f010007c01dac40f207103501a7589740aabac423806102c80ec03a019e204e80fa06b01f0068017d58e061c40bf01fc0e2064030807ebf071023c02f015808003e00e0025c010007103581a006002baa817903701a007c03001780a404c004d621c40be05e00fa07903081533815c09e048023f2015009804b82241096a012004f017804801e004cba1c50428197b587141fc0fc07c02000dc03b01b806b8806e02e00c005e01f00e8044019fa0e106f035c1a0099048eb107f01c40de064ba409e04e02400c2021ee06a034019e0be050027c109c80cf05f02c015e0ad04272033c1760b0057827c109c407f83f41f38d8ba20e406782f811c08401700b0051bc0d405f02ec14009f0470213fc1c80d4067832412208402771018009f04c8247f41f20e106f036819e0cdf907203781a00cf06682c015a0a9047022ff41f20e405782b4153dc0e406f03501a00cf066823809dfe0fa07b03901a80cf05f6b02e014009f04d826412c0860427101c209f04ce002f816e0a004f8267fc1f20e4070835019e0bee203e41c20c0008f101c209d04cea033c17c0b7050027c109fa0ed07302b7880f9075039017c0a904b72033c17c0af055029813fc407e83981600ad0467101fa0f9070eb03341760a004e8233841ba0d6066f083741ac09d,0x1489140c13b61350130712b01280121a11c31184114510c51086103d100e0fb80f790f3a0ec90e8a0e650e0c0db50d420ccf0c780bf80b920b560b0d0ab40a820a020991093b08fc08b0084d07f707a1077106f1068e062b05ee0598050e04c5045503ff038f035f031602c00283025301fd01ce0177012100d700a7005e002f0000)) else (if page < 20 then (0xe2030015c09e01ff603841ac0d00668310119320910450227701a007c03001780a404c00e0046802c015a0a004c824411dc20ad04f0260122021e282b4122021ba009e04e0184043de0ae054029c10d74013c0980308086740ba03681ac07c03c01d80cb9418a0b705802bc15397438a0cc0640017fc1f80fa07803b81c00de06002f816f7003c81c40dc06c02800c38817c03e81e40c202900ef102f811c04001f40d805c0100077880e506a82b4133c408003fc1c80cf04ffb039c1c20d7067827c133c408e008003e01d00a00335885e010007903881a00c205a01b80a6e8155023009c04c00e0040016008802b58974838817c08f047013c09c04802000fa06101f0080021c407f83e41ae09f04cf100c202100fdd00e20244038018ba01c40708240043fc0fd070833c14209f047df80540260120009e106d0364193fa0e106e03541920c4042fe83ac1b80d006783341890007e83e81e80e6056e5d0e2833019006a0334001f20e706b8326000fd07a03b01c209d8003f41c20de068027c13b0007c83941c20c504cc001f20e4070835019e0c50500213c01980b9057026758974025c09e037019006e0300178038009dac1f80f804081c6000fd070837819e099048ee82e813809b04546007002000c805001e007ec05e02ec1600ad052022f3019609c04802341097804001e40d005502280e2e8046013809801c00a402c011e2835410b9741980c8062815408b0007e83d01cc0dc06282f32f030016c07f01f807ffc1fa0e506682ec13bc507502dc15e0a70457903a01c40dc06102480e0061ac43880ff03e0182fc02a010007902480c0040019eac7030b801e40e2064030812406002fcc050826c12008d0450212e807101f20e10604001fc0ec07103701b00bc05001f00c3f41e80ec07403981b80d806a82ec1700b2,0x14e414a71451142213b3135d131412e412a51269122a11c6117d113e10c1106a10130fa20f650f1b0ec50e6e0dee0d6e0cad0c630c330bf40bb50b5f0b200af10a9b0a4509fb09af0972092808d10887081607da074d070e06b7067b062405ce0585052e04c804a50459040203b6036d032302c10282021c019c01460107008a0000) else (0x1ac4ba455504c0063fc1c20d406782bc13e09904267831416e0b005782a413f2e038813c07c030017809801dc508003fc1fa0ee06f02f816fac43880f90300083880fd07c830015a0a904f8267880ff07e83a81c00c905682a4138099e203fc1a80a604f826411d8d8ba21c401700b0051d40cd05e02dc15e0ad055029ffc19e0be05782a814c084aa811e08e00f8076037010007c03a0110056d03501920b704c825011174038811c04f02440b802000c0053880ff07703501a00cf0668244109c407f83b81a80d0067833411c084e2837819e0bb05b82b413e09a0426783141600ad04f8274123c20d0067831413e091042c001f00e106f03581a80d00668320131974aa81c509b03f816c07901f00ec07003700e806c009c40b804e810007103581a007c03000d6b108e03800ac05401d80740337e038812e096032412207103580f806002fe2038419e09f048eb10bc04b816e08003c81c40c205a02b00f807603801b80c005fdac3880e507081f80f9fa0e1067832416e099048f030bc05c01f0080038818409203801b80c38a0e1066830016c0b1057027c132091eac7032aa04b80dc06401f00c005e02900f8012fc03b015e0a404880b0039c80d4067831415e0ad0500246e008003e81c40dc04f02680c3b583841bc0d005001f00f1fe0fd07203841a80cf0628280122084ff07e83901c20d406782fb2e87142e00f806a82000e206e02780c2000ff07c839418a0b7ff06a033c1760a004f82139019e0b705802bc13e0848f018409e03e017808003e01a8003fc1c80d406782ec13fc507282f01700b204e02632e974038a11e04e017807c02000f806401dc80d0067831417c0af0568247141760b705682a4123fe0fd070833c132091d6217004001e40e206e0278134061e00d006002b81580a0048823811900070837819e0cd0500266000fe07d03c816009e03e01d80df880e106a028013e08ee106a834019c0cd0620230115c5072831c12f0007c83941ae0c505bf030be03f010007903901b00cc06401ddd00e2030012202200b80280091c030816c07602000e8017880cd06482b415209d0455c0100071036019c0c2030008f1010007902480a4040019e203d41980c80520230110085,0x1961192218bf1869180517a1176216fe1680162915dd157a15241497144113ce135d12ec127b122511cf1151109d101f0fb90f2c0eef0e210dd50d7f0cf20c740bda0b810b1e0aba0a6109e4098e090e08c4086e081807b4075d07060679061605cd0584051104a1044a03da0390032d02fd02b3023301cd0176011f00bb00640000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x75038419a0c905b82b4152088ff07e82ec15a0a004f8274115e40e206e03081780920300106482d81600ae05682a4132086aa81c40a080c005e02000f8013f81e40e203e01b80bc05200e8e018409a03c00e80500238d01a80af050027c10e0368003fc1dc0e406a02dc13fc507e833c15e0ad05482665007903880dc05e0290126a033c1760af050027c1331803c812404001900a0046020f907b838419e0bf04ff0835c19e0c505d827c133fe0cf057828013e084018de010007d03c81d80e2029f907702bc15a0a9047021ff41f20e707082b41520949d02e80fe06b01d80bc03500070835019e0c905002778817e03f81e40e206b01f73839019e0af05682a41171c02e013407601f00e8047fc1ae0be05b82c8132036f9072831416c0b005702a7941920b70548298123fe0cf05782a814c09f8003e41ae0c90638316dc1600ad054824411bfa0fa07c83941c20c58003fc1fa0f90728387941920b005682a41337803f81e40c205501bf082dc15e09f04cd782b4152099043f0835c13e0990447101f20cc0308147e41c20c004f8277f41f20e104c8247880ff07e83e4139f40f4071030817809a020c680e106a033c16e0af04f8274039dc0e807383781a00cf06482f01600ad0548238109c407a03941780a904a7101e80a404e82675885e02500b704001e40d403701800a6000ff07e839418a0bbe106002f816e09f04cc001fc0fd07c838418a0c005d82dc13e036008e5d0e28214098048ba409e01780880240110078013fc1d60e106d833c19a09abf01c507f833c15e09f01880b0051974aa81c5097039409e03e01d80c005f7004001e40e2067028013c061fa0f907083781b00d005bf6b0e203840f0020e203fc1c20cf066832415a0a904ff101d40e1068033c19a0c905682a413fac438817807f82000c003c0100074033740aa80e406782d81600af056827010803e01c00dc06402000c8044014004e284001fe0fd077037816e0afb002000fa06102c014004001d,0x16bb165815f51593153014ca1468141113b81361130a12b3125d120611af1159110310ac105610000fa90f520efb0ea50e4e0df80da20d590d100cc60c7d0c340bea0ba10b570b1b0adf0aa30a660a2a09ee09b1095c08e9084507fb07be073e06f406ab061305d4056e051804a5042503c1036b032c02bb023d01bd00c800640000) else (0x3880fd06682b413b7e8ba212c07e83541780b705902a413a09a01e00ec06002fe203fc1f80f007203801a80cf06002a6aa04780bc04f01d80dc04001f002756381955016c06e03200f806e03001780a402c00e0040013f41dc0e406f03501a00cf05d82dc13e08401d00dbab1ac438817807c01f40f207103200e005e01f00cdd00e284401980c8060013c06002000e804401d7402300de06a02f814009f047021007002000455409b04b82500b603700f806e03001780a4009ac410007903881900c2054028012406002f0107141ca0c005802b815a0a904881f40f207101065d0e285f81980c804001fc0fa06e02780fb2e85c01980c804001e40e206e02781140619742e00cc06402000f2071037019009e030d4067831c16c0a004f827413008e0424001fe0e407083501a00cf05d02bc13f740aa811804e026006e0290100028009ac42fc0d404001fc0f206402a013c07d55038811e08c04400a003000f8064023ac42fc0d404001fc0f206402a00bc03fc0c2fc08003f81b80c805e01f00ec06f6c079037019c07c03701900c005e00ee0617003f81e40e407103501900a0030eac7030b801f40f207102680c005e011d6217e06a02000fe07d032015009e03eaa805e01f00e003e01900a0044014004d621c40bf04b816e08003f81c40c802fe205e02780f806e029010007c032011eac70309701c40c803b01b80c005e00ed625540e201fc0e2064030815003e01dff07c83841920b605802b81520a4d6217e04001fc0fa06402a013c07dac438814105b82000f207101780a7fc1dc0de068032818c0bf04f8213ab1c0c25007903881bc06e02f014eb109703c00c803b01b80c005e00ebf01c507f833c15e09f01880b0051c80cf06582e81600af05602a4109ac438817804001f40f202000e8066aa071025011801800a40400190056b10b002000fe0610280134040019eac7030be01f40e206603080ec03b00079030814009a03c00e80640190007903081540a003b010007c03b7809401e40e206101800a404c019d62178070836413208003f81a00a90007d03a01b009a03b00f8074023c504001fc0fa06e02f00ec06e01afa071030817809e04d01800bc041c504001e40e807103380ec06e02f8003e41c20cf062827c13204f9b01d80ae03e01b80c8052007ff07203501a00cf066823809d0007f83e41dc0e406a02bc13fc20de05f02f016e09f04e823bfc19e0af05682a413e08e018eb10e201f40f20710370184023fe0f707202ec16e0af04700df5887100fa07903881b80a0030bf02000fe07a03c81c406e02fd621c40bc82000fe07102800bf901a80cf06282c015a0a0048ff83841a80bb04f824411c084,0x1e8a1e4d1d8c1d0e1c9b1bda1b361a8f19f5195b18c11827178f1702167515e8156b14ed146d13ed136d12ed126d11f0117010f010700ff00f700ef40e740df40d840d110c9e0c2e0bbb0b480ad50a6509f2097f090c0899082907b9074806d5066505f40585051404b0044c03e90385032202bf025901f60190012c00c600630000)) else (if page < 24 then (0x1ac438808003f81c40c205001800bc04001d00c80535887102c208003f81c40a0030017eb10e205f810007f038815009fc407e839019e0cd05782b7b019a0bc05782b410b740aa81c4028013c07003000e8064022004e2030013a01e00c00432f071018009c01080471b17443880ad04881fc0f2071d626362e8871025c0fe07c02000e206101800b0040011d621c408e83f81fa0c004001e40c2020d625540e204701c007f03c81c40dc0610100074033ac43880f007002000fe079030814004001de061c40bc04bc10007f03c81c40dc05001855408c016006e02000c8034014006d621c409783f81fa0c004001e40c2020d506482dc15209f04cfc83b819e0af05682a413a084f407282f01700b204e8217fc1d40e405f02dc15e0aa0476b10b002000fa071030812404001ff9072835c1920b7cbe1c407f83e419e0cd0648277880ff07c83c01c80d4064830015a0a9052027c13bc407f83e41e00d406783201800a904f82772f85c019008003e81c40c2030017f101fe0f9072037819e0c9e203fc1f20de0678324133c407f83e41aa0ae04f8267880ff07d83bc1a80cf06482674485c019808003c81c40c804f0186890b0038019808003c81c404001ffd06a82f01700b20520277880ff07e83e01e00e4070033c18009f04efe835419a0c904cf5635887102f00ff07e83e01e00ee07203801bc0cd06002000f207103080e3880ff07e83901a80cf04ef602f015e0ad05202332e87142e00f807282000e204f01872838419a0c90568277941aa0bc05c02c814809de203fc1fa0e505682a413bfe0d405d82dc13e0990470218109c407c83941b40d405782a014009904802135887102fc0fe072838410007c03d01e40e203eee06f034019e0ca057027812008a02775638185c0100071034014009e0450185f80e283f419e0af01600a0031ac438817e0bc03f81c80e104001c407c0380104001f20e706c029e000fd070833c18a09f04ef703841a80d006782f813e09d0425c010007903881b0092030008f083501760b704e8266000fd070835019e0c504f8277fc19e0c505d828013e09dff07e838419e0c504f827409f0007f83d81c80cf06682f81760b704e8230077c407f83f01f20f0072038019e0c005682a413bc407f83ec1f20e406a02a413f7e8ba21c407f83f419e0bc04a00b00517e8ba21c407c835413a02c0147101fe0fc07803901c00cf066832418009f04edfa2e883d01780b70590250058028,0x1bfd1b561ae31a7d1a2619dd1950190618ba185417a01720167915ec155f14ec146c142313c0136a13071294125811f2114d10c2104f0ff80fa10f4a0ee60e730e000daa0d1f0ce30bee0b970b4e0adb0a920a3c09e5097508ea085007d3075306ed0653061605bf054f04eb04a2043e03e8038502ed025501f10171010b00730000) else (0x67030015804e01666030015804c01664030015804801667030013004e00c66030013004c00c6002b013802c00e67030015c04e01767032018004e02467030013804e00e66030013804c00e67033009c04ccc06002d8098036cc06002b809802ecc060027809801ecc06002a0098028ce06002a009c028c0054027005001cc004e0240038010ce060024009c010c005d0240074010c0057024005c010c004f024003c010cc0600240098010c80600240090010c00540240050010c004c0240030010cc0640300098048c00560240058010c00560260058018c0056027805801ec005602a0058028c0057027805c01ec005702b005c02cc0057027005c01cc005702a005c028c0057026005c018d621c506a830017407f03d815b8a10007083541a00c000f6b104001f40f206c03400f0076038019009003a019e106a834019c0cd0620244114085e2030012201e00e006357871010007d03c81840aa02000f80778808003e81e40c202000e8066e8071018001e00c004388080030816c0b003e015008003a019d621c404001fc0f406a03200e005e02600b756381955038808003f81f406002f014808403e01b00cdd02aa07102fe0e104e80f8070030008eb10e202000fe07901800bc053aa0cd05e02b413a09ad621c4094839010007d03c8184053ac438817909702000fa06101800bc04001f00b003b880ff07203501920bc055028413e0990425f90e285f81800ba05b02000ffac4cbe5540e2853822008403f81780a004f0180080023c407f03901c00c00407101fc0e40700300100061e2030015c09c03080b8042010e203001380900308084021ac438816107c02000fe07903080bf880fd072033c15e0ad0427101fa0f906002b815a09f04e82000fe07103080c0042010fd06b035019e0cd05d827f880fd07c830015a09f03881840a2010,0x151714db149f1463142713eb13af1373133712fb12bf12901254121811dc11a01164112810ec10b0107410380ffc0fc00f840f480f0c0ed00e940e580e1c0de00da40d680d2c0cf00cb40c4e0bf70b500ae00a960a1609b2096608e8085b07a7072706c106780605055e04d3046d03b9036f031802b4025d01ea019300d4007e0000))) else (if page < 27 then (if page < 26 then (0x32e87141fc080037017807c03801b80c0052026002eb12e8047813c098042015009e03e01d8080009c507c83b81c80d406802f81760b704f82381098d015c09e01f80df58997caa81c501f00ec06002f0100064023ac4aa80d404001fc0fa06402a013c07c02000f8074009ac42220e105f027c11c07901e00ec04001d00c80332f871410007f03e81e404001d00c804401d8d816c0ae03f80fc07797c38a0b603e81e407c03b01b80c005e00eba03d01b807c03b01800bc05401a0076b109782000fe079037013c07c03700ceb12e807141c80e106002e814209f04001fc0fa07901f00dc0339781800ba05b00fc03fc0c1c808003f81f40f206402f013c09a03e01df141fc0d506002e816c08003e81e407dac41980c806002e816c08003e81e40c805402780f806e02000f80472f04001fe0ee06f03001740b604f027013009002780fb8a10007203841bc0d40500264109ac4cbc1c509703f41f20cc064030014809403200f806002f00880380099783880c001700b00215541800900085550e28354181c406002b80f002e0086002b813809003880c4039800ae04e026005c015e2030015c0ad01700a0021c5072830000b9783880c004e00732f0300120010aaa0c80600122aa8300150028aaa0c005700baaa833018004caaa0c004e0072aa830013c01eaaa0c004c00630013c09002780bc01fc5060026010a018e283301900c005700bb8a0cc0640300150028e2833b1b83032f18d4181970181c502763506002e80759781800ba01d5c82dc050018c005b02a006c028c005b02b006c02cc005b026006c018c005b02b806c02ec005d02b007402cc005d02a0074028c005d0260074018c005d02d8074036c005d02b807402ec004e0260038018c004f027003c01cc0054027805001ec806002b809002ec8060027809001ec00540260050018,0x151e147713dd13451306127911c5111e109110450fb80f3b0ebb0ded0da10d070c890bae0afa0a8909a10955092308f108a70851080807b107810742071006de06ac067a0648061605e405b20569052c04e204980482046a0445042d041703e503b303840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0xff07c83841a80cf05d82bf2f87142000fd07c03841a80c704c7142200c005701400600200088033841a80cf05f027c132084d6265f2e80714220090018008003bc50bf03781a80c005f027c13809004202000fe021cbe1c508003f41f20e407083781a00b704765e07e83e41c20de068030013c07f01ff141fe0fd07c83a01c20d404f0213ab1c0ccba1c50b8039410007d0388190061ac4c681c50bf035014009f04202000fe0790320150077ac438a17e070835017609f04882101000790320153ab1c0ccbe0e406f034019e0b005782b015208403c81c40d2064e283841800b004e8244051ac4aa811e04201fc0a804f01b808003e004eac70332f97e8ba20ff072033c16e07903881a40c9ac4ba01c508f03e41c20c0050027412006e0184041f20e10600047b583e41c20cf04e824410207f038f141fe0f90708274123fe0fd07083781a009d048f6b0e283e01c209d04882040e3ac4ba01c408f046012206100e6b10e205801f0080030814003e01dd625d00e2047823811806002440c201d00a0028009ac438811e08e018403e01d00b71010007903081540a001d00ceb107c01840b4059d621c403c818403e01d00ceb12e8871018009103f81a406002fd6216007c83d81d00d505c02000c2050010007f5885801f0080030814007602000f80775885801f0080030813404001f008e5f0e205c01fe0f9072030015209004001f40e206f03080c005e010d621c409683e00fe071032007f5887102fc17c07802000fe07d037756381997c1fe0ee072033c16e0a903c81c40d2064f907b03541920b8054eb132f87102e00ff072833415207c03c81c405fac438817104001fc0e2064017eb10e205f81c80e104001fc0e206401c00bc041e20c0e5070835419a099e50668264122085d621c403e819009e030017808003e01d008eb10e204b80c804f01800bc02200eaa80cc06403000dc05e02780f806002f010007c0320110025540e203fc1dc0d4068033c19202f00f803f589abcaa81c404001f40f2061017807c03bca0c905b82a414c099e284b81ca0c005f827c0dc030017803aaa071023809f04d821004001d00a00478816007f03f41e80e006e830015a0a404f824011a08003c8080021d58e0612e032013c06e03001780a802355038812e03a00bc05402900a004758974038809e04e0260023c406002b813c09c04c024005d97c1dc0e407083781a80cf047014409c011aa81c404281b80b805801800bc04001d00c803b841bc0bb05b827c122084e284001c80e106a027c132084ed60fe07e0300102011e203d015a099042dd00e2047812205e017808003e00e,0x1dec1d961d231cb21c5c1be91b441ab71a3719c61939188517de171016b9162c158514eb14ae143b13f1139b133512cf125c11b5114f10eb10ac10530fe00f460ec60e530d780d120c9f0bf80baf0b150aaf0a150a0009c4098808fb088807c7073a06ad066405e60566048d040d039a034102dd025001b6016000fc00b000730000)) else (if page < 28 then (0x1dc0e406f03501a00cf06282c015e0ad0548264109ac438a0fe07083501a00c004e026010003e010007c031c80e106a033c18a0b004e82478a0ff07c83901c20d405002132f03141800ae056827812207101f80c403f0007f83e41dc0e106f037419e0cd06282c015b97cbf45d10b803841a00c906282c015a09904001f40e206e0278117969ac42fc0fd070835418a0ad04001fc0dc05e01f5c010007d03c81c409a0490186b132f87101f80f807803901c20d5050013c0610007e83d01c20cd056eb132f07141fa0f907083781a00c005702700dc06402f00f806002000f80675887101e0081c6c5d1094039019e0be05782b410807903880c0058008ee06782f815e0ad0548213f41f20ec070827758997c38a17007083781a00a004001fc0e2030d6265f2fc87142fc0e106a034018008003f80faaa04a00d004501800bc052017005001358997cbf45d10e285c01c80e106f034015a08003f81c406197838a0e4070830015a09103f80fef808003e81d00e204d00eeb132f83fc1c80cf06002dc158079034819358997c2f817807e03c018a08003c811403a019d6265f0e285f02f00fc07802000f203700ceb132f85c018a08003c81c40dc04f02280c35885f02f011c04001f40f207101d808003e01d00ceb10e205e01fc0f0072038410007901f00c005e0200076b12e807101c209e04e02000fe07903880f8023d58e0617004001fc0f20720388134060011d625540bc82000fa03e01d80dc04001f00e80475897403880e104f026010007d03c81c4060011ba05540e205e41c209d01f00e0060011d625d10e2033018008003e81e4060011d621c407202000fa079038813c060011d621c40b802000fe079038813406002f00d6b10e204b818009e048019009e030017ed834019e0bb05682801320910470233880ff07203501a00cf0668244109ac4ba01c404f027013008003e81e758974438817007f03501980c0050026412008003000c0021ac438817004001c40dc0600278134061ac4ba21c40b883f818008003000c003fac4c6c5d10e205c41fc08003c81c407c0300167101fc0e106f033c19a0c0056828013bd58e0617003f81f40e204d02480ec061ac4cbe5d12d387102e00fe070835019e0c0056828013a08003c8134061c0c2e008003f81e40e40710268124061c407f83901b60d406782b413bc407f83901bc0d7068033c19804eff070834019a0c905b8280132091d621c40b882000fa079038f5638185c01c808003e81e40e206f02780c358997c3880ff07203501a009104202000fa07102700c358830005b5502e20cc064030010806e02f014009e0450180080022004d625f90e285f81f20e406002bc10007f03201780a803ec6a1c50bf030017e0af04f82000ff9781800ba05b013c03e01d00ceb12e804781a809e04201780a804f01f008003a004d625d008f027813008402f015c09e03b01000132f87141fa0f9070831c15397c38a0e104f8270122031d6217e03f81f40e206e03201780a803e,0x2225218120cd206a20061f791ee11e061d5f1cfb1c611c171b221af01a3c19e619aa1910187617f6173516c2166b15de154414b7142a138312cf123511a8110e10740ff40f740ef40e670de70d6a0cf90c860bc50b450ac50a2b09ad092d084507c5076106f006800627059a04e604c10400034c02d9027301cc013200d900800000) else (0x68932f974838817007e83841b40ce05f02ec16e0ad053027c138098048023810808003c81c40dc068032013c0780300148064021fa0ec06e03681aa0d006703341920bbd621c407c03901800ae05682100c00300085c010007903b01d00e206e03280f00700320180053880fd072033c1920c704f82135899783880c005681fc060010d620ff072030015a08403000c358997c38a0ff07c03901c20d006002d815c09f04e026006002f008eb131a04b816c0ae037019007c030007001358974038a11004e02600a0030008eb12e807142200ff07703841a80d005b827c13008402800c00238d038a0e106a830015c0ad04f82640e2030008eb10e203fc1c80c00420180060011d6265e0e2030013809803e81e4023c4077038417c0af056827c109c20d005682a413e091d6265f0e283f01f00f001b80c0033f80f807203501760b705682a41380980426b1072030013c060cbe1c507203841600af05682a413be80bb05b82b4152094,0xb4b09ad093008a307fe079a073406ce05f3056604f30425038b031802a5024101f8018500fb00bc00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1813 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9397 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x20000000000800000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000100000000000000000000000000002000000204004000488020409101401102024110000080001001020002010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9398 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9398 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9398 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9398 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9398 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9398 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9398 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9398 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9398 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9398 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9398 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9398 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9398 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9398 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9398 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9398 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9398 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9398 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9398 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9398 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9398 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9398 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9398 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9398 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9398 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9398 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9398 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9398 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 21, refAt (1792+i.val)<9398 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1813) : refAt i<9398 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9398, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1813) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9398, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1813
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a70141c267c16b500558696801560c2e0055807c801561952005580bd80156195a005583c980156194a0055808480156060e00558378801560d62005583658015615ea005584fc801560b260055802a80a0e0ff6028383aa80a0e0c220283865080a0e058a028380a580a0e00ce0cea8099c32b4026703090099c2c0c026701a50099c093c02670d2d0099c336c026701890099c13640267039f0099c24f4026702930099c1bdc119100858237802160b6e0085870e80216082200858702802160bce00858696802160c2e0085820980216082e0085820c802161bce008583938021611ea0085848d80216012600858042804ce122a0133820d804ce111a01338193804ce0aca01338205804ce05060133809980f460f2e03d1844d80f46180e03d1870680f4603ba03d182ce80f4605f603d183e980f46017a03d180b080f4611ba03d1850a80f46059603d181e88124602e6049180a182e7a07a30d2d01e8c379c07a3061701e8c104c07a3032701e8c04ac07a306fb01e8c105c07a3009301e8c364c07a306f901e8c11bc07a30cab01e8c1bc407a30b5101e8c29b407a30cc101e8c317c07a3026d056a405860826016181938058602560161837d805860816016182ce80586082e01618049805860832016181728058604de016185fd8058612da016180b98058613060161843d8058617860161817c805860b3e016181288389a02670d2d0099c185c0267046f0099c16dc026704110099c379c026709150099c106c0267088d0099c15940267040b0099c0a0c026704130099c0c9c026704170099c024c0267091b0099c23d402670cab0099c10bc02670cbf0099c30f402670c390099c1004026700510099c0f440267059d0099c02f4026706970099c2fd40267000f0099c16cc026701610099c04cc173d03d1847a80f461a5a03d1830b80f4608de03d182db80f46082203d186f380f46122a03d1820d80f46111a03d182b280f46081603d1814180f46187a03d1848d80f46187203d1802880f46195603d1821780f46080203d1865f80f46082603d1819380f46082e03d1804980f460df203d1830480f4604f203d183c980f46048a03d1813680f4618ce03d185cf80f4602860dc48141c104c050703270141c04ac0507046f0141c042c050705f30141c166c050702450141c1674050700bd0141c006405070b050141c1bec05070be506924091604e202458149809160832024581ca809160e4e0245820b80916082a0245829d8091604f2024583c9809161c4a02458124809160ba602458490809161806024581d280916036e0245825b809160e16024580fe80916045a024584548091609220245812280a0e050603d181e88186612f204e682f9c042c0be7041302f9c0c9c0be7012b02f9c1be40be7060902f9c11bc0be700c102f9c37140be706fb06984174e04de05d381ef8174e0f2605d3813c8174e072a05d381248174e0c3205d384548174e118e05d380fe8174e0c4a05d38119821c20acb041302b2c11bc0acb05b702b2c24540acb041b02b2c0c9c0acb041102b2c04ac0acb041702b2c024c0acb091b02b2c23d40acb0d2d02b2c379c0acb0d9302b2c185c0acb0ca902b2c331c0acb0bf102b2c10140acb040102b2c1c5c0acb04c902b2c227c0acb00f902b2c001c0acb073302b2c18ec0acb016905cf41326123604c9838b81326062a04c984ac81326082604c981938132608de04c982db81326082204c9820b81326012604c9847a813260e4e04c986f3813260c2e04c981b18132602ca04c980b18132602ea04c9833a813261a3204c986e48132613a604c9815e81326058604ec81b1c11bc06c705b701b1c104406c7010b01b1c104c06c7032701b1c04ac06c7041701b1c024c06c708bf01b1c228406c70b9f01b1c34bc06c7034b01b1c050c1c45026d838b809b6062a026d820b809b602ca026d80b1809b60cea026d868c809b613a6026d816181cc2010b0e050042c179c010b091b0042c23d4010b07270042c34b4010b0de70042c1054010b046f0042c16dc010b0e1d0042c1044010b0d930042c185c010b06090042c32ac010b04070042c100c010b0e1f0042c102c010b08110042c1874010b09850042c29d4010b08950042c3174010b06490042c0b2c010b0e250042c1674010b01090042c154c010b0dad0042c0d8c010b059b0042c0f6c010b025d0042c021404db026d0264c315c09930a6d0264c3834099306af0264c0b8c099300b90264c167c0993020f0264c1974099308c70264c235c099303d102644154e1bce055380b98154e02ba0d3881b1c102c06c705e701b1c29d406c702cb01b1c389406c7059d01b1c042406c7089501b1c182406c7046f01b1c36b406c7059b01b1c0d8c0aa702e302a9c09440aa706fd02a9c174c0b3d0363850a80d8e11ba0363839380d8e08320363820a80d8e0aaa0363847380d8e05020363848180d8e036e0363814d80d8e07c60363827380d8e06c6070a8042c0424010b04170042c2254010b01450042c102c010b04130042c024c010b04190042c1054010b05e70042c1824010b046f0042c0b94010b03db0042c0974010b0bfb0042c25b4010b016b0042c05b4010b01730042c05dc010b0dad0042c154c010b059b0042c1dd4010b026d0042c167c010b02510042c083c010b065d0042c1a9c010b08d70042c19ec010b005b0042c17cc010b04c90042c02140acb05b502b2c0b7c0acb00d502b24389608320e25820a8389604f207f88408c11bc102305b70408c3874102304110408c387c1023040b0408c104c102304170408c024c10230e050408c179c1023091b0408c23d4102307270408c34b410230de70408c22fc102308a10408c1064102304150408c364c102306170408c32ac102304070408c100c1023041b0408c223410230e250408c1e5c1023089b0408c23fc10230c070408c3834102301dd0408c20441c530c4f0714c1c641c5306490714c21141c53059d0714c0bec1c5307d30714c03e41c5306bd0714c36a41c51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa384a28028e090600a3862c8028e06fa00a3852e8028e058a00a380de8028e083e00a380e38028e18b200a386558028e080e00a382018028e0c9200a386968028e0c2e00a383bf8028e18ba00a384228028e1ba200a383b98028e0b2a00a380558028e016600a380698028e0d6a00a384198028e019e00a380518123201a700d301e8c00340d99028383c980a0e125a028384888323a00ab0d2d002ac185c00ab017b002ac32b400ab0793002ac09e400ab0ca5002ac0c2400ab0307002ac32a400ab0cc5002ac375c00ab0405002ac093c00ab01cb002ac1c7400ab0e0b002ac165c00ab0a3d002ac03e400ab032b002ac164400ab077b002ac0adc00ab00550141c05cc050701190141c050c0507) (ReplayFast.packedGroup 2 0xa386568028e0daa00a3816d8028e1af200a386528028e0e5e00a384b68028e084600a383c08028e1a5a00a3830b8028e02f600a3813c8028e021200a381848028e060e00a386558028e080e00a382018028e0c0e00a383878028e0c0a00a3804d8028e012e00a381418028e059600a380e58028e19aa))))
def a0 : List (Nat × Nat) := [(42,0x6b132f07141c80e106002b413e08403f81e4060010), (66,0x35887101c80c005682100c0030), (81,0xd6265f0e285f02f014e08e04601c20c0056827c10807f03c80fc05e010), (105,0x4700b604d010007403400b), (153,0x38a0fe07c03901c20de06a030015a0a004c8244112084), (176,0x1ac4cbe1c407e83841b40d506702000fe07903881b80a0030), (290,0x1c407e83901c20cf06682b413e084), (310,0xba05540e205fc1bc09f04e026011c08401c008003a011), (321,0x1bc0d4067830017c0a004f8210074036), (433,0x6b10e205f81fc0e407082000f207101800bc040014), (612,0x1ac4ba01c407f03c01c80e104f82100f2030017808003a011), (681,0x1ac438817107801fc0fa06e), (761,0xd621c404001fc0f207102680c005e011), (1810,0x3880e1067828013e084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ba802ac006400ab017b002ac32a400ab0109002ac1f2c00ab016b002ac024400ab0b07002ac147400ab0593002ac0bfc00ab038b002ac236400ab05bb002ac133c00ab0ca1002ac0adc00ab0473002ac202c00ab02c5002ac0b2c0ea900018237800060b6e00018208800061a5a0001830b8000602f60001818080006080a000182008000612b20001865380006194a0001842d80006195a000183c98000604f200018084800060612000181838000605ca000181d380006042e0001810e800060756000185198000612da000184f38000612de000180b98000602220001808c800061b2200018212800060596000183768000609560001826c80006047e000181ce800061be20001816d80006094a0001802a80006126a000186f18000603ce000182cb8000612160001807c80006059e000181b280006097e0001800080ff200ab02db002ac101400ab0401002ac329c00ab0ca5002ac34b400ab085b002ac32b400ab0279002ac185c00ab0e13002ac1bcc00ab0b11070b4000e1c0a000380428000e195a000383c98000e0bce0003813c8000e0612000382378000e0b6e0003870e8000e0822000386968000e0c2e0003802a8000e0836000380538000e0daa000384b18000e0006008181828020602f20081820780206073a008181eb802061bd6008183918020604be0081827180206119e008185638020613720081846380206137a0081839d80206079e02468001c32b4000703090001c1b54000709630001c32940007072f0001c25b4000704230001c1e04000706c90001c11bc000705b70001c01540007041b0001c2acc000707930001c09e400070d2d0001c185c000701090001c364c000706090001c32ac000704070001c100c000700af0001c08ec000702d50001c232c000702430001c0b2c000701cb0001c1c6400070cd50001c3174000706490001c100400070dd90001c1014000701150001c044c000701730001c046400070d8f0001c3634000709350001c24bc000701e70001c242c000702cf0001c020400070c590001c30540007008d0001c075c000701d50001c147c000706a70001c0ff4000703410001c000c097d0081838c80206080200818202802061b1a0081865680206126a008180f380206121600818167802061196008186f18020619aa008183c9802061956008181ca8020619f6008182188020612ca008180408076612d601d98470807660a3e01d9818680766060601d981fe807660eb601d980ec80a06058a028180df80a06118e028182ca80a060462028180698314a048706d50121c1cbc048706c90121c32b4048702790121c32940487046f0121c16dc04870ddf0121c28e4048709370121c05cc048702db05a6408ee195a023b8184808ee0daa023b84b1808ee08de023b82db808ee00aa023b820d808ee04f2023b8696808ee0c2e023b8655808ee080e023b80de808ee0396023b838c808ee18ae023b8200808ee1bb2023b8202808ee02e6023b86ee808ee0136023b804b808ee0906023b8651808ee14ba023b832d808ee037e08c880dec1b54037b072f00dec1b24037b0cad00dec1e4c037b027900dec3294037b046f00dec16dc037b0d2d00dec185c037b0cab00dec377c037b0a3900dec05cc037b0b4d00dec0b6c037b092d00dec2444037b06f300dec33bc194500af836a802be0e5e00af8364802be195a00af813c802be194a00af8237802be0b6e00af80e4802be1af200af86ef802be147200af816d802be02e60b3e8053c179c014f0e050053c11bc014f05b70053c3874014f04110053c0214014f00550053c106c014f0ab30053c32b4014f07930053c09e4014f0ca50053c0c24014f03070053c34b4014f06170053c1be4014f06050053c32a4014f0cc50053c375c014f04050053c093c014f09f30053c072c014f071d0053c382c014f0b030053c1004014f05970053c28f4014f0a390053c259c014f05550053c2564014f07130053c1644014f077b0053c0ccc014f02eb0053c0adc014f00a30053c1c5c014f03290053c0c54014f01bd0053c02bc014f01150053c044c014f01730053c0464014f04f30053c1494014f083d0053c13ec014f067d0053c0c4c014f0ddb0053c029c04770335011dc0ce40b8100af80e5802be195a00af8127802be1a5a00af83bd802be056e00af8199802be08de00af82db802be082200af830b802be02f200af8654802be080a00af82cb802be04f200af8652802be021200af8183802be0c1200af8653802be0d6200af8357802be0d9600af8057808ee0476024386508090e09d6024383e78090e0eaa024380b28090e058a04f4811dc164404770405011dc100404770959011dc165c04770cad011dc18240477046f011dc0804047707ef011dc164c047706ad011dc0b0c04770cff05bb406f60e3a01bd80e5806f6195a01bd82d2806f611d201bd81f78251a014701cb0051c0c2401470cad0051c1c74014709b10051c09e40147024f0051c1554014702810051c259c014707930051c329401470d790051c27ec014701890051c2b940147039f0051c290c014709030051c09940147023b0051c23bc014701af0051c1d54014704e70051c2764014705450051c0dac014702430051c1da4118d00558696801560c2e005586528015602120055865680156061200558183801561b260055865580156080e005582018015602f60055802a8028e0d9200a383978028e0f0200a3836a8028e1b9a00a384b18028e022a00a380898028e02e600a3808c8028e024a00a380a18028e02ba00a385ad8028e05b600a386bc8028e014601bd80de80f46119603d1849a80f461bc603d1851180f4603ce03d1862780f460e3203d1866a80f460c9203d1848580f4601f203d186f280f46059e03d1800180f460ec203d181fe80f46025603d180ea8120a037b0cad00dec35e4037b079300dec09e4037b0d2d00dec32ac037b0c5700dec10bc037b0c3900dec27cc037b01cb00dec382c037b077b00dec1004037b032d00dec0adc16dd) (ReplayFast.packedGroup 3 0x81834f802060ffe00818413802061c32008183e880206103e008182cb80206071600818650802060a3a0081817f816ea00ab0d2d002ac185c00ab017b002ac32a400ab0405002ac1e4c00ab0109002ac11bc00ab05b7002ac1be400ab0609002ac177400ab06f1002ac1ac400ab06a1002ac140400ab0b51002ac2a4400ab02f9002ac165c00ab040f002ac0bd400ab02f7002ac0d1400ab0347002ac1a9c00ab0377002ac0e7400ab00550040c232c010301ed0040c074401030ad30040c2ed401030aa90040c210c010307850040c0e7c0103035f0040c08dc11c100558654801560f26005582c88015600aa008183798020601360081804b8020607160081846c802061942008185ba802060792))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33d0046c027c011b06270046c25b4011b05930046c142c011b02ff0046c04a4011b058f0046c16d4011b01b70046c2064011b07350046c0804194100818654802060b220081800c802061a5a0081830b8020614f2008181678020602f600818202802060802008184ac802060212008183048020608de008183bb80206066a0081819b802060142) (ReplayFast.packedGroup 1 0xcc32a400330591000cc006401030d2d0040c185c0103017b0040c042401030a790040c0b3c010300810046c0cec011b))))
def a1 : List (Nat × Nat) := [(0,0xd626340e283f81c80e106a830015a09f04201e4060011), (1,0x35883901800ad0420180060010), (12,0x1ac4cbc17e0bc04b81c80d4062830015c09f03f81e40a004f02280f8060011), (42,0x35899782e00e406f03501a00cf062830015a09f04201fc0f20500278114060011), (81,0x1c507f03e41c80e106002c415c09f04c8244112084), (222,0xd6265f0e283841a00c0057028013e08404001fc0f0030), (289,0xd6265f0e283b81c20d0050027c10808003f81e00e2030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81004fc07c4013f0c1f004fc315c013f08cb004fc0774013f01ab0233401561c0a005581648015600020055815a801560bce0055847a80156000600558205801560832005581ca801561a5a005586f38015606f2005581a98015606a2005586c98015619560055820380156080600558303801560e1e0055830b801560c120055823780156131a005586cc8015600aa009f82ce8027e1b2e009f86d68027e10f6009f85848027e12f6009f82cd8027e0b3e009f81718027e084a009f843f8027e0f1a009f81098027e1426009f80428027e011a009f82978027e01f2009f85368027e1996009f847f81c62011b02f90046c03f4011b04950046c1334011b03d5021040216082e00858209802160c0a0085859b80216057a008584a28021603960a14802ac1c9c00ab0419002ac105400ab0413002ac293400ab00550042c0214011b008d004fc315c013f01dd004fc06ac013f0bd9004fc2c2c013f02a9048f40236149a008d802a802361956008d8203802360806008d848d802360c92008d847a80236108a008d862e802361a5a008d830b802361bce008d86cc802360692008d820980236064e008d845f802361142008d820b80236082a008d83048023608de008d80838023608a6008d84ad802360202008d835e8023607ca008d861980236189e008d817180236067e008d80468027e0192009f806e8027e0ac206668046c32ac011b04070046c100c011b091b0046c2934011b06490046c23d4011b0c5d0046c0d24011b0d2d0046c379c011b08a10046c1064011b04170046c185c011b04230046c0234013f015f004fc146c013f0dd5004fc14a4013f0303004fc314c013f0595004fc06fc0aad008d829d802360e8a008d813d802360826008d8193802360602008d86f3802360df2008d8237802360dca008d838f802360b1e008d82cf8023615160d9c8042c32ac010b04070042c100c010b091b0042c2934010b06490042c23d4010b08450042c3174010b07190042c34b4010b06170042c379c010b0d990042c09ec010b04190042c0e54010b07270042c22fc010b08a10042c11ec010b04170042c1054010b04130042c364c010b02e50042c0dd4010b00810042c0b2c010b00850046c315c011b01dd0046c06ac011b0ac90046c07cc0949008583048021608de008580838021608a6008584ad8021602020085835e8021607ca008585c08021605c6008581d480216075a05aa8040c0d24010307010040c18ac0b690055838c801561a5a0055830b801561bce005586cc8015608320055820a801560c1200558237801561956005582038015612f600558212801561ac20055828180156089e0055807e8015618a6005583278108200070d2d0001c379c000708bf0001c2284000704150001c104c00070d930001c11bc000705b70001c185c000706090001c32a400070cc50001c335c00070e1f0001c331c000704050001c1874000708910001c23fc000707c70001c1044000704010001c165c0007041b0001c17b40007098d0001c256400070c290001c03e4000703490001c0c54000706bd0001c21fc000704530001c1f540007094d0429400061c0a000182f38000608de000182db800061c3a0001820880006010a0001818480006195a0001813c800060f26000180018000600020055836a8015612c60055802a802060836008186ae802060e2200818396802061bd6008181ce802060e460081812f8020609c60081846780206158e008184dc80206118e008184de802060e76008181e78091a00ab0cad002ac0c2400ab06d5002ac258c00ab0ca5002ac1cbc00ab096d002ac1b2400ab0ca7002ac34b400ab085b002ac1e4c00ab0617002ac042400ab0307002ac364c00ab0cab002ac05ec00ab0dcd002ac05cc00ab0111002ac046400ab0125002ac1ddc00ab02db002ac35e400ab0019002ac0b5400ab08cb002ac24dc00ab0b99002ac0b2c00ab0e17002ac304c00ab092f002ac379400ab0007065b40066195a0019836a8006605b6001986bc800660f260019813c8006619560019800c80156122200558496801560de6005586778328a00330ca5000cc1cbc0033096d000cc329c00330d2d000cc216c00330309000cc0c1c003302cb000cc071c00330d7b000cc304c00330cb7000cc32ec00330cbf000cc188400330013035a40006194e00018652800061a5a0001842d80006057e00018656800060f260001813c80006061200018237800060b6e000182088000605920001865480006080a000182008000612b20001800080066083600198559800661aba00198388800660e5a0019858c800661bd6001981ce800661c2e0019838180066006600198036800660032005584b180156073e0055812f801560ab20055827180156151e005582cb80156119e005582c980156158e005584dc801560fea00558463801560b220055839d8238200330405000cc100400330717000cc0e7400330deb000cc32b400330ca5000cc0c2400330307000cc34b400330ca7000cc097400330217000cc0ec4003303ab000cc30d4003309e7000cc265c0033023d000cc2e7400330adb000cc165c003306a9000cc2714003304a1000cc0ca40033038f000cc20f400330593000cc0b0c0033002d000cc127c07f90001865480006080a0001820080006194e00018652800061a5a0001842d80006195a0001813c8000608de000182db8000608220001830b8000602120001818480006060e000180008006612c60019802a8006602e60019808880066023a001980a180066003200818465802060102008d84b680236011a009f82c98027e0c62009f816d8027e1af2009f85cc8385a011b0cad0046c081c011b0abb0046c2e641c2d008180bd80206080a0081819a80206066e008183ff80206104e008182c9802060b2e008181038378a00330ca9000cc101400330401000cc329c00330ca5000cc34b40033085b000cc32b400330309000cc0c1c003300190040c0b6c010306f30040c35e4010309110040c071c1c2d) (ReplayFast.packedGroup 3 0xa780958029e064e00a786968029e1bce00a7845f8029e114200a786c98029e0c2e00a780578029e014e0107862b8041e14da010785fc8041e01f2010782278314a014f04130053c029c020f02e30083c0934020f0b050083c15c40b3d00af81a58388a014f04130053c105c014f00930053c0c9c014f06090053c11bc014f00a10053c0b2c014f0a150053c1e94014f02bd0053c203c014f016b0053c04f4014f0ad5034f40286082e00a186978028602ca00a180b18028602d600a1840780286134a00a184038116a013f0719004fc1064013f0395004fc1c9c013f0d2d004fc379c013f047b004fc1054013f0413004fc0de4013f0d93004fc32ac013f0407004fc0dd4013f03df004fc0e24013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f5004fc379c013f08bf004fc2284013f0415004fc364c013f0617004fc1824013f0cab004fc101c013f0403004fc2934013f0719004fc2114013f0da9004fc027c014f05d10053c042c014f06bd05364027e149a009f804f8029e195600a782038029e080600a7848d8029e0c9200a7847a8029e108a00a7862e8029e19aa00a7838c8029e0826) (ReplayFast.packedGroup 1 0x13f0413004fc105c013f046f004fc16dc013f0411004fc024c013f0d2d004fc0c04013f088d004fc246c013f))))
def a2 : List (Nat × Nat) := [(0,0x1ac41c80c005682100c0030), (1,0x1ac4cbc1c406002b41380600180078020004), (12,0xd6265f0e285382200e106002b813e08403f80fc060011), (42,0xd621c407f83901800ad03c8180060010), (64,0x1ac410007d03c81500760370100074032014), (66,0x6b12d4071025c0f0070835013e06402780c005e004), (70,0x3ab1cb41a00cd06202f015a0a404601f40e206d), (79,0xd6265f0e203f81c80e1067830015a09f04281e4060010), (80,0xd625540e203901c208504001fc0e206e03200e006002f0100074032014), (87,0xb802000f207603881b80ca03c01c00c8060014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6090050c32a401430bf10050c331c014304050050c1004014307170050c0c54014300a10085c17440217010b00f3c1af4113d00a1820280286080200a184ac8028608de00a18304802860df200a182db80286082200a186e280286083200a181ca80286014201e782c88079e113e01e7807c8079e0de201e782818079e017a01e7817c8079e17ee0c6a8082c11bc020b06090082c1be4020b0d2d0082c185c020b0de70082c16dc020b09150082c106c020b04110082c32ac020b0d930082c0afc020b02070082c3714020b088d0082c0de4020b03510082c041403cf040b00f3c166c03cf027100f3c079c03d703df00f840416082601058237804160b6e0105848a80416083601058208804160256010581938041612360105847a804161a5a010586f3804161b260105830b804160c12010586548041617e2010580f580416080a010580828086e0ba2021b80858086e0802021b84ad8086e0a62021b844f8086e0e2e021b800381cca040f04130103c105c040f046f0103c16dc040f04110103c024c040f03270103c05cc040f01430103c36a4040f09c905cf407c604f201f18393807c6083201f1820a807c6052601f18138807c6180601f183c6807c60fe601f180db807c607c601f184e381cc203d7041300f5c11bc03d705b700f5c245403d7041b00f5c104403d7012b00f5c105c03d7009300f5c0c9c03d7091b00f5c23d403d70d2d00f5c379c03d70d9300f5c185c03d70ca900f5c2fc403d70cc700f5c101403d7040100f5c256403d7071700f5c028403d7059100f5c227c03d701d700f5c03e403d7000700f5c0b3c03d7073300f5c2024173d00a1818a80286082600a18237802860b6e00a1820880286025600a1819380286014201eb81b1807ae02ea053080f3c1e340c2901d98202807660b2201d983428165a03af072700ebc106403af01dd0485404a608de012982db804a60bce0129802a804a6122a0129820d804a6057e0129820c804a6072a01298702804a612360129847a804a60e4e01298696804a61bce0129845f804a611420129820b804a6082a01298209804a60002012981bc804a60c2e0129813d804a6131a012983a2804a61b7601298707804a61b3201298205804a60b3a012980ea804a6025201d780eb8076603b201e7807a8079e020201e782268079e172e01e782cd8079e0b3e01e783278079e151601e784638079e09a201e7814e8079e0b0a01e780fd8247a03b3034900ecc34b403b3061700ecc182403b3046f00ecc109403b3045300ecc074403b30cbf00ecc30e403b30c3d00ecc333403b300c900ecc037403b3069300ecc014403b3074f00ecc16bc03b3059b00ecc193c084101d780948075e04f601d786968075e0c2e01d786f38075e08de01d782db8075e122a01d7820d8075e1b7601d7847a8075e123601d787078075e081601d782ce8075e03aa01d784688075e1b3201d7820c8075e072a01d784508075e082e01d782098075e06f201d781a88075e0c1201d785848075e12f601d7836f8075e05c601d780628075e1a1a01d782128075e10fe01d782cd8075e0b3e01d7815e8075e0c9e01d783c68075e151601d781098075e166e01d782108075e187601d780468075e028e08228094c09ec02530d2d0094c185c02530de70094c11bc025305b70094c24540253041b0094c36ec025308f50094c246c02530e0f0094c102c0253059d0094c0754025308d10094c3664025307450094c0afc025304190094c0e54025307270094c105c025304150094c104c025303790094c1824025302e50094c04a403af01d100ebc114c03af0b4f00ebc040403af059b00ebc2e5c03af064f00ebc167c03af08c700ebc2a2c03af029d00ebc134403af04c300ebc07ec0b0901d58468807560e4e01d5820c80756082a01d582098075603ba01d580d58075617b201d5858580756055204c280e8c30e403a30c3d00e8c333403a300510040404a61b7601298205804a60b3a012986cc804a60832012981ca804a606f2012981a8804a60c1201298237804a61612012984bd804a60dbe01298171804a6018a01298212804a60b36012982cf804a60c9e012983c6804a604360129812d804a6118e01298046804a6044e01298281804a605ea0486802ac106400ab0395002ac179c00ab0e05002ac23d400ab0727002ac34b400ab0de7002ac11ec00ab0415002ac000400ab0379002ac0ad400ab02c9002ac364c00ab046f002ac16dc00ab0617002ac182400ab0cab002ac000c00ab040b002ac01540253041b0094c2a340253061d0094c2614025308f70094c22540253038f0094c0b2c02530cd50094c10440253009f0094c2854025302bd0094c02bc025308dd0094c334402530a6d0094c0774025301ab0094c1674025301090094c154c02530dad0094c1abc0253059b0094c0b8c02530bf70094c1784025305550094c235c025301eb0094c240c025302a10094c06dc03ed00af86f3802be0c2e00af8085802be101e00af80b5802be02aa0d38804fc1054013f038f004fc1064013f0395004fc11ec013f03db04be401561c0a005581648015600020055815a801560bce0055847a8015600060055820580156123600558696801561bce0055845f8015611420055820b801560826005581a8801561b2600558237801560b6e0055830b801561956005582038015608060055818080156064e0055802a8027e0822009f84468027e0126009f80958027e013e00af82ce802be021200af8053802be025200af838c802be108a00af86d4802be015e01d185e1807460f1a01068094c34b4025306170094c042402530de70094c104c025302c90094c32ac025301cb0094c2fbc025301970094c285402530c290094c1afc025301070094c05cc025301430094c215417f5010782058041e10f6010785e18041e0b3e010781498041e04e2010781288041e042604ca8053c102c014f059d0053c0424014f03a30053c09bc014f01610053c02e4014f00b70053c167c014f059b0053c084c1381) (ReplayFast.packedGroup 3 0x105830b804160c12010582378041603920105855b804160d7601058464804160b260105868a80416168a01058169804160fc20ca08050c093c14b1005580008015606a200558702801560bce005586c98015608de005582db801561a5a0055830b801560df200558304801561956005586f38015611ea0055848d8015600aa00a1815f80286122a00a1820d80286025200a1820880286111a00a18103802861b8a00a18082802860142010782058041e0b3a010782cd8041e02120107805e8041e0f1a0107837e8041a01430cab0050c34b4014306170050c364c01430de70050c0afc0143046f0050c16dc014309150050c106c014302070050c1044014308bf0050c2284014304150050c104c0143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa10083c1c64020f085b0083c0d6c020f057d0083c123c020f03070083c2664020f099b0083c11bc020f05b70083c185c020f06f90083c32cc020f0e170083c2e3c020f01c70083c2e44020f039b0083c238c020f040f0083c1c7c020f0ca10083c168c020f05f1054d40416056a0105865480416080a010582008041612b2010582de804161a5a) (ReplayFast.packedGroup 1 0x83c329c020f0ca50083c34b4020f06d90083c32a4020f04050083c1004020f03090083c32b4020f))))
def a3 : List (Nat × Nat) := [(42,0x1ac43880e406002b40c0030), (79,0x1c407c835415a085), (80,0x1c20cf062827c122085), (83,0x6b132f87101fa0e106a833810a08003f81e40e2030), (87,0xd625540e203c010a07f03e80c005e00e), (130,0x358997825c0ff070835018009f04c822010a06402780c005e011), (131,0x35887142f817808803fc1f00e4070830015a09f04c0214100030), (232,0x6b106002b813809804001f40f205401d80dc05c011), (234,0xe203fc1c80de06782bc15a09f), (235,0x7101c80cf05782b414c09f), (236,0x63405d82b815007f03c81c4076037), (259,0x6b131b07102e20fe072038412008003c81c406002c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6090007c104c001f04150007c1064001f0de70007c246c001f09850007c257c001f0c470007c106c001f032d0007c0c54001f000f002ac0ad400ab00550064c10440193088d0064c029c01930c490064c2724019302070064c1b6c01930dc50064c31ec01930c7d0064c084c019302710064c2704019300c9006ec31fc01bb00bd05fa4032611ba00c981388032604a200c984df80326180600c9846380326036e00c9815080326045600c9812a8139a014f04170053c104c014f00930053c11bc014f05b70053c364c014f0cab0053c101c014f042d0053c2614014f041b0053c246c014f0c470053c34b4014f0de70053c1664014f04050053c32a4014f06170053c1824014f0a4d0053c072c014f0c7f0053c029c019301090064c285401930ce90064c0af4019301a70064c1afc01930b45061f401561c0a00558164801561b260055865580156080e0055800080156085a005582f38015612be0055848d80156188e0055818a8015608de005582db80156130a0055820d801561a5a005586f38015611420055820b801560826005584ac80156131a005583a28015600aa00c9862480326139200c9854380326010200c9809b80326026a00c980648037601ba010583eb804160a56010585f1813ca00ab0d2d002ac185c00ab0de7002ac11bc00ab05b7002ac364c00ab0cab002ac101c00ab042d002ac261400ab041b002ac366400ab0417002ac104c00ab0599002ac101400ab0ca9002ac182400ab0a4d002ac072c00ab0c7f002ac37b400ab0d97002ac285400ab097b002ac0af400ab01a7002ac21fc00ab0b45061f4003e1c0a000f81648003e1b26000f86558003e080e000f80008003e085a000f82f38003e12be000f848d8003e188e000f818a8003e08de000f82db8003e130a000f820d8003e065a000f83938003e1a5a000f86f38003e1142000f820b8003e0826000f84ac8003e0b32000f830b8003e0df2000f83048003e00aa000f82088003e111a000f805c8003e1892000f84e48003e040e000f836d8003e1b8a000f82648003e18f6000f863e8003e085e000f81288003e0f2e000f80828003e18fe000f805e8003e17ea000f834b8003e001e01078679813c2020b07970082c09e4020b0e210082c232c12ed00b9820b802e6082600b98049802e608de00b982db802e61b2600b98655802e6080e00b98216802e6130a00b9820d802e61a5a00b986f3802e6083200b9820a802e60b3200b98202802e6195200b9830b802e6149a00b980e5802e60f2a00b98684802e618fe00b9850a802e605da00b9813a802e6021200b983d5802e604de00b980b0802e602e600b98171802e601720105805b8041618f60105863e80416041e0105812d804161c4e0105817c804160a5e0105817a8041601f2010582598041603160c42802ac106400ab0415002ac364c00ab0cab002ac101c00ab0001002ac10b400ab0e05002ac179c00ab027b002ac384400ab0d09038c400061c0a000182f38000608de000182db800061a5a0001830b800060c12000186538000600020055815a8015606f20055802a80416060e0105818480416194a01058656804160afa01058247804160db2010584a1804161336010584cc8041606b6010581ac8041608960105865480416080a010582008041612b201058050804160e320105842d804160b7a010580828041e0836010785598041e1aba010783898041e1632010786598041e1c2e010783818041e062a010780198041e00da010780888041e020e01298388804a6073a01298085804a6196201298491804a6176a012982cb804a6138a0129817c804a6121e01298194804a6133a012983b7804a60a0e01298173804a606720129817a804a610d20129814c8163a021707110085c11bc021705b70085c104402170ca90085c1014021704010085c2acc02170ca70085c329402170d2d0085c216c02170cad0085c0c2402170d5d0085c2c6402170e170085c01b4021709590085c16f4021702d50085c33640217009b0085c025c021706f30085c2a741941010784688041e122e010785898041e15de0107816d83862020b0ca70082c3294020b0d2d0082c1b64020b0ca90082c1014020b04010082c0c24020b0cad0082c0284020b07190082c216c020b06090082c185c020b046f0082c250c020b044b0082c15f4020b048f0082c0c1c020b09990082c266c020b05b70082c0414020f04110083c05ec020f0b630083c05cc020f01110083c2d6c020f01070085c32c40217010b0094c385c025302c70094c170c02530aab0094c32840253009302c94042e05b6010b86548042e0392010b854f8042e15d2010b82c98042e01260ca08083c0b6c020f0ca70083c3294020f0d2d0083c1b64020f0ca90083c1014020f04010083c0c24020f0cad0083c0284020f07190083c216c020f03590083c0b54020f00970083c1bcc020f0ca10083c2a7c020f0e170083c071c0cb10105818080416194a0105815a804160db20105865480416080a010582008041612b20105818480416195a01058050804160e32010582de80416194e010586968041610b601058304804160c2e010582378041612860105822580416133601058247804160afa010582db8041611a2010580828041e060a010784d58041e1726010785778041e1452010784008041e0e26010782c98041e19420107816d8041e041a010781978041e063a010782c88041e1c32010785a98041e023a010780488041e1376010784f58278a020b03010082c1b64020b0ca90082c1014020b04010082c0c24020b0cad0082c0284020b07190082c1824020b0d2d0082c185c020b046f0082c329c020b09430082c3294020b044b0082c0d54020b057d0082c123c020b03070082c2664020b099b0082c16dc020b0b630082c0444020b011d0082c050c020b015d0082c041c020b01c90082c2adc020b01050085c1aec0217058f0085c32c4021705930085c04bc0217020d0085c2ba4021703270085c28d402170ca10085c1914081d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd930064c1664019304050064c32a4019306d50064c1b24019306d90064c32b401930d2d0064c185c01930e090064c214c01930c470064c15bc019301c90064c28bc1929005586568015611a2005586c9801560b32005582028015619520055836c801560f260055836a801560612005584b1801560f02005586528015619560055820380156085a005584ac8015608de005582db80156039600558580801561bf20055843e80156146e0055849b80156192a0055820d801561936005582078015605b60055810680156187e00558359833b2001f0d930007c32ac001f04070007c0004001f042d0007c2564001f0e050007c0b24001f05e70007c11bc001f05b70007c34b4001f06170007c1be4001f) (ReplayFast.packedGroup 2 0x1930d2d0064c185c019303090064c364c019305990064c101401930ca90064c0c1c019306090064c11bc01930ca50064c1b240193044b0064c37340193015d0064c050c019303010064c16dc0193040f0064c0d24019100dd810580376153e0e148064c11bc019305b70064c103c0193))))
def a4 : List (Nat × Nat) := [(0,0xd620e406002b40c0030), (7,0xd621c407203000c0030), (42,0xd621c507f83901c20c0056027c122030), (83,0x1ac43880fd070830015809f04882140fe030), (92,0x1ac43880fd070830015809f04882100fe030), (100,0x35887141fe0fc070830015809f04001e406e030), (110,0x358974038a11007f83b81c20d4068030016e09f0420140060011), (133,0x6b132f07141fc0f907083301900c0052027c12806401800bc022004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161841881c8202530cab0094c101c025304030094c0b5c02530d930094c34b4025306170094c22ec025303090094c32b40253000f0094c006402530cc50094c1b640253003b0094c0c04025304d90094c341c025306490094c11bc025305b70094c103c025304110094c05ec02530ca50094c1cbc0253096d0094c1824025306c90094c112c025307930094c09e4025303070094c1be402530c570094c1f94025301050094c120c025301070094c3164025305bf0094c025c02530ce30094c05d40253071f035a4041e072a010787038041e04020b108082c185c020b017b0082c3294020b072f0082c25b4020b07ad0082c05d4020b017706e7400ee1b26003b8696800ee0c2e003b845d800ee05ae003b8184800ee195a003b8007800ee0032003b8662800ee0db2003b8180800ee08de003b82db800ee10ea003b8064800ee0fca003b81bb800ee01ba003b84d5800ea01bb0cad006ec1b6401bb00c9006ec0c2401bb0963006ec1e4c01bb0019006ec09e401bb0ca5006ec2e3c01bb039d006ec0abc01bb0d07006ec35f401bb0a29006ec091c01bb06d1006ec218401bb09a103b5400ee05ae003b86c9800ee1a5a003b830b800ee1176003b8184800ee195a003b8007800ee0032003b8662800ee0db2003b8064800ee0fca003b81bb800ee10ea003b84b1800ee0f02003b8364800ee19aa003b8180800ee08de003b82db800ee0c12003b8655800ee080e003b8201800ee081e003b81a4800ee007600dd824180376041600dd854f8037610fa00dd869b80376071600dd85cc803760c9200dd870380376059600dd866780376108a00dd81968037618b200dd8315803760ea600dd8362803760dca00dd809a8037609f600dd836380376056e00dd81fe8037603a6049c801dc11bc007705b7001dc103c00770349001dc0b5c00770d93001dc34b400770617001dc22ec00770cad001dc0c240077000f001dc006400770cc5001dc1b64007700c9001dc1c6400770401001dc1014007706c9001dc17a400770301001dc32ac00770407001dc100c00770607001dc1c3c0077003b006ec050c01bb015d006ec214c01bb0dcf006ec15bc01bb0427006ec328c01bb020506bc40326041a0934801dc0d2400770d93001dc34b400770617001dc22ec00770cad001dc003c00770309001dc0b5c00770019001dc3314007706d9001dc258c007706c9001dc18240077046f001dc315c0077003b0064c032401bb0c59006ec0cc401bb0b1b006ec221c01bb0767006ec1c8401bb015703fe40326195600c9820380326080600c9816b803261b2600c98696803260c2e00c9845d80326061200c9865680326001e00c9800c803260c9200c983f28032606ee00c981a48032610ea00c98662803260db200c984b1803260f2600c983978032619aa00c9813c80326040a00c981ca8032611e200c9851780326199e00c9842280326059600c98380803260ea600c982c78032601aa00c9802a8032611e600c983688032604560246802ac0ccc00ab0781002ac1b6400ab040b002ac32b400ab0723002ac166c00ab0225002ac375400ab0247002ac053c00ab0861002ac1494083d003b81a4800ee0c12003b8696800ee0c2e003b8237800ee194a003b8662800ee0d92003b8225800ee060e003b8184800ee0efe003b836c800ee0e32003b8007800ee195a003b8655800ee080e003b80e4800ee1be6003b8517800ee0b3e003b862c800ee01ee003b858d800ee0c020504800cc072c1605000f838e8003e0daa0cc48000c3814000305e70000c364c0003046f0000c16dc00030cab0000c101c000300010007c10b4001f05990007c2564001f04050007c32a4001f000f000cc0c2400330cad000cc1b640033072f000cc1e04003306d5000cc258c00330279000cc1e4c00330423000cc015400330411000cc00640077041b001dc2acc00770c75001dc0324007702cb001dc072c007701c9001dc35dc00770c49001dc311c00770043001dc00cc00770d5d001dc1c440077072d001dc0c5400770d73001dc326c0077052b001dc117c007707d7001dc325400770583001dc249c00770595001dc31f40077003b03174032608de00c982db80326083600c98656803260daa00c9836c80326061200c984b1803261a5a00c9830b80326136200c9818280326037a00c984658090a0033046f000cc16dc00330055000cc104400330609000cc34b400330617000cc329400330d93000cc166400330405000cc32a4003306c9000cc112c00330cad000cc1b54003306d9000cc0c2400330963000cc0c1c0033077f000cc32ac00330407000cc10b40033017b000cc373400330173000cc044400330125000cc3774003302db000cc35e4003300c9000cc312400330019006ec385c01bb08cb05cc403261a5a00c9830b8032602f600c9820280326195200c9836a803260e5e00c98364803260db200c9865680326039600c986b48032612220c14802ac364c00ab0599002ac101400ab0ca9002ac1b5400ab06d9002ac32b400ab0ca5002ac0c2400ab0cab002ac101c00ab042d002ac256400ab046f002ac16dc00ab08d1002ac015401930c490064c032401bb041b006ec357401bb0df9006ec245c01bb0b13006ec2c6401bb0a29006ec0b2c01bb02db006ec30fc01bb0c47006ec33dc192900c986c98032600aa00c9862480326195a00c984688032604f200c982cc80326080a00c98654803260daa00c9836c80326061200c984b18032608de00c982db803261a5a00c9830b80326060200c9806480376060a00dd84d5803761a0e00dd84da80376145200dd85778037616be00dd870d830fa01930d930064c015401930c490064c32b4019308d10064c182401930d2d0064c185c0193046f0064c3294019305990064c101401930ca90064c1b240193044b0064c1b54019306d90064c0c24019309630064c0c1c0193077f0064c32ac019304070064c10b401930dcd0064c0444019300dd0064c326c019300c90082c2e3c020b02af0082c341c1c2d) (ReplayFast.packedGroup 3 0x2d8184800b60db2002d84b1800b60f26002d83c0800b60032002d813c800b6115a002d80b0800b60c92002d82b8800b60b3e002d8142800b61552002d81e5800b61086002d80c1800b607fa002d80168016600b206e280b0c32b402c3027900b0c0c2402c3083700b0c2b8c02c30c030391404a61a5a0129830b804a608de012982db804a6007601298208804a602f6012986c9804a6117601298656804a605ae01298184804a6001e0129800c804a6198a0129836c804a60f260129838c804a6080201298304804a6081e012981a4804a6025201618465805860bae0161851680586126a0161862c80586182a016182418058605b60161819880586063a016180a28058602da016180ba8058602ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xca50016c32ac005b04070016c100c005b04850016c0c9c005b012b0016c1eb4005b009b0016c05b4005b016f0016c05d4005b002d002cc316400b304eb002cc0c7400b30d79002cc20bc00b30581002cc204c00b30649002cc00bc00b3045f002cc1d9c00b30753002cc010415b1002d804d800b60256002d8242800b606ee002d81ce800b6195a) (ReplayFast.packedGroup 1 0x5b03090016c32b4005b000f0016c0064005b0c570016c05ec005b0cc50016c1e04005b06d90016c3354005b))))
def a5 : List (Nat × Nat) := [(0,0x6b107203000c0030), (7,0x38a0e106a830013e010), (12,0xe4070835019e0c505802b413e091), (22,0x38a0fe07e83901c20c005802b815a0a904f81fc0f2071037017806e010), (29,0xd620ff07203841800ad04f81e4062010), (42,0x65f2aa07141dc0de06b83401980bc05802b414808e04001f40e807102e008003a014), (100,0x7f839019e0b005782b413e084), (110,0x65f0e283fc1fa0f807703901c20d405802b414809f), (130,0xd6265f0e283f01e007f03c80dc05e019), (131,0x1f80f807203841bc0d405d82dc15a0a904f826011c084), (148,0xd620fc07203841800ad04f81e4062010), (176,0x65f0e283f41c20d406802ec13e099)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x401006ec00a401bb02d7006ec181c01bb0723006ec319c01bb078f006ec0ae401bb065f006ec1e8401bb0ccf006ec004c111d00d581ce8035606ee00d58656803560f2600d581848035600fe00d5839180356180600d583688035604560246803fc0a14155100698656801a605ae0069843a8037200ab0327002ac00b400ab02bf002ac34b400ab07e5002ac0ddc00ab0041002ac185c00ab0077002ac01e400ab003b002ac364c00ab08bb002ac32b400ab0793002ac0c0400ab0279002ac329400ab0309002ac0c1c00ab02d7002ac11bc00ab05b7002ac103c00ab00550034c104400d304d90034c04ac00d30d070034c035400d30c670034c116400d30c8d0034c01fc00d100d5865580356085e00d58200803560e2e00d586968035605c200d582e4803560d6a00d5838180356199a06da803fc0e5400ff0cad003fc1c8c00ff084d003fc125c00ff09a3003fc119400ff01c7056b401a6072a006981bb801a6195a00698184801a612c600698180801a600d2007f81f7801fe11e6007f852b801fe0da2007f81158091a00d306090034c34b400d306170034c11bc00d30ca50034c1b2400d3044b0034c32b400d307230034c319c00d308250034c0bd400d300f30034c2aa40d4d00558237801560b6e0055820780156069200558180801561a5a0055830b801561356005586c98015611760055824280156005a0055815f801560fca005581bb8015619560055803b80156085e0055820080156197e0055830480156194a00558020801560d9200558225801560f020055839780156195a005581848015600f20055801d8015612c6005583c98015600520055813c8015605ae0055843a8015600aa00698646801a600fe0069838b801a603a2006980e3801a60736006985b0801a6048e0069816f801a610c200698368801a6083e00698633801a602060069803480356028600d580af803560a0a00d582b78256a00d3046f0034c16dc00d3040f0034c0d2400d303010034c185c00d309ab0034c182400d30ca50034c1b2400d3044b0034c122400d308530034c373c00d308870034c01a40ac5007f81bb801fe195a007f8184801fe12c6007f813c801fe1af2007f81c8801fe00b2007f8391801fe0e0e007f80bf801fe0f0a007f8330801fe0466007f8463801fe08720b3a802cc072400b30af9002cc06b40f61005586c9801561a5a0055830b801561176005586568015610ea00558237801560b6e00558207801560692005581808015613560055801680156057e005583f28015606ee005586558015600ee005582178015608020055865f801560082005583978015606120055803c801560076005584b1801560f260055813c8015605ae0055810280156072a00558517801561af2005584788015605960055838b80156199e00558666801560e02005583a9801560b1e0055806a8015600aa00598479801660da2005981158091a00830d930020c34b4008306170020c22ec00830cad0020c0c240083002d0020c01dc008300790020c00ec008309630020c1e4c008302790020c0b5c00830ca90020c1014008305910020c1004008305970020c2a54008308cb0020c175c00830a2d0020c24d4008303770020c37fc00830ca10020c164c008302db0020c1c5c00830041002cc0e7400b307df002cc231c00b30ad3002cc1e1400b3022f002cc091c00b306d1002cc0e7c00b302850554401061a5a0041830b8010608de004182db801060822004180bd801060602004186568010604f20041865280106081e0041826c80106142e004186738010605ce04a8801dc364c00770d2d001dc185c007708bb001dc32b400770793001dc329400770309001dc0c1c007702d7001dc11bc007705b7001dc182400770ca7001dc0b9400770cd3001dc1b5400770217001dc087400770ca9001dc279c00770caf001dc25bc00770cb1001dc101400770377001dc10940077044b001dc232c007705d7001dc28b400770935001dc2c3c00770ca1001dc164c007702db001dc10440077031d001dc0c9c0077012b001dc25b40077017b001dc20bc0077050b001dc33840077016d001dc05bc0077040f001dc160400770ba1001dc1f7c0077045f001dc00bc00770421001dc16d400770c37001dc01a4007700410239400b61b26002d8696800b60c2e002d845d800b6195a002d8652800b60612002d816b800b608de002d82db800b60c12002d8007800b60032002d838c800b6198a002d866a800b60802002d836c800b60d92002d8397800b60f02002d83c9800b6084a002d8225800b60076002d8208800b612da002d80bd800b6005a00598465801660bae0059851680166126a0059862c80166182a005982418016605b60059818e8016602da005980b780166064e005980958016600fe005982c080166059e0059822f80166096a005981698016603c200598210801660296005982bf80166015a0059818f801660ace0059808781d2a005b01290016c34b4005b06170016c11bc005b05b70016c00ec005b04110016c05ec005b0d930016c22ec005b0ca50016c0b5c005b03090016c32b4005b000f0016c0064005b0cc50016c1cbc005b096d0016c1824005b06c90016c112c005b06d90016c258c005b07930016c1e04005b0cd50016c0c04005b02790016c0c1c005b0cab0016c101c005b04030016c315c005b07e50016c0ddc005b002d002cc120c00b3038b002cc016402c70c5900b1c025c02c707a900b1c059402c7016300dec05bc037b017500dec060c037b064900dec0cb4037b01bd00f3c0b2c03cf01c700f3c333c03cf084500f3c062c03cf0c5300f3c1ad403cf03ef00f3c033c03cf070700f3c0adc09f501bd8304806f608de01bd83d2806f60eaa01bd834f806f6058a0ad880c5c0cbc0317032d00c5c19c40317057500c5c117c0317003d00c5c1b140d8d018381c58060e0392018382a68060e035e018382d48060e0eaa0183812c8247200b3038b002cc0ddc00b3037d002cc22b400b30201002cc219c0ad9) (ReplayFast.packedGroup 3 0x2986c9800a6117600298180800a6005a0029803b800a600f20029801d800a600820029815f800a60fca002981bb800a600aa00298034800a60822002980bd800a6064e00298652800a60f020029865f800a60b7a00298655800a6085e00298200800a6195a00298184800a612c6002980148035604f200d581838035605ae00d584568035602c200d5838b8035601aa00dd812080376078a00dd81e580376108600dd815b8037601ba00f38170803ce0fba00f3841c803ce0d6a00f3820f803ce199e00f38381803ce0e720628806ec0adc01bb0d93006ec34b401bb0617006ec22ec01bb0ca5006ec1e0401bb0077006ec32fc01bb05bd006ec0afc01bb07e5006ec0ddc01bb0cab006ec10bc01bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b0014c32b4005307930014c0c04005302790014c16dc005306070014c1214005300550014c01a4005304110014c05ec0053096d0014c00a401ab0c8d006ac13ac01ab0cef006ac0c7401ab07a9006ac35e401ab082f006ac059401ab0717006ac0b0c01ab07a1006ac1f5c01ab04a5006ac071c199d00298696800a60c2e00298237800a60b6e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcab0014c185c005300770014c10bc005304010014c18240053046f0014c364c005308bb0014c3294005300410014c1b240053044b0014c1e040053072f0014c01e40053) (ReplayFast.packedGroup 0 0x14c00b4005302bf0014c34b4005307e50014c0ddc0053))))))
def a6 : List (Nat × Nat) := [(20,0x1ac41c80e106002b815a09f04201e406e031), (22,0x6b107203841800ad04f81e4062010), (29,0x1ac41c80d506002b413e08403c80c405c028), (32,0xd6265e07203841800ad04f82100f2031), (44,0xe106482d81600ae05682a413e099), (63,0x77039c1bc0d006783241780b005682a411c084), (193,0x7e83841bc0d005b82c01520a404f826411c084), (197,0x358955023811803c813407602000e8064028004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f84b1800be0c12002f8652800be0d92002f8225800be0f02002f8397800be04f2002f816b800be18ae002f80178025e0906009782fa8025e118e009783cc8025e0252009782088025e12da009780a58025e079a009781e98025e09260097841f8025e012e016381ce8103a012f02bb004bc3164012f009700b1c335402c70d2d00b1c185c02c7017900b1c051402c70d8100b1c059402c7016f00b1c05dc02c7016100b1c107c02c7066100b1c0d9c02c70c5300b1c1d5402c7010300b1c0b2c104101618032805860072047280a5c0ddc029705f500a5c231c0297039300a5c32b40297030900a5c03540297072300a5c24940297023100a5c1e140297024700a5c074c0297035f024e404a6041609168017c364c005f0d2d0017c185c005f08bb0017c11bc005f05b70017c00a4005f041b0017c2acc005f0cad0017c1e4c005f002d0017c32a4005f0d830017c315c005f07e50017c0e4c005f03770017c0c24005f06d50017c258c005f02790017c0b5c005f0cab0017c101c005f04030017c1214005f002f0094c19240253053f0094c0c940253003b0094c1044025300550094c3164025308ed0094c026c0253040f0094c0e74025303d701c44026e013601298652804a60e5e012984b6804a60c1201298237804a60d9201298225804a61b02012980b6804a602de00ac802ac0e4c00ab0377002ac0c2400ab0041002ac01540253028b0094c1d0c025303cb0355402b6090a00ad818e802b60ffa00ad840981d9a00ab0393002ac0ddc00ab0cad002ac0e5400ab0041002ac0a2c00ab007f03554010606ee00418391801060bb208f2801dc0ddc00770cad001dc0c24007706d5001dc258c00770279001dc0b5c00770875001dc0ac400770df9001dc245c00770b41001dc071400770723001dc176400770df5001dc231c007704e3001dc2a5c1199002f8656800be0612002f836a800be12c6002f813c800be0392002f86bc800be0b8e002f86fc800be0aaa002f8391800be09d6002f85718240a005b04050016c1644005b08730016c1004005b00770016c1c64005b024f0016c072c0f35002986c9800a61a5a0029830b800a6117600298656800a6194a00298184800a6060e0029816b800a608de002982db800a60c1200298303800a6194e00298180800a6005a0029803b800a600f200298014800be056a002f81bc800be0db2002f82be800be091e002f84a1800be06b2002f81aa800be1952002f84cc800be195e002f8658800be084a002f8225800be0f72002f8383800be080a002f853d800be166a002f8650800be06fe002f81c8800be0802002f82c9800be0822002f818e800be09de002f824b800be0256002f80bd800be12da002f8049800be105e002f8169800be03c2002f817c800be0a16002f83d0800be0842002f8056800be029605668014c34b4005306170014c00b4005300790014c01dc00530d930014c22ec00530cad0014c09e400530ca50014c0c24005302d70014c11bc005305b70014c1824005307930014c00ec005309630014c0104005306c90014c1cbc005307810014c112c005300290017c232c005f05d70017c28b4005f09350017c0324005f02db0017c1044005f017b0017c25b4005f0b5b0017c0594005f01750017c0154005f01070017c043c005f002f064e4043e073a010f86568043e1196010f81848043e06ee010f83ef8043e118e010f85698043e00fe010f83c28043e0e46010f81178043e0da202468017c34b4005f06170017c181c005f0cab0017c101c005f042b0017c3204005f0c930017c15c4005f031d0017c167c005f082f0017c1e84005f002f0087c1f5c021f058f0087c0f840e25010780bd8041e03920107841b8041e0b52010782cf8041e01ee0b22802ac11bc00ab05b7002ac32b400ab00c9002ac104400ab06c9002ac1cbc00ab0ca5002ac24d400ab02db002ac34b400ab0617002ac05ec00ab0b5b002ac05dc00ab0175002ac28b400ab08cb002ac1e4c00ab05d7002ac0c0400ab0309002ac0c1c00ab0cab002ac136400ab0d07002ac0154020f04310083c3264020f0c9d0083c1004020f0dd10083c380c0e2500558237801560b6e00558207801561a5a0055830b8015602f60055830480156064e00558095801561b9e0055832283242005300410014c364c00530d2d0014c185c005308bb0014c32b4005303090014c00b4005300770014c01e40053003b0014c258c005307930014c0afc005303010014c09e4005302d70014c1f94005303770014c00a400ab0c97002ac0e2c00ab00550083c0e74020f01830083c0374020f00f30083c126c020f06cf0083c0f14093100f381ce803ce06ee00f381e5803ce11b200f38487803ce07a60492806ec0e2c01bb0377006ec32b401bb0309006ec035401bb0723006ec1c1401bb06d1006ec126401bb03c7012340356071600d583a18035610ba00d580e98035611b200d5812380356046a0784802ac34b400ab0617002ac00b400ab0077002ac00a400ab0c97002ac0afc00ab07e5002ac010400ab0d93002ac22ec00ab0cad002ac0c2400ab0079002ac00ec00ab0963002ac0c0400ab0279002ac11bc00ab05b7002ac103c00ab09ab002ac015401ab0c8d006ac01a401ab00d5006ec104401bb04d9006ec037401e701c70079c172401e708eb039140376195600dd803b80376085e00dd8200803760e2e00dd8652803760f0200dd865f803760b7a00dd815f80376199e00dd8381833c201ab0cab006ac34b401ab0617006ac01dc01ab042f006ac100401ab0717006ac0cb401ab0349006ac0afc01ab07e5006ac364c01ab08bb006ac1b2401ab0cad006ac0c2401ab0963006ac0c1c01ab0609006ac11bc01ab0875006ac082c01ab087d006ac34dc01ab0b99006ac0b2c01ab0ccf006ac333401ab062b006ac1d4c01ab06e5006ac04dc01ab0135006ac1f6401ab0ae7035a401a6195a0069813c801a61a5a006980e4801a619b60069843e8136200ab0793002ac09e400ab07f9002ac0724020d) (ReplayFast.packedGroup 3 0x2f86c9800be1a5a002f830b800be1176002f8656800be0f26002f8237800be0b6e002f8014800be0836002f813c800be0612002f8016800be1952002f836a800be12c6002f8017800ee1aba003b801d8025e0252009786b981c4200770ab3001dc1b5400770cad001dc0c2400770ca5001dc357400770b19001dc14fc00770d2d001dc360c007707e5001dc0e4c00770377001dc258c00770793001dc09e4007702d7001dc00ec012f0055004bc1c44012f072d004bc23b4012f039d01c4400be1a5a002f86c9800be0c2e002f845d800be08de002f82db800be0052002f820d800be1566002f8656800be0f26002f8016800be1952002f86c1800be0fca002f81bb800be199e002f8184800be0daa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x307001cc0c240073077f001cc1e04007306c9001cc042400730609001cc11bc00730179001cc051400730d81001cc2c7c0073047d001cc05b400730039004bc00f4012f0601004bc117c012f0753004bc04c4162d003b816b800ee1952003b8202800ee001e003b803c800ee0e22003b84918165a001f0cad0007c0c24001f000f001dc00641989) (ReplayFast.packedGroup 0 0x73031d001cc32940073072f001cc25b40073))))
def a7 : List (Nat × Nat) := [(7,0x65e0e283901c20c005802b413e010), (20,0x35883901c20c0056827c0f2031), (22,0x634070833c15c0ad04f82380e2031), (23,0x6b107203841800ae056827c108031), (28,0x6b132f955038a07f03e81c40d003e01d80dc05201d), (29,0x32f07141fc0f907203841800af056827c0e2031), (32,0x32f87141f20e406402ec1600ad0548260120084), (42,0x32f87141f20e406f03401760b605802b815a0a904c024011c084), (52,0x7141f80f807203841a80c005b827c132084), (77,0xd6265f0e281fc0fa07101d80e006e02f), (86,0xcbe1c509d04d80fe07d01d80e006e02f), (106,0xee07203781a00cf064831416e0b005682a411c084), (110,0x65f0e283e01e00ee07203781a00bc05b82c015a0a904c024011c084), (121,0x7e83bc1c80b705802b41520a7), (131,0x6b132f85e01fa0e106f034013e09903f81e40e2054), (135,0x32f87141fa0e406f03401600af05682a411c084), (148,0x7f83e41c80e106a033c16e09f), (165,0x65f0e283e41dc0e406f034016e0b005682a411c084), (176,0x9d02e80f403e01d80bc03a00b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf90098c32ac0263042f0098c1004026303490098c2244026309ff0098c379c02630d930098c22ec026304170098c104c026300010098c0bc4026305e70098c1be4026306090098c11bc02630c390098c36c4026309f50098c2164026301cd0098c1a340263077b0098c180402630a0d0098c0adc0d0501098696804260c2e010986f380426131a010986cc8042611220109802e804260816010986c980426117601098000804260bce01098237804260616010983048042619560109820380426089201098084804c6033e013180cd804c6034a013182cd804c6115e01318227804c61b620131807c810aa02130d930084c34b4021306170084c22ec0213046f0084c104c021300010084c0bc40213098d0084c21fc021304170084c18240213082d0084c0c2c021304490084c21bc02130de70084c3664021303490084c2244021303270084c0c04021309ff0084c01740213040b0084c1064021303950084c179c02130cab0084c101c021300970084c321c0213042b0084c041c021307170084c2164021309f50084c2dcc021301090098c330408fd0109845f8042611420109818b8042609f201098188810ca020f07250083c2244020f024f0083c11ec020f04190083c1054020f03b90083c34b4020f09dd0083c073c020f0db50083c0e34020f077b0083c2324020f017d0083c06cc020f029f0083c151c03ed0097807c8025e0bde009782278025e05a6009782a88166a00bb0d93002ec34b400bb0617002ec22ec00bb0417002ec104c00bb0001002ec0bc400bb05e7002ec11bc00bb05b7002ec32a400bb0405002ec100400bb0715002ec261400bb041b002ec0174012f0591004bc025c020f00170083c00a4020f0b370083c21fc1319009786968025e0c2e009780008025e08de009781858025e0c12009786548025e0b22009782248025e0b6e009782f38025e080a009782008025e130a0097820d8025e0e82009784ac8025e1bce009786c98025e11760097820b8025e0826009781788025e198a0097870f8025e1122009785248025e0bda009782cb8025e10fe009783098025e1482009783088025e0f860636802ec11bc00bb05b7002ec179c00bb0ca9002ec101400bb0401002ec261400bb041b002ec1c5400bb0741002ec256400bb0d2d002ec379c00bb0d93002ec185c00bb08bb002ec105c00bb0413002ec000400bb02f1002ec0b5400bb08ff002ec335c00bb089f002ec272400bb00f9002ec00a400bb098d002ec370400bb0349002ec366400bb0913002ec331c00bb0037002ec370c00bb0817002ec214c00bb01570529400a6082600298237800a60b6e0029820d800a6064e0029838a800a60e82002984ac800a60832002981ca800a61bce00298178800a607720029830b800a6082200298446800a6127600298095800a61b8e002981ee800a6121e00298610800a611620029818181472000305e70000c364c0003046f0000c16dc00030d2d0000c185c00030cab0000c101c00030e050000c0004005302d70014c22ec005303070014c0c2400530ca50014c32b4005302790014c00a400bb042d002ec166400bb0959002ec101400bb0ca9002ec1b6400bb06c9002ec1cbc00bb0781002ec1b5400bb077f002ec1e4c00bb0963002ec00bc00bb0c49002ec01dc00bb06e9002ec16f400bb0c3f002ec232c00bb0933002ec239400bb0b33002ec083400bb08e1002ec0174012f041b004bc36140e21005d8237801760b6e005d83c9801761196005d847280176041a005d82088017612da005d813c801761266005d85998017611c2005d816e801761b26005d8516801761936005d864a80176063a005d816d801760c12005d8696801760c2e005d8225801760b32005d8202801761952005d865580176080e005d82168017612b2005d86b380176064e005d80bd801760256005d83d5801761076005d80b68017602e2005d80ba801760b02005d805980176020e005d825e8017608be005d8055801760d8a0c468017c1b54005f0cad0017c0c24005f02d70017c37ec1b05002986c9800a61a5a0029830b800a6117600298656800a605ae00298237800a60b6e00298014800be0836002f8017801760db2005d865480176001e005d82028017600ee005d803c801760b22005d859a800ea005f046f0017c16dc005f00290017c106c005f0ab30017c364c005f0d2d0017c185c005f08bb0017c32b4005f02790017c3294005f03090017c0b5c005f06090017c32ac005f04070017c100c005f07930017c00bc00bb08cb002ec175c00bb0a2d002ec24d400bb00c9002ec0b6c00bb0411002ec042400bb003b002ec1b2400bb072f002ec1e0400bb06d5002ec360c00bb096d002ec258c00bb005d004bc248c012f0dff004bc2b74012f040f004bc1c44012f0649004bc1e14012f0d81004bc3354012f0c59004bc120c012f0325004bc2b4c012f016d004bc0ff4012f031d004bc1a9c012f013102c0401761b26005d8696801760c2e005d845d80176195a005d81848017608de005d82db801760052005d820d80176005e005d816b801760192005d801d801760daa005d84b1801760e5e005d8211801761566005d86c1801760f02005d820880176126a005d816d80176145a005d8465801760f26005d82eb8017604f2005d8652801761956005d82038017600ba0097803c8025e1aba009783888025e0e5a009782158025e19820097864e8025e19260097862f8025e1632009786f58025e063a0097838b8025e0e06009783918025e064a009785428025e04be009783eb8025e09c6009780478025e04ce0097829b8165200bb0d93002ec34b400bb0617002ec22ec00bb0ca5002ec1cbc00bb096d002ec1b5400bb0423002ec11bc00bb05b7002ec317400bb0cd5002ec316400bb0483002ec313c00bb031d002ec0174012f0039004bc103c012f03d7004bc0acc012f0deb004bc1c8c012f0c53004bc097c012f04e3004bc0bac012f0267004bc1654012f014d004bc00f4012f00a9004bc15a40a6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16386658058e02c6017180c2805c6030e0171861c805c613ea017185018167a02c70cab00b1c10bc02c7040100b1c065c02c7046f00b1c16dc02c705e700b1c000402c7013100b1c103c02c7005d00b1c0dec02c70d2d00b1c379c02c7014d00b1c30e402c70db100b1c27d402c70a0300b1c0dcc02c7059f00b1c086409a5014d820c80536072a014d81bd8053608f6014d820a8053606e2014d81c680536109604d28098c1064026303950098c0dec026304170098c0ee4026303dd0098c243c026308b10098c07ec026304950098c06940925010982f380426049e0109800080426131a010983a280426021201318665804c60262014d80e78053613ee014d80d28041a02630d2d0098c185c0263) (ReplayFast.packedGroup 2 0x2c7039500b1c05fc02c7018d00b1c1e1402c7059f00b1c078c02c70def00b1c154418a5010981808042600ba01098696804261bce010986c9804260c2e0109845d80426082e0109820980426000201098178804260bce01098237804260b6e0109809880426081e010984468042610fe010980848058e057a016383c58058e166e))))
def a8 : List (Nat × Nat) := [(0,0x3588390180060), (20,0x35897403880fe07c03c01ca0e10568278060011), (23,0x197c38a0e4070827c122031), (46,0x1ac4cbc1c406002b413c060), (75,0x34485c025c0e505e02b411808003c81c40dc03e01b80c005e029), (131,0xe203fc1ca0e1067830015c0ad04c824411c08c), (132,0x1ac43880cf06002b815a09e04881e40c0010), (152,0x3880fd072838415a091), (166,0x7101ca0ad04c8230110085), (177,0xcbe17007283001760ad054826412008c044821010007d03c81c4060010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa990012c005c004b00250013c009c028b059b00a2c167c028b071500a2c32e4028b070d00a2c2ec4028b046b00a2c0c64028b062b00a2c0394028b0aff00a2c0634028b046900a2c1b1409f500e5815f80396083200e581ca803961a5a00e5865580396080e00e5826880396085600e582f08039605a60d128035c017400d7040b0035c34b400d70de70035c364c00d706170035c22ec00d704170035c000400d702f10035c179c00d7046f0035c16dc00d7006b0072c167401cb01090072c315401cb0c570072c36dc01cb016b0072c0394028b041b00a2c23dc028b089500a2c156c082100e580b580396082600e581788039608de00e582db8039610fe00e585248039601ca07ac8084c18240213046f0084c0c2c021303b90084c0eec0213040b0084c1674021306230084c1064021303950084c0dec021302f10084c16dc0213061d0084c04c40213041b0084c103c02130d990084c2c240213087b0084c2f0c021302e30084c167c021302110084c067c021308d70084c27f4021304cd0084c1254021303a50084c0db4086d006b802e801ae1a5a006b86f3801ae1b26006b830b801ae1176006b820b801ae082a006b8000801ae0bce006b8237801ae0b6e006b8304801ae1956006b8203801ae0806006b803580426083601098546804260c3a010984c28042611ee0109844a8042605960109862a804260822010986d58042602120145816880516028a016383ab8058e170a0163846d8058e1b4e016386298058e1b4a016382cf8058e17aa016381268058e1202055480a2c0004028b028700a2c0f64028b05e700a2c23dc028b098500a2c1874028b0d2d00a2c379c028b0d9300a2c185c028b08bb00a2c1054028b09dd00a2c098c028b0daf00a2c236c028b084100a2c0924028b055500a2c0a6c12050109820b8042608de010982db804260bce010980358042608360109847b8042608220109844a80426028a0109830e8042619aa0109862a80426130a0109866880426151a01098696804261bce010986c9804260c2e0109845d8042611420109820a804260826010980008042605e2010983048042619560109820380426080601098627804260bd601098191804260212016383248058e0056016386118058e0d3a0c248084c364c02130d2d0084c185c021308bb0084c379c0213046f0084c16dc0213006b0084c106c0213061d0084c3154021305e70084c2614021308f70084c36ac021300010084c0c2c021306090084c3344021304490084c225402130c4f0084c1abc021302e30084c1344021303b90084c0eec021304d70084c2a34021302cb0084c14ec0213037b0084c1064021309dd0084c36bc021308db0084c1f74021308d70084c155402130ba50084c08e411f5006b84ff801ae00ba006b820c801ae072a006b8000801ae06f6006b8696801ae1bce006b86c9801ae0c2e006b845d801ae1142006b823d801ae082e006b820a801ae0826006b8178801ae0772006b82f3801ae08de006b82db801ae0616006b8304801ae1956006b8203801ae0806006b8180801ae064e006b8084801ae18aa006b838c801ae0bd2006b862b801ae07fe006b8224801ae02c6006b8208801ae111a006b837f801ae1b56006b8095801ae1a76006b860f801ae07ba006b8487801ae189e006b8361801ae1162006b8160801ae0606006b80fe801ae03f6006b85d3801ae092a006b80b2801ae02d6006b815d801ae105a006b8023801ae0c96006b85bf801ae16fa006b80e1801ae1b460c528023c2284008f04170023c1054008f04130023c00dc008f09d70023c1a74008f043d0023c011c00d7006b06124058e1a5a0163830b8058e0002016382378058e0616016383048058e18ae016382248058e19aa016382f48058e1bce016386c98058e11760163845f8058e11420163820b8058e0826016381788058e0bce016386558058e080e016382018058e0c0e016383878058e131a016381a48058e10fe016384168058e00360163800f8058e08fe0163822d8058e0306016382138058e12260163862e8058e0632016380bf8058e030e016380b1805f6157e017d80be8167a030f071900c3c0c9c030f0cab00c3c313c030f05eb00c3c03e4030f031b031f405fe1956017f8203805fe0806017f8303805fe0e1e017f82f4805fe1a5a017f830b805fe0002017f8178805fe1bce017f862b805fe131a017f80c1805fe084e017f80bf813420307034900c1c104c0307032700c1c0c04030708bf00c1c105c0307060900c1c00ac03070b7300c1c057c0307056f00c1c256c0307061100c1c04b40307005b034d405fe1b26017f8696805fe0c2e017f845d805fe08de017f8209805fe082e017f8304805fe0002017f8178805fe131a017f843f805fe105a017f800d805fe19aa017f800f805fe08b6017f8185805fe0892017f8584805fe05c6017f8392805fe0832017f81ca805fe08f6017f82f3805fe13ba017f80b1805fe03d2017f80be805fe0b3e017f8130805fe0512017f8690805fe0f7a017f85e2805fe06ce01fe80bec364c02fb0d2d00bec185c02fb08bb00bec11bc02fb041300bec105c02fb060900bec21fc02fb082d00bec0af402fb0de700bec366402fb034900bec0c0402fb041500bec03dc02fb0def00bec140c02fb0c5300bec03f402fb060100bec1e3402fb085300bec04b402fb005b00bec15ac02fb01d300bec05fc02fb01b100bec0b74093d016380008058e05e2016386968058e0c2e0163843f8058e1bce016386cc8058e08de016381858058e0c12016382248058e1b260163845d8058e08320163820b8058e082a016381dd8058e0bce016380b1805f602e2017d82cf805f61a3a017d857f805f6059e017d8629805f60c26017d84ad8113a02e302f100b8c34b402e3061700b8c21fc02e30de700b8c366402e3046f00b8c0c2c02e3060900b8c112402e3041900b8c0e5402e30d9300b8c22ec02e3041300b8c03dc02e30def00b8c140c02e30c5300b8c180402e3055100b8c0b4c0d15) (ReplayFast.packedGroup 3 0x2586c9800960c2e0025845d80096082e0025820980096000200258178800961956002581a480096004a002786208009e085e0027865f8009e0802002784e48009e1b82002784898009e187a0027801b8009e1b860027840b8009e10a6002780a78009e02a2002780ab8009e12aa0a668012c0004004b02f10012c34b4004b06170012c11bc004b05b70012c179c004b006b0012c2454004b041b0012c21fc004b086f0012c379c004b0d990012c0d24004b04130012c0c9c004b005d0012c102c004b037b0012c364c004b08bb0012c105c004b04150012c0eec004b030b0012c1824004b06070012c1814004b0cab0012c101c004b04030012c1124004b082d0012c2d3c004b0b090012c1754004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2bf0012c2454004b041b0012c0094004f040f0013c2634004f0a490013c0f74004f090f0013c22c4004f093b0013c00a4004f0da90013c07ec004f0dc50013c124c004f059b0013c1344004f064d0013c167c004f00c50013c03dc0a0100258237800960b6e002582f38009600d60025848a8009608360025815f8009613fe00258696800961bce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd2d0012c379c004b0d930012c185c004b08bb0012c105c004b02f10012c0ee4004b05e70012c11bc004b05b70012c1be4004b06090012c32ac004b09ff0012c01ac004b) (ReplayFast.packedGroup 0 0x4b005d0012c102c004b04190012c0e54004b00010012c0dec004b))))))
def a9 : List (Nat × Nat) := [(18,0x1ac43880c005702b413c060), (35,0xd621c408e02000fe07a03b01b80c803e01c00c005e01f00e805001e00c), (114,0xba25540e204b819a0c005702b41500a403a00bc028011), (132,0x1ac4cbe1c4072838419c0ad04882000e2030), (184,0x6b10e203941800ad04802300fa07902480f805e010), (193,0x1ac438808003e81e40e206401f00bc03e019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde7000fc185c003f08bb000fc006c003f0411000fc307c003f0c43000fc0004003f02f1000fc34c4003f0413000fc04ac003f088d000fc0c2c003f0609000fc1124003f0327000fc3114003f0741000fc22fc003f0419000fc105c003f0415000fc1be4003f0da1000fc36e4003f0c7b000fc0224003f0a47000fc2b2c003f0859000fc0b3c087d001b86968006e0c2e001b80008006e08de001b81858006e0c12001b86c98006e004a001b861f8006e0892001b82cc8006e080a001b86548006e0816001b82db8006e0bce001b86558006e080e001b82168006e130a001b820d8006e188a001b83a08006e12b2001b86f38006e1176001b84508006e08f6001b820b8006e082a001b82098006e05e2001b84c68006e0e4a001b81a48006e10fe001b80c18006e1612001b84168006e188e001b84e58006e05c6001b815e8006e0042001b800d8007e003e0057823f8015e039e005781c68015e0b3a0057822d8015e06320057850d8015e04ee0057815d8015e00520057863e8015e0f22005786958015e1432005780c88015e098e005785308015e0f0a005781568015e03a6005780d8807da005300df0014c37540053014f02b9400961a5a002586f3800961b260025830b8009611760025820c800960826002580008009605e2002581dc800960bce00258237800960b6e0025837c800960c120025865580096080e002581bd80096072a0025802e80096081600258012800a600ae0029848a800a6083600298035800a6082200298446800a60dfe0029849d800a610a2002980148058e1b52016380958058e07ba016384878058e1162016384618058e1b8a016385da8058e0606016381538058e01f2016383788058e0b36016383c68058e174e016381718058e018a0163805e8058e02d2016380ba8058e0b3e016382ce8058e0c76016381088058e1386016381148058e056e04c48035c11bc00d705b70035c179c00d700570035c245400d7041b0035c017400d7040b0035c364c00d70d2d0035c185c00d708bb0035c000400d703bb0035c0ee400d7030b0035c182400d7098d0035c01ac02c7059d00b1c188c02c700bd0584401ae131a006b8237801ae0b6e006b82f3801ae00ae006b848a801ae0836006b820c801ae004a006b80ee801ae0e6e006b802e801ae0816006b81ca801ae1a5a006b86f3801ae1b26006b830b801ae1176006b820a801ae0002006b80a9801ae1b7a006b838a801ae00d60dc080a9c0eec02a703b900a9c235c02a70bf700a9c29ac14d1006b814a801ae131a006b8237801ae0b6e006b82f3801ae122a006b820d801ae0832006b81ca801ae0002006b81dc801ae13ba006b8489801ae00d6015381248054e11ae015385fb8054e0f0e0a5e8035c0d2400d70d2d0035c379c00d70d930035c185c00d708bb0035c105c00d70dbd0035c166c00d707130035c040c1641005780128015e11fe0057802e8015e0816005786968015e1bce005786c98015e0c2e0057845d8015e0002005781788015e0bce005782378015e0b6e005783048015e18aa0057838c8015e00ae006b820d801ae11ee006b844a801ae1276006b86d5801ae00d6015382ce8054e0eea015386d68054e0b3e015382ef8314a00d70d930035c34b400d706170035c22ec00d70de70035c11bc00d700250035c23fc00d7089b0035c313c00d70c550035c1c6400d705e70035c16dc00d7005d0035c015c00d7041b0035c23dc00d70dab0035c182400d708950035c000400d702f10035c24ec00d706af0035c0b8c00d704190035c0e5400d7047b0035c105400d7038f0035c224c00d70a8d0035c0b2c00d709070035c0dec00d703bb0035c32ac00d704070035c100c00d7006b00a9c1d5c02a70baf00a9c236c02a7055500a9c09a402a701c100a9c150c0eb1006b86c9801ae1a5a006b830b801ae1176006b86f3801ae08de006b847f801ae1136006b8627801ae0c12006b844a801ae0002006b8178801ae0bce006b847b801ae1276006b8357801ae05c6006b81ec801ae0e32006b84ee801ae04c6006b8681801ae1b5e006b846d801ae0956006b813282ea200af0741002bc23fc00af0719002bc226c00af0c4f002bc106400af0395002bc34b400af0de7002bc364c00af0617002bc22ec00af0417002bc105400af0413002bc000400af02f1002bc0ee400af05e7002bc32ac00af0301002bc03e400af00570035c223400d706ff0035c24ec00d70da90035c0f7400d7090f0035c22c400d705030035c113c00d703030035c314c00d70ba70035c2dfc00d701690035c05bc00d701750035c317400d70aa30035c00dc11890057847f8015e1136005786278015e1a5a0057830b8015e01f2005783a08015e0bd20057820c8015e03ba005782058015e072a005786f38015e1b260057845d8015e082e005782098015e0002005781788015e0776005781dc8015e0bce005786558015e080e005782018015e0c0e005783878015e08de005781858015e0c12005784c68015e0e8a005786cc8015e028a005782138015e1226005780358015e18ba005782ce8015e006e005783118015e0eea005782f18015e1786005782978015e004e005782cf8015e05c6005782a88015e0c020057840b8015e0422005781308015e0f1a005780968015e00ae015382b58054e03020153816e81312028b0d9900a2c0d24028b00f900a2c1d04028b041300a2c0c8c028b041700a2c1be4028b060900a2c11bc028b002b00a2c1a34028b060100a2c1844028b0a0d00a2c253c028b015700a2c057c028b08a500a2c1b140da5006b814a801ae1a5a006b830b801ae1bce006b84c6801ae1b32006b81a4801ae0e82006b847f801ae1136006b8627801ae0832006b81ca801ae1b26006b845d801ae082e006b8000801ae0772006b82f3801ae13ba006b8489801ae18ba006b801b801ae004e006b86ea801ae18a6006b8124801ae11ae006b85fb801ae0f0e0a5e8013c03e4004f04150013c104c004f01530013c055c004f015f0013c294c1545) (ReplayFast.packedGroup 3 0x1f81cc8007e08de001f82db8007e0836001f861f8007e1bce001f830b8007e1176001f82088007e183e001f86218007e0002001f81ee8007e154e001f81608007e0826001f80958007e0dfe001f81858007e0c12001f82248007e064e001f82cc8007e080a001f86548007e188a001f83a08007e082e001f81788007e049e001f800f8008618fa00218138800860c9a002183d7800860b3e002181818008603fa002185d3800860a96002180b28008602d6002180ba8008618ea00218416800860ae20021815e80086008e00218623800860576002180e78286a003f0d93000fc0094003f046f000fc16dc003f05e7000fc32ac003f0407000fc10b4003f0985000fc106c003f0c3f000fc34b4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd2d000dc379c00370617000dc22ec00370001000dc0bc40037030b000dc182400370c3f000dc11240037001b000fc1044003f088d000fc34c4003f0c1f000fc310c003f001f0010c31fc0043087b0010c2f0c0043064d063d4007e0832001f86968007e0bce001f86c98007e1956001f82038007e004a001f82168007e130a001f800d8007e111a) (ReplayFast.packedGroup 1 0x370d93000dc009400370599000dc101400370ca9000dc102c0037046f000dc16dc003705e7000dc32ac00370407000dc10b400370985000dc106c0037))))
def a10 : List (Nat × Nat) := [(13,0x1ac43880c00570278122060), (18,0xd621c406002b413c060), (19,0x1ac438817d0b802000f207101f00c005201a), (20,0x10007d03a01c409a03c00f807402800c), (162,0x35887101f808003e81e40e206401800a403e019), (169,0x1fe0e5067833417c0bc05b82bc15a0aa)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25853f8009618720025822480096105a002582ea800960b72002582cf800960632002585458039200430d2d0010c379c00430d930010c185c004308bb0010c36f40043059b0010c25640043095f0010c1a4c0e2d000381808000e0832000381ca8000e0002000381bd8000e0036000383938000e1a5a000386f38000e1b260003830b8000e11760003820b8000e082a000382098000e05e2000381dc8000e0bce000382378000e0b6e000386558000e080e00038001800860e32002180128008611860021807c8008600ae0021820880086111a0021849d800860126002180108016e07ba005b84878016e089e005b85da8016e1162005b86298016e03fa005b80d08016e0f1a005b83cb8016e036a04ec802bc34b400af0617002bc364c00af0025002bc32ac00af0407002bc0c0400af0003002bc1c6400af08c3002bc03e400af0419002bc077400af0403002bc179c00af001b002bc246c00af0649002bc23d400af0845002bc317400af0413002bc0c9c00af0de7002bc228400af0417002bc105400af0001002bc0bc400af027b002bc263400af005b002bc314c00af0057002ec040c00bb0083002ec01ec0dcd005b820c8016e03ba005b81ca8016e082e005b820a8016e0826005b82a88016e0342005b83c68016e0f2e005b83fd8016e036a005b81658016e10ee005b85988016e0102005b81628016e026e0654802bc34b400af0617002bc379c00af0d99002bc0d2400af0d93002bc32ac00af0407002bc1c6400af08c3002bc331400af040b002bc22ec00af0419002bc105400af0413002bc2f0c00af0c53002bc316c00af0dd5002bc06ac00af0ac9002bc009c00af01f3002bc0b1410ed0025865580096080e00258201800960bce0025800d800961236002581808009600060025832480096198a0025820c80096072a002580008009606f60025847a800961a5a002586f3800961b260025830b8009611760025823d80096082e0025820a800960826002581dc8009608de002582db8009618ae002583e380096004a005782088015e111a0057837f8015e183e005781ee8015e121e005786278015e0d86005784588015e0606005780fd8015e174e0057824a8015e02ea005781ab8015e0ae20057829f8015e0b3e0057810a81112004b0d2d0012c185c004b00010012c11bc004b030b0012c1824004b03010012c000c004b0c570012c1124004b07c70012c32ac004b04070012c100c004b05e70012c006c004b091b0012c1924004b08f50012c3174004b0cc50012c1064004b03950012c0dec004b0de70012c364c004b08bb0012c2284004b04170012c1054004b04130012c0bc4004b03bb0012c09ec004b098d0012c3664004b087f0012c009400af0c53002bc011c00af0057002dc316c00b70775002dc167c00b70aff002dc1e3c00b701e3002dc06540aa1005781808015e0006005786968015e0c2e005782098015e082a0057820b8015e1142005786c98015e1176005786f38015e0bce0057800d8015e11ea0057862e8015e1956005782038015e08060057848d8015e0c92005783e38015e0002005782378015e0616005783048015e0892005786cc8015e05e20057843f8015e004a005786298015e1612005781718015e10de0057866a8015e198a0057820c8015e0776005785448015e0b3e0057807b8015e02e2005780678015e0882005782818015e0342005783008015e0ff2005780968015e00b6005782b58015e0596005782938015e014a068e8023c315c008f0d2d0023c1344008f0c4f0023c1784008f02d302364009606920025819380096089e002580818009612b60025803380096028e00258309800960c660025803e800960d8a043a8001c179c0007001b0001c23d4000702c90001c34b400070de70001c364c000706170001c22ec000704190001c1054000700010001c2934000701310001c04240007088d0001c000c004b027b0012c0ad41a11001b86968006e1bce001b86c98006e0c2e001b845d8006e0826001b80008006e05e2001b82f38006e08de001b82db8006e0c12001b86558006e080e001b80128006e085a001b86228006e12b2001b84c28006e0e82001b820d8006e064e001b800d8011e1892004780238015e1492005786e38015e1226005786108015e1b7e005786238015e0c360057842a8183a008f0d930023c32ac008f04070023c0094008f042d0023c179c008f001b0023c2724008f0c490023c11bc008f05b70023c2614008f041b0023c3114008f07410023c2564008f0d2d0023c379c008f06170023c22ec008f04170023c104c008f00010023c0bc4008f03490023c3704008f09130023c31d4008f00370023c370c008f08170023c214c008f014f0023c0544008f01570023c255414cd001f800b820b20037046f000dc16dc003705e7000dc364c00370cab000dc101c00370025000dc10b400370985000dc106c00370c45000dc1d0400370d2d000dc379c00370617000dc22ec00370419000dc105c00370415000dc104c00370001000dc0bc40037001b000fc25d4003f058d000fc03e4003f001f0023c1044008f088d0023c1bfc008f093b0023c0f74008f03990023c0084008f044f0023c140c008f0c7d0023c0be4008f08b10023c0c0c008f01fd0023c2e9c008f054b0023c05a4008f016f0023c05d4008f0c750023c2a8c008f00370462400860256002180b9800860232002180a18008610ae0aa2800fc364c003f0cab000fc101c003f0025000fc006c003f0975000fc1634003f0599000fc1014003f0ca9000fc102c003f046f000fc16dc003f05e7000fc10b4003f0985000fc106c003f0c45000fc1d04003f0d2d000fc379c003f0617000fc22ec003f0417000fc1054003f0001000fc0bc4003f098d000fc1d14003f0349000fc3664003f0145000fc311c003f09cb000fc073c003f0037000fc009c003f0dd5000fc15bc003f0c7d000fc1844003f0253000fc34a4003f0d2b000fc366c003f059f000fc2014003f059d000fc0a5414c1) (ReplayFast.packedGroup 3 0x25800d8009605920025848d800960006002584c68009611ea002587078009608160025801080096000200258178800961a5a0025830b8009610fe002586f3800961b32002581a4800961b260025845d80096082e002582098009608de00258185800960c1200258028800961872002580128015e0892005784168015e0b3a0057801182c2200a304190028c105c00a304130028c014400af0315002bc2cc400af0081002bc04dc00af015f002bc195400af0089032b40096131a002580008009606f6002582f38009600360025848d800961a5a002586f3800961b260025830b8009611760025820b800960826002581788009608de00258185800960c120025865580096080e00258201800960e2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd930011c185c004708bb0011c105c004704130011c0bc40047046f0011c0c2c004706090011c2634004703490011c36640047087f0011c383c0047040b0011c0084004700250011c32ec004707130011c30f400470c8b0011c11240047082d0011c2c24004705d50011c008c00af05b9002bc167c00af059d002bc0c5c00af0a8b0072400960bce) (ReplayFast.packedGroup 1 0x4700030011c00040047037b0011c179c0047001b0011c246c004708f50011c0b2400470d2d0011c379c0047))))
def a11 : List (Nat × Nat) := [(1,0x1ac43880c005681e40c0010), (13,0x6b10e2030013c060), (15,0x1d58e0612e038819007603701800bc03e011), (16,0x1ac4d121c4070833018009803e81e403c011), (17,0x35887101fe0c005702b40f2060), (35,0x25c0cd06002f015c0ad054029012006e01f00dc060010), (40,0x358871010007d03c8074032011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3000dc329400370001000dc0fd400370ca7000dc18240037046f000dc0c2c003703b9000dc0eec00370d2d000dc185c00370623000dc0fcc00370307000dc2d9400370173000dc045400370d93000dc1b5c00370ca9000dc101400370599000dc1004003705e7000dc32b400370309000dc0884003708db000dc0f0c003703c1000dc0efc00370847000dc0bc4003705b7000dc1c540037001b0011c103c0047039d0011c22c400470023002bc104400af0b5b002bc2d5c00af0099002bc164400af0ca1002bc07bc0fd9002381278008e1952002382028008e0802002381578008e054a0023850f8008e1aae002384cb8008e19420023838b8008e0e260023817581f9a00370001000dc000c003706d7000dc32a400370405000dc100400370715000dc3294003703f5000dc329c00370609000dc11bc0037030b000dc0ee4003703bb000dc34b400370617000dc188c003703f3000dc0c1c00370b65000dc057400370143000dc05cc00370115000dc0c2400370221000dc211c003702f1000dc16dc00370023000dc32c400370b57000dc006c0821002380018008e1b26002380008008e0dae002386548008e080a002382cc8008e13e6002382008008e0612002381e18008e077e002386568008e0bce002386968008e0c2e002380f78008e147e002383f68008e115e002386508008e1b960716800dc329c00370001000dc000c00370847000dc3294003706d7000dc32a400370405000dc100400370715000dc1ae400370cc9000dc0c1c00370309000dc088c00370779000dc0fd400370609000dc11bc0037030b000dc0ee4003703bb000dc34b400370617000dc188c003703f3000dc2d940037015d000dc050c00370125000dc047400370d93000dc1664003709f3000dc256400370221000dc0bc4003709ad000dc164c00370007000dc32840037037d000dc080c00370a21000dc32bc003700f9000dc0cac00370adf000dc1b94003705b5000dc163c00370acf000dc1c5c0037098b000dc312c003700b7000dc02a4003707eb000dc02cc0037034303084001e194a0007804a82a4a000700010001c179c00070d930001c11bc000705b70001c34b4000706170001c1be4000706090001c32ac000704070001c104c000704170001c1064000708bb0001c379c0007001b0001c23d40007091b0001c000c000f042d0003c31d4000f0c470003c2564000f09850003c0c54000f041b0003c008c000f0c490003c2724000f00510003c103c000f098d0003c2924000f03990003c024c000f012b0003c1b6c000f0c7b0003c0094000f0c7d0003c09c4000f064d0003c1ebc000f058d0003c0c0c000f00f90003c001c00af0ba7002bc1ccc00af0169031d400960182002586e28009600260025808a800960222002583eb800960b9e04f08011c179c00470d930011c32ac004704070011c000c0047042d0011c26140047001b0011c34b4004706170011c22ec0047046f0011c16dc004700230012c1044004b088d0012c029c0171002383048008e08de002381858008e0002002381dc8008e0776002386968008e0c2e002386c98008e00060023800d8008e0bce002385268008e18fe002383118008e0396002382cc8008e080a002386548008e0816002382db8008e1956002382038008e085a002384c28008e0836002386f38008e11760023820c8008e082a002381788008e0806002383038008e0e1e0023813d8008e131a002386848008e1b320023843f8008e0eea002385848008e06a60023815a8008e17860023863d8008e05c6002383cf8008e043e002380cc8008e1862002382578008e010a002380d3830fa0007001b0001c364c00070d2d0001c185c000708bb0001c1064000704150001c179c0007046f0001c16dc000700030011c106c00470a8d0011c1874004708f70011c2454004708950011c0b2c00470cd50011c1044004700230012c316c004b02790012c1fe4004b009f0012c2854004b02bd0012c06ac004b00af062b4008e1a5a002382378008e0b6e002382f38008e00060023820d8008e11ee002382088008e0c2e002380008008e05e20023849d8008e112a002382a98008e122a0023830e8008e198a002386f38008e1b260023845d8008e0c12002383ba8008e1b5a002382cf8008e0bbe0c528010c1054004301770010c055416910003820c8000e072a000380008000e06f6000382f38000e00360003848d8000e0e4e000386968000e1bce000386c98000e0c2e0003845d8000e082e0003820a8000e0826000381dc8000e08de000382db8000e0df2000383048000e0602000380018008600460021844d8008600420025820880096111a0025837f800960126002580958009607ba0025848780096176a00258458800960606002580fe80096174e002580b48009602e6002580ba800961b8a002580128015e17ee005783c68015e0f2e005780da813b2004b0c630012c31dc004b00f90012c001c0c750021820c800860046002180ee800860006002181ca800860bce0021800d8008612360021847a800860e4e00218164800861b2600218696800860c2e0021845d80086082a00218000800860776002181dc8008608de00218185800860c12002184c6800861c1e00218205800860042002580a9800960b3a0025831180096017a0b088011c000c004702bf0011c0c04004704190011c0e54004700010011c0dec004705e70011c006c0047091b0011c23d400470d2d0011c379c00470d930011c185c004708bb0011c11ec004704170011c1054004704130011c0bc4004703b90011c11bc004705b70011c1be4004706090011c008c004b04110012c2234004b06ff0012c24ec004b00930012c0f74004b090f0012c22c4004b03030012c07ec004b0ba70012c124c004b04950012c05cc004b04d10012c3714004b038b0012c1b0c004b03570012c14fc004b03a10012c09bc004b07090012c0ec4004b09810012c10d4004b04450012c0bd4004b07db0012c1404004b078d0012c03141895) (ReplayFast.packedGroup 3 0x57838a8015e19fa005786c58015e000e0057816d8015e14ee0057814a8164200370301000dc000c00370cad000dc179c0037024f000dc364c00370001000dc1b5c00370ca9000dc101400370599000dc18240037046f000dc0c2c003703b9000dc0eec00370d2d000dc185c00370ca5000dc188c00370307000dc0c2400370223000dc088400370ca7000dc211c003703f5000dc0fcc003702f1000dc16dc00370b65000dc05cc00370119000dc050c0037015d000dc006c00af01cb002bc382c00af0d69002bc32bc00af0ca1002bc35ac00af0411002bc21f400af0593002bc23b400af07bb002bc184400af0023002bc103c00af039d002bc2e3c00af0a1f002bc1374144d002381a4815ba0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57836b8015e1952005782028015e0b32005781ce8015e132e005781758015e137a005781528015e1942005781838015e0442005786538015e108e005782118015e0546005782ca8015e007a005782008015e0e2e0057818a8015e065e0057827a8015e00e2005780258015e12b2005782f38015e195a0057846d8015e0446005786648015e194a) (ReplayFast.packedGroup 0 0x5780018015e0612005780008015e0782005781dc8015e1b26))))
def a12 : List (Nat × Nat) := [(1,0x3588710180060), (3,0x65d2aa071425c0e501d80c005e01f), (13,0x1ac418009104001e40c0030), (16,0x35887102fa08003f81c40c802f), (17,0x5f010007d03c81c40d603b), (18,0x1d58e0655404001fc0f207203881340760300100074032011), (43,0x1ac42000ff07e830013c09803000c004001d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x401002dc1c5400b7001b002dc0b5c00b70d93002dc166400b709f3002dc256400b70307002dc0c2400b70221002dc329c00b70847002dc332400b70ca5002dc0bc400b705e7002dc11bc00b705b7002dc34b400b70617002dc015c00b70411002dc016c00bb0873002ec37dc00bb02d1002ec33d400bb0d6503894016e08de005b82db8016e00ae005b82088016e0036005b816b8016e0006005b86c98016e0002005b836b8016e1952005b82028016e0b32005b84f98016e0802005b84ac8016e0612005b81e18016e060e005b81108016e077e005b86538016e108e005b86648016e194a005b81788016e147e005b83f68016e19ea005b804c8328200af0001002bc000c00af06d7002bc32a400af0405002bc100400af05e7002bc32b400af0d93002bc166400af001b002bc0b5c00af08af002bc1c5c00af0307002bc0c2400af0223002bc1e2c00af03c3002bc0efc00af03bb002bc11bc00af05b7002bc34b400af0617002bc21d400af005b002bc21cc00af0057002ec106c00bb02b1002ec28c41599005b86548016e080a005b82cc8016e195a005b86528016e147e005b83f68016e1b16005b81048016e0ebe005b81fb8016e03be0990802bc0b5c00af09f3002bc1b5c00af0ca9002bc2da410e5001b80018006e195a001b81838006e0002001b81848006e0446001b83c58006e0bce001b81278006e1b26001b836b8006e1952001b82028006e0b32001b81108006e11b6001b81fa8006e07e6001b82378006e0b6e001b800d8015e08360057802b8016e060a005b84d98016e00b6005d80e5801761c16005d8559801760e8e005d82aa80176119a005d812b80176076e005d8251801760eaa005d84a3820d200b70001002dc000c00b706d7002dc32a400b70405002dc100400b7046f002dc16dc00b7001b002dc106c00b705e7002dc0c2400b70057002dc0c1400b709b3002dc1c5c00b70cad002dc093c00b70d93002dc166400b709f3002dc0c1c00b70221002dc236c00b70609002dc0c2c00b703b9002dc0eec00b70d2d002dc185c00b70ca5002dc188c00b703c3002dc0f0400b703bf002dc329c00b70847002dc0bc400b70715002dc1ae400b7005b002ec104400bb0179002ec356c00bb040f002ec0e7400bb0d71002ec2b0c00bb0997002ec37a400bb03b5002ec07bc00bb07ed02a04016e194e005b80008016e0006005b84238016e194a005b836b8016e1952005b82028016e0802005b838a8016e0d72005b86648016e060e005b81848016e0446005b83bc8016e08de005b82db8016e0036005b820d8016e0bce005b802b8016e060a005b84d98016e0e2e005b86c98016e0b32005b84f98016e0c12005b81858016e0772005b81dd8016e1a5a005b830b8016e0c46005b81108016e07ea005b81f98016e195a005b81788016e1ab2005b85188016e0e26005b82c98016e1b16005b86bf8016e1962005b84d68016e00e6073e802bc11bc00af05b7002bc006c00af041b002bc000c00af0cad002bc0c1c00af0001002bc0c2400af0223002bc1e2c00af05e7002bc093c00af06d7002bc32a400af0405002bc100400af0959002bc364c00af0599002bc088400af08db002bc182400af030b002bc0ee400af03bb002bc34b400af0617002bc329400af0623002bc332400af03f5002bc0fcc00af02f1002bc329c00af0057002dc072c00b70e0b002dc2acc00b70967002dc28e400b70555002dc32bc00b708e9002dc35b400b704b9002dc0ecc00b703b7002dc0b6c00b70173002dc046400b7011d002dc047c00b704a3002dc1d5400b70b67002dc284400b70593002dc2db400b70411002dc1bbc0b21005782378015e0b6e0057800d8015e0836005780018015e195a005782f38015e049e005786c98015e00020057836b8015e1952005782028015e0b32005784f98015e0802005781838015e0612005781108015e11b6005783048015e0616005781dc8015e0776005786968015e0c2e005786528015e0c46005781118015e077e005786538015e108e005786648015e0ef20057838a8015e0d720057802b8016e0822005b802d80176081e005d86b8801761562005d86f0801761586005d86fe801760606005d85128017602ce0508802dc11bc00b705b7002dc015c00b70411002dc000400b70003002dc1b5c00b70ca9002dc101400b70401002dc1c5400b70d93002dc166400b70609002dc0c2c00b703b9002dc0eec00b70d2d002dc185c00b70ca5002dc188c00b70309002dc0f0c00b703bf002dc0fd400b703f3002dc0bc400b70ca7002dc35b400b70173002dc2d9c00b7055b002dc027400b70ca1002dc164400b701ef03f64015e194e005780008015e0006005784238015e194a0057836b8015e1952005782028015e08020057838a8015e0d72005786648015e060e005781848015e0446005783bc8015e08de005782db8015e00360057820d8015e1b26005782cc8015e13e6005781de8015e0442005781f98015e195a005781788015e0bce005786968015e0c2e005783048015e0562005786b78015e1ab2005785188015e1366005782078015e0e26005782c98015e0e2e005786b68015e0056005781928015e062a005786c58015e02260057808b8015e0a66005786bf8015e0e7e0c84800dc000c00370cad000dc0c1c00370001000dc0c2400370223000dc1e2c003705e7000dc093c00370d93000dc1b5c00370ca9000dc101400370599000dc27cc00370401000dc256400370221000dc236c00370ca7000dc211c00370423000dc0f0400370cc9000dc0fd4003703f3000dc0ee40037046f000dc16dc00370d2d000dc185c00370301000dc006c00af0305002bc26ac00af017b002bc355400af09a9002bc26f400af039d002bc104400af0713002bc1c5c00af02a3002bc265c00af02a5002bc0c5400af08c9002bc165400af02eb002bc328400af003d002bc0cbc00af04f5002bc011400af0057002dc072c00b70e0b002dc1e9c00b7087d002dc32bc00b702b9002dc2d740b25) (ReplayFast.packedGroup 3 0x497001ac0b4c006b0369001ac0aec006b019b001ac107c006b0713001ac00d400bb005d0033c1fb400cf0ca10033c122c00cf004b0033c157c00cf0d870033c02ac0b69005d86c9801760002005d8001801760dae005d865480176080a005d82cc801760036005d816b801760612005d81e180176077e005d8237801760b6e005d802d80176081e005d81ce80176092e005d82f3801760782005d8458801760802005d838a80176195a005d8457801760e2e005d84f98017607ea005d81f980176194a005d8696801760c2e005d8439801761962005d84358017610be005d856280176054a005d81c9801760b26005d8208801761056041a802dc000400b70003002dc1b5c00b70ca9002dc101400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x405001ac1004006b05e7001ac32b4006b0d93001ac1664006b001b001ac0b5c006b08af001ac1c5c006b09f3001ac2564006b0309001ac0f0c006b0307001ac088c006b03bf001ac329c006b0847001ac3324006b0ca5001ac0eec006b03b9001ac11bc006b05b7001ac1de4006b0715001ac1ae4006b005b001ac103c006b039d001ac225c006b) (ReplayFast.packedGroup 0 0x6b0001001ac000c006b06d7001ac32a4006b))))
def a13 : List (Nat × Nat) := [(13,0x6b106002440c0030), (26,0xd620c004f0244100060), (43,0x1ac41fe0c004881f40c001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358518800d61366003582c9800d60e2e00358427800d619f20d228004c329c001300010004c000c001308470004c3294001306d70004c32a4001304050004c1004001307150004c1ae40013001b0004c331400130d930004c1664001303070004c0c24001302210004c108c001306090004c11bc0013030b0004c0ee4001303bb0004c34b4001306170004c188c001303c10004c0efc001305e70004c16dc00130009001ac103c006b039d001ac22c4006b0303001ac00d4007f003f0027c1044009f004f002bc328400af0541002bc026400af0267002bc142400af0997002bc05cc00af0d5d05d94013e08de004f82db8013e1a5a004f830b8013e0bce004f80008013e0006004f81838013e0612004f81108013e194e004f84238013e0846004f80048013e081e004f86c98013e0dae004f86548013e080a004f82cc8013e073a004f801a8013e007e004f82088013e05aa004f81df8013e0782004f84588013e0606004f86528013e0802004f838a8013e0d72004f800d8013e198a004f842d8013e12b2004f83048013e0616004f81dc8013e0776004f83118013e0446004f86648013e07ea004f81f98013e054e004f82e58013e1192004f80278015e0e26005786f08015e1766005780b98015e1b22005782848015e109e005785ca82652009f0ca70027c0004009f00030027c211c009f0ca50027c1ae4009f0cc90027c1b5c009f0ca90027c1014009f04010027c2564009f001b0027c3314009f05bd0027c34b4009f085b0027c1824009f046f0027c0c2c009f03b90027c0eec009f06170027c188c009f03070027c0c24009f02230027c0fd4009f03f30027c0bc4009f05e70027c0134009f0b710027c3644009f00490027c2ecc009f04770027c358c009f0d5d0027c283c18d1003f8184800fe077e003f81e0800fe1162003f8181800fe0dae003f8654800fe080a003f8200800fe0e2a003f8656800fe060e003f8110800fe11b6003f81de800fe0446003f8652800fe194e003f86b7800fe0a92003f8157800fe054a003f814a800fe1506003f85d9800fe0b2a003f84db800fe1942003f82c9800fe19ca003f8090800fe12d2003f8389800fe065e003f818e8022a006b046f001ac16dc006b0009001ac103c006b0ca7001ac0004006b0003001ac211c006b0ca5001ac1b5c006b0ca9001ac1014006b0401001ac1c54006b06b9001ac006c006b0cc5001ac2564006b0609001ac0c2c006b03b9001ac0eec006b0d2d001ac185c006b0623001ac0c24006b03bd001ac0c1c006b0223001ac0884006b03bf001ac3324006b03f5001ac0fcc006b05e7001ac32c4006b0035001fc2ecc007f0d5d001fc3784007f0d6f001fc26cc007f0703001fc1044007f0717001fc02741a45000986538002600020009800180026108e00098652800260dae0009865480026080a00098200800260e2a0009835c800261992000984ac80026003600098662800260b7a000986968002610b6000986c9800260b32000983048002608de00098185800260772000981dd800260c2e00098311800260612000981e180026060e0009811180026077e000981fa8002607e600098178800260bce000982db800260c0a000986b680026022e00098088800260246000980a1800261b220009816580026109e0009802680026009e00098389800260736000986af800260836000981a480026006a000985da800260576000980c9800260a1a000983c280026083e0009855c80026195e0009807c80026065600098004800fe0c8e003f8625800fe0156003f8081800fe01a2050e801ac364c006b0001001ac000c006b06d7001ac32a4006b0405001ac1664006b0401001ac006c006b0cc5001ac1c54006b0ca5001ac1824006b046f001ac0c2c006b03b9001ac0eec006b0d2d001ac185c006b0623001ac2564006b0cc9001ac0c1c006b0309001ac088c006b03f5001ac0fcc006b0ca7001ac216c006b0847001ac1ae4006b0d91001ac0134006b0713001ac0e6c006b084f001ac0dbc006b011d001ac16f4006b03c3001ac0f04006b02f1001ac32c4006b09af001ac26b4006b0007001ac0e24006b0593001ac0df41941001b86c98006e0002001b80018006e0dae001b86548006e080a001b82cc8006e0bce001b86568006e060e001b81848006e0442001b846d8006e0786001b81118006e077e001b81f98006e1a5a001b830b8006e049e001b83c58006e00360035816b800d6115e0035801a800fe060a003f801f8015e0396005787058015e005a0057852d8015e0f46005782568015e09ca005783f68015e128e005780c78015e134e04a2801fc00d4007f0305001fc006c007f02d7001fc0004007f0003001fc1b5c007f0ca9001fc1014007f0401001fc2564007f0d93001fc1664007f0309001fc0f0c007f0307001fc088c007f03c1001fc0efc007f0ca7001fc211c007f0cc9001fc3294007f03bb001fc0ee4007f05e7001fc11bc007f05b7001fc1de4007f0715001fc1ae4007f0057001fc103c007f039d001fc22c4007f0897001fc125c007f0749001fc0c0c007f02d3001fc0da4007f02bb001fc0bac007f08cf001fc107c007f05a3001fc00fc00b700ab034c4015e006a005782378015e0b6e005786968015e0c2e005780bc8015e00ae0410801ac0004006b0003001ac1b5c006b0ca9001ac1014006b0401001ac179c006b0cad001ac364c006b0599001ac006c006b02d7001ac22bc006b0717001ac0c1c006b0309001ac088c006b078b001ac093c006b09f3001ac0884006b08db001ac1824006b046f001ac0c2c006b03b9001ac0eec006b0d2d001ac185c006b0ca5001ac188c006b03c3001ac0efc006b0ca7001ac211c006b03f3001ac0bc4006b05b7001ac00d400b701cb002dc382c00b7002d002dc1e8c00b704ad002dc28fc00b707ed002dc2b8400b70947002dc11d400b702bb002dc0c5400b70ca1002dc104400b704a3002dc2bc400b7032f002dc25b400b70093002dc0b1400b70783002dc059409ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x423001ac088c006b03c1001ac0efc006b03f5001ac0fcc006b046f001ac16dc006b0cb1001ac00d4007f039d001fc26dc007f0749001fc1c4c007f0267001fc233c007f004d001fc2dc4007f0595001fc0124007f006d001fc25a4007f0d89001fc1f34007f0007001fc19a4007f02db001fc164c007f0ca1001fc1044007f029f0440400d6000600358000800d607e6003581fa800d6196200358004800d6060a00358653800d6108e00358652800d60dae00358654800d6080a00358200800d60e2a0035835c800d6003600358662800d612b200358304800d608de00358185800d60772003581dd800d61a5a0035830b800d60c4600358664800d60612003582f3800d60b6e003584d5800d61a0a) (ReplayFast.packedGroup 2 0x6b0009001ac0c14006b0ca7001ac0004006b0003001ac211c006b0ca5001ac1b5c006b0ca9001ac1014006b0401001ac1c54006b06b9001ac3324006b0959001ac006c006b0cc5001ac16f4006b0d93001ac1664006b05e7001ac32b4006b0307001ac0c24006b0221001ac236c006b))))
def a14 : List (Nat × Nat) := [(4,0xd620c004f02000c0030), (13,0x3588300122060), (26,0xd620c005702780c0030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca9001ac0c1c006b0309001ac088c006b0221001ac329c006b0847001ac32b4006b0ca5001ac0bc4006b05e7001ac11bc006b05b7001ac34b4006b0617001ac0124006b0591001ac00d4009b04110026c0134009f0ab30027c071c009f05c30027c106c009f0bb30027c3284009f017306b5401360002004d8001801360dae004d8654801360092004d82c880136194a004d866480136080a004d82008013612b2004d800d80136198a004d82de80136194e004d86968013610b6004d86c9801360b32004d8184801360786004d8183801360446004d81df8013607ea004d81f98013605e2004d81dd801360772004d8237801360b6e004d830b801360c12004d838980136009a004f82078013e073a004f85da8013e08ca004f815c8013e06d2004f844b8013e03da004f86578013e0bca004f836e8013e0222004f85d18013e08ee004f807d8312a009b00030026c3294009b0ca70026c0004009b08470026c11bc009b05b70026c00d4009b04110026c25b4009b00090026c34b4009b06d70026c006c009b0cc50026c216c009b0ca90026c1014009b04010026c2564009b05e70026c32b4009b03070026c0c24009b02210026c236c009b06090026c0c2c009b03b90026c0eec009b06170026c188c009b02230026c3324009b03f50026c0fcc009b02f10026c35b4009b01730026c3644009b0b3f0026c0b6c1ae900358000800d600060035836b800d6195200358024800d60b2200358004800d6194e00358652800d61a5a0035800d800d6198a0035842d800d6080a00358200800d6060e00358184800d6044600358110800d6195a003582f3800d6041a0035853e800d6006a004d8088801361c2e004d80e38237a009300090024c0004009300030024c1b5c0093001b0024c3314009303090024c0f0c009303070024c088c009302210024c0efc00930cc90024c0fd4009303f30024c3294009302f10024c179c0093046f0024c16dc00930d2d0024c185c009306090024c329c0093003f0024c35b400930bb30024c00d40093040f0024c357400930de10024c26cc0093053f0085400fe0012003f8001800fe194a003f8000800fe1992003f836b800fe1952003f8202800fe0802003f84ac800fe0036003f8662800fe0b7a003f8653800fe1a5a003f842d800fe0c12003f8237800fe0616003f81dc800fe0776003f830b800fe0c46003f8183800fe0612003f8111800fe0442003f8656800fe0bce003f8088800fe023a003f868d800fe1af2003f870b800fe038e08de801ac0004006b0003001ac1b5c006b001b001ac3314006b0ca5001ac0bc4006b05e7001ac11bc006b05b7001ac34b4006b0617001ac1824006b0ca7001ac35b4006b0bb3001ac103c006b0d5d056040026000200098001800260dae0009800d80026198a0009865480026080a00098200800260612000981e080026077e0009865680026194a000982f3800261b2600098237800260b6e00098696800260c2e0009838a8002600120035816b800d600ee0035803c800d60b22003582cb800d60b96003584f4800d6006a003f8182800fe007e00498682801261742004984db801261b160712801fc00d4007f0305001fc0004007f0003001fc1b5c007f0ca9001fc0c24007f03bf001fc364c007f0d2d001fc185c007f001b001fc3314007f0009001fc01dc007f0079001fc172c007f0405001fc1004007f0715001fc1644007f02d7001fc165c007f09e9001fc3394007f0ca7001fc211c007f0ca5001fc1ae4007f0599001fc179c007f0cad001fc0c1c007f0221001fc236c007f0223001fc0f04007f046f001fc16dc007f0875001fc00fc009309ab0024c2bb4009309b7066e400d6000200358001800d60dae00358654800d61a5a0035830b800d6003600358662800d600120035803b800d60b2200358184800d605ae00358202800d600f2003582cb800d613d2003582c9800d60802003584ac800d6199200358652800d6077e003586c9800d60b9600358650800d6194e00358423800d60e2a0035835c800d60b320035801a8012616f2004980b38012619ca004982f380126195a004981838012604420049846d801260c1200498237801260616004981dc80126077600498311801260446004981e08012607ea004981f98012605e2004982db8012616aa004982088012610ea0049801f8012608360049866f80126081e0049857680126055e004984db83372007f0cc5001fc3574007d0035836b800d6195200358202800d608020035838a800d6198a00358427800d6009a003581c8800d60e26003581cd8217a00130ca70004c0004001300030004c211c00130ca50004c1b5c00130ca90004c1014001304010004c1c54001306b90004c006c00130cc50004c256400130d930004c1664001303090004c0f0c001303070004c088c001303c10004c0efc00130cc90004c0fd4001305e70004c11bc001305b70004c34b4001306170004c0024006b0305001ac00d4009300490027c1044009f0d050027c05ec009f039d0027c26dc009f041b0027c1d24009f0bb50027c1c4c009f09b30027c233c009f04650027c1c5c009f071b0027c283c009f02b90027c0c54009f02d90027c265416950049801a8012600120049818280126194e004980008012600060049842380126194a0049836b801261952004982028012608020049838a801260d72004986648012612b20049800d80126198a004982de801261b26004982cc801260bce0049865680126060e004981848012604420049846d80126078600498111801260782004981df8012608de004982db801261a5a0049830b80126052a0049801f801261356004981ce80126136e00498541801261542004983a480126176a004983898012619ca004986508012605d60049815d80126009a081c801fc0a54007f0ca9001fc1014007f0401001fc1c54007f0cc5001fc236c007f0d7f001fc28c4007f09b3001fc164c007f0ce5001fc1c5c007f084f001fc3374007f0b47001fc2f740b2d) (ReplayFast.packedGroup 3 0x438021813d2009b0ca70026c3294009b0d2d0026c216c009b03070026c0c24009b02230026c0884009b0cad0026c35e4009b0ab70026c346c009b02b70026c01b40db9004980008012600060049836b801261952004982028012608020049838980126006a0049818280126194e00498652801261a5a0049800d80126198a0049842d8012612b2004983048012608de00498185801260772004981dd801260c2e004983118012607ea004981f980126061200498183801260bce004982db80126081e004984d5801260ce600498518801261366004982c9801260e2e00498381801261c2e0049819280126062a004983498012600660049829a8312a006b0009001ac0004006b0003001ac1b5c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4386c98010e0b32004381838010e0612004381108010e108e004382118010e0c12004382378010e0616004381dc8010e07760043830b8010e0c46004381e08010e0bce004380248010e073a004382a48010e1542004383a48010e1192004382ca8010e1942004381758010e007a004381978010e009a0043838b8010e0e060043870b8010e062a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f8202800fe0802003f8389800fe007e0043801a8010e060a004380048010e194a004386648010e12b20043800d8010e198a004382de8010e194e004386968010e10b6) (ReplayFast.packedGroup 0 0x3f8000800fe0006003f836b800fe1952))))))
def a15 : List (Nat × Nat) := [(4,0x358830013c060), (26,0x6b106002000c0030), (31,0x1ac41fe0c004e018006002f), (36,0x35885c01fe0fc06002700c0030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcd0019c049c17ad000981bc8002603420009820c80026072a0009820080026085e000982098002608de000982db800260c1200098203800260c3a000984488002600120033820d800ce0856003382f5800ce05c600338061800ce064e003386cc800ce18360033859c800ce01f2003382bb800ce0b3e00338281800ce084a00338109802320063001b0018c1004006304050018c32a400630cab0018c10bc00630d930018c101c0063042d0018c000c006307250018c27fc00630d2d0018c379c006306170018c22ec006304190018c105c006300010018c11bc006305b70018c329c006304090018c10340063002d0018c302c00630c550018c317400630cd50018c036c006300370018c347c0063041b0018c00c4006708c70019c193c00670c5b0019c02ec006700e10019c28ac006700eb01f5400c6082e0031801b800c608f60031820a800c6082600318304800c608de00318179800c61656003180a7800c602a2003186a6800c6100600318161800c600620033818c800ce0b9a03fc8016c1064005b03950016c1004005b042f0016c104c005b046f0016c16dc005b06090016c101c005b061d0016c067c005b08910016c0024005b041b0016c10ac005b05eb0016c0b8c005b00c30016c02ec005b03270016c3664005b0c1b0016c2ce4005b0aeb0016c03e4005b05770016c167c005b0d950016c0b34005b05030016c1094005b020f00464006e13fe001b86968006e1bce001b86c98006e0c2e001b845d8006e082e001b80008006e08de001b82db8006e194e001b82048006e081a001b84ac8006e0e32001b838a8006e0e26001b830e8006e006e001b820d8006e1b32001b868f8006e187e001b86658006e004e09e08001c27fc00070d2d0001c379c00070d930001c185c000708bb0001c105c000704130001c000400070cab0001c101c00070003000dc10040037042d000dc10140037042f000dc32a40037040b000dc166c003700bf000dc035c00370103000dc002400370c0b000dc315400370c5d000dc1a1c00370037000dc183400370961000dc229c00370aad000dc05240b69000982098002608de000982db800260c120009830e8002611220009820d800260856000985848002618360b388001c34b400070de70001c00040007046f0001c16dc000706170001c329c000704090001c1034000709590001c1c64000707150001c27c4000707130001c18740007041b0001c30b400070d1f0001c25840007076d0633400061b2600018237800060b6e00018696800060c2e00018653800060bce000180008000e0776000381788000e00060009818380026061200098656800260dae0009842380026077e000981e0800260442000981118002607860009865480026080a000982cc80026003600098662800260012002d83c9800b60066002d816b800b600f2002d8016800d60fda003582cb800d6152a00358650800d613d200358208800d60b2600358027800d61566003580e3800d6073600358021800d60836003586b5800d610be00358095800d602ea003580bb800d607020035801a8015e0fc6005782a0822c2009f00010027c000c009f06d70027c0c24009f03c30027c0efc009f0d2d0027c185c009f05e70027c0024009f03070027c088c009f0cad0027c1e4c009f0d930027c32a4009f04050027c1664009f00330027c00b4009f02d70027c1fb4009f0ca10027c11bc009f05b70027c006c009f0cc50027c01e4009f0a950027c1044009f05970027c27a4009f05930027c024c009f04010027c2564009f06090027c0c2c009f03b90027c0eec009f0ca50027c188c009f0ca70027c211c009f0cc90027c0fd4009f02f10027c1c4c009f003f0027c103c009f0d050027c1c44009f09410027c2cfc009f041b0027c05b400930327052a400fe073a003f844b800fe176a003f80ef81192006b0001001ac000c006b06d7001ac32a4006b0d2d001ac185c006b05e7001ac0024006b0307001ac0c24006b0223001ac32b4006b0793001ac364c006b0405001ac1664006b0033001ac00b4006b02d7001ac006c006b0cc5001ac01e4006b0597001ac27a4006b0593001ac0f0c006b03bf001ac1fb4006b0ca1001ac2a54006b046f001ac16dc006b0609001ac103c006b0711001ac106c006b03270322400ce194e00338001800ce194a00338696800ce00020033836b800ce003600338662800ce10b600338654800ce080a00338200800ce12b2003386c9800ce0b3200338184800ce078600338183800ce0446003381df800ce1992003381fa800ce0bce00338237800ce0b6e0033830b800ce006a00338182800ce008600338389800ce007e003382c8800ce009200338208800ce1a0a003380bd800ce073a0033820d800ce176a003383a4800ce136600338232800ce119e0033838b800ce0e060033870b800ce057200338507800ce062a003380198013e08be004f82958164a009300010024c000c009306d70024c32a4009300350024c010c0093003f0024c1644009303070024c0c24009302230024c32b4009300090024c1e4c00930ca70024c329400930d2d0024c006c00930cc50024c216c00930d930024c1014009305990024c1004009305e70024c0884009308db0024c0f0c009303bf0024c0fd4009303f30024c0a540093020d0024c29f4009307890024c1c5c009307030024c385c00930caf0024c2714009303290024c00cc009301110024c267400930b6f0024c0124009f02c30027c0e74009f05210027c2ed4009b036704c34010e060a004380048010e0006004386568010e0612004382f38010e08de004382db8010e1a5a0043830b8010e1566004385cd826aa007f0035001fc0c14007f0009001fc0004007f0003001fc1b5c007f001b001fc3314007f0309001fc0f0c007f0307001fc088c007f0221001fc3324007f03f5001fc0fcc007f02f1001fc179c007f046f001fc16dc007f0d2d001fc185c007f003f0021c10440087017b0021c106c008709b30021c14fc0215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3270019c379c00670d930019c22ec006700010019c182400670ca70019c00c4006705150019c2ce4006703210019c0c6c0067098f0019c11fc006706430625400c60b6e0031820d800c6064e00318177800c6023200318076800c60276003185e0800c6148a041c8001c27fc00070d2d0001c379c00070d930001c185c000708bb0001c2284000704170001c104c000700010001c32ac000704070001c100c000706070001c1c3c000700030018c006c006304010018c10b4006304050018c10bc00630ca90018c00c4006701a10019c0ad4006703790019c002400670c0b0019c17a400670c550019c317400670cd50019c11fc006700db0019c00dc006706950019c109c006704430019c167c0067) (ReplayFast.packedGroup 2 0x35807c800d6082a003581c6800d6082e0035801b800d6082600358193800d6070600358166800d60cf200358030800d600c60035803a800d60276003586a6800d6114e00358525800d6058600358174800d6111204b08019c11bc006705b70019c106c00670d2d0019c185c006700f90019c104c0067))))
def a16 : List (Nat × Nat) := [(0,0x1ac4180060), (1,0xd621c407f83901800ae04f02700fa010), (4,0x358997cc6c5d10e2039019a0ae056824410a08003e81c40c2030), (13,0x6b12e807101800ae04f02700fa010), (22,0x6b132f98d8ba21c407f839019a0ae056824410808003e81c40c2030), (24,0x70332e84a41f00cc06402000e206101b80c004001f), (25,0x6b12aa07101f00cc064030007c02f014809804001f), (26,0x35887101920a504c8220100079038818407c03001780a403e01d), (31,0x7e83b01d40e606602c015e0ad0520270120084), (36,0x65d2aa071426c0fe05b01e407c03b01b8074036004), (38,0x1980a104d824011a084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf90033c0fb400cf01190033c047400cf01430033c1f5415450063820c8018e054a006381cc8018e0e4a0063820a8018e0c9e0063845c8018e118e006384548018e053a006381398247a00bb0033002ec100400bb0405002ec32a400bb040b002ec32ac00bb042f002ec364c00bb0407002ec10b400bb046f002ec16dc00bb0003002ec103c00bb0aaf002ec106c00bb0419002ec0e6400bb09ff002ec34b400bb0de7002ec185c00bb08bb002ec228400bb0417002ec000400bb02ef002ec166c00bb00bf002ec00d400bb02d1002ec224400bb0c0b002ec315400bb0c5d002ec2f0400bb0037002ec015c00bb00e9002ec316c00bb0575002ec0b04170d00358200800d6085e00358209800d608de003582db800d6083600358193800d60c1200358203800d60856003582f5800d601f20035831c800d608a6003583a6800d60de200358190800d6023a003580a1800d60faa08528019c104c0067046f0019c16dc006700030019c103c00670aaf0019c106c006703270019c27fc006704170019c000400670d930019c34b4006706170019c2564006707190019c1c54006709f10019c1c4c00670d470019c1c5c00670033001ac00d400bb0c3f002ec332c00bb019f002ec017400c7005b0031c0ad400c70d030031c176c00c702fd0031c22e400c70c850031c19bc00c70c730031c04e400c700e105bc4017608de005d82db801760836005d8696801760c2e005d807c801761b26005d861f801760526005d820a80176071a005d820980176064e005d820c80176054a005d81cc801760e4a005d86f3801761176005d823d80176082e005d80008017603fe005d83f4801760fe6005d81668017604e6005d8135801761192005d814f801760366005d848f8017603ee005d863980176059e005d805d801760a2a005d807683502006b0417001ac00dc006b0413001ac11bc006b05b7001ac106c006b0327001ac34b4006b0de7001ac364c006b0617001ac22ec006b08a1001ac0004006b02ef001ac1824006b0057001ac00d400bb0c7f002ec234400bb024b002ec017400c70b150031c36cc00c708d50031c0af400c702b50031c2ee400c701390031c04f400c7013f0031c1b0400c7095d01fc401760826005d8193801761a5a005d86f3801761b26005d830b801761176005d80008017605ca005d85dd8017612c2005d863d801760186005d80658017601ee005d85b5801760696063c801ac34b4006b0617001ac0004006b0417001ac379c006b0057001ac104c006b046f001ac16dc006b041b001ac0c9c006b0d93001ac22ec006b07bf001ac067c006b0035002ec0ad400bb0379002ec340c00bb0443002ec11fc00bb07e9002ec0bf400bb08b9002ec0b4c00bb0c61002ec31c400bb0471002ec04f40cdd00358149800d6033e003583df800d61a5a0035830b800d600020035820b800d61bce0035802b800d6083200358152800d6073200358392800d608f60035802d800d603fe003583f4800d60fe60035801a8017604e6005d8630801760f16005d812582c5200af0037002bc02ec00af0a2b002bc03ac1a810035820b800d6006e00358237800d60b6e0035820d800d61a5a003586f3800d61b260035830b800d6117600358000800d600ae003580c4800d200b70415002dc0e3400b70725002dc11ec00b70419002dc079400b701e3002dc231c00b70785002dc0a7400b701db002dc06c403ed005782378015e0b6e0057820d8015e1a5a0057830b8015e01f2005782098015e064e0057820c8015e054a005781cc8015e0e4a005786f38015e1b260057845d8015e082a005780008015e070a005781668015e11520057833c8015e04e6005781358015e00c60057808c8015e0276005784648015e1456005785228015e053e0057848f831c2006707150019c00040067046f0019c16dc006700030019c103c00670aaf0019c106c006707130019c351c006707170019c27c4006707190019c2564006709ff0019c34b400670de70019c105c00670d930019c185c00670033002bc31f400af0c3f002bc02fc00af0d41002bc2c9c00af00e9002bc03ac00af0961002bc25cc00af0d01002bc0c6408fd0033820a800ce071a0033820b800ce006e00338237800ce0b6e0033820d800ce0832003381cc800ce1a5a003386f3800ce1b260033830b800ce11760033823d800ce000200338177800ce0c1200338448800ce0086003380198015e056a005781bc8015e032e005786818015e06e2005780c28015e14020057857b8015e08aa0057845c8015e14ca005781748015e009e005782058015e0b36005785e08015e0b3a005780938015e021a06e08027c34b4009f0de70027c364c009f06170027c22ec009f04130027c0004009f06090027c11bc009f0ca90027c228c009f05ed0027c03e4009f09d50027c04ec009f0b3904a64010e1a5a004386f38010e1b260043830b8010e11760043820a8010e0826004380008010e05de0043866b8010e1996004382058010e01f2004385e08010e024e004380768010e01e2004380a08010e14a60aa28019c105c006700370019c104c0067046f0019c16dc0067041b0019c0c9c00670d2d0019c379c00670d930019c185c006708bb0019c1054006700010019c0bbc006700330021c32a40087040b0021c166c00870bc10021c0364008700e90021c03ac008700ef0021c0504008706770021c229c00870a4b0021c00540087047f02d8400ce082a003381c6800ce08de003382db800ce08360033820c800ce073200338696800ce1bce003386c9800ce0c2e0033845d800ce08f600338209800ce000200338202800ce0bda003382cb800ce0066004380c48010e006a0043822a8010e0086004f808c8013e0236004f808e8013e0286004f852782a8a00870d2d0021c185c008700f90021c104c008703270021c379c00870d930021c22ec008700010021c0bbc008706090021c11bc00870ca70021c1024008703ed0021c24ac008708630021c162c008706f10021c18e408a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcd5068f401760832005d81ca801760826005d844880176033e005d804b810aa00670d2d0019c379c00670d930019c185c006708bb0019c00040067046f0019c16dc00670cab0019c101c006704030019c02fc006701030019c2c24006704ff0019c106c006701150019c045c0067015d0019c187400670c0b04e84000e13fe000386968000e1bce000386c98000e0c2e0003845d8000e082e000380008000e08de000382db8000e1956000382038000e000600338207800ce155e0033820d800ce0066005d820080176085a005d820280176085e005d8654801760816005d802e801ae00c6006b82ce801ae00ce006b8215801ae1122006b8605801ae18aa006b802b8317200cf04150033c104c00cf) (ReplayFast.packedGroup 2 0xbb0401002ec101400bb0ca9002ec102c00bb0d2d002ec185c00bb046f002ec0c2c00bb0609002ec112400bb0033002ec166c00bb0d93002ec32ac00bb0407002ec10b400bb02f1002ec379c00bb08bb002ec000400bb0ca7002ec102400bb040d002ec366400bb087f002ec017400d70c550035c317400d7))))
def a17 : List (Nat × Nat) := [(1,0x6b10e203fc1c80c00570278138010), (25,0xd621c4060027813807d037013407c010), (26,0x35898d8ba21c407c02b8150080038814009a030), (33,0x6b10e203301800ae05681e407c02e010007c034010), (39,0x6b132f155038814006002b815007902d00f805e004), (43,0x35883e0100071030813c07c03b017808003e01d), (45,0x7101fe0e405682ac132084), (46,0x35897443880e5060027813807d03c80f805e010), (49,0x7101fe0fd072033c19a0ad), (51,0xd621c404001e40e206102780c005e029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59d0029c0bbc00a70bc10029c256400a70d930029c22ec00a704150029c006c00a700530030c103c00c300f50030c2dfc1ba5005f805d8017e01c2005f8394822da00a709cb0029c11bc00a705b70029c187400a7041b0029c033400a704130029c0c9400a709cd0029c105c00a704150029c22d400a70d530029c1d9400a7006f0029c04d400a70a4b0029c04bc0979002b8209800ae0056005384e68014e00a6005f807c8017e0b12005f83058017e0dea005f802f812fa00bb046f002ec16dc00bb061d002ec106c00bb0413002ec00ac00bb0001002ec273400bb0d2d002ec379c00bb0d93002ec185c00bb08bb002ec32a400bb0405002ec166400bb0891002ec17b400bb0597002ec1fc400bb00f9002ec22d400bb0cd7002ec32a400bb0405002ec165c00bb0001002ec273400bb0d2d002ec379c00bb0417002ec105400bb0617002ec2cf400bb047f002ec16c4009d004b80738012e01d60d52800dc033400370413000dc00ac00370325000dc2734003708bf000dc228400370183000dc0d24003700f5000dc0404003706a5000dc144c0037047f000dc04f41831000386968000e1bce000386c98000e0c2e0003845d8000e08320003820b8000e0002000381778000e08de000382db8000e0616000383048000e1956000382038000e0806000380018006e0822001b86088006e088e001b81788006e0036004b82078012e0732004b80198012e0802004b82168012e1c3e004b82058012e085e004b8025801760b36005d802e8018618aa0061862e8018619aa006185a18018612a6006180b281caa00bb0cab002ec100400bb042f002ec11bc00bb05b7002ec187400bb005d020d4012e1a5a004b830b8012e0002004b805f8012e0066004b86f38012e1b26004b845d8012e1a62004b82278012e17fa004b86a28012e1816004b862a8012e18ba004b8071814e2006704130019c11bc006705b70019c1824006709590019c1c64006707150019c1c4c0067061d0019c2d0c006709530019c106c00670175055e4000e13fe000386968000e1bce000386c98000e0c2e0003845d8000e08f60003820c8000e082e0003820a8000e0826000380008000e08de000382db8000e195600038001800ce003600338207800ce155e003381ee800ce073200338152800ce0836003380198012e0f5e004b81758012e0096006186068018618820061861f80186085e0061866580186187a0061862b8018606f6006182008018601f20061801b801861a8e0061838b80186071a006181c4801860582006185318018600c2006b8047801ae022a006b809b801ae14a60aa28025c1054009700330025c11bc009705b70025c000c0097001b0025c103c009704190025c0a94009703990025c1ebc009702730025c09ac009708c90025c0a7c009702eb0025c2abc0097041b0025c0f74009702f10025c27fc00970d2d0025c379c00970d930025c185c009708bb0025c11ec009704170025c0004009706090025c32ac009704070025c012c00d7042d0035c0dec00d7005d0035c302c00d70c550035c317400d70d470035c015c00d70c4d0035c316c00d7038d0035c06cc00d708d50035c0e2400d7077d0035c0b0400d70c510035c157400d7011504c4401761b26005d865580176080e005d8216801761a5a005d830b8017608de005d8185801760c12005d82248017613fe005d86f3801761176005d845080176082e005d820a801760826005d8000801761122005d80cf801760856005d82f5801760aa2005d807c8017605a6005d81f480176023a005d803a801760122005d809e801760a06005d85518017613aa005d8462801760f8a005d801e8322200970d2d0025c185c0097046f0025c0c2c009706090025c1124009704150025c0a7c009705b70025c106c009702f10025c1c9400970de70025c364c009708bb0025c11ec009704170025c0004009707190025c1c54009709f10025c1c4c00970d470025c015c009707170025c0e34009701b30025c07dc009702cf0025c010c00970c7f0025c23540097077d0025c31ec009700c30025c2c9c16d50043820a8010e0e2e004381c68010e08f6004381bd8010e033e004381c48010e0aa2004381608010e05a6004385318010e00e203e88019c11bc006705b70019c000c0067001b0019c103c00670aaf0019c106c006709ff0019c105c006700010019c364c0067004b0019c1c54006709f10019c1c4c006700330021c00dc00870043061f4012e08de004b82db8012e0006004b800d8012e081e004b85578012e0836004b820c8012e0732004b81ee8012e1a5a004b86f38012e1b26004b830b8012e1176004b820b8012e0002004b81778012e1956004b82038012e0802004b82168012e080a004b86548012e0816004b82cd8012e017e004b801a8012e1122004b85538012e1816004b862a8012e18ba004b81608012e1782004b807481d720067046f0019c16dc00670aaf0019c106c00670d2d0019c379c00670d930019c185c006708bb0019c105c006700010019c181c006707190019c1c54006709f10019c1c4c006700370019c00cc00970c7d0025c02fc009700d90025c2c9c009709610025c1f040097097f0025c00540097000d0505400ce082a0033838a800ce08de003382db800ce155e0033820d800ce0e26003386a3800ce0e2e003381c6800ce082e0033801b800ce13e200338209800ce064e0033820c800ce0732003381ee800ce08f600338177800ce06f600338147800ce13ba003381c4800ce110a00338160800ce05d60033825d800ce14c600338174800ce009600338038800ce026e003382c38292a003709ff000dc34b400370de7000dc364c00370617000dc22ec00370001000dc11bc003705b7000dc0c2c00370609000dc32ac00370407000dc006c006704010019c10b4006704050019c10bc00670ca90019c11240067040b0019c00cc00bb059b002ec017400d7041b0035c187400d705df0035c302c00d70c550035c2f3400d70c510035c049c17ad) (ReplayFast.packedGroup 3 0x2d8237800b60b6e002d830e800b61122002d8030800b60b36002d85bf800b6081e00098004800b200c300bf001a4014e0e4a005380018014e058e005384ff8014e1a5a005386f38014e08320053820b8014e082a005380008014e05de005386c98014e08de005382db8014e0c2e005384ac8014e0e320053838a8014e13960053830e8014e139a0053820d8014e019a005380258014e00ba005382058014e1782005380ce8014e00be005382ce8014e00a60061861f8018616fe006183278018609be0061846380186053a0b8c8029c102c00a70d2d0029c185c00a700010029c379c00a709cd0029c11bc00a705b70029c187400a7041b0029c0b1c00a709cb0029c033400a7004b0029c017c00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3586f3800d6080e00358216800d6005a00358217800d60832003581cb800d608f60035820a800d605de00358237800d60b6e00358304800d60602003585e0800d6006a006b8093801ae0282006b80ad801ae06ee006b81c5801ae00d600778207801de177e007785db801de18b60077808681b8200d708a10035c040c00d705f704a5400b60816) (ReplayFast.packedGroup 1 0xd61a5a0035830b800d6000200358200800d6080a00358654800d60816003582cd800d6017e003584e6800d61956003586c9800d61176))))
def a18 : List (Nat × Nat) := [(1,0x1ac43880c00570278138010), (4,0x358997cc6c5d10e203fc1c80cd05702b412208003e81c40c2030), (13,0x6b12aa071010007d03c81c40c203e01800bc03e019), (21,0xaa81c403c81c40c203001780a403e019), (22,0x1ac4cbe6362e887101fe0e405702b413a09104001c40c2030), (25,0xd625d00e2027813807f03881900c2010), (26,0x35897443880ff07203301800ae04e81e403e010), (33,0x5d00e203d01ca0cd05e02b413c091037017007c0300178098040018), (37,0x1ac4ba01c40b082440c201c), (41,0x6b12e807101fe0e406002b813c010), (46,0x1ac4cbc5540e2030015c09101f007c032010), (47,0xd6216004001e40e206102c013c04001f), (48,0x35898d8ba21c407c02b8150080038818409a030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5865580016080e0005860780016000a0009820080026085a0009820280026085e00098448800261952000982158002600c2000982058002600ce000982cd800260b3a000980048017600c6040e8002c0004000b02ef0002c34b4000b0de70002c303c000b04130002c11bc000b05b70002c1874000b041b0002c0c9c000b09290002c23f4000b04170002c364c000b06170002c1824000b09590002c1c4c000b079d0002c1c5c000b0c2b0002c0c54000b00cd0002c103c000b000d0002c013c000b0005002ec31fc00bb0c7d002ec09fc00bb08d1002ec092c00bb01a9002ec2ee400bb0b15002ec04dc00bb0135002ec0b9400bb066b0528400161a5a0005830b800160002000586f38001608de000582db800160c3a0005820d80016009e0005861580016081e0005817780016181e0005844880016005a00058031800160b3a0005863980016081600048027c0334009f03150027c105c009f04130027c02ec009f0d4b0027c21b4009f061f0027c17ec0b69002d8633800b60b36002d820580012001b046f0006c16dc001b061d0006c106c001b00010006c0334001b03150006c34b4001b0de70006c2284001b06170006c02fc001b00d90006c2ca4001b05170006c0054001b000d0016c03a4005b00e70016c03ac1a9d000583e38001600020005806680016062a00058696800161bce0005820b80016082a0005830b80016195200058202800160b2e0005859e8001601f2000583b180016000a002d8305800b6009e002d80328309a00070d2d0001c379c000700010001c0bbc00070d930001c11bc000705b70001c185c000706090001c32ac000700030016c0b1c005b002d002ec104400bb0c11002ec0bc400bb0035002ec312400bb0c55002ec335400bb037b002ec273400bb0953002ec1f2400bb080d002ec0f7400bb0aa50626400d60b6e00358203800d60c3a0035820d800d6006a005d85f7810b2006b0413001ac16dc006b061d001ac106c006b012b001ac1c54006b09cb001ac18b412a5002d820c800b60006002d81cb800b61b26002d8237800b60b6e002d8696800b6005a003581dc800d6006a005d862480176198a005d862a8017618ae005d82058017600ba007782cd801de0346007784c9801de0522007782a8801de081e0077847d801de03c60077803c801de140e04d0802ec34b400bb0617002ec11bc00bb030b002ec182400bb0c57002ec112400bb0001002ec273400bb0d93002ec312400bb037b002ec1c6400bb0cc5002ec106400bb0397002ec379c00bb08bb002ec228400bb047b002ec105400bb0413002ec16dc00bb0cab002ec101c00bb0403002ec02fc00bb0053002ec106c00bb0931002ec0f6400bb038f002ec224c00bb040f002ec2a9400bb0baf002ec0b0400bb0103002ec01e400bb0649002ec1a4400bb05fd002ec2f540b1d0053805f8014e08de005382db8014e0602005385848014e00c2005385d68103a006b002d001ac0bc4006b0419001ac000c006b0397001ac27fc006b0d2d001ac379c006b0d93001ac185c006b08bb001ac104c006b0001001ac11bc006b05b7001ac0c2c006b0609001ac32ac006b0407001ac1874006b041b001ac00d400a704010029c10b400a704050029c10bc00a708910029c066c00a70ca90029c112400a7042b0029c018400a7040b0029c166c00a709930029c154400a7040f0029c0b4c00a7087f0236400d608de003582db800d60c3a0035820d800d6000600358445800d6005a00358178800d6058e003584ff800d61a5a003586f3800d61b260035830b800d611760035820c800d6000200358177800d612b20035838a800d6139600358025800d613da0035802e800d60816003585e0800d6132600358207800d60036003580a2800d619960c3e8016c000c005b09ff0016c34b4005b0de70016c364c005b06170016c22ec005b04190016c104c005b00010016c11bc005b05b70016c32ac005b04070016c100c005b00530016c1004005b042d0016c1014005b042f0016c32a4005b002d001ac3154006b09cd001ac00d400ef01a3003bc2dfc00ef040f003bc01dc0107041b0041c01e401070bd30041c316c010709490041c02ec0107010d0041c32d4010700e10041c01ec010706630041c281c010706490041c12040107073f0041c0b7c010700b50058401ee1956007b8200801ee085e007b86c9801ee080e007b8216801ee1a5a007b86f3801ee0c2e007b845d801ee0832007b8209801ee0c12007b8237801ee09a2007b82f5801ee0ca2007b8463801ee05e6007b83008190200f30001003cc273400f30d2d003cc379c00f30d93003cc185c00f308bb003cc2f3400f30c51003cc049c17ad00778237801de0b6e00778001801de1b2600778655801de080e00778029801de085a00778696801de0c2e00778000801de1176007786f3801de080200778202801de195200778016801de18aa0077801a801de16fe00778207801de03460077866a801de085e0077820c801de072e007784ff801de082a00778180801de1b320077800d801de179a00778626801de0bb6007781b7801de00b60077803b801e61c0200798503801e60a7a007981d68226200ef0d2d003bc379c00ef0d93003bc185c00ef08bb003bc106400ef0413003bc000400ef04d1003bc313c00ef06b7003bc03e400ef0c1b003bc0b340cf100358000800d6139a00358655800d61a5a0035830b800d61b260035845d800d61bce00358203800d6085a00358200800d6080a00358654800d6005a00358205800d6085e00358177800d608de003582db800d60b360035801a801de083600778498801de081e00778035801de17160077862d801de01c20b1c8035c000400d700d70035c34b400d706170035c02fc00d70cab0035c100400d7042f0035c379c00d70d930035c22ec00d708a10035c105c00d704130035c182400d7046f0035c313c00d705eb0035c0c8c00d706390035c114c00d706af0035c1a0400d701190035c057400d703210035c15ec0c05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8261800b610ee002d8441800b6058a002d80fb800b609ea002d8167800b6008a002d8038800b6026e002d8309800b612b607b48004c10640013046f0004c16dc0013061d0004c106c001309290004c23f4001300010004c1e74001307130004c34b400130de70004c1c5c00130c2b0004c103c001303990004c0014001303dd0004c0034001309590004c0ee4001307270004c105c001304150004c0bbc0013037b0004c22440013002d0004c067c001305510004c1854001301f90004c07ec001302730004c09ac001309bd0004c2324001304db0004c09f4001301b702314001608de000582db800160c3a0005820d800161a5a000586f3800161b260005830b800161176000580008001605de) (ReplayFast.packedGroup 2 0x2d83e3800b60832002d8237800b60b6e002d820d800b61a5a002d86f3800b60002002d8615800b6081e002d81cc800b6062a002d8393800b61b26002d830b800b61176002d8450800b608f6002d820b800b6082a002d8152800b6110a002d813f800b605d6002d8139800b61806002d814f800b6036e))))
def a19 : List (Nat × Nat) := [(1,0xd621c406002b813c010), (2,0x1ac43880e406002b813e091), (4,0x35897403880c005702b413e091), (6,0x6b12e80710180091026808003a019), (22,0x1ac43880ff07c03d01d80cf066830013e08e017808003a019), (26,0x75638198d838809e04882000fe071032018405801c), (39,0xd621c404001e40e2061027808003a019), (41,0x35898d8ba21c407f839415c0ad04e82000f2071037018409a030), (53,0xd625d10e2030015c0a804801f409a010), (61,0x1ac4ba21c407203341800ae054024011807d037014007c00e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d820a800b6052e002d81c7800b60e4e002d823d800b60832002d84e7800b6178e002d80d7800b6005a004784648011e11a6004780fb8011e037e004781558011e0ee2004782e28011e06c209ee8022c000c008b00050022c3174008b00010022c11bc008b05b70022c0034008b041b0022c0bbc008b0d2d0022c379c008b0c0f0022c24c4008b040f0022c036c008b0c0b0022c315c008b07190022c364c008b0c490022c185c008b08bb0022c2284008b0cab0022c101c008b04030022c314c008b0ab50022c040c008b006b0022c00b4008b06490022c1384008b05fd0022c00f4008b0b7b0022c316c008b061f058e400f608de003d82db800f61262003d8207800f6082a003d814b800f6071e003d8662800f61b26003d8624800f61a5a003d86f3800f60c2e003d845d800f60002003d804f800f61a6a003d8455800f6179a003d8628800f618b6003d809381baa005b04190016c0e54005b07270016c11ec005b04150016c273c005b0bc70016c06bc005b08c90016c2e24005b090d0016c06fc005b01e500ff400360006000d80028003618ba000d8000800361816000d820c800361b26000d862480036072a000d862b800361a5a000d86f380036082e000d81778003608de000d82db800360c2e000d818080036001a002d81bd800b6005a003d8208800f609b6003d8446800f617ce003d8604800f607ba003d8147800f6017e003d8260800f609aa003d868b800f618a6003d80fd81fa2005b0d2d0016c185c005b00030016c0014005b0c570016c11bc005b030b0016c1824005b000d0016c1124005b0d930016c3124005b037b0016c0eec005b03b90016c0c04005b0c5d0016c0004005b0c0b0016c1064005b03950016c3354005b07270016c22ec005b047b0016c1054005b05b70016c32ac005b04070016c100c005b003d0016c0a44005b00450016c103c005b03dd0016c0a94005b07af0016c0bac005b02730016c09ac005b08d30016c2324005b029f0016c130c005b04e90016c220c005b03890016c011c005b06490016c14fc005b00cd0016c00b400bb02bd06854011e082a004780db8011e053e004784698011e0e4e0047820c8011e1232004786818011e0372004783c98011e17560047811682192008b003d0022c34b4008b06170022c000c008b00050022c315c008b046f0022c0c2c008b06090022c0034008b04490022c364c008b0c490022c0dec008b02f10022c104c008b03270022c3174008b00010022c302c008b07c70022c1064008b03950022c379c008b08bb0022c105c008b04150022c1cf4008b0c2b0022c21fc008b0c510022c3134008b00470022c2cdc008b0d1d0022c2f7c008b05db0022c0af4008b01d305d5400f61a5a003d830b800f60006003d8002800f618ae003d8237800f60616003d8304800f6001a003d8224800f60602003d862e800f60002003d8605800f60832003d86c9800f61892003d81ca800f60e32003d86f3800f61176003d820a800f605de003d82db800f61956003d8629800f6017e003d8030800f601b2003d8584800f6081e003d81ee800f6051e003d8700800f6110a003d81d7800f60976003d8174800f61a92003d828b800f6024e003d8280800f613c6003d807f8256a001b04130006c0c9c001b00030006c0014001b0c5d0006c0004001b0c0b0006c1064001b0d930006c3124001b03950006c315c001b07190006c1c9c001b0d2d0006c379c001b06170006c22ec001b047b0006c1054001b02ef0006c32ac001b04070006c303c001b000d001ec314c007b0009001ec018c007b0c5b001ec0434007b0067001ec013c007b042b001ec327c007b0c4d001ec0ddc007b0455001ec2464007b0015001ec3144007b098f001ec2bec007b034d030f400560832001581ca8005614e2001582ed8005603ca0c168004c0004001302ef0004c34b400130de70004c303c001303010004c185c001304df0004c0024002b09db000ac02ec18b5000d8180800360006000d80028003618ba000d8000800361816000d862b8003619aa000d838c800361b26000d8624800361a5a000d86f3800360c2e000d845d800361142000d820b80036082a000d865580036080e000d820180036017e000d80308003601b2000d81688003606ee000d81c580036001a00158422800560c92001580668005616520015828b80056002a003d8074800f601ce018a8006c34b4001b06170006c0004001b00bf0006c0024001b02ef0006c379c001b0c0f0006c3174001b0c0b0006c1064001b0d930006c3124001b03950006c1c64001b08bb0006c11ec001b0cab0006c101c001b04550006c0034007b0c5b001ec0434007b0a1d001ec049c007b08bd02d0400360832000d8152800360e4e000d820a800360826000d85c380036123e000d81b88003603ea000d83c9829ba001300010004c0bbc00130d2d0004c379c00130c0f0004c0c0400130d930004c185c001308bb0004c11bc001305b70004c103c001304df0004c2c24001309db0004c043418b500058164800161a5a000586f3800161b260005830b8001611760005820c80016082e0005820a800160826000580008001608de000582db8001606160005830480016195600058203800160c3a0005820d80016000a00098004800360802000d821680036080a000d821780036072a000d8448800361952000d83e3800360892000d8215800360bd6000d8030800360816000d807c800360b36000d80cf800360aa2000d81698003607d2000d808e8003600ea000d804880036027a000d855180036164a000d84ea8003614a6000d801e830ba001300050004c11bc001305b70004c18740013041b0004c24a4001308fd0004c34b400130de70004c0004001302ef0004c364c0013030b0004c185c001306090004c2564001307130004c1e74001307170004c30ac0013000d0004c013c0013040f0004c0f74001300090022c31f4008b0c3f0022c31fc008b028d0022c1124008b01a90022c00b4008b04110022c2fac17d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1001ec302c007b0419001ec364c007b0c49001ec0e54007b0c57001ec3354007b0cc5001ec34b4007b0de7001ec185c007b08bb001ec0bbc007b0609001ec32ac007b0407001ec100c007b0c0f001ec24c4007b0297001ec103c007b00db001ec0114007b002d001ec2114007b0649001ec1384007b0065001ec011c007b0377001ec1f6c007b003d002ec34f400bb078d002ec2dec00bb0c5b002ec02ec00bb03f1002ec1bf400bb02f9002ec03f400bb0425002ec125400bb01e502104011e0002004780018011e000a0047866a8011e18160047862e8011e08de004782db8011e001a0047820d8011e05de004786968011e1bce004786078011e1262004782078011e1956004782038011e0806004786c98011e1892004780168011e108a004783248011e00ca004782708011e008a0047806d8011e082a0047814b8011e18ae0047830b8011e1176004783048011e09a2004786278011e008e005d802e801c618b60071805d801c6021a06ae8032c104c00cb03250032c036c00cb08a10032c105c00cb01150032c044c00cb05230032c149400cb09570032c1b1c17c5005d8393801760832005d820b80176123e005d84558017603f6005d81bc80176034206b68023c11bc008f05b70023c24c4008f040f0023c364c008f0c490023c34b4008f0de70023c185c008f08bb0023c0004008f06090023c0b94008f009f0023c22ac008f0c5b0023c02ec008f010d0023c187c008f06af0023c049c07d5) (ReplayFast.packedGroup 1 0x1ec1054007b046f001ec16dc007b000d001ec106c007b038f001ec000c007b0005001ec3174007b))))
def a20 : List (Nat × Nat) := [(2,0xd621c406002b813e091), (4,0xd621c407e039018009f04801e405e010), (6,0x1ac43880c005702700f2010), (10,0x3880ff07e83901c00d4066832415a0a9050827c138099), (22,0xe203fc1f20e405702b413e099), (30,0x1ac43880e406002b8138010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1000ec2f240b15000d865580036080e000d8201800360006000d815f800360002000d849c8003613fe000d8696800360c2e000d8063800361bce000d820b8003608de000d82db800360836000d8006800761882001d865f80076187a001d86a880076164e001d84b08206a001b046f0006c16dc001b041b0006c32ac001b04070006c100c001b02bf0006c0004001b09390006c34b4001b06170006c031c001b0de70006c364c001b08bb0006c2284001b06090006c181c001b06050006c0014001b04010006c1014001b0ca90006c102c001b059b0006c0024001b01150006c0444001b01270006c34fc001b0cb90006c3224001b07f70006c17e4001b0af30006c0c3c15310009836f8002608a60009807a81132000b09590002c1c54000b07130002c20a41aa1000386968000e1bce000386c98000e0c2e0003845d8000e0002000382378000e0b6e0003800180016000a0009862480026198a0009862b80026001a000980048007605e2001d800e800f60822003d8698800f6007a005386298014e16fe005382078014e111a005382ef82f32007b0d2d001ec185c007b0009001ec0bc4007b0de7001ec000c007b0005001ec315c007b046f001ec16dc007b001d001ec1044007b0d31001ec0c2c007b0609001ec1124007b02c9001ec0034007b0bf3001ec364c007b0c49001ec22ec007b0001001ec02fc007b044f001ec2ff4007b04ff001ec2cb4007b0103001ec03fc007b040f001ec256c007b0c05020d400760012001d81dd800760772001d8001800760592001d80068007617e6001d820c800760376001d86c980076000a001d862480076072a001d862b80076198a001d8393800761a5a001d86f3800760c2e001d845d80076082e001d820a800760002001d81778007608de001d82db800760df2001d800e800f618a6003d80d1800f61326003d8148800f6183a003d82a8800f6081e003d847d800f611a6003d80f1800f603f6003d8268800f6140e003d84f2800f6179a003d8628800f609d2003d80a1800f6179e071e800ec34b4003b0617000ec000c003b0005000ec315c003b046f000ec0c2c003b0609000ec0024003b0449000ec0034003b0419000ec364c003b0c49000ec0e54003b0719000ec379c003b08bb000ec11ec003b0415000ec0004003b05b7000ec32ac003b00bf000ec014c003b041b000ec0e3c003b0931000ec0a5c003b03d9000ec2f6c003b040f000ec040c003b006b000ec13fc003b089d000ec0574003b030303324002608320009800180026001a000980dd80026000a0009862b800260f8e000986c9800261892000981ca8002619aa00098662800260e4e00098696800261bce0009830b8002611760009823d80026082a000980008002605de00098237800260b6e00098607800260012001d849880076052e001d820780076007a001d862980076183a001d800e8017606ee005d85c5801761712005d85e88017618b6005d80ff80176113a005d85e680176021a005d816980176056a005d808e801760d6604fc800ec000c003b0005000ec0034003b0001000ec0bbc003b0d2d000ec379c003b0c0f000ec315c003b0009000ec24c4003b003d000ec314c003b005d000ec364c003b0c49000ec068c003b0419000ec0e54003b01bb000ec3074003b08d3000ec011c003b02cb000ec11bc003b05b7000ec103c003b02c9000ec2fcc003b07c7000ec3354003b0719000ec3314003b0617000ec22ec003b08a1000ec1824003b04d1000ec313c003b0651000ec231c003b02f3000ec1804003b05fd000ec108c003b0065000ec316c003b010d000ec0fc4003b007b000ec044c003b0119000ec0074165d0065820b8019617a6006586cf80196179a006582ca8019602ba066c802ec000400bb02ef002ec34b400bb0de7002ec303c00bb0617002ec030c00bb00bb002ec314400bb0b83062d4011e0832004780dd8011e0e4e0047820a8011e120a004780db80f8a007b046f001ec16dc007b0001001ec0bbc007b0d2d001ec379c007b0c0f001ec000c007b0005001ec315c007b000d001ec0024007b0931001ec103c007b0415001ec0a5c007b07c7001ec1064007b0d93001ec3124007b0395001ec3354007b0719001ec185c007b08bb001ec2284007b0413001ec32ac007b0407001ec01ac007b02d1001ec2e2c007b0b85001ec316c007b0b89001ec0434007b0a3b001ec2274007b0681001ec0474007b02b5001ec0d3c10f1000980008002605de00098696800261bce00098607800260592000985f9800260832000980dd800260f8e000986c9800261892000981ca800260e4e0009830b8002611760009823d80026082a000982098002608de000982db800260c120009820d80026019a00098004800f6054a003d85de800f616fe003d80ff800f618b6003d8629800f605a6003d80f1800f60176003d8086800f60dc2003d81fd800f615fa003d8093800f6069a003d8165800f60c3e03e68006c1064001b0d930006c000c001b00050006c3124001b03950006c315c001b0d2d0006c379c001b06170006c22ec001b047b0006c1054001b00010006c11bc001b05b70006c0c2c001b06090006c302c001b0c5d0006c0034007b041b001ec0e3c007b003d0023c0ee4008f02f10023c0dec008f04490023c0f64008f08930023c0b04008f0047002ec103c00bb0aaf002ec0a3c00bb0c01002ec104400bb0bff002ec34c400bb0c4d002ec140400bb0a73002ec340c00bb04d1002ec313c00bb0909002ec268c00bb00fb002ec119400bb05df06284011e1a5a0047830b8011e08de004781858011e0c12004782248011e198a004786c98011e1892004786f38011e11760047820b8011e00020047806d8011e008a004782ef8011e179a004786288011e022a004780938011e02ba004780618011e0d12004782d68011e0a5a05b48022c0004008b00db0022c34b4008b0de70022c364c008b06170022c22ec008b0c530022c2ad4008b01030022c13fc008b01150022c057413bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb815f8002e1272000b80638002e1bce000b86c98002e1176000b820b8002e0826000b83038002e0e1e000b83048002e0c0a000b82378002e140a000b823c8002e0c06000b80a88002e02aa000b80ac8002e0a22000b80088002e0026000b8005800de153200378644800de197600378214800de08be003784a881182003b046f000ec16dc003b0931000ec103c003b0cab000ec101c003b0403000ec0afc003b0001000ec24e4003b0d2d000ec185c003b00c7000ec379c003b0d93000ec22ec003b08a1000ec105c003b0413000ec329c003b0409000ec3194003b0c6d000ec32f4003b0017000ec20a4003b0037000ec036c003b0bd7000ec1a54003b03eb000ec312c003b0c77000ec0bb4003b) (ReplayFast.packedGroup 2 0x5c11bc001705b70005c24c40017040f0005c32ac001704070005c100c001702bf0005c0004001709390005c34b400170de70005c2284001704170005c185c0017001d0005c040c0017000b0008c049c0023015d0008c19fc002305f10008c15e40b69000b86968002e0c2e000b80818002e0002000b806b8002e1956000b82038002e0806))))
def a21 : List (Nat × Nat) := [(1,0x6b10e2030015c010), (2,0x6b12e807101f009e04e02000c205001800bc040011), (4,0x1d58e0617007202000f207102680c005e011), (5,0x1ac43880ff07c833018009e04e00f805e011), (6,0x6b10e203e01c80cc06002b813c09c), (34,0x1ac43880f9066030012007d037008003a010), (35,0x7101bc0cd050027c13a08c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1d841480076179a001d800e800de021a00378229800de18de00378080800de1796003783db800de11aa0037817a8350a003b0d2d000ec379c003b0001000ec364c003b0617000ec22ec003b0cc7000ec2f34003b0cbb000ec031c003b0417000ec104c003b0609000ec11bc003b06fd000ec1abc003b001f000ec317c003b006f000ec01cc003b006d000ec198c003b0b5906454003608de000d82db800360002000d8177800361a5a000d86f380036181e000d8009800361262000d8207800360832000d81ca80036001a001d8392800760006001d815f80076094e001d865580076080e001d8201800761272001d830b80076018e001d845080076082e001d820a800760c12001d806d80076003a0037817d800de021a00378229800de0202003783a8800de0f6e003780a7800de02b60037817a800de1502003781f5800de05ce003784ab800de05da00378460800de0ee2003781c2800de070e003781ed800de03f600378155800de0bc20037847c800de09a2003785bd831e2003b046f000ec16dc003b0001000ec0bbc003b0d2d000ec379c003b0c0f000ec24c4003b040f000ec036c003b0415000ec0a5c003b0419000ec0e54003b0725000ec185c003b00c7000ec364c003b08bb000ec1824003b06fd000ec13fc003b06af000ec1a8c003b0425000ec0be4003b00fd000ec1084003b064f000ec0794003b001d001bc0ddc006f0495001bc0aec006f078d001bc24fc006f08b3001bc074c006f0c83001bc0d740ca5001d86c9800761a5a001d830b800761176001d8643800761a4e0c608009c003400270cab0009c101c002704030009c000c002702bf0009c0004002709390009c27fc00270d2d0009c185c002700c70009c379c002704170009c11bc002705b70009c106c00270013000ec3104003b0cbf000ec30f4003b0d51000ec2c9c003b0961040d4004e0826001382378004e0b6e0013820d8004e064e001380008004e05de001386968004e1bce001386078004e1956001382038004e08060013815f8004e12720013830b8004e018e001386c98004e11760013820a8004e000a001382008004e080a001386548004e0816001380088004e081e001380318004e0b3a001380868004e00ce0013865a8004e0856001381bb8004e0026001d808e800760286001d8692800760a32001d803e814c2002702bf0009c32d400270d2d0009c185c0027010d0009c0004002700c70009c379c00270d930009c22ec002704150009c18240027046f0009c1bf4002708490009c2a4400270db70009c167c002706a70009c01b40027054f0009c0adc0c69001183048004608de00118586800461b32001182298004601ea0011808081eca001b00010006c0bbc001b0d2d0006c379c001b0c0f0006c27fc001b00030006c364c001b06170006c22ec001b04170006c11bc001b05b70006c0034002309310008c103c0023000b0008c310400230cbf0008c30f400230c670008c036400230ad10008c040c1029) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9590009c3444002704050009c20a4002700050009c32a4002709310009c102c0027040f0009c036c00270bd70009c0fac00270c7b0009c0bb4002700e10009c2f240b39000d80008003605de000d8696800361bce000d8607800361956000d8203800360806000d800180036057e000d849c8003613fe000d830b80036018e000d820b8003608de000d82db800360026000d849880036081e000d8006800de18820037865f800de187a00378687800de01b60037800b800de17ae003781f5800de190a00378176800de01c2003785e4831ca002f00e9000bc206c002f045d04b04003608de000d82db800360002000d8177800361a5a000d86f380036181e000d8009800361262000d8207800361956000d8203800360806000d800180036057e000d849c8003613fe000d830b80036018e000d86c9800361176000d8450800360832000d820b800360826000d830480036001a0017808a8005e022e0017808e8005e024e001780ae8005e003a001786448005e002e0037800f800de12ba0456800ec1824003b046f000ec036c003b0b2b000ec1a24003b052d000ec1a2c003b05b5000ec021c0bfd000d8237800360b6e000d80008003605de000d8696800361bce000d8607800360026000d849880036081e000d820a80036052e000d81c7800361956000d8203800360806000d800180036057e000d849c800360c2e000d8063800361b26000d845d800360c12000d8006800761912001d865d80076198e) (ReplayFast.packedGroup 3 0xca90009c10b40027046f0009c16dc0027041b0009c00440027040f0009c0a3c002703dd0009c1064002703950009c0bc4002704170009c104c002706090009c181c002706050009c2214002702eb0009c004c006f0115001bc0474006f0127001bc007c006f0b37001bc145c006f0a99001bc3524006f0a0906444004e0816001382378004e0616001383048004e0892001382808004e0de2001384ad8004e0856001382288004e1a66059a8006c32ac001b04070006c100c001b00030006c0afc001b00010006c24e4001b0d2d0006c185c001b00c70006c379c001b0d930006c22ec001b02ef0006c11bc001b05b70006c303c001b000d0009c10b4002705990009c311400270c750009c30fc0027))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5800080016127200058696800160c2e00058063800161bce000586c980016117600058237800160b6e0005820d80016000a001380088004e081e00138009800de17c20bec8009c000400270d930009c34b4002706170009c22ec00270de70009c031c00270cab0009c101c002704030009c0afc002709390009c0014002704010009c10140027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x46f0009c2f34002705010009c1a8c00270cc70009c0bd400270c830009c330c002700db0009c2304002708290009c0b9c12e10005865580016080e0005820180016057e) (ReplayFast.packedGroup 0 0x9c379c00270d930009c22ec002704150009c18240027))))))
def a22 : List (Nat × Nat) := [(2,0x6b10e203e01ca0c004f027005e011), (6,0x1ac43880e406002b813c09c), (8,0xd621c404001f40f207103080c005e011), (9,0x1ac438817007f83e41e80f0064030013c09c03e81c40dc06102800bc040011), (11,0x6b12aa05840c203e01d807c03a011), (14,0x1ac42f8160097047017608003e81c40c205001f00f007603701800bc04001d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1813 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1813 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1813 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1813 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1813 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1813 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1813 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1813 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1813 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1813 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1813 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1813 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1813 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1813 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1813 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1813 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1813 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1813 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1813 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1813 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1813 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1813 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1813 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1813 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1813 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1813 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1813 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1813 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1813 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1813 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1813 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1813 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1813 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1813 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1813 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1813 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1813 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1813 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1813 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1813 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1813 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1813 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1813 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1813 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1813 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1813 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1813 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1813 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1813 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1813 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1813 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1813 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1813 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1813 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1813 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1813 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1813 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1813 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1813 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1813 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1813 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1813 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1813 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1813 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1813 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1813 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1813 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1813 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1813 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1813 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1813 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1813 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1813 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1813 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1813 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1813 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1813 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1813 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1813 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1813 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1813 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1813 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1813 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1813 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1813 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1813 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1813 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1813 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1813 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1813 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1813 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1813 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1813 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1813 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1813 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1813 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1813 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1813 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1813 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1813 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1813 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1813 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1813 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1813 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1813 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1813 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1813 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1813 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1813 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1813 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1813 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1813 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1813 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1813 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1813 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1813 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1813 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1813 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1813 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1813 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1813 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1813 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1813 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1813 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1813 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1813 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1813 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1813 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1813 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1813 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1813 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1813 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1813 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1813 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1813 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1813 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1813 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1813 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1813 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1813 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1813 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1813 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1813 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1813 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1813 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 31, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1813 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9311) : outRef i%2≠0 → outRef i/2<1813 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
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
        · by_cases he27_31 : i<1984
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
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
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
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
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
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
          · by_cases he58_60 : i<3840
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
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_109 : i<6976
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
        · by_cases he82_86 : i<5504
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
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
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
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
        · by_cases he100_104 : i<6656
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
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases he106_107 : i<6848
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
    · by_cases he109_127 : i<8128
      · by_cases he109_118 : i<7552
        · by_cases he109_113 : i<7232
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
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_122 : i<7808
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
      · by_cases he127_136 : i<8704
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
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9311 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9311 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9311 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9311 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9311 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9311 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9311 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9311 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9311 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9311 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9311 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9311 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9311 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9311 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9311 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9311 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9311 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9311 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9311 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9311 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9311 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9311 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9311 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9311 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9311 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9311 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9311 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9311 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 21, newAt (1792+i.val)<9311 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1813) : newAt i<9311 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
