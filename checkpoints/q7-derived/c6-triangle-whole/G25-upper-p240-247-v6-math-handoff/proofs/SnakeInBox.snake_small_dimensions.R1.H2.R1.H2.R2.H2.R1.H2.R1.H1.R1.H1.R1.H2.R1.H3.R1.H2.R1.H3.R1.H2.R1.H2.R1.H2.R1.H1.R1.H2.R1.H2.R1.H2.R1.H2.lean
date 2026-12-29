import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x152ca131498a9d14ec9fb52d14ab528949c52554860d8899a521425529581fd294ca52528148406cc99d26781362660133265c467129c68810d84d11a9c7a7121948352087ca094472c07a94811b601b104a85ea17a424a094824e093024b07301c8071c1b206b41ab06a8114044410f else (if page < 2 then 0x3240c9253714d95238da6369cc1b3098c2738994d853514c152e54b0529d48d2b48d4c3528a3428cca3d28c8d17388d4d553014a652754965230da436d0db51fb47e3350c7ec3500da51c2c6fe34447061bf4d1052fd48b52f94cf2234b242220b292228b2152f54a452214bc528c5d3 else 0x4e154374c5d3154ba52e74bb922948c51e54fb0c61315cbe32f9d2b246490b241e92f541e5004400918e47f91fd41bcffa464118d3fd8ff5462d0b0417505c40fcfe837bcdf037d4df137dce5837e0e5953854e053794db535d4d253394c953114bb52cd4a9527d49039dd4dd53694c3)) else (if page < 5 then (if page < 4 then 0xeac3aa0ea43a70e9439d0e683990e603960e503930e483900e0437e0df437a0de43750dcc36d0db0eb43a9ce923a40e7839d0e3738d0e2c36dcdb236a0d843534d1b3368c3b2eccba32d24adf2980a3e269497b24bc8ae1fc073a1c405fd0da825a06e013e4ea13a94ed14464df937f else 0x1d207471d187451d0473d1cf065d193464b192463618c4625188861c186c60b182060717fc593161440f102c40a10244081010403100840110003fc0fec3f70fd83f50fc43f00fbc3ee0fb43ec0f543d40f4c3d20f383c50f103c30f043c00ef43ba0ee03b70ec43b00ebc3ae0eb43ac) else (if page < 6 then 0x3128c46310cc423100c3f30f4bd52f3cbcc2f18a892a20a852a08a7d29eca73279c9e527849d627549cd26b884a2124848211c83f20f082c20a88282090823208882020448011fd878f1e3478c1e2c78a1e147841e0c7821df077b1de47761dd47741dc47701dbc7681d9c75f1d60749 else 0x2978d2638c49a4268ce241ce0737348c5fc17e45fa36547e12b347dd31ac7df2b246fb1b806f428a497a25e05c525dcc392ec8baf2eb493c24ec5c015fc57a07c01cf07341ca04ac115044950f543150639e8e433900e3f3774dd9374cdd23744dd034d8d3134bcd2d34acd06340ccf0))) else (if page < 10 then (if page < 8 then 0x2a509f13198dee364c7993884e22383cdaa35ecd7a34e8e5638bce2d00e0d083a14e8e3ab0ea5542d50154014ff53f14fb53e94f953e14f753d94f3006c1580b588fa23cccbd23d547b4be52fd51d14724ad12b351a546a481519550d516d4d5929645cd07041990654178ff83face6a else (if page < 9 then 0x32f8cc10ad82b50c483112db4d522dbcb720cb015a083c17616805ae089d3894ead3124eb1236461017851513be43dd3c24efd19e0651209500c2423ad50ee4f94ec74c155091ab43e9541079a19a4fd43b18018425c3fe3820cc854089314a2920d4130574003093700285770040bf4 else 0x381405835991ad1660e6d5428d6813fcd6b08380133684dcb3840a9527c8bf5319cd3b34f0a9627ccc682fd8d0a35b49ba3730d6a35bcdc704385e240050244e890002f2c7724d7cfdb413d0524e6cfd63cb142208a00fe1edc7de2a0019c36e4c9e088431923d8d4e23d0246052414a)) else (if page < 12 then (if page < 11 then 0x18a875218508081650e45253005f0c603470b10028296415b3038209108c2e60d082fa25b0efa3180efd05551db06081e63030e522d7ce060c9c959541494a16645a515612892b289a01058c9537b049e4a352b90678ff4165d1cd062c10415f8db8252d50841a8c0014f4b2c01541a0 else 0x26250233148f031434e6f4e4ccd328842a548804211f9470437ec69026305d6154c154168843c09d82312984bf1269ccaf4a18e091b10d9d0ae426014fc1bd084815e10e48d62d44511285052a34a8dc92db8c1e1478d453ff907304b8bec27a4d983ff4e9b392440e0e803b30e14629) else (if page < 13 then 0x375c05d011807a2e8455a4b042302634a450ed89205030c7a3154ddf2a40837197ca871e04d9c3f445783adcc5f0abc7e741105b525f031337293bc24a82343950e021f2c2c60168be406f827f06b8d6e1c0479434c8000214c845279875119a8d693784d38215c79b24e09391fc87f1 else 0x17dd0781474be65010e5339454062d4c6c005443700c59503296036b012c0450d102db02640aa23f02c5177421e0cecb3008542720a1c0bb0a0034802084eb2fc89831240b1d07402c2098c21308d82332f805b011e506c114c11f1a3907510f46973758e8c3904e42214084b1e38dd5)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x19987971f886c917805d810ace6e1c0ce55314cc331ed413f2d48e7025204153789302087cb851ce50184e203e80a5041b1a594f0001825f176c98e017033e08204142478e3e4c6ce0445980114a411ec4d552ae39a4e684be941e516d2ef4a4459a13505a615386c832a12162e583e7 else (if page < 16 then 0x1c88cf410bc43b2258bf7106441a16580d80368d8e1a4439f11ec53401c449701e14f253d0e504b2c7b9199ce4f0e1040d1ecc2443a2c0f7081901739b0e4e02e09f43ffd16a459419b0920ff30470d130580baa20f41bb06e51d54c70c69341137d4fb52e41018e4437a8deb376c057 else 0xf851c45aca390a14b25247cf103b7491d2e541f745c00d14590418368827012f0dff05b521737f85d5304c2da3cec8ac207c5011214103015859f37a47881e60efc1b1c0530d146990ab043a47505af1b1848911b05e613602470aa047a230cfd93d5c1d910941f51080c542fa4474)) else (if page < 19 then (if page < 18 then 0x3bc0ce3455409343cd3f03c0f8e509517b4fad42b0d5940e501d3f9509d00a0d6c560356136434481b64ccd26d4775211470d24a48f52504b953674e7425942d92cc4c41261497c3770f586111014c303a343b237684a81ee8cf514a5006173c4b139940904700ee005bc6890b4519c else 0x48707120a74c931c588e61c5c4b511f00e8496901e243cb991b0926816a8b172c58b0f4fa50a2495501b1fe061a33702023478cdd080413b03c80f335fc9793848cde3844d96365cdaf36b81d20464d44347cdbe4f0c1b703340df46b835f51f40cb50213fb4f152254d3d3994394cc6) else (if page < 20 then 0x4b089bc23c90904b192c3326c45701b0b834b4d2ba11404ba11708ee3020164180062b2cb4cfe021855620c8465117c49d33f138c09e0429086052c114452835d80190bd4d6405b0cbc1e18b26386d29f02ccfcc45a02cc2874d474edcf563bd842a50ecd7445f4e8630a4aa046c52cf else 0x3e54234740b6703c40c4459cb10409521b51b51b91e8cd723630d884a789fe2b1516340a82e810a05f14a5447624346c12458d8d45bc28a0a311853bed1b4469ce1a50bc3342400d61361ce1903e142e3a0419815346b30a2c4704a2d43036240fa4a49284112d2d235d4d794b68cfd))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x3d7d40f0dd80693d811f4316908a385cb8903d808b0b3861926d07b23074e47375093035c46af05a00c201a013814385374f5ce1c373ce1f2700d8b3b280c145f89bf1d654fd357c33d1c950554720b2731f8c090cb4ec031d8c0f2d890a11ea86cf2de88bd3bdce1e124448d34692a4 else 0x1e840c3331cb8c46a8337393049900140b41b0c2ff2ef8bde4db8f8b31791f7484c74b0d9101f3bd08720668dcd384ce8337800ee31e0eab28408b52fb943c0d5c1a7068cb5d314108804e506d30a070c33a8d8a36413ba36448c53b850cf18a10ca1898bc13cfce7e4a3c1a146b11b7) else (if page < 24 then 0x3b6cc7231ccc710b20bbb0becf38118043309f0bef13c06d60b887a613d4ab433e8eea0c682f11eb542c47c80bf12d809f24208e8128c4a61f1004a25003433f60b802da401a32c47801b54f512fb40f52d98dc32d18de71f30aa54d8c6840cc090439ece480cb86d01b4871445fc8be else 0x49242963b306b41a040a90260b9a2cb82c30d50eec0a38494287d0ef231d1612c7cf043bac711136c0312e2834b2b0436f2b0cabe03544dd2d686f6054cb2b13908711334f3a32508e113e04f113a88e01b444ec3c284ce137085d32ed251115450a32dc5a413b44cc2d2c9120bdc536)) else (if page < 27 then (if page < 26 then 0x4728f4c226cf09284451a28950d61f40aab18611e03a002382af488c0874b3619052930f8c3e515445452ad50d22a5c88618f84880c6c53801dc48c122848b2dd13350a4449612684ad12b8ebb0a4c2e1224049b0294040007c69e3d8cf411aec288008cf360330a9c3ccc7d8025c6dd else 0x13784071ef043000080d3123d266032850432d10e6237c8c61a4cf0b13f86cb0be02f92cecb152aec5442f7054a0f34a9a378cf6d3b50ee843e00ab3dc0b5c0f84b752c4c4f20e18f6e0ef0f713c14444196cb1c3fb0f584b98f5a46f0332150454046c13d5474d0d443c11b33cf834d) else (if page < 28 then 0x37e8b0a39f0ee439890d51ae92a63984df419644cf26cd0f113ec2b22a4d1ce09748b62dd86ce3c0046209dce5b118406f01d891813e4b592328f3d3d00f4a27bc4e911ccb771314a2321583e62858e6009f446d3a7c2ca22d0531116844f22984c61af844102703b4203421724088c9 else 0x15100c1cef50c108310a5cdf9096c2eb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5220f000d3d4880ca08963c0548852208a80f544c40e243d414d14880a80244177d48802e548846a488946a068f0ce44674219488032052e1df453314dcb01302c4bc0e2008111a477c120cb8723984c312084a836bc3352cf8dae0dbc41d09a80012b843ac209c3f30a04ebb00f8da1 else (if page < 2 then 0x5221488522148809408d25221488522031d0c7d4880c4d488522148852214880cf0af5291cee80cf8ad601149bb1600b5e522148812a406e5220b0314b03d2137052152208550afc34e0af948811202ab1e00b1809143d709e047f52214880f59488090c2df13c113722a54885220ea8 else 0x5221488220d48852214885221488522148852214885221488522148852214885220a3952214885221488522148852214885221488522148852214885221488522148838344de5221488522148852214885221488522148852214885221488522148852214881df94880f8d4883b75488)) else (if page < 5 then (if page < 4 then 0x52214885221488522148852208855221488522148852214885221488522148852214885221488522148852214885221488522148822b1488522148852214885221488522065d522148852214885221488522148852214885221488522148852214885221488522041e52202ef2321488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885220ae65221488522148852214885220463522148847994885221488522148852214881a9d48852214885221488522148852214885221488522006d52214885221488522148852214885221488) else (if page < 6 then 0x5221488522148852214885221488522027f522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52202ec522148852214885221488522148852214885221488522148852214885221488522148852214885221488106d488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522097e52204d95220d72522148852214885221488))) else (if page < 10 then (if page < 8 then 0x522148852214885221488093d488522148852214885221488522007c522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else (if page < 9 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214883abd4885221488522148852214885221488522148852214885221488522148852214885221488522047352214885221488522148852214885221488522148852214885221488522148852214885221488522148818c5488)) else (if page < 12 then (if page < 11 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x5221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214882d754885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488) else (if page < 13 then 0x5221488522148852214885220d71522148852214882d994885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885220ae852214885221488522148852214885220db0522148852214885221488522148852214885221488522148852214885221488)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x5221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488022d488522148852214885221488 else (if page < 16 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488)) else (if page < 19 then (if page < 18 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488) else (if page < 20 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488) else (if page < 24 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488)) else (if page < 27 then (if page < 26 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488) else (if page < 28 then 0x52214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488522148852214885221488 else 0x148852214885221488522148852214885221488)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3880c405e011e203101780a7101780a4023c406202f016e202f0168047101780b40532f096cbc2532f08fcbc23b2f08ccbc223f80c405e00fc405e02b013cb4223b405a02b006fe03b01780afb01780ac017ac05e02d015f602f01680ae5211f948447480a404e009fc06e02f013e701b80bc04fb80bc04e007ce02f014809ef014809c00fb80bc052027c202100c80470808403a011c202100e8066100e80640238404201f008e1010807c0338404201f00ec201f00e80463e1118e84470817404201dba01d00d8037b00f8074037f00e806c01719088e102c808403364032017004d700f805c00f5c03e01900bee01f00c805e100e804401b3405a01d006cd016804401b3403a011006da01d00880366807401a00bb402200d005f402200d005c9014806401324052011004c900c80440134806402200992019004801e48044012007c8044012007,0xa460a1809ea09bd098f09620935091f090908f308dd08c708b1088408570841081307e607b9078b075e07480732070406d706a9067c064e062105f405c60598056a053d050f04e104b304860470045a042c03fe03d103a5038f03610333030502d702aa027d024f022101f301c60198016b013f011100e300b50088005a002c0000) else (if page < 2 then (0xfe07b03580eff81f40f603bbc85c6f2161bc8447c81dc0d20598103c81dc0b3fc0ee05701bff03b819c06ffc0f207701bff03c81dc0cf710b0dc429b71097dc425b71094dc423f71088f1036813405bf40e206d026f103681ac09be40d2049014f10348124053e40e2069014e90338124053e40d2067024f903881a40cf610a7d8425f6108fd8423b6108cd842230206102e8166040c205f02ec081f40c205dfa06102e80770817409a01dfa06102e8137081740b601dc205d02d8136040f206102cf90308164033840b204900cf90308164093e40b205700cd902b8124033840b2057024d3c25f4f088d2425f4509fff01f80bc03ffc07e037017fe037017807ff80fc07602ffc07602f00ffe03b01b80be7612f9d847e761119b84be6e11f9b02d807c03801b80c804c016,0x9600932090408ee08d808c2089408650837080907db07ad07970781076b0755073f0729071306e506b70689065b062d05ff05d105a30575055f05490533051d050704f104c2049304640436040803da03ac037e034f032102f302c502970269023b0225020f01f901e301b50187015a012c00ff00d200bc00a60090007a00640000) else (0x7c83dc1ce0b7f907b839c1affa0ed06682b7b41d60cd056fc83a41920a9e90738324153f20e907382a7f41ba0cd04efe83741b609df906c8324133f20d906b8327e817c0bc05d82c815403afa05e02ec1640aa04d00eaf81700b7059029812c036f605f02e016e0b204b00dbdc17e0b7053df82dc166097b1056829411bd60ad055822fac1760ad055dd82b415608be705b829c10f6e0a9053821e8413e09b04bed82ec13e09bdb05d82741377609d04d822f5c16e097043eb82dc13e097d705b826412fae09904b821edc132097043eb827c132097cd056827411b9a09d046822eb413a08d045e482a4132089a904c822410f020790388186040fa071030c081f40f20618103f81c40c30207f03c8186040fe079038c081fc0fa0618103f81f40e37f0bedfc2f37f0b8dfc2c37f0a7dfc2937f09ddfc26f7f097dfc25b7f094dfc23f7f08edfc2230207f03d81defa171be8586fa12f,0xab30a840a550a2609f709c80999096a093b090c08dd08ae0858080207ac0756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf029002610232020301d401a5018f01790163014d01370121010b00f500df00c900b3009d008700710042002c00160000))) else (if page < 5 then (if page < 4 then (0x19809e048013003c010c804f024009001e0085d027812003a00f0042b013c09001600780215009e04800a003c010fe04e02400fc01c0084e02400e601c00878027012007000e00438013809003000700217409c04800e8038010ac04e024005801c00854027012002800e00427012002300e00427813809000f0070021fc09804801f8030010f004c02400e00180085d026012003a00c0042b013009001600600215009804800a00300109e04c024003c0180084e026012001c00c0043c01200700098042e812003a009804202081fd03efd81efe40f3ee077f503af681b7ac0d7d2069dd02eed816f640b3aa055cd026e48126fc07f72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e3c01f1a00d89004c3801fec1d60db05dfe83ec1b60bbfd07d83ac177fa0fb075836fdc1ce0d705bfc83dc1ae0b7,0xa550a0c09c3097a093108e8089f0863081a07d10788073f06f606ba0671062805df0596054d050404bb0472043603fa03e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240022b0216020101ec01d701c201ad01980183016e01590144012f011a00eb00bc008d005e002f0000) else (0x1f809e04e01f003c01cf804f02700f001e00e4f02700e601e00e78027813807000f0072e813c09c01d00780395809e04e00b003c01ca804f027005001e00e7f03c013007e0380063c017409803800e8031fc0b604c01f806c018f005b02600e003600c7802b01300700160063c015009803800a0031fc09e04c01f803c018f004f02600e001e00c56027813002c00f0062a013c0980140078031fc09c04c01f8038018f004e02600e001c00c5d027013003a00e00627813809800f0070031e00e00380180027e009e0380078027fc09003f01cc021fc0f004801f80e0010fc07802400f80700087c03c01200780380043c01200730380043f81c009003f0180021f80e004801f00c0010f807002400f00600087002400e60600087803801200700300043f019809003e0130021f00cc04801e0098010f806402400f00480086402400e60480087803201200700240043f817409003f00e8021f80ba04801f0074010f805d02400f003a0085d02400e603a0087802e812007001d00438017409003000e8021fc0ac04801f8058010fc05602400f802c0087c02b01200780160043c015809003800b0021740ac04800e8058010fe05402400fc0280087e02a012007c0140043e015009003c00a0021e00a804801c0050010e005402400c00280085d02a012003a0140042b015009001600a0021e0090038008c0217409001d008c021fc09e04801f803c010fc04f02400f801e0087c027812007800f00427812007300f0043c013c0900380078021c009e048018003c010,0x11b11168111f10e3109a105110080fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b850b490b0d0ac40a7b0a3209f609ad0964091b08df0896084d080407bb077f073606ed06a4065b061f05d6058d054404fb04b20469042003d7038e034502fc02b3026a022101e501a90160011700ce009200490000)) else (if page < 6 then (0xfe07802e80fc07001d7f038017407e03000eb8017407303000ebc01c00ba0380180075e00cc05d01c009803ae006602e80c004c01d70032017406002400ebf81e00b603f01c006dfc0e005b01f80c0036f007002d80e006001b78033016c07002600dbf81e00ac03f01c0059f00f005601e00e002cfe07002b00fc06001678038015807003000b3c01900ac0380120059fc0ba05601f807402cf005b02b00e00360167f03c015007e03800a3f81c00a803f0180051e00e005401c00c0028f005d02a00e003a0147002e815006001d00a3c016c0a803800d8051e00ac05401c0058028fe07802780fc07000f7e03c013c07c038007be01e009e03c01c003de009e03981c003de00e004f01c00c001efe06602780fc04c00f7802e813c07001d007b3017409e02600e803dfc0b604f01f806c01ef005b02780e003600f7002d813c06001b007b3016c09e02600d803d740b604f00e806c01ef005602780e002c00f7802a013c070014007bc013c070011807bf813807e0398073f81e009c03f01c0039f80f004e01f00e001cf807802700f007000e7802700e607000e7f038013807e0300073f01c009c03e0180039c009c0398180039e00e004e01c00c001cf006402700e004800e7003201380600240073f817409c03f00e80397409c03980e8039e00ba04e01c007401ce005d02700c003a00e7f02d813807e01b0073c016c09c03800d8039c00b604e018006c01cfe05602700fc02c00e7802b01380700160073f815009c03f00a0039fc09c03f008c039fc09e04e01f803c01c,0x11d8118f1146110a10c11078102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909ad0964091b08d20889084007f707ae0765071c06d3068a064e061205c90580053704fb04b20469042d03e4039b0352030902cd0284023b01f201a90160011700ce008500490000) else (0x1b40d602bda06b025fb03681afb819c04fa40ce027ee069033fb02d806ee816c037740b604bee05700bd7023805ec815c02fdc0b2057fa03d00efd01e80b7d0168077e80f4077e80ec03be80ec05be4072019e4052019e406e019e406e029ea025f404bc80579012fa039ea033f4067d80dc0675808e7011f4032015d804ee013ac03600b9600d005d600d005ec01a00b9c02e0079c012007b802400fda8eafd00e5bbb0db3fc0fc07c01f80f8078fe07e03c00fc07c0387f03e01e007e03c01c3f01f00f003e01e00e1fc0fc07001f80f8060fe07c03800fc0780307f03c01c007e0380183f01e00e003e01c00c1f00f007001e00e0060f007001cc0e0060fe07e03300fc07c0267f03c019807e0380133e01e00cc03c01c0099fc0e006601f80c004cf007003300e00600267f03f019007e03e0123f81e00c803f01c0091fc0cc06401f8098048,0xa3d0a1c09fb09da09b90998097709560935091408f308d208b10890086f084e082e080d07ed07cd07ac078c076c074c07380725071206ff06ec06d806c506a50692067f0660064e063c061c05fb05db05bc059c057c055d0545052d051504cc0483043a03f103a8035f031602cd0284024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0xbf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db06c306b015ad415fc13801ce7c715073019b961c5c1cc066e587030720193761b0c1b405adb46b106a01536c1abc1a8054d606870660133ab1d041e0070eac72d07501ab9f1c541d406aaa808a0420028009a20cba0c802476907e03e00f8078ed60f803c76b07f01fbb583f00f9cf8e2fac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c08400300122007103080a40400110070022000c205e02c014007c02000f806801d6004001840bc05c0280082c006102f01700b00500105f80fe07a03b01b80bc03eb001e40e206102f01600a0020fd07c83d7ac1960abfb07582afec1da0ebef07683afbc1ce0a7e9073829fdc1d20e7eb073ee836c137b20d704bed835fd01780b80590290129760b7059d682a414b3a09904ad5826c1175608f045cd823c1175608d045d3825c10f16087ee073,0xae80ab60a840a520a2009ee09bc098a0958092608f408c20890085e082c07fa07c807890757071806f306ce06a9069106790661064906310619060105e905d105b905a10589054a04e60469041203bb0364030002de02bc029a027802560234021201f001db01b9019701820139011700f500d300b1008f006d004b002900140000) else (if page < 9 then (0x5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160074b80dc03e01780a804c00e9701b806002f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b00523805c01e008003a01a00a4700b803c010007402800c8003e41ec0f406482e2000fd07a03b01b80bb8003f41e80dc06682b6000fd07d03d01b80bbfe05f82e816c0ae04f7b03781b00d7063025a30058010006402c0088083f81f80f80780382000fd07a03b01b80bcf005882b81580a80484001fa0fa07a03b01790007e83e81e80dc05e7003641ac0d406402625006801800a404c008e006e83681a80cc04e7e03801ba0da06a03325806c01800b405400cc804c024011208604270028413c09c04c0243e01e00e90730390191980ac0480234114084f007683a81c80cc056740381ff03c81840a003700f8066d8120036008702358da604e0072d30260031ac09e04c025c10d9809c0480234114084aa800a0030012f01600ad0550290119c009003501980c806000875638181a80cc064bf02000fe07303700fb761abfc01c80d4069033019009002801173831c1700b00548293f01c00dd06d0350139b40ba04f026c115c80d406603201680ac054011004b901a80cc06401100480140060025dc0e406a0330190045c80b405602a008802400a00300127e07202d01580a8012b6808802400a00300131b17e416c036,0x12a7125011f911a2114b10f4109d10460fef0f980f410eea0e930e3c0de50d8e0d370ce00c960c4c0c020bb80b6f0b260adc0a920a4809ff09b5096b092208d8088f084607fc07b3076a072106d8068f0677062205f305db05b605910555050c04da0491043b03fc03b2039a032b02e20299025d01ee017f013500c6007c00320000) else (0x76a35781a80cc064eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b01536c19a0bb0500274133c08d5e013e046af039f6a381f6a03901a80cc06402d01580a96004001840bc0570248080023ac40b405602a4001840bc05c02800c00400110070032b00d804401e00b802800c004e046af03c81840b4059e800e003501980c8060e280e40325d305600b2e982a00517ec16c036c6e0ba01d68906601335703300997e015802cbf00a801465c05d00eb1a02d806da18190048d620d606a01580a97441580a801600a38b03901c006403070235781680ac054e046af06b81680a9f00e003c01a80cc0640305c408c02600b00380100078881d80bc05802b811802dd00b805802a4148087e705c02c01520a40444001fa0fa07c83341776e0b00548290132087bb01e00ee06602b00db5416c09c01b0073f81ee0e606b02db9815c0a8053821ba815c0ac055822ba81740ae055822bf81f60ea06d02eb5816c09e04b821b5013809804a8213f01f00f50720352000fa06102f014004001d00a0033901680ac02200e8054014006b002000e206102f013404001d9d02e80fe05b01f00ec06401db601f00da06a03201300594803401600a00490230022fc08003f81e80ec06e02f5f010007d03d01d00b803c8e017007801d00d00500192e03700f806002f013003ac008003081780b005001058010006102f01700b0050b002000c205c02c01400414c03601700a004d025003220050010004401c00c0044400a00300088038018008,0x11771138109e105210090fe40fbf0fa70f410edd0eab0e2e0dcc0d800d340d0f0cea0cc50ca00c7b0c560c310c0c0be70bc20b9d0b780b390afa0abb0a7c0a3d09e70990093908f008a7085d081407ca078e0752071606da069e0662062605ea05ae053e04dc0478041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 12 then (if page < 11 then (0x5d204f026003c018ba409e04e007803974813809800e0062d382a013c02800f76a03501980c8013e7e0fc07801f00e1c0c04755025c06e03380f807603001780380090007103701b00a003e01800bc04c00e8003f81c40ce05e02800f806002f0075b01780b003e01b809804001f00c803b901a80c8037017809c02400a0024001fc0e206b02f014007c030015c400e2061018008002200e0045f80fe07903881b80bc03e01bc400e2061018007c02200e0064700b604d0100074034014008c780bc03e01d808003e01d0074b80e206b01f00ec06002f0074b80dc03701800bc05201f0074b00e206b01d80c005a024d806402e01500a004c8250120084db05f02f01760b205500eb701980bc056028013a09404802137014007c03001780980400110070023e41e80e706482dc13318030815407002000c80223803b016808003a019005df810007f038819c0bc03e01beb107801c2e008003881b80ce06102480c35881a80cc0649701c40dc03e01b80bc05200e8003881b80d806801b80bc052024eae6b1d62023d620138003081780ae05001b8080032014fe07802b815807e0188047e41ce0b705802a41497c03f81f40c204d01d80b71b174415c0a801b809ebf02400210007f03e81cc0dc05c01f00f35883800c10007d03881b809a03001000740239a0bc05802b41540a48003e41e80f007203601900b805455400c8044014009f907382f816e0b204b021eaa004fe41920b005482901332801c00c0052023004554026804401a0068c016007002000c804efc08003f81cc0dc05ee806ed011f3e376dd82b414009d04a022efc08003f81b80d605e01d80def812c04001f40c204d01780b40237e04001fc0fa06e02f00ec05fd58e0655409701b80c803e01800bc05200e0025540248044014009,0x14931454141513d61397135813191301128112041187110a109b102b0fc70f630eff0e9b0e370dd30d6f0d180ca80c520be20b660b1d0ac60a6f0a0b09e60982095008ec087c0864084c083407c4076e072506ce0682065d05fa05d50565051c04ab046c041603fe03b5036b032c02e202980273025b021201ae013d00d9003f0000) else (0xbf0128054026012007903880c004df00f007203201700b00548290111fc0fc06d02f81780bb059026811603ae806402e01600ad0548260120084ba009c04c0084023ac40e70007e83e41ec0d805c63405b02b80fe03fb802000f2071037014006002988018409a030016808002200e8003f41e80cd0568276000c205e02480e0032014008df010007d03a01b009a01db002000c205e02e0140033cfc1f80f004081fc0c30006102f014009a02d00e80666c0b603b00f807603801b809a6c0b603b00f806e02600b75638185c01c808003c81c40dc04d018004620050018007402200e0044600b0049014808003201480030817809a03c00e806402310038814005202000c804401d1c02e008003a01a00665c05d02b815802bf907382f816e0b205480db1a02d815c0a8013f4035785f810007f03e81b80c805e02a00fba01cc0b805b02c015c0a905275638183981c8066032702357858010006102f014009a02000cf5638185e01c807f03c81c40d406402c6e02f00f806002f013008003e0160077d028013406002000e805002200ebe04b010007d030813406002d008d5409400e0060029013009002200adc03e01d80c005e02d0120038019780b003e010007c0320160070022aa01f40e204d0180074032011fe07d03081780aa05001d8083e81d00e206e03081340780309401c409203801480900237004001c40ce05001780a65007102480dc05e029008f803300e005a02b0150099fc0e003f01a80cc0640305c00fa07103701a00a0030bc02000fe07903a016006f000710370124052026008df00fa07a038818409bb00c905b8280132087bb05802b414809d045c600ae049010006400ff20d705d82dc13e036bf45a707802a00e0028bc01fc0f2068030815edc1520a004e826410fcfc1fc0fc03f01f39f83f81e007e03874107802400e0010ba409c048007002174813c09000f0042e9026012001800855504f026003c018,0x162c15b9154914cc145c141d140513bb137c131812b4126a120711b01159110d10aa10460fef0f620f0b0eb40e510ded0da30d640d0e0ccf0c420bdf0b930b130a930a1709a8093708c4085507e60780071e06bc0665060e05b70561050b04b4045d040703bd0374032b02e10298024c020201b9017a013b00fc00bd007e003f0000)) else (if page < 13 then (0x35783800e6060eac7032aa04b80dc06401f00ec06002f00700125c072037019007c03701800bc05a0120070012aa044010805002480c005e02000e80440098d015c0a804800c71a02b8150031008e682f01600ad05502a6000c205e02e014004001d00d0032d80fe07903701840bc03b01b809a740ba03f81f407c03b01900aae90278130090030808402174013c0900308086000fd075836c19bac42fc17c07802000fe07d03300f8077d60db05f02ec11603aaaa0fc07001f00c15541fc0ac03f00b2aa832013c04800f5d22aa83c013007000c55507002b00c002ce004e01a80cc06403000736d83680af9a0ad046821abf1554025140860427e836c17c0bb059027c07578092037017808003e01900a003ac008003081780b005000ede02e81600ae056829011808a8003081780b605001d808003a014bf45d105602a004b2e03880f805e02a013003b5783800d40660320182000fd07c83ac1b80bcba409e04e02601200218e01840b603b0100074019c0c1e0070e0607203501980c9748130090030808403b1e02f00dc05e02000f806401dd58e0655409701b80c803e01b80c005e00e0027b02f816e0a604b00daaa044407c03c01b80bc05a02a008802a2006102480c003201100768606b82e013209604a00a4022009d620f803081680b2054e0617807e03e01e00720248066aa83f813807e00e55507803300e004cba009000855507f02780fc01eaaa0e004f018003d5541c00a803000a2aa827813801e00e5d004c0063b5169c0b405602a55507f03800fc060aaa0fe06601f809974013c01eba009c00e5d02d3808ae916a40456a413c02200f5d22d3827804401e,0x130a12d8123e11a6111910da109b10520fe20f720f0e0eb50e760e390db90d700d310cf20cb30c670c280bd20bad0b7e0b590b370ae10a720a1b09b80948090908b20866081c07d007790754071506c9066505cb0582050204ab043803ec03860347030802e302a40265022601e701c201830144010500e000bb00960071003f0000) else (0x174013c09801b805fac19a0bc05802b415208b9401c40ca0380148098023ce0be05c02dc16409601b4041f60e006e8350199da8dda0f003876a35783c00e1f80f007783b41c80cc8003f81e80e206e03601780a003e0185800c205e02e014009202000cd001f00c004001f00d005802200e0045d204e02601200150085b01d80dc03e01c00dc064030017809801dda8e826afed463505d019805e02bb505550480048021d0023c07202f015007c037010007c03a00e0027f03901b80c804901b80bc05a0290090038009da8d5e08003f81c40c805e02800ec06002f00763405d02b00dc03e01d80c806002f00d003aaa04440dc05e01f00c005e02000f8064009c08d5e55408f01840a8037017808003e004e046af0b002000f607703081780a0020dc05e01b80c005e029010007c03200eb603f81e40e206e02f00f806e03200b4001f40e206e02e01340940300088033ab1c0c25c07103200ec06e030017803ba01abc2fc07f03e81900c205401f00bee80f406e01f00ec06002f0168038019b80a003e01b80bc05202000c804401db80a003e01d80bc05a02000e804401d8d0aa80b604c822410802f01380130817809a03e01d807c03a0110074001ec0e206b02800f806002f007554088014009202f0148080022004aa8110042014009202f01680800230007c83a01ce0e405f02dc152036bc04a010007903b01c40600290135540b0817807c03b00f80740233605b01fc0ce03801b80c805f4007603000e806402200e005de02e00f807601f00e806401d4006002d00e80680320110076e01f00ec05e02d0148038019f40e206102f013404001d0064001840b605001e007c03a00cbe05b82c815209904380da3807d030808003a01a00a4700fa0610168074034011db066828013a099045c600ae04900f80640232803400bc052011003c600c204901480740339a0bb05802b414808b8e01f409a01d00c80463806102d80ec03a019e820f007001c00c1cfc1fc0f803f01e2aa83e01e007803873f07c03c00f0070e820f804f01e003d5541e009e038007aaa83c013807000e55507803800e0060,0x182917ea1794173d16e7169d166b163915f01573150f1493144713bd1398134c130d127311dd114310b610290f9c0f1c0ea00e230da60d260ca60c290bad0b310abe0a4f09df096c08f90888081707b1074d06eb0689062705c50563050004aa045303fc03b30369031f02d5028c024201f801b9017a013b00fc00bd007e003f0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x76a3579748aaa09800c6b12e9155413801c8003f81d80dc06102f01600a003e00eeb10b002000fe07b03081780a002000cdf808c02a013809804800e002d8d8ba213605b02a007c03801900bc02d74023009c04c00e0052016008f5635781cf58858010007f03081580a80500268067b51cfc1e0070be05e02ec1640ad04e822c0757804001e40e605801c5800c205e02c014009a02000edd02aa801e000fe07603881b80d805e02800f8061bb00e7550047da8aaa09000874107f03800fc0608003f41e80f007203701980bc05647007802000e804c0198d8ba212805b02b81580a803400c2e8027813805b00dfc03801a80c805c02801320940444001f20f406b831c171ec0be05d82e012c09001b0042000c205e02680c003a01100747807c02f010007c026011d6211c030816407601d00cf6a3579740aab2006a0330190044010005001800984092038018006402801100776b07f03e016c080037017807c03801b80c802ddac1fc0f805b01b80c205e01d80dc04dd00dda55409701b80c803e01d80c005e00e00276a31a84b817406e01f00dc06002f00744005e029010006402200e0066b12e91554120010ba409e04e02400c2021ed071507801c80e1fa0ed07302b7819740aaa06a0330193e41b40d405b8280132094f003901c00b405602a004801400600273039019a0bb05802b4149f20da06c8266e816c0b3ea07202dc1520a7eae072ed47410397783a41c80abda06b0353a81cc0e4f907503a4153fa0e607202ec1600ad0526ec009cb807c030017808c03e0118003f81840ae05001b8080032014b802000fe071032814005e011d6216004001fc0c205e02d0140040019bc01e40ec071034018407bac0cd05d82b414009dc6c5d105702a00e2031cbc0ba05b0240066010,0x1463141713d8135b12db127511f5118f116a10ea10b81055100b0fa70f820f050eed0ed50ea30e640df30da90d360cf70c870c3d0bda0b770b200ac70a950a2509c3092908a9080f078f072b06ec06a00661063205e60590051304bd048e046c0430041803f303c403a20380035102fb02e3028c021c01b8013800e10098004c0000) else (if page < 16 then (0x4e817407f03580ec05e01ad6065d050027413204c02447007802d00e80680320118e017009a03b00e80640237e03f81e40dc06101b807e000f9074035c17c0b701b46005202000c804c0231c016808003a013008eaf078038010207f009c6006e01f00c804400b1c01d807c03a011002f6a04e01f40c205d02b4700c204d016807403355413809000e00423806102680740340119601f409a03001680a80235502380bb04f826c10803c01000740280110025d02aa84b023803c01800b404001d008d7e09604a023803c01c00c005e02d014808003a01100273e2aaf3e2d3f4135783c00e1ac0cba0fd07c83901600ad054d8010007d03081600a002000eeb12e91554130018ed455507801c2aa82601200180085d22aa83c012007000870235785e023808003c81c40ce06101d80dc04001d9601c40d603b01800b4019740aaa0fe07c01f80f1740aaa005ba0555005fc03801a80c805b82801320940445d02aa81cf579740aaa0f0038756381955025c06e03200f806002f014807c0097e01f20e705b82c015a028da06a0324140099043ee033415a0a004e8253e41920a905002641298d8ba212805702b015003701800232e04b01740ae05602a0019520a004f82641280878801c40c20300138080022007dda0f807803800e0059024ee03400f806002f014809801c0089d02e80da06b01f00f0076032aaa0cc04f013003d7e0ba012808c02a013003801b80c004c020008802afc02a0130090004c001f20f406482a41330007e83e81e80e6056dd02aa84e817407a01f00f0077740aaa0f006401c00910007e83e41b00d705bc001f20e706b8326000f907a039c16e0a9ba455507002400c0010ba055507e03c00f8070d5e5d02aa83800c1da8ba05550700182e815541f00e003c0183b51abcaa812e037019007c03001780b401c004,0x14ff14a8144f13f813a1134a12f312a9125f121311c9117f113310e910aa106010090f6f0eef0e3b0e230e0b0dd90d730d0f0cd00c9e0c5f0c130b6c0b150ac90aa40a7f0a0f09ea09ab091108b8086f082607dd076a071106c80664060b059c053804f90452041303c9037f031902cd0283024601fc01b00164012500e6009a0000) else (0x2e804440dc05e01f00c005e029010007c02200e0024a00f204901800a404c011fd06682b414009d04a6af07c01c40d4069014d540880140060029010007402200ed6217e04001fc0dc06402f015006e02fba009c0480184043d80cc05e02c015a0a404e0240109bc0d406482b414009f04e826411c084ba009804801840438d015c09003880c6740ba03d00f807602f00e802fd01760b705682a4129700a003c018008003a0110070017681920a90500264129740aa812c08e046013006c02b80c005a01d00900475883e00c205a02cc081e40a004d01c00bc052026010006402200eba00ba04e024007602f016808003e011ed60fe07e02040c37e0aaa0ac04e02400a003c01800800220088003f41b60bb0500277b583f81f0081030db02000fe076037017807c037013005b1a02b813c03f01bdd01e80dc03e01d80c005e02a00d003b501920b7056828013a09904270033417c0b805702700c001f9f01f807e03a01b007ac008003c81840bc0490100047811abc2c00e004001840a0049010007c03a011aa801d008803400dda8d5e55404001c40c805002680f806002f01680380090007903081780a0038010006402c014e7c0e40700182e915541c009c0300073b51748aaa09c00e7e836c1980bc056028013a09404802135899742c00cc06402000fe06102a0140040019d5e12e03901b80c803e01780b40520220070013b51abc10007f03881900bc05001d80c005e00eb0033019008003081780a805000e80672e17e025c0ba05601b807c02f008803aaa02000c205502800f006e01d00c8046000fd07c83901a80cd05b82a41330007d03081780a002000e8068029ac42c008003f81840a004d0100066e014009a03b01800bc03e01d008c001e40d006102f0140052019008e5c05d02d810007f03c81b80bc016aa8110030812406002d00f80472f17442580ba05702b015000c8003881b809a02d010004401d0006102f014009a01d00d0047c81c40dc06102f0124060020c905b02c015c0ad054826410df20c905d82c015a0a904e82137014007c02f016808002200b8e018409a03c00e80500232c01800bc05a02400e802e300790248080032014008fd02f81780bb059022c075b20d705f02dc16409901b58010006102f0124032011,0x19ee194718f018a7185b17e81768172916b9163c15fd15be155a151114a2145913b2137312dc125c121d119011461107108a104b0fce0f6b0f080ebe0e5a0dc00d810ccd0c500c1e0bd20b930b160a7c09e2094808ca084a07ca075906e9067606070597052404be045803f50392033002cd026a020801b1015a010300ad00570000))) else (if page < 19 then (if page < 18 then (0x248017400b94093aa0cdaa049aa04d9a005e406a0330190084d906aea825754193ea0d5a701b80bc050025011801dda0dd066ee834419bba0cd065ee83575c18e087bc02200fe2051008f10308146e416fa40b2049b2049004c0017c0bc05c02c2000be05e02e014172099a104f82768413e099bf05b827efc14209fbf05d827ee41537e0bb05bde82ef6813401bba0cd046d882b41537a0ad8002f01700b00505f02f01700b00505fa04c00b00420180085550560240058010aaa09c04c00700315541c009003000435885e010007903881a80cc05801c73f08083f40fc078aaa09e04800780215541f00e003c0183700f806002f016808c03a011b002000fe06102d814004001dd6065d04e82640980488003881b809203701780a4023ce0c905802a410f0006102f01600a003e010007c034016ed471736c9abc23810007e838019a06a01d80b403a011ed60fe07c02040e355017c0b705902a410803600f806402e004f906482d81520a004f8267e41bc0d4066827c13a0990470212fc155415809c0480140060020008802388184092030014809803a019e206e02480f806002f014809803200e8003e41e80f007203801ac0d406402e0150098,0xde20dce0dbd0da90d940d800d6c0d580d1c0d070cf20cdd0cc80c710c4f0c2d0c0b0bf60bd40bb40b930b720b5d0b3c0b1b0ade0aa10a8c0a6a0a480a260a0409e209cd09ab0996097509530931091c08df08a30857081807d9079a072706e806a9066a060805a4055804f504b9043c0388034902bc026601f60176011400980000) else (0x1d80cd05682a413bfc06002f015008003e01a880124060029010004401d7603b8003f81d805e02000f806ac008003f81840b00490104780fe02f010007c0356003f81f40c201d008c780fe03e010007c0340118e01f40c202000e8016000ad05482836013a0990445800fe07103081600417c0bc05c02040636004001840bc0490100066000be05e02dc14118034812407002000c8052e008003881b00c2030017dc0100071034018406002fb802000e206802480c005f9a0c9ec05682a4119be0d404fce826412c088b104f01c005802800f58827813002c01400780315c092047b604b005db026812f3812408f3409600b92047003d5002e5002e502ae5012ed032e9024811f481970817c0affc0be057fe05f02de102f816ef007802ef007801f6817409b7409a04bfe06102fc0417e0bdd2049004c8016a005a104e8266f00f803e020fd07cd100c80540260120009da0d1066f68334197fa0bdbd04ec0417e0b1f905cf703781a00ca063023afc07f03b01c40c203e,0xbbd0b810b2c0ad50ac00a6a0a1309c9097f092808de08ae087f083507f907a20765070e06b70660060905f405c505a30574052b04d504b40493047204510430040f03fb03e703d303bf03ab038a037603550334031302f202d202b202910270024f022c020b01fa01e801c601a601830139011700f500e000cb00a80093004a0000)) else (if page < 20 then (0x3b015a0aa054dfa2e883b015402c01458010006102a8140041b809d04c8233a01cc0b605702b4153de0e405b02b815a0ab054eb10be01fc0fa07103501980ac03caa8110042014006002d010006402355005e00f0025c01000710370194061a20cd05682a6000f907a03c01b00c805c02a220049018007c032011880124060029010007c0231002480c005e02000c8046c007f03e818409a020bf01fc0f406e02b80f806f8407c03000f8058022008ba40a100f007003174014201e00c5f80fe07d03080ec05fab8098048aa814e08802100dc05e02680c00400110025c010007f03881b0060011f004f01c009804800f6ae2aa044006002000c8046aa044009a0300100064023550220049018008003a011d6065d0260123e41ec0e806a82e22004901800800320110074780bc03e010007c02c011b0030014808003201400880325c07f01b80bc052011bc05802480f806e01f00c80465c06e01f00dc05e029008eaf07001fc0be054aa811002680c004001100300123c05b01f00ec04001f0077803801aa090028f101f00bc0540200088022fc08003f81f40d605e01f70035413806000e5f810007f03b017806e02fd5c065e805682a414dd58e065540bf04781c808404001fc0c805701f008003e004c80540240112086e406b03501900bc050027c13a0948f015c07c02000f806401dd58e0617004001c40c804d01800a728136000fd07d03d019a0bcd405f027c13a0849f04782123c06101f007c02c011fd07c83a01b1ac40c205f02a648274132096ed610103e01e2dc06ffc0fa07101d80bc05bb00c90548274133cc0e406682ec15a0a9,0x12ae127f123311e911ba1171111b10a8103510030fb90f8a0f260edc0e850e2e0de40d8d0d380cf90cc70c7d0c580bcb0b740b2b0ad20a790a2009ee09b2095b090408a2085807f6079f076006fa06a30667061205bb057f0528051004e1042003e40374031d02aa0296024c021001ee01a401750143011400e200cd008500490000) else (0x32f80176103532f83e416e0b005682a41337004001c40d604d0184d002f6a357955025c07203200f80760300178013dc1ae0a004c8252e008003c81c4092030017d682a414c088e606682b415209dfd07c83d81d1fa0db05d82741331c02a80ec04001f00eeaf07f01840be054cbe05a02b65f02ae482e01600ad054829b5819740dc03b01b80bc05a029eac70335819742e008003881b806002dd805b827c132094e805682a4111ac423c05602a00f804001f00e803ad80ec05e01f00dc04c02000f805802374014209e01b807002f580a8052d800c205c02b80640236004001840b805801058010006102e01240400198002f017003f010eec02d015bd01640ad0548253e813406002d010007402200e88013406002000e804401df20f606f035c192096d806402a014009904a02401090005802741339a09d04d02672f81972f83578819407c03b01780b401dc08cba16004001f40c205e02800835819740e2051d6065d02aeb032e819758197400bac0cba0d5ed60ec06e01f00f19c0b005002480c005e02900470307202000fe07203881900bc05001f00bc02374012006e02800f806e02f0148080033ac0cba17008802000e206e02800bc04001d008803a000c205e02480c005e019008e883241700b00548293570357570157570017341960bc05802b4149920b805802a414c0a4d5c11001780a403e019008c0017c0ad054eec030817c0a9bb00fe05f02a4001f20f606482c015397c098048,0x10ea10d210ba1061101710030f760f3a0ee30eb40e780e490e0d0dc30d840d5f0d470cfe0c980c180bdc0bad0b3a0abd0a710a4f0a0509bb09640927090208c60864080d07c407610731070206ea06d2067d060a05d805b3058e05690544050504a30409038902e2027f0236021e020601ee01a5015c010300d300a1006f00250000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x6a02dc14009f0427e83e41de0e4066dd2050824003c0180085a804800bc02400f0026a02ec14009f0427d02f81780bb059026be81780bb05b8268075b60a004e82501199741980c8032e5d0b8033019008003c81c40dc030d600cc0640016e804b80e406e03200f806e03001780b4024004dd855408f017807c02000f806401dc08aaa0a101100780317e014c08801600a3f81f40c205001d80bc04001ded617808081e40d005801bff03c01980c803f01c3c01c00cc06401c00c1760b70580087f81e0070030817c0a96003e818409201f00ce101f00dc06001f00c8044011ac4aa812e037019007c03701800bc00974814202f011004801e0049701b807c03001780a400f2e03880f805e023008cb80dc03e01800bc0540118003e41e80e7070032018f9741e0070035019b2e83800d406603073e035019afc02c4058028e0465d02d015b7817c0b704f8268114084aa812e03901b80c803e01b80c005e02d0026c0274132096bf45d105880b0051c00b104e018005802800e7163581977c01c00900380147e81b80d603b01b80c005e00e8003f81f40dc05e01d80dc0357609d04c8230117fc0fd07c832413e099bf02000fe07902f00dc05f97c2fc08003f80f80777e04001fc0e205701f00de5c07f01f00c005e02a0077203301900b80500264110084bf02000fe07102d80f80777e03f81e40e205e01f00dee0080038819c092030fd06682b415208c9d01ac07603700f80772f858010007f0308140040019cbe17003f81f40e20500187d03881840bc04d01800bc0415a0a904782132f81a80cd1e03f80ec03e01d008de02680f807603000f8074023dac1fa0f603881a4093ec0be05c02dc1640a6,0x1363132712eb129f1253121711ce11851149111710a410720fd80f650f190eda0e780e1f0dd60d8d0d5e0d150ccb0c690be90b900b390aef0a980a410a0209c3099e096c093a08e40857082807e90793076e073206d0066d063105e80591054504ee0497043403dd0386033c030002b6025001f701950166014100f7009500490000) else (0x6af08f03800a803b017808003e01de806ed2aa04b80dc06401f00ec06002f00265d0bf03f81f80f007202000e006e01f6b032e85c01f80f804001c40dc030d6065d07c82dc1520a004e82671b17e425c0d405f02ec0dc03e01b00c005e00eaaa0f006a81c2e805840a0030016808003a011a804c02400b0038012006802800c004d5e12e03901b80c803e01780b405202200f8012f011804001e40ec0490100066e8047813c09802b80f804402000765c07b0258074036e406a03341960be05b821006d0007e83e41ce0d705d82dfe81ec0e705e02ec16e084fd06d82f01760b704e80ebe81760b704d6f02f017609f04edd006a02f810801e00e7c02400f002f007fe837413a0990444e826411e0848003f81d806002f013007e5006501c00c0052008e006603200ca060f006603200e0065ed66b032e84001f20ef03e01e3f81c00cc06401f80c19742fc0fe04001b80bc03e01b8016fc08003f81ac0bc03e01dd5507f033019007eaa813609704a016c06e01f00dc06002f014eb10bf05c02c00fe078038010005001f00c0052020c6c5f906b82f81760a601b7e83e41d40d8a701b80bc059025012401d4e03701780940490070026aa01b80bc03e01800bc04001f0070034013d58e0617007603701000710370140092030bb05b82b413e08604200ebf01c00d406602f014009d04a02325c07f01f00c005e029003fd03ac17c0bc05d8268117dac1920b803f81f00ee037ed60e703e01840b2019f006a81c0098048d6065d03901a80cc05a02b6b103e81840ba0568003f41e80e606e02f3b519740fe07b03301900ad74022009e04e024009a0300106f035017c09f04c82381096e0a004f826411d74016e08e00f00637813e09a04b023ae8035017c08400f00632e037c1a80bc04e80e806dc80df06a0274132084ed60df06a02e00f8078fd07302c015a0aa05255400b8028013a80bb05b828013a099d405d82dc13a099,0x160b1598150b148b141813b2131812e612801204116a1106109310540ff10f9a0f440eee0ebf0e830e370dfb0dbf0d900d3a0cf00cb40c780c120bc90b560aff0ac00a33098c0933090408ad085607c9073c06e60676061f05c90570052404e8048f0450040603ad034702f102b50276023a01ee0195014c010000b70085003c0000)) else (if page < 24 then (0x6a031c16c0a004f827413008e04273f35785f81fc0f004001c00c805401f00efb51abc2fc08003f81900a803e01df403811abc2fc08003f81b80c805401f00ef5884780a803e01d808003e0190077e83b81c80de06a03401760b704f8210074036c6c5f9097035017606e01f00c005e02900f803bf41a80c904f8274132084e046b032e955010006102800c0040019008d54088014006002000e8064023ac0cba55408800c0040019008803b5c18e0be05c02dc1640a701b7023581974ba055404f02600dc03e01800bc040011e0465d0b0038010002000cf0235819741fc0e004000f806e02000f807401dc08d6065d0b003f81c0080010007c03bda8cba6362e803f815c09e04c00f8060020008f6a32e85c0100071032014006002dd600d50260123b81d00e706f03401920bc05802b415208e0424b80e203e01800bc04c00ee0465d2aa05841c00d403701500a003e017808003e00eb002000c204d00f8077f41f20d5be05e02ec16e0aa04d55409701b807c02f01680a4009abcba05550b003f81f80e000e8046aa02f81760b7056821003e01d00d80132e97402c00f807002781300800308140041ac0cba16004001e40c205e0260083811ac0cba16004001840bc0500100074023c08d6065d0b0038010002000e80475819742c008003c81c40c205e0100077811abcaa811e02a00f804001f00c80380092e01f00c005e023e7c12e01f00ec06002f0076b82f816e0b205702a0132086eac70332e85c01980c804001f40e20640185c010007d03881b809a030c6c55409702b813c06e01f00ec06002f00300135785f81c80e004001fc0fa064030015007dabc1fc0e004e017c0a801ce046ed32e85801c00800100067781760b7056827c134084f605d82dc14c036cba0cc0640016e007903881ac09a030d860fe078038013c07002fff03c00de02faaa0e006603200c100071037013406002d01200775819742e008003c81c405e02ddf06a02f81780bb05c02df811abc2c0080030814004001d00ce5d2aa04b81c006e032018007c03001780b401d6007e83e410006102f0140041cfc2020fe03f01f00f15541fc0f007201f80e1974aa812e03700f806e03001780b401dc08cba16004001840a002000ce5d0b003c010007003080800331e03080f805e02000f806b541700a004c825b57974023c0e006a027813005401f00dc05e020,0x1b0f1a9f1a12199f1912189f1808176e1718168b162515b2154f14a8144f13b51335129b122811f6115f11081054100a0fe80f9f0f390ec60e460db90d460cb90c460bc60b390afc0aa30a4009b3095c08c2083507dc0776072006e406b20668060f05e005a1053e04d80482040f0375031102c5027901f90193012d00d6009a0000) else (0x1fa0f906a02ec16e09fe0465d2aa04440dc05e02800f804001f008803bf01f20e006a02f01500a004e826412008c0424001c40dc06102f014009203001480800330007103081780a004d01e00c005e02000e8067a01c08cba55407001b80c805e02800ec06002f010007c009da8d5e55403901900a803b01800bc04001f00c8013e41e00de06482b815a0a904e8238108031cbe17e04001fc07602fcbe17c0a7047023007d03881b80c205e026808003a01900765f0b082000e206e03681a40bc05002680c001df20ee072037819a0bc05802b415208e0426b132e95501aa080038818406002000e804401d55022007103080a404001d008f56381997c2e008003881900a0030014e5f07c832015a0a004e8264121ac4cbe07903881900c20540180083241700b605682a414009e04c82532f84e826c07f03e80ec070037017e5f07c83901900bb05802b41520980480213b81ce0de06803241780b005682a411c0848e01b40b604d0100074035c0c1c808003f81c80e206402f014005e01f008d5409401a006002f014805c014004d6265f0b802000f207103700c35885f825c07f03881900c203e01800bc01dac42e0079038818406002ddb617e08e03f41a80be05d82e016e09f04802000fe06e02f00f004001d00a004358997c2e00e404001c40c8030016dd02aa044013c09804802100a0030016c400a0020008803800bac4cba111070020007c03700f80471a058416c0ae05401b807c030fe07a037015c09203e01b80662004d010007402200e0044001fc0fa06c030817007602fd6065d2aa01b807c03701800bc052020008c001fc0f203701800bc04c01fd6216008f03e010006101f00ec04001f008fc03801a80cd05d82a414009d04c82135884bc10007f03e81b80bc05c02a00f807997c1fc0fc070020007c020d625d008802701300500180080023974ba0161070027807c0300178080023974aa80e0037018007c02f016808002397c1fc0f807203801a808001f00835819742c00fc07002000c205e0100067581974aa811001780b4040011f906682ec1500a004e82641200848003f81b80c205702800ec04001f008df82e802a013009003080f806e03000f8046c011e04001fc0c205b02800bc04001fcba17e07e021010007f03c81b80c805e01f7e83581a80cd05d827eaa01c40a003e01780b405402000c8046c008003f81840b0020008f403811abc2fc0d404001fc0f206402a00fb5819742e011804001c40d605001c00c004001900a76a32e955010007102800c005a020008c780ae03e01b808003e011e0617e0b802000fe071030814007c03b01b80c3811ac0cba16004001e40c2020e0465d2aa05fc0dc05e02800f804001f0074b80e203701800bc054011,0x1f351eec1e521dbb1d311c9a1bd91b321aa81a5c199b1901187717dd177716f71691161e15ae153b14ae142413cd133312c0125a11cd117410720fff0f7f0f350ec20e5c0dfa0da30d400cb30c500bc30b460ab90a6009ed096d08ed087a07fa0794072406a7061a059c050f04c6044603ef036202bb023b01e4014a00e400570000))) else (if page < 27 then (if page < 26 then (0x10007c83d01920bf05b82801330007e83e41c80d405d82b4132084cb80d4057027813a09901f807ff01f20e407002b41500a004e8264120084cba55407f02000fe07903880f806e03001780a65006702480c0052026008f6b0b803f81f00710370140060029ed60fe07e83e41dc0e406a033413208ed6068708003e41e80e406a033013208403881b80a003001680a403b9741fc0f807001c40c003e01800b6aa03c015c099038818006001d00c7e83ec1f20bb04cf6b06883340f8078d620fe07e03500e206e02800f806002d00e80335885c01fc0f8038814006002dfe07002e80c003f017807ef81760b203f81f40e206e02800f006002f01680440199781740b603f80fc05ffc0b604f026007e02f00c6a82ec16e0a4fe04f024007e0370178043f817409e04800fc05e010c680f007003501760b804f82640c002f008cb81a80bb05c02dc0dc03e01800bc023abc2e00fc04001c40dc06602800c005ba80bb04f826411d974aa80f007002000c003e01800bc05b97425e0fe07e03e01e008404000c005e01ffe06a028013e09801f80ec05e018aa8071037014007c03b01800bc03e01d008df804402000e206e02800f806002f01600a001d9741e00e004f82640e206001780b00235500fe06e02f014006002f00f8074022004cb855407002f00fe07103701800a002f00f807402355022007f037014006002f00f807402397025c11e05e02dc0fe030017807c03a011eac70335819742e007f03e81c40dc0500187e83e417c0b80586b032e9550220030010007402200eeac7033581974aa80b104f01c40dc05e02800f805e02c0100074023ac0cba5540b881b80bc05001800bc04001d008d5405d01b80a003e01d80dc05e02900e8046aa02e80e203e01d80dc05e02900e8047501760b605802b815a0a904c8218109c08d6065d2e815501fc09e037014007c03000e804401ddac1fc0fc04001b807602f010007c03a00eed617e07f03f01f008404001b805e01faa817103880f805e02000e80472e955027413607f02d80fe07901f00ec06e03201880bc03a004aa812e08f01c40bc03e01800bc04001f00880380095500e205e02800f805e02000f804401c00800265d07002000fe07103701900bc05002680c005e02d010007c033a80bb05b82b415209f0427c83781920a9050027c132084ed465d07002000e206402800c005a02000cf101f00ec05e02d010007402200eaa806e02800f806002f010005c02200e00500135019a0a9050027c13a09904257e2aa03e419a0bb05c028013a09904200132e85c01f008003881900a004901800bc05ba80c905682a414009e04e82641090007102680ec05e02d00ef4038b9c08d5e55403f815005e02d014808003e0190024001c40dc04901800b4052019,0x1f7d1f191ea81e421db81d1e1cc71c541bd41af91a861a1319d7199818fe189818421791174516ef16c0166a1614158715091489144d13cd134012d0124311a91129109c0ff50f750ee80e5b0e1f0dac0cd10c370baa0b2a0aad09f9096c08ec088607b80711067705a9055304f0046303f4035a02f7026a01dd016d011700630000) else (0xd6207f03e81c40c205601d807c023cfc1fc0ee0720350174099048023810808103f01c40c2010d6216007002000c205e028008003bc08d6065d02f00f807603000f8074032011f003901c00c205402800f8076030010007c032011005002000c004f004001fc0e003e01d80c004001100700175795501fc0f004001c00c806102a00f807601f00e8047f41f20b005076b3441744aa817809b03f816c09d04c821010007f03c81b80c205e01f00c8009ab82c00fe07c83c013208003f01c00c205e0280080023d00e046af0bf03500fe07903201840a803e8003f41f20e406a032411dd00e046b032e81fc0f206101f0083811ac0cba5d02aa02601200800308140060020fe07903701840a003e01b8074033fa0d406482dc1580a004e8264120084e8070235819740fe079030817807c020008eec357058010006102f0140040019d5e5d008883f81e007903801840bc050010007c01dc08d5e5d008883f810007903081780a002000f803aaa04041e00ae04201c40c002fcba0fe07e03c01c00ba05b018006002fcba17007f03f01f008003881b80a0030016e5c097035016e0ac03700f806002f008e362fc83f81f80da06a02f81760b70548274108036cb855405d02d815c0ac05400c005e011fe07e03e015809e048021010007103700c005e02c00865d2aa03f81f80f004001c007c03001780b6aa04041e00ae05682100c1fa0e405b82c015a0a905382135819741f20de06402c015a0a904c024011c084fd06f03401920b705802b415208e0427803801a20b005682a4121abcaa811e07001fc0c0054017808003e004d405f02ec16e0b005682a41097007e03801aa08003881b80c00480187f03f01f20f007002b413e090042018006002f0085c015a0a904c024010808003881b80a0030cba17007f03e01c0071037018006002fcba55407f03e01e00e0040018006002f0100047f01f00f00700284120080037018006001e00c8043a01bc0d006482d81600ae05682a4109fc0a804f024007e02f0140043f01e00de068032416e0b005682a4109f00f006f03501a00c805802b41520980480213581974aa80fe03700f806002f010007c032011aa806000c5f8056024006202fde04f826813208e043fe83e41c80d405b82a413a0848003e41e80d706482a7f41f20e406a02ec15a09d0427e83e41a809d04ce5d2aa03f81f80f004001c007c03001780b401d7007e038010007103701800a00300168046e00f807002000e206e030014006002d008fe83e01c80e006a02ec15209d04cc041f80f8078038017fdacd6065d08003f41f20d405f82b8152099ed60fd07c83b81c80de06a033417e0990477e03e41c80e006a02b415009d04c8242020f8078038017e0ae05682741330107e832417e0ae0568274132084cba101078038017e07103000c005e00e,0x20201fad1eec1e791dec1d141c8a1bd61ba71aa519f11964190d189a18001791171416871614156d14c6146013e0135312d3122c11ac10fb106e10150fb20f180e9b0e450db80d550cd70c330ba80b280a8e09ea096d090a088d07f6075c073706f806af064c0602059f056304c9043e03b3034302f9026c01df016200f100800000)) else (if page < 28 then (0x1dace7e0fe07803901a80c904702040fe061f001776b08003901c00d404e823810807c03c4001fa0f907203801a809d04702135883f81c0081038c001fc0fd07c83901a00cd04c823b2e83f01c008003881b40c805001800b4040019d705f02ec1700b70536ed07f03f01c0081038f3f07f03f0102071030f002600c001880027413208003081780a003e010007c0237e8ba20f807803b81c80e006f03501600980480210058028f907803901c00d405882b815009d04c8243581974bf05540880400060020008df808003e41e80f0072032015009002800c004001900a003b581974bf00fd07c82a40590007e83e41e00e406682b4150099d5e5d009604702300e003e01e00c005402800c005a02000e804802200ed1065d07e83e410007103701840bc05001800a4041ac4cbe5fa2e885c01c80a904c024010808003881b80a0030d6216007c82000fe0610280080033ac0cba0fc07c83c01bc0d005802b815a0a904c0240109c0cd6065d2aa038010007903880c0040019008e5d07002000e206001480800320110076b032e85c01fc0f8078038017c0b005702b415209c04c0240108080038eb032e95501fc0f004001c40c20300100064023748aa811807383801520a104e026012008404001840bc05802800e00400190080012aa04780fe037010007c03a0110025d206a02f816009904802100c2021d6265f2aa021010007f03881b80c2030010004758997c1fc0f806a02000e206e01f00c358997c0f207103080c0041ac0cba57e2aa03f81f20e405f82b815209d04c8213f81fa0e406a02fc1600ae05682a413c0990427e83901a80b705802b41520990425f807c839019a0b705802b41320840146b032e95501fc08003881b80c202901000475897441c80ac05402000fe07103080c0032011d625d30b803901520980480210100071037014006197423c11007003500fe07b03b81c80bc05402800f806002000f8047a01ac0cba17007f03c010007e03881b80a0030014f6a2e9155413c01eba455507f03e016c09004001b80c205e01f00ec064010ed60fe07c01c40bc05001f00dc060029dda0fe07c0380102071d620fe078038010007101f00a40320110076b12aa03f81080800388184052019008f6b07c83901a80c904701f358858410007f037015007c02000f806401dac42220fe078038010005001f00c0052020eac7030b802000fa0710370140052011d6255404001e40e202d0100064023ac410007f03881b807c037018007c032011fe070017c03f3a09904001840bc05001f00c004001f008e5f04001fc0c205001f00ec040019d6065d0b0038013c08003081780a001e00c8047811974aa80e0040015007c02000f8064009ac0cba0e0054027013009004001c40dc06102f00c005a0200086b107002b013c09c04802000fe06102800f807602c00f5d02b015009003f81f40e206e02800e802000cd6065d0b004041fc07e03081780a0020d6065d0bf82000e206e0308178060020,0x21e52158214320c3205220131fa21f081ebf1e731e271df81d6d1cac1c221baf1aee1a951a24193c189517d4176116ad1613159314ab14111302128f121c1182110210a910020f6b0efb0e7b0dee0d540cad0bd20b2b0aec0a3809b8096c08df085f0806077906ec066c05f9056c053d04b3044003a60319024b0197010000800000) else (0x1dace8073f3811ac0d5e68732f1974c6a5d02aa03f81e00e406a02e015c0a104e026412008403f81c00dc06403081780a8050017808003000e0026352e883f81e00e4070035013c09c04c8240108070010003a000fd07c83c01c80cd056826411e084cba5d107f03c01c80e006a027813809004202000e0049010003bc01a80b005682a413c08403f81c007e01ecba16107f03c01c80e006a02c015a0a904001c00bc050010007c02200eed673f07f03c01dc0e406a033413208e04081fc0c39741fc0f0070035013c09004001c004001d008003b2e83c01c00d404f024010007f03801b80bc04d018008003a00e,0x76d059b04da045c038e0304021c017500ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1801 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5392 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x8000000000180000000000000040000000000000000000180000000008000000000600000000020000000000000000000000001000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001001000100000010040021201001080014012401100000000800101004010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5393 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5393 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5393 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5393 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5393 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5393 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5393 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5393 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5393 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5393 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5393 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5393 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5393 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5393 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5393 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5393 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5393 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5393 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5393 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5393 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5393 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<5393 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<5393 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<5393 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<5393 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<5393 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<5393 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<5393 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 9, refAt (1792+i.val)<5393 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1801) : refAt i<5393 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5393, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1801) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5393, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1801
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66701bec252c06fb03e101bec239c06fb005b01bec0df40879034d80db80d3613aa034d81eb80d360dea034d85c680d36077e034d830e80d361196034d86fe80d36069a03a780d480e9e074e04ef805f813be0d7604ef816d813be157e04ef81c8813be096a04ef8268813be130204ef834a813be097204ef809a8193a096b008f035940e9e108a03a786b680c7a069b03bf01a6c1874069b0d2101a6c1354069b036101a6c0054069b0b7101a6c1a94069b04ef05224008e171a002381e18008e077e0023830e8008e1196002386fe8008e03560023856e8008e061a002381d38008e069a002384598008e004604b580d6812d60cea04b584b2812d6072204b586dd812d60a3204b58190812d6025e031e8011c1824004700b50011c0f5c004706f50011c187400470dfd0011c2c64004708210011c00cc004700350011c1344004707e30011c1d4c0047002b0011c2914004704210011c008c096b0991025ac06cc096b0093025ac2f2405e1034d80e880d360b16034d83eb80d36077a034d86fe80d36077e034d830e80d3611b6034d830480d361a42034d826a80d361632034d81b080d361482034d85b880d360066034d802a80d3600c6034d840580d360642034d83b380d36069a04b58056812d60fb604b5818f812d605b604b581d681e62074f0dfd01d3c0f0c074f03bf01d3c1874074f08db01d3c1824074f08cb01d3c06ac074f0bd301d3c1d2c074f081501d3c0314074f00bf01d3c06b4074f053301d3c19d4074f019901d3c00b4074f002b01d3c30ec074f08b301d3c0e44074f013701d3c1344074f03df01d3c2c14074f087101d3c12e4074f099101d3c1c5c074f01b301d3c0e9c165103db84d380f6e09c603db81e180f6e077e03db830480f6e0c3a03db846580f6e1bfa03db85cf80f6e035603db865180f6e036e03db84ea80f6e096a03db80e880f6e025603db809380f6e0dd603db838880f6e0ec203db839880f6e0e1e03db845980f6e10ae03db865f80f6e035a03db833a80f6e00f603db84b280f6e072203db86dd80f6e07b6085b86db8216e08aa085b84c08216e1952085b809a812e210af07cd042bc1a2c10af0789042bc339c10af0e0d06fa41c3e012e070f81df81c3e0c3a070f869081c3e09aa070f844e81c3e197e070f830381c3e077a06508375c049c0dd7012b0375c07440dd703bf0375c18740dd70dfd0375c14340dd706f50375c178c0dd706890375c339c0dd7090b0375c0eb40dd70df50375c265c0dd70e0d0375c33a40dd704d50375c216c09a104b586fe812d6078604b581df812d60c3a04b5846d812d60c1204b585cf812d6035604b5842b812d60dd604b58388812d60e1e04b580d6812d60cea04b5803d812d6096a089383e68224e112608d186db82346099e08d186e382346018a08d1844d8234609de0a448449c0e44112709570449c37f4112700970449c232c112705fd0449c04d41127064f0449c194c112706950449c2a54112704d10449c2b84112706b30449c21140639070f804b81c3e11b6070f865f81c3e0ca2070f81de81c3e0c0e070f819f81c3e0e1e089382a78224e018e08938468830420dd70dfd0375c236c0dd703c30375c0efc0dd70b9f0375c06ac0dd706f50375c1bac112701ad0449c12d40ce906eb86fe81bae012e06eb846d81bae197e06eb83dd81bae0e3e06eb81f281bae0a1e06eb830381bae077a06eb832881bae067206eb819d81bae112606eb846881baa10af03bf042bc182410af061d042bc348410af04d5042bc32fc10af0361042bc2dc410af08570652c234418210ca386fe8328e012e0ca384d38328e09c60ca385098328e07860ca381df8328e0c3a0ca3846d8328e0c120ca384658328e173e0ca380d58328e11e20ca3826b8328e0d7e0ca381958328e09a20ca380958328e024e0ca3845d8328e19460ca58286832960fb20ca583b083296197e0ca5839883296035a0ca5833a832961a420ca584b28329607220ca586dd832960a3203da8651c04ac194701d10651c37f4194700970651c0efc1947061d0651c236c194705e30651c1a24194703ad0651c33f4194707990651c3484194704d30651c21fc1631048383408348a065706090195c005c06570dfd0195c025c065708db0195c205406570bd30195c0cec065707530195c00ac065700c50195c0474065700bf0195c2644065705110195c11fc065704830195c0db40657032b039441c9e155e072781e181c9e077e0727830e81c9e0c120727870981c9e1bfa0727846d81c9e0c6e072785cf81c9e03560727820b81c9e0de6072783dc81c9e0a1a072781fc81c9e07ae0727865f81c9e035a0727833a81c9e1a420727869f81c9e15160727865181c9e096a072780e881c9e0bc6072786fa8214a096b08b3025ac19cc096b0957025ac2a2c096b0391025ac232c096b0dfd025ac2e7c096b01ab025ac3854096b0135025ac12d40e4f04b90393c17f40e4f09f50393c1c9c194b0cf10652c329409a10e1581c8838560c9e0e158329838560d2a0e15854a83856194a04d08651c2a2c194708b30651c0e44194703d70651c232c19470dfd0651c2e7c194708f10651c21c4194705190651c37fc194701370651c12e41947072f0651c328c1c2b0575070ac047412e10e1386fe8384e11b60e1381e18384e077e0e1382a28384e0c6e0e1385cf8384e03560e1381e58384e144e0e1385588384e14560e1381e78384e07a60e13820b8384e0faa0e1383dc8384e0b160e1381fc8384e197e0e13804b8384e00ee0e13833a8384e1abe0e1385ea8384e0d120e1384b88384e1bbe05748708c29f41c2308c70708c2e841c2308cb0708c065c1c23019f0708c15141c2303d10708c0f341c2303c90708c0f141c2303c10708c2abc1c2306370708c37f41c230b9f0708c06ac1c2303c70708c0f2c1c230a270708c2ac41c230a290708c28ac1c2303cf0708c0f4c1c2304170708c1bcc1c2307d50708c13dc1c23058b0708c0fe41c23050f0708c2b3c1c230e0f0708c1ee41c21) (ReplayFast.packedGroup 3 0x8db0058c232c01630a7d0058c2e7c01630d210058c13540163081b0058c005401630b710058c00cc016300350058c018c016300690058c0274016300b101bec0c7c06fb037d01d3c0f84074f01b301d3c023c074f03a70277c22ec09a103e1846d80f86101a03e1864782642074f0dfd01d3c023c074f009301d3c1344074f02f101d3c209c074f039301d3c0c84074f06a301d3c1734074f069f01d3c193c074f071701d3c0664074f066302fd40df609aa037d86fe80df60356037d826980df60896037d83d580df6179a037d845d80df6036608ce8058c0744016303d70058c1bd40163058b0058c37f401630b9f0058c02b40163012f0058c0ecc016303210058c02c406fb03ed01bec291406fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b802a800ae00d2002b81be800ae09a2002b81d3800ae170a002b84c8800ae00560c8e81d3c162c074f0dfd01d3c236c074f01b301d3c024c074f0a0901d3c0bc4074f04d301d3c2f24074f039301d3c11e4074f019501d3c0594074f06f901d3c068c074f0cf501f940df6011e0bb88058c074401630b8d0058c37f4016303bf0058c18740163) (ReplayFast.packedGroup 0 0x2b82c5800ae1bfa002b846d800ae173e002b833c800ae006a))))
def a0 : List (Nat × Nat) := [(17,0x32e18d01fc0f0072035019809e04e026412008403f01c00c205e028008003e004), (21,0xe2a65c2fc15502000fe07802e015a08403f01c00c205e028012406002000f8074022004), (88,0x1c54cb85f807f03c01c80d406682b013209004202040fc07003081780a0049010007c03a004), (405,0x5d0078027813808003f81c00dc06102f01500a004d010007c022004), (422,0x3571970bf00fe078039019a099048021010007e03801840bc050010007c03a004), (446,0x1cf825c03b01800bc03e00e), (493,0x3571970c680fe07803901a809e04e026412008403f81c00c205e028008003e004), (496,0x55408f01b80c205001f00c005e02d010007c022004), (577,0xf007001c00c0018), (602,0x2aa05840bc03b017807c03a011), (885,0x6ed32e17e01fc0f00720334138099048021010207f038018404001f), (903,0x2fc02b012007f03701780a002f00f8074024004), (915,0x35798d01fc0f007203801a809c04c824010807002f008003e004), (1800,0x31a83f81e00e4070035014209c04c8240108070), (1801,0x65d31a03f81e00e006a01c00bc050010007c03a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b183dc806c60c3a01b1831b806c6082e01b181fc806c60a8a01b18558806c607a601b184c9806c612a601b18557806c6178201b186b2806c6018601b18060806c6035a01b18271806c6036e01b184e3806c6001201b18054806c60bd201b18403806c608a201b180d88170e0d1205c380ca8170e196a05c385888170e0aea05c380cc8209209c7033d0271c0f3c09c706f30271c264c09c709530271c151409c708f10271c0f9c09c708150271c175409c706930271c066409c703490271c367c09c70b110271c1a2409c70195041e402c61bfa00b1831b802c6078e00b181e5802c6079e00b1827b802c60a8a00b181e8802c6079a00b181e4802c6078a00b181e0802c6144e00b1820b802c60faa00b18287802c6159e00b181fc802c6156200b181e9802c60b1600b18379802c6005600b1821c802c6132600b18461802c612a600b180cf802c6155e00b185cf802c6016204e382718170e03a205c3842c8170e10a605c386ff8170e121605c384828170e11e205c381ee8170e119e05c384b28170e09de05c3819e8170e138605c380048170e015205c383a08170e006605c380148170e08a205c382eb8170e069205c380ca8170e156a05c383fd8170e03320b108277c242c09df03ad0277c265c09df09050277c248409df05450277c0f4409df03cd0277c0f2409df03c50277c0f0409df065b0277c272409df00bf0277c13bc0b8708b502e1c11640b8709e902e1c06fc0b8701bb01d9413be1bfa04ef80d5813be04d204ef8225813be07b604ef8137813be012206c28271c37f409c706370271c0f2c09c703cf0271c13dc09c705450271c0f4409c703cd0271c0f2409c703c50271c0f0409c70a270271c105c09c707d50271c143c09c70acf0271c0fe409c70ab10271c0f4c09c7058b0271c248409c7002b0271c10e409c709930271c230c09c709530271c067409c7019f0271c2f0409c700c10271c02fc09c7034d0271c06dc09c709570271c271c09c703f30271c2b9409c7033d0271c270c09c706970271c201c09c701ad0271c01dc09c703fd0271c1a2409c70d4301ff40fce0a8a03f3851380fce07a203f381e680fce079203f381e280fce155e03f386fe80fce0d7203f3835d80fce07fe03f381fe80fce156a03f3869f80fce1a860d2681a6c0f44069b03cd01a6c0f24069b03c501a6c37f4069b08f101a6c0f9c069b074b01a6c30ec069b01ad01a6c01dc069b007b01a6c063c069b03ff01a6c0ff4069b0a5701a6c22cc069b039101a6c2824069b017701a6c05d4069b087101a6c1cbc089d00b186fe802c60c6e00b181e3802c6079600b181e7802c609ee00b182a2802c607a200b181e6802c6079200b181e2802c6078200b18513802c6082e00b183ea802c60a1e00b18567802c607f200b18558802c607a600b182c5802c60de600b18514802c6005600b1821c802c6132600b18461802c612a600b180cf802c6155e00b185cf802c60f9200b180f0802c60162034d80db80d3612ae034d84e380d36069a03f380e880fce025603f3809380fce10b203f3842980fce169203f3867380fce121603f381d680fce120a03f3846780fce132e03f384b280fce07e604e3845a8138e08b204e384408138e11c204e383a78240a07e701cd01f9c248407e703c701f9c0f2c07e703cf01f9c105c07e703c901f9c0f1407e70dfd01f9c06ac07e703ff01f9c112c07e703a701f9c0f6c07e703fb01f9c1b1c07e7005901f9c213407e70b7d01f9c00bc07e700c7037640f6e182a03db80c380f6e0e2e03db838a80f6e02fa0a6a81a6c0f1c069b054501a6c2abc069b019f01a6c00ac069b043901a6c18dc069b03cb01a6c0f3c069b041701a6c0fe4069b01e101a6c02c4069b01b701a6c271c069b03d101a6c0f34069b03c901a6c0f14069b03c101a6c1f24069b0ab101a6c0f4c069b058b01a6c2484069b07d501a6c0c9c069b06f301a6c28ac069b0a2901a6c289c069b08c301a6c37f4069b0b9f01a6c2eac069b00c101a6c0474069b00f901a6c1a5c069b03fd01a6c0d3407b7024b01edc0e9c07b7047d01edc1b2407b70b7b01edc2fe407b701cd01edc262407b704b701fd40e9e12a603a7804a80e9e012203a7821680e9e07f603a781c980e9e0b2a03a7845d80e9e0b9a03a7838c80e9e0e2e03a780a780e9e0aa603a781d480e9e16520aba81a6c02a4069b092101a6c067c069b035901a6c2dac069b00eb01a6c372407e100b182a2802c607a200b181e6802c6079200b181e2802c6078200b183e4802c6078e00b18558802c607a600b182c5802c6124200b181e5802c6079e00b183ea802c60de600b18515802c6145200b18513802c6132600b184a9802c60c6e00b186fe802c611e200b181f3802c61bfe00b182e1802c60bc200b1808e802c607fe00b18009802c61ace00b18364802c61b3e024a8009c02d4002709210009c0254002700910009c10b4002703fb0009c2cbc00270ba90009c0634002701990009c1084002700130338400ae033e002b8557800ae0c6e002b853e800ae1bfa002b80cb800ae118e002b85d0800ae1c22002b81e1800ae077e002b830e800ae0c12002b84ec800ae11b6002b8709800ae0906002b8011800ae1422002b853b800ae127e002b8621800ae082e002b8379800ae0066002b801a800ae017e002b86ad800ae0a1a002b81eb800ae07b2002b84b6800ae0fd6002b84b9800ae0aea002b804b800ae09a2002b80cc800ae0ea6002b8485800ae1722002b8674800ae098a002b8375800ae15e6002b860480baa004701970011c120c00470aaf0011c29f400470ba10011c0f0c004703bf0011c1874004706090011c384c004708cb0011c37f4004701ab0011c1c9c004709a70011c138c004703db0011c2e34004700230015c06dc005709d50015c0d34005701d10015c02c4005708b30015c00ac074f01ad01d3c19d4074f007b01d3c2594074f039101d3c36ec074f032101d3c04bc074f031f01d3c36dc074f045501d3c32a4074f098101d3c05cc0975) (ReplayFast.packedGroup 3 0xdfd0058c18dc016303c30058c0f1c016303cb0058c0f3c016304f70058c1514016303d10058c0f34016303c90058c0f14016303c10058c289c016304170058c1f540163050f0058c2b3c016303f90058c2ac4016303d30058c162c016309210058c1bcc0163002b0058c10e4016309930058c230c016309530058c06740163019f0058c2abc016300b10271c187409c709d90271c0cf409c701b10271c074409c7012b0271c049c09c708590271c214c09c70dff0271c2d2409c7090b0271c0eb409c709050271c23c409c703dd0271c259409c70ce70271c270c09c707410271c02fc09c703550271c1bb409c704010271c2d9409c701bf0271c240c09c70ac7058e406c6067a01b181e5806c6079e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x92102e1c10e40b87099302e1c230c0b87095302e1c067c0b8703d102e1c0f340b8703c902e1c0f140b870aaf02e1c37f40b870b8702e1c2fbc0b87011d02e1c06b40b87007702e1c01ec0b8703ff02e1c0ff40b870d3f02e1c28240b8704e302e1c0a9c0b870d2702e1c113c0b870aa502e1c3504051904e386fe8138e035604e383e98374a0163) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x60902e1c1a0c0b8701f102e1c00ac0b87025b02e1c18dc0b8703c302e1c0f1c0b8703cb02e1c0f3c0b87041702e1c0fe40b87054502e1c2ac40b8703d302e1c162c0b87) (ReplayFast.packedGroup 0 0x2e1c02c40b87))))))
def a1 : List (Nat × Nat) := [(9,0x1978c6a55406f02b413e09004202000fe061028013407e02f0100074020004), (17,0x18d01fc0f007203801a809e04e0264120084038008003e004), (21,0x3f81e00e4070035014209c04c8240108070), (88,0x2fc83f81e00e4070035014209c04802100e001d), (216,0x65d2e803c01c80e006a02f813e098048021010007002f008003a019), (422,0x6b034397442200fe07803901c00d406602f813809004202000c205e010007402200e), (467,0xcbc63507c83901a80be054827c12008403f80fc05e010), (493,0xfd07d83e41c80d406682ec15209f), (505,0x65d2e895502200f007003781a80c804c024011c0840380124040011), (625,0x6b032e83e41e00e406f03401600ad0548260120084), (631,0x8003f41f20f0072035019a0c8058827c13009003f81c00dc061028012406002000e806002200e), (737,0x2fc83f81e00e4070035014209c0480210100070)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5819380296067a00a5846d8029614fa00a580d58029611e200a5818380296002e00a582de802961b3e00a581898029606b200a5818880296141200a5816b802960eee00a5842e80296137a00a584df80296032a00a580d1802960b9600a5802580296014a018383168060e07e2018380c180fda06230dfd0188c236c0623033d0188c16f4062303150188c005c062306370188c0fe4062304170188c2844062309a70188c1a0406230bed0188c01a4062303110231c095408c703c70231c0efc08c701ab0231c135408c706950231c17c408c70ae9026740b9e03a202e781df80b9e0c1202e7819e80b9e1bfa02e7830e80b9e11b602e784c980b9e12a602e782e380b9e036e02e784ab80b9e05ce046381a58118e09aa046385048118e09a6046386f08118e06ae046381d68118e0e820463842c8118e0de609d481a5c0cf4069708db01a5c0d840697001501a5c1aac0697046701a5c06640697003301a5c00a40697006301a5c2c44069707dd01a5c117c0697019501a5c02f40697046301a5c11440697034b028fc20240a3d02e780e880b9e067a02e786fe80b9e11b602e7842980b9e0f9a02e7837980b9e0dea02e785f680b9e13aa02e7801980b9e005202e7840380b9e0d3e02e7834b80b9e05ce06bb85048134a0b8f01d102e3c264c0b8f095302e3c23c40b8f06a502e341ae6077e06b9830e81ae6035606b9833a81ae614120d208352c07440d4b08590352c35a410a505c781df8171e0c1205c7819e8171e0c3a05c783e68171e0de605c785f68171e09ae05c780198171e005205c783f18171e101605c783f38171e033205c781a48171e09aa05c785888171e141205c780ca81dda05db019f0176c00ac05db04390176c230c05db00b10176c0efc05db06090176c067405db09d90176c0a6c05db03c70176c0cf405db0dfd0176c187405db08db0176c264c05db09530176c2abc05db06370176c2e7c05db01ab0176c171c05db06810176c0fe405db03170176c105c05db0a110176c284c05db0a050176c170c05db0bed0176c00cc05db00290176c015405db009d0176c0bb40d4b01b70352c27540d4b069f0352c0b8c0d4b0d470352c28240d4b02d70352c0d5c0d4b05d70352c1dcc0d4b095f0352c028c0d4b0b370352c31440d4b0949052241a7e0012069f819e81a7e06c2069f800a81a7e0d56069f822f81a7e0332069f81b881a7e1622069f852281a7e032a069f80518114205db002b0176c10e405db08c30176c02c405db019f0176c0efc05db06090176c067405db09d90176c0a6c05db03c70176c171c05db06810176c170c05db083b0176c1db405db033d0176c37f405db061d0176c236c05db09930176c2abc05db08f10176c0c1c05db02ed034fc16f41b3d05c381df8170e0c3a05c386fe8170e035605c3833a8170e1a4205c386a38282205db03bf0176c187405db06090176c0c1c05db00170176c18dc05db03f90176c0c5c05db04170176c284c05db0a050176c1a0405db03c70176c0cf405db0dfd0176c236c05db09930176c254c05db0aaf0176c2e7c05db01ab0176c0c4c05db05c30176c0d6405db0bed0176c16f405db00330176c00a405db01090176c0c5405db0aa50176c0bb40d3f0695034fc351c0d3f0a09034fc0b5c0d3f0777034fc26fc0d3f0195034fc02940d3f0b11034fc29140d3f019902af41a5612160695834081a5617da0695803481a5600660695831b81a5607f20695819e81a561bfa0695846d81a5614fa0695826a81a561aa2069581b081a560d560695804881a5608be069580cc81a5606e20695817c81a5615e6069580c480fb20b8f019f02e3c00ac0b8f043902e3c230c0b8f00b102e3c0efc0b8f060902e3c06740b8f09d902e3c0a6c0b8f03c702e3c18740b8f099302e3c254c0b8f0aaf02e3c37f40b8f01ab02e3c171c0d2b0957034ac19c40d2b05fb034ac06b40d2b0675034ac34840d2b0667034ac22fc0d2b05f9034ac22cc0d2b0673034ac1c6c18d106718490819c615ae0671847b80c0a0ccf03bf0333c18740ccf0dfd0333c06ac0ccf01ad0333c19d40ccf0d210333c34fc1a4d05fb86fe817ee11b605fb831b817ee143205fb83c980fca0b8f019f02e3c00ac0b8f043902e3c230c0b8f00b102e3c0efc0b8f060902e3c06740b8f09d902e3c0a6c0b8f03c702e3c18740b8f099302e3c254c0b8f0aaf02e3c37f40b8f01ab02e3c23c40b8f01b502e3c0c340b8f05fb02e3c06b40b8f067502e3c34840b8f05c302e3c22fc0b8f08b302e3c0e440b8f0d3f02e3c28240b8f091302e3c05dc0b8f087102e3c34a40b8f06f102e3c2f640b8d030d849080c3615ae030d847a80c320bf70dfd02fdc236c0bf7063702fdc1d2c0bf7061f01f94170e077e05c3830e8170e1bfa05c380d58170e035a05c3833a8170e1a4205c3845f8170e14be05c384598170e072205c3869f8170e141205c384388170e089e05c383978170e07460c5681f9c1d2c07e70bed01f9c275407e700bf05ca40a6e067a029b86fe80a6e077e029b830e80a6e11b6029b84c980a6e12a6029b82a280a6e07a2029b855780a6e0c6e029b81e580a6e1562029b81e780a6e07a6029b820b80a6e0de6029b83dc80a6e0b16029b81fc80a6e1242029b80d880a6e03a2029b842c80a6e10a6029b86ff80a6e1216029b81d680a6e120a029b81ee80a6e12ca029b800480a6e0152029b86f180a6e1bc2029b801480a6e1bbe029b822880a6e0d56029b80ca80a6e03320b108058c00ac016304390058c264c016309530058c067c01630aaf0058c1514016306370058c0f0c016303c70058c0f2c01630ab10058c0f3c016303d30058c105c016306f30058c162c016303f90058c2484016300b1014dc096c053701f1014dc1a0c05370609014dc170c053701d1014dc04ac05370127014dc216405370853014dc37fc05370b49014dc242c053703ad014dc0a6c07e708f101f9c0fcc0bf70ce702fdc02fc0bf706ed02fdc06fc0bf70a2302fdc2c740bf7090d02fdc2b1c1205) (ReplayFast.packedGroup 3 0x9530051c230c014709930051c02c4014703bf0051c1874014706090051c2764014708db0051c0cf40147029b0051c0f1c014702ed0051c0744014706b90051c0b9c014706810051c0fe4014703170051c2fb4014704170051c00cc014700290051c01540147009d0051c284401470a130051c2814014700a50051c06dc014709d50051c1a7c014702e30051c2824014702d70051c0d5c014707730051c175c0147095f0051c028c03070b3700c1c3144030709490522402960c6e00a581fc80296082e00a584d380296098e00a586fe80296078e00a580e8802960d7200a5855780296077e00a5830e802960c1200a583408029617da00a5803480296005200a5819280296107600a583b6802960d1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa383ea8028e0a1e00a383028028e15f200a385588028e07a600a382c58028e145600a3856b8028e145200a385578028e173e00a387018028e15fe00a3857b8028e045600a3866e8028e15c200a386b38028e17f200a381268028e049600a3808e82e4200570aaf0015c18dc00570dfd0015c2e7c0057019f0015c00ac014704390051c06740147) (ReplayFast.packedGroup 1 0x28e0c6e00a381e58028e079e00a3827b8028e0a8a00a385138028e1bfa00a381e88028e079a00a381e48028e078a00a381e08028e082e))))
def a2 : List (Nat × Nat) := [(21,0x1fc0f007203801a80a104e0240108070), (81,0xcba0fe07803801a80a00480210100070030808003a010), (333,0x32e97e01fc0f007203801a80be04f8260120084038008003a019), (390,0x1fc0f006601c00c205f), (421,0xba00de04f823810206102800c005e02d0100074032011), (505,0x7022aa02000c205e028012006002000e806402200e), (737,0x6342fc15501e00be04802100c0031), (765,0x5d0078032010007003081780a00300100074032011), (819,0x31a17e01f00f007003781a80c804c0240108031), (824,0x1fc0f006401c00c205f), (847,0x1bb023811806f027c11c05002480c005a02000e806402200e), (850,0x3b583f81c80d40648238102061), (860,0x18d0bf010005f024006202f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa385028028e078e00a38051802c6058a00b1857f802c615ee00b18267802c60be200b1817c802c6195a00b18361802c605ae00b18171802c61a8e096a8051c0f0c01470dfd0051c06ac01470cbf0051c1c3c014706750051c351c12d5000b80158002e155e000b80518002e0786000b81df8002e0c3a000b83048002e001600b18309802c6067a00b180588042e15fe010b857b8042e099e010b814d8042e09a2010b81ae8042e021602d581eb80b56171a02d5837a80b56105202d5856b80b560a6a02d583228291202170dfd0085c02340217035d0085c0d540217033d0085c24840217010b016ac17a405ab05d504ea40a6e077e029b830980a6e0c3a029b816a80a6e0366029a8058c028c016303c30058c0efc0163000b0058c184c01630dfd0058c1874016308db0058c182401630aaf0058c29f401630b9f0058c06ac01630ba10058c182c01630e130058c02c4062703d70189c2e34062706f30189c1bd406270d5d0189c0314062700bf0189c12d4062706310189c2b9c062709cd0189c1344062704cf0189c06cc062701ad0189c19d406270d3b0690402c6078600b181df802c60c1600b18304802c6067a00b186fe802c60c3a00b1846d802c6012e00b1805880c4e14220313850980c4e0656031384ea80c4e0c960313800480c4e0152031382da80c4e0ef6031381db80c4e032a031380e480c4e005a0b668058c37f4016300970058c0f0c016303bf0058c1874016308db0058c18dc016301ab0058c13dc016307b90058c2e54016306b30058c0314016300bf0058c1344016306310058c310c01630cbb0058c133c0163070f0058c06b4016306750058c22f41a75000b86fe8002e0146000b81e18002e077e000b830e8002e11b6000b83048002e0056000b85578002e173e000b80d58002e1196000b80588002e12a6000b857f8002e15ee000b84c98002e162e000b82678002e0366000b816a8002e09a2000b83618002e09aa000b800580c4e07ae031385c680c4e0de60313865680c4e14260313826980c4e157e0313856b80c4e12d6031381c880c4e05da031384ab80c4e062a0313868680c4e0bfa0313854a80c4e026a06528005c0f0c00170dfd0005c2e7c001709930005c254c00170b170005c06cc001708db0005c1b0c001704d50005c2bfc001704cf0005c2bdc001701ab0005c248400170ae10005c042c001702ed0005c06dc001709d50005c0c44001703130005c0c540017007b0005c002c069b004702a740c5609aa0315845980c5609a60315855f80c560ce6031584fa831a2062709570189c1354062708cb0189c37f40627068b0189c0c7406270cad0189c05ec062704d30189c2afc062709550189c0e44062706530189c04d40bf90311849080c46154a0311808e82112060f08db0183c1b0c060f04d50183c22cc060f0cad0183c19e4060f04d30183c2afc060f00690183c19cc060f01a7023540bb6132602ed84a980bb611e202ed826b80bb60e9602ed840a80bb6035a02ed833a80bb6033202ed868f8204202170dfd0085c2b84021709210085c2e7c021708db0085c1b0c021704d50085c0efc021706370085c1bcc021707b90085c0f5402170cad0085c134c02170abf0085c25ac02170d710085c26240217073d0085c2a94021700ed0085c01340217010b0176c1dec05db08410176c18e409cd02d581df80b560a8a02d5831b80b561bfa02d585cf80b56079602d5855880b56145202d5851580b56178202d581e780b5607a602d5856b80b56023a02d5805f80b56018e02d583ea80b560f7202d582c580b561abe02d585fc80b5616f602d584de80b56184202d5834480b561bbe02d48058c37f4016300a30058c0f0c016303bf0058c1874016308db0058c182401630aaf0058c29f401630ba10058c182c016300230058c2844016308fd0058c246401630c430058c105c0163049f0058c02fc01630d5b0058c1434016305750058c2e440d1100a380158028e0a8a00a381e88028e079a00a385578028e0c6e00a386fe8028e173e00a381e38028e079600a385138028e156200a385148028e145600a381e78028e07a600a3856b8028e0faa00a382c58028e030600a3808e8028e016200a381738028e014602ed813c80bb60d0602ed804b8362a05cf03c70173c0f2c05cf03cf0173c2bfc05cf0af70173c337405cf0bf901fd4028e155e00a381e38028e0a8a00a385158028e15ae00a380c18028e016200a385588028e07a600a382c58028e079600a381e78028e144e00a3831b8028e1bfa00a3805180b9e0c1602e783dc80b9e012e0d8a8051c00ac014703c70051c028c05cf0aaf0173c151405cf0a2b0173c2b5c05cf01830173c02c405cf00bf0173c030c05cf06370173c0f2c05cf03cf0173c13dc05cf0a270173c37f405cf03d10173c0f3405cf03c90173c0f1405cf03c10173c105c05cf07d50173c143c05cf06050173c2be405cf0ab10173c0f4c05cf058b0173c2e7c05cf0e0b0173c271c05cf01b70173c005c05cf0e010173c178405cf06930173c0d3405cf07370173c06b405cf03ff0173c15d405cf01b30173c0ff405cf0d710173c381c05cf0d5f01644060e0a8a018385588060e07a60183831b8060e180a018385178060e0d12018385c8815d2016305450058c0f1c01630ab10058c0f4c0163058b0058c0f2c016303cf0058c1f5401630a2b0058c28a40163002b0058c0f44016303cd0058c18dc01630dfd0058c2e7c0163011d0058c02c403070aff00c1c2bdc03070cdd00c1c2fe407f500b1831b802c6078e00b181e5802c6079e00b1827b802c60a8a00b18513802c61bfa00b181e8802c6079a00b181e4802c6078a00b181e0802c6082e00b183ea802c60a1e00b18302802c615f200b18558802c607a600b182c5802c6145600b18557802c6173e00b18052802c61c1e00b18305802c60f7200b1804b82f52014b05450052c28ac014b03d10052c0f34014b03c90052c0f14014b03c10052c18dc014b0dfd0052c196c014b02630052c025c17a9) (ReplayFast.packedGroup 3 0x3cb002bc0f3c00af06f3002bc216400af090b002bc214c00af0905002bc233400af01b3002bc18dc00af04f7002bc151400af0a27002bc37f400af03d1002bc0f3400af03c9002bc0f1400af03c1002bc105c00af07d5002bc143c00af0605002bc2be400af0d71002bc06b400af04f5002bc28ac00af0ad7002bc28a400af0aaf002bc2e7c00af07c9002bc187400af0203002bc383c00af0c75002bc078400af03fb002bc2ef400af08bd002bc015c0163006f0058c020c0163042d0058c2cfc01630ab9055a4028e155e00a3831b8028e1bfa00a385cf8028e035600a3812a8028e0d0200a381fc8028e047e00a3818b8028e053a00a3820b8028e11b600a381e78028e142200a385098028e0796))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4170085c151402170a290085c289c021703d10085c0f3402170dfd0085c2fb402170cbf0085c01a40217073b0085c0fec021708bd0085c0aec021706c50085c2ae4129d00b182a2802c607a200b181e6802c6079200b181e2802c6078200b1831b802c60cb600b18131802c618fa0cb2802bc00ac00af00a3002bc002c00af01d1002bc0f1c00af) (ReplayFast.packedGroup 1 0x21701b30085c06b4021706370085c0f1c021703cb0085c0f3c021704f50085c1f540217))))
def a3 : List (Nat × Nat) := [(5,0x7f03c01c80e006a027012008404001c00c2020), (43,0x63507f03c01c80e006a027813809004201c0040010), (81,0x3f81e00e006a028013809004201c00c0020), (82,0xcba16107803801a809e04c01fc0e006e028008003000e), (88,0x19741e009e04c01c00dc05e02800f806002000e806002200e), (133,0x31a95501e00bf05882780fe07003701780a002000e806402200e), (193,0x65d0b003c010007003081780a0020), (371,0x1d00e0465e31a85f81a80a004f821010007f03701900a802f), (374,0xd5c63407203501980b605702b413e09904202000c205e028007402200e), (387,0x5f82aa0334174084037014009203e01d80dc06002f0100074022004), (392,0x8003f81e40c204901b80bc040011), (394,0x17e01f20e406f033416c0ae0470210058028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c50011c0f0400470dfd0011c06ac004700430011c18cc00470b170011c008c00af01d1002bc216400af0853002bc37fc00af0d0b002bc35c400af08f1002bc37740895002382a28008e07a2002381e68008e0792002381e28008e0782002383e48008e0686002386fe8008e1562002381e98008e0b160023866e8008e0c6e002381e58008e079e0023827b8008e144e002383ea8008e082e002382878008e0c0a0023857c8008e1242002385158008e1452002385cf8008e17fa002380898008e022a0023808b8008e023a0023839d8008e09320023864f8008e0c92002380d68008e157a002383448008e1ae2002381b48008e06ce002381268008e10a200238032819b20017002b0005c1514001703d10005c0f34001703c90005c0f1400170dfd0005c2e7c001700a30005c002c004701d10011c008c00af02a5002bc0aac00af01f1002bc1a0c00af0609002bc1c7c00af012b002bc049c00af03bf002bc0f9400af02a7002bc0aa400af03c3002bc241400af090b002bc35c400af03c7002bc233400af01ad002bc0f2c00af0a27002bc28a400af01b3002bc0f3c00af0417002bc015c020f0aff0083c2bdc020f028d0083c0a4c020f0c370083c2df4020f0ab50083c01a41841005780158015e0146005780058015e03a2005780118015e0556005780938015e0552005784858015e0256005781538015e120a005784668015e0366005786b88015e035a005783048015e077e005781e18015e078e005786fe8015e03e20057846d8015e0d06005782a28015e07a2005781e68015e0792005781e28015e0782005785cf8015e04f2005787078015e1a4a057a8011c00ac004700a30011c002c004701d10011c2abc00470dfd0011c2e7c004701ab0011c015c004703c30011c0efc0047061d0011c236c004702550011c008c020f0aff0083c2bdc020f04cf0083c042c020f04d10083c0d74020f008d0083c1b0c020f03430083c1354020f096b0083c134c020f05cb0083c32b4020f03530083c26e4020f06e70083c2e34020f008b0083c041c0f29010b82678042e0786010b81df8042e03a2010b82a28042e0c6e010b86fe8042e173e010b80d58042e0796010b85138042e1562010b85148042e079e010b81e98042e0de6010b827a8042e0f72010b82c58042e0bc6010b84298042e1bc6010b82f88042e1ae2010b80348042e186e010b855c82afa00470dfd0011c00ac004700a30011c002c004701d10011c015c004702550011c0f0c004703bf0011c1874004708db0011c2abc00470a7d0011c2e840047060b0011c384c004700230085c184c021700b10085c042c047f03d7011fc2e34047f06f5011fc2fb4047f003505734042e1bfa010b80e88042e0162010b819e8042e11b6010b81e18042e077e010b85cf8042e024e010b8085808fe047e029b826780a6e0c62029b832580a6e006a029b851f8275204ab03c3012ac0efc04ab061d012ac06ac04ab0675012ac25ac1a41023f8509808fe1422023f86fe808fe11b6023f865f808fe0eca023f83df808fe0f76023f83c4808fe1216023f84b0808fe117a023f8268808fe0d7e023f86bb808fe001209d48085c0f0c021703bf0085c37f402170b9f0085c1bcc021707b90085c2164021708530085c242c02170d710085c06b402170bed0085c32fc021700290085c00d4021700690085c1fb402170cb90267402c6036600b18047802c6012600b18268802c6099e00b1845d82582004703c30011c0efc0047060b0011c37f40047061d0011c236c0047002b0011c028c0047000b0011c074400470aaf0011c2e7c004701ab0011c232c004700230058c28440163091b0058c105c016306f30058c0f5c016308590058c214c016300970058c1bac0163090b0058c35c4016303ad0058c23c4016308cd0058c06b401630cff0058c1e64016305cb02a74015e0056005780518015e0016005780e88015e0a8a005781e88015e079a005781e48015e078a005781e08015e155e0057831b8015e1bfa005785cf8015e078e005781e58015e144e005785588015e1456005781e78015e07a60057856b8015e082e005783798015e0faa0057827b8015e0b160057842c8015e10a6005782878015e0256005780938015e1216005784828015e1ae2005781d68015e0c0a005785a48015e1612005784668015e035a0057857c8015e03660057802b802c6033a00b1857f802c615ee00b184c9802c607f600b186ff802c611e200b181ee802c6132e00b18684802c6039a00b180588042e09de010b83578042e13c6010b819e8042e0012010b80548042e0e82010b80148042e0212010b82a78042e08a2010b81aa8042e0762010b81b68042e065e04e88058c0f2c016303cf0058c1f54016304170058c151401630a290058c289c016303d10058c0f34016303c90058c0f14016303c10058c18dc01630dfd0058c1f240163042d0058c078401630b7d0058c30f40163006d0058c1a441579005780158015e0146005780058015e03a2005781e38015e0796005781e78015e0de60057842c8015e1216005784298015e120a005784668015e03660057831b8015e09ee005782a28015e144e005786fe8015e07a2005781e68015e0792005781e28015e07820057820b8015e0faa005782878015e0c0a0057857c8015e1ae2005780d68015e155e005785cf8015e00ae00b180588042e0f720ca68058c015c0163002b0058c028c0163000b0058c0744016303c70058c0f2c016303cf0058c1bcc016308590058c242c016308530058c2414016308cd0058c06cc016306370058c13dc016305450058c289c01630dfd0058c0f44016303cd0058c0f24016303c50058c0f04016304170058c1f540163050f0058c181401630af90058c35c4016301ad0058c2ac4016303d30058c162c01630a2b0058c2b5c01630aaf0058c2e7c016303bf0058c383c016300b10085c0cf40217010b011fc1a14047f0d79011fc0fec047f08bd011fc1004047f0631011fc192c047f0035011fc28fc138d) (ReplayFast.packedGroup 3 0x2381fd8008e19ba002380118019603e2006580228019604b6006580328028e022600a381738028e13ae00a386b58028e03a200a384298028e1bfe00a385a48028e1c0a08f08032c1a0c00cb0aff0032c151400cb03d10032c0f3400cb0dfd0032c2bdc00cb0cdd0032c0efc00cb03c90032c100400cb09530032c248400cb03c50032c2e7c00cb073b0032c26f400cb01ad0032c01dc00cb03fd0032c0a1c00cb08b30032c015c00cb04770032c1cf400cb01a70032c325400cb067304784015e0346005780268015e14de0057809a80eea004709930011c2bdc00470aff0011c254c004705450011c2ac4004703d30011c162c004703cb0011c0f3c004706f30011c0f44004703cd0011c0f240047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2381e68008e0792002381e28008e0782002385578008e0c6e002386fe8008e173e002381e38008e0796002385138008e1562002385148008e1456002381e78008e07a60023820b8008e0de6002383ea8008e09ee002382c58008e07f2002382878008e10e6002383998008e0c0a002381df8008e15fe0023857b8008e13260023857c8008e0802) (ReplayFast.packedGroup 0 0x2380058008e0056002382a28008e07a2))))
def a4 : List (Nat × Nat) := [(5,0x1fc0f007203801a809c04802100e0020), (17,0xc6a0fe07803901c00d404e0240108070), (43,0x55405682a413208401b80bc04e004), (88,0x1970c6810005000fc05e01f), (298,0xc68100050024006202f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10785f98041e0f020ab48016c00ac005b04390016c002c005b08d70016c0f1c005b03cb0016c0f3c005b0dfd0016c2e7c005b002d0083c0f5c020f020b0083c13cc020f075d0083c2454020f042b0083c2f84020f0a270083c28ac020f00c50083c03a4020f0bd50083c1b54020f01b30083c3354020f042d0083c08fc020f01ad0032400b60872002d846b800b6078e002d8490800b604b6002d8216800b6020e002d866a800b6005a01fb86bd807ee023a01fb813c807ee0b0a01fb80fd80a1e07820287855180a1e079203c4813cc031404f30915013cc157404f301df013cc0fec04f30a6106ce400b6078e002d81e8800b6079a002d81e4800b607f6002d81e2800b60782002d82c2800b60b06002d848a800b6005a02798356809e6076e0279805a809e6015209c68083c041c04f301ad011f4096e1242025b846b8096e19ae025b80f88096e0792025b81e28096e0782025b82c28096e0b06025b83748096e122a025b83188096e0c96025b80628096e1af6025b824d8271a047f08bb011fc2354047f08bd04574041e12420107846b8041e0146010782888041e0e3e01078083808fe085a023f866b808fe03e2023f84d4808fe0a8e023f823e808fe0792023f8085808fe078a023f8514808fe0782023f82c2808fe122a023f85f1808fe0d7a06348083c22ec020f09790083c2484020f09870083c2354020f08bd0083c0e4c020f08cd0083c03c4020f00970083c2404020f047d0083c0724020f01cd0083c2e9c020f01630083c2014020f03850327403c611ae00f182c2803c603b200f181e0803c6078a00f181e4803c6079a00f18548803c607a200f18074803c6085600f186df803c6151e00f184c4813ca0057000b0015c235c0057061d0015c0f1c005703cb0015c0f3c005704170015c37f400570b9f0015c00ac01e301d10078c369401e30def0078c37dc01e3012d0078c0eb401e303d10078c289c01e30a290078c28ac01e303d70078c082c01e303cd0078c299401e304f30078c1d7401e306e50078c0f2401e303c50078c03c4020f0c750083c08cc020f0ce90083c33f4020f04b70083c0ffc020f08f10083c33bc020f0799010e403c6121600f18465803c60c3a00f180d5803c6035a00f1803c803c612ca00f18381803c61b7602268044c242c011303ad0044c25e401130ce90044c115c01130af30044c12dc0113039b0220400ae0016002b846b800ae0c3a002b81e3800ae0796002b81e7800ae1bfa002b85cf800ae0356002b80158022607ae008981058022609e6008983ae80226122a008982158022617c2008981e880226144e0089851580226018a0089807480226079a008985ea802260daa008981e48022603660089866a80226085a0089803280226035a0089803c802260e060089869d8089a00cb03d70032c13cc00cb042b0032c0f4400cb03cd0032c0f2400cb03c50032c28a400cb03cb0032c0f3c00cb06e50032c187400cb0dfd0032c2e7c00cb0dad0032c2f7400cb021d0032c089c00cb0ab5069d400ae11ae002b830e800ae078e002b80d5800ae1242002b801580196020e0065803c8019600ca008982168022603e2008981e480226078a008980ac802260782008983808022607f6008982c280226005a0089848a802260aba008984bb80226011200f18062803c6070200f18077803c601e2023f8549808fe0932023f86bd82c8203e3092100f8c0f3403e30a3500f8c298403e30c2d00f8c309403e303d100f8c2e4403e3011d043a405661176015980d6805661196015981e2805660e06015981ff805660722015986548056607060159809a8056609720159838b805661302015980ac807c60846041e8032c00ac00cb01070032c01e400cb007d0032c06b400cb09210032c235c00cb052b0032c0ef400cb03c70032c0f2c00cb03cf0032c019403e301f1011fc10ac047f0d7b011fc13cc047f00c3011fc0314047f023f012dc2b8404b703d5012dc096c04f30a6705bf4096e1b0e025b86dc815e2047f03fb011fc084c047f021f011fc29ec184901f1803c807c6035a01f18490807c611ae01f1830e807c6078e01f181e5807c6079e01f180d5807c607a201f18514807c6145601f181e6807c6079201f181fd807c6078a01f18381807c615c201f181e0807c607fe01f186dc807c60b0a01f181ea807c6122a01f182ae807c6021a0bfa8032c248400cb08cb0032c235c00cb052b0032c0ef400cb08bb0032c019403e308bd00f8c233c03e3011d00f8c27ec03e30d7b00f8c2efc03e3096700f8c126c03e303b500f8c226c03e309c700f8c02dc03e300a100f8c26240c21010784908041e11ae0107830e8041e077e010781e38041e0146010784808041e08fa010782888041e0e3e010780858041e07a2010785148041e020e01f181e6807c600ca01f181e4807c6080201f181e2807c60a8e01f181e0807c60b0a01f1848a807c60d7a01f1820d82f8a021708d70085c10ac02170d7b0085c03a4021709ed0085c256c0217046d0085c0dd40217037b020d4041e1202010784908041e11ae010781e38041e07a2010781e68041e0792010781fd8041e078a010785a18041e1536010781e08041e0b0a0107848a8041e005a010782b68041e076e010781b382c82014708d70051c047401470d7b06c04019607260065845e801961176006584bc80196130e00658490801961196006584808019608fa006580e480196039a006583a680196100a006580a08193a005709210015c235c005701b30015c025c005700950015c3354005705850015c10b4005703c10015c0f14005703c90015c0f34005703d10015c35ec005700e90015c008c005701ad0015c01f4005700790015c137c00570d3b02704008e0782002381e28008e0792002381e68008e07a2002382158008e09e60023851a8008e11ae002385478008e1b7e002386238008e07aa002381ec8008e13120023867e813820017000b0011c008c005703c30015c0efc0057061d0015c21cc005706090015c00fc0905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11700fdc047403f7049900fdc2efc03f7096700fdc126c03f7098900fdc271c03f700a103084041e1532010784c482fea005b09210016c028c005b05110016c2404005b047d0016c151c005b0aa10016c1424005b0a9b0016c1c7c005b010b0590400ae0c3a002b81df800ae078e002b81e5800ae079e002b820b800ae0016002b86fe800ae173e002b8015800b60872002d80168041e03a2010786d28041e1bde010786fb8041e025a010784828041e1216010786b88041e07a2010785138041e1452010785158041e07ae010781288041e0416010780f18041e119a010780d68041e079a010782798041e0eba0107848a8041e0366010786398041e0792010785de8041e0466010781e28041e00de) (ReplayFast.packedGroup 2 0x10782168041e11ae010782958041e077a0107830e8041e078e010780d58041e1242010780f88041e0792010783808041e07f6010781e28041e15c2010780168041e00f2010783818041e07fe010784b58041e020e01fb8215807ee1af601fb8279807ee023a01fb854c82622020f09210083c0f2c020f03cf0083c28a4020f0a2b0083c041c03f7))))
def a5 : List (Nat × Nat) := [(5,0xfe07803901c00d404e0240108070), (17,0x5d30b803901a80bb04c821010007f0388184060020), (21,0xc6a0fe07803901c00d404f0270120084030808003a010), (22,0xcba0e004001fc0e206e03080f807603701800bc04001d), (50,0x32e85c01fc0f006a02f81760b7048021010007e0388140060010), (68,0x10007e83e41c00d405d82dc138099), (81,0x19742fe0e004001c40dc06102f00c004001d), (120,0x80827813009004001fc0e2061018008003c010), (131,0x18d41fc0e407003501740b6050024010007f03881b80c203e017808003a010), (133,0xeac6b107002000f607703881b80c205e01800bc04001d), (172,0xc6c5d107203501760b6057027013209004201c406202c), (248,0xcbe0fe07203801a808003f81b80c205001f00dc05e020), (287,0x5d82dc1600a0)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22f80758282203870c2d00e1c32d4184900eb8480803ae085600eb8279803ae124200eb846b803ae15c200eb83a3803ae168600eb84c4803ae06b200eb80758229201930dfd0064c01e40193007d0064c06b4019301ab0064c0f44019303cd0064c0f24019303c50064c1c0c019303ff0064c22fc019303910064c22cc01930d3f0064c138c01930de70064c349c019309570064c297c019308710064c0e8c019303a5038b4019e04b60067803c8019e00fa006780d68019e12420067846b8019e0356006780d98019e012a006780488019e00ce00c982168032603be00c981fd8032609b600c9811680326042600c9810f8032615fe00c9819e80326152200c981e680326146a00c9853f80326078a00c9838f80326072200c9845980326141200c9806180326018200c980648070e01f201c380818070e07a201c381e08070e085601c3839a8070e09e601c380e1808be045e028784c480a1e0a620287824f80a1e18da0287838b80a1e03220287826c80a1e0dfa0646812dc248404b708d7012dc0f1c04b703cb012dc0f3c04b700a3012dc144404b7071f012dc096c050f00910143c2b84050f035d0143c31bc050f09010143c11f4050f03c90143c0724050f010b0143c0f14050f0a290143c28ac050f03c10143c2fec050f03d50143c160c050f08d70143c31dc050f09c70143c258c050f0a830143c03a412b1025b846b8096e0c3a025b80ef8096e07f6025b826d8096e1522025b81e68096e146a025b81e28096e01d2025b81e88096e1bae025b82158096e18c603fc8009c24840027000b0009c00ac002701fb0009c254c0027019d0009c235c0027061d0009c0f1c00270dfd0009c2e7c002701ab0009c230400270af70009c004c04b7042d012dc025404b701f1012dc0f2404b703c5012dc0f0404b70afb012dc1ba404b70d63012dc1c3404b700cb012dc06b404b70079012dc1c0c04b703ff012dc282404b7025b0143c10ac050f0d7b0143c13cc050f011d0143c040c050f09890143c151c050f03650143c26b413e5025b869f8096e11ae025b86fe8096e0356025b82718096e1b9a025b81ec8096e01d2025b827982e22019708d70065c1c34019700950065c358c019703550065c2484019700a30065c1444019709010065c11f4019705470065c1c7c0197010b0065c28a401970b1b0065c0f64019700cb012dc2e44184500cb846b8032e018600cb80608032e01d200cb84ad8032e08da00cb86068032e12be00cb85908032e138e00cb81b98315200270af70009c2304002709210009c0f1c002709870009c2354002703930009c032c002700a30009c004c04b70901012dc11f404b701c9012dc073404b70163012dc054416b900cb81c98032e11aa00cb84c38032e15ee00cb84608032e117600cb84bc8032e124200cb846b8032e0c3a00cb80d58032e035a00cb803e8032e00f200cb84678032e04b600cb81e48032e079a00cb851a8032e14c200cb853f8032e07a200cb81f58032e085600cb829d8032e1af600cb82798032e018600cb80608032e023a00cb807c8032e01960287864b80a1e03ba0287827080a1e11560287819e80a1e0386028781ec80a1e1312028782e680a1e0b2a0287824f80a1e0d420287838b80a1e0e320287819880a1e0cc603de80e1c2484038708d700e1c02ac0387035900e1c170403870dc900e1c070c0e2d00cb82798032e072600cb846a8032e130e00cb857b8032e118200cb84908032e12a600cb830e8032e099200cb80ed8032e175200cb819e8032e033200cb80a88032e0d4200cb837c8032e02c600cb81ea8032e131200cb82e28032e039200cb86248032e01960706813cc0ff404f30c9701ff4096e078a025b83818096e192e03fe8009c2484002708d70009c0f1c002700a30009c14440027071f0009c004c04b7042b012dc35ec04b704f3012dc03a404b7025b013cc0f1404f303c9013cc36fc04f30a8f013cc0f6404f30c7f01ea4096e08da025b84f68096e0856025b81c98096e11aa025b84c38096e15ee025b84608096e12a6025b80ce8096e0c3a025b81e08096e15f6025b812d809e607fe0279869a809e61752027981fe809e602a2027982d5809e60df205c4812dc37cc04b70c7f06714004e15ee001384908004e033a001381e38004e07a2001381e68004e0792001381e28004e07820013857d8004e0026025b824d8096e12c609c68009c2bdc0027019d0009c0f44002703cd0009c0f24002703c50009c0f0400270afb0009c0f1c00270a290009c289c002709530009c235c0027061d0009c03a40027095b0009c096c0027075d0009c324c002703ff0009c34d400270013013cc0ff404f300d304e34096e11ae025b80748096e08da025b80e28096e0186025b81e88096e079a025b81e48096e078a025b81e08096e0dd2025b84608096e1242025b84a98096e0c3a025b81e38096e04b6027981ff809e61a6a027985d4809e607fa027980cc809e6029e027982f7809e619e6027986ec809e60d42027982088288a04b703d1012dc0f3404b70921012dc0f1c04b70d89012dc2e6404b703a701ec407ee132601fb84a9807ee11ae01fb830e807ee078e01fb81e5807ee079e01fb820b807ee0a1a01fb86fe807ee173e01fb80d5807ee118e01fb858b807ee162a01fb8666807ee036601fb8216807ee020e01fb81eb807ee046601fb8279807ee0eba01fb8215807ee07a201fb8513807ee145601fb81e6807ee13de01fb8532807ee079201fb80fd8096e035a025b803c8096e0e06025b81138096e00ae025b84598096e12d6025b81c88096e1b06025b80618096e018e025b807c8096e08ee025b80d38096e0dc6025b820f8096e0ce6025b83e38096e0322025b81f38096e0d4e0b8e80fdc0f2c03f703cf00fdc0f5c03f704f300fdc10ac03f70a2b00fdc299403f70a2900fdc289c03f706e500fdc1d7403f7025100fdc235c03f70dfd00fdc2e7c03f70a7500fdc039403f700c700fdc36b403f70bdd00fdc360c03f7021d00fdc25ac044d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6782798019e0dca006782158019e17ca006785148019e0192006780748019e1926006786d68019e044e0067869a808720027000b0009c00ac002701fb0009c254c002708d70009c1874002703c70009c37f400270b9f0009c2484002700130033c096c00cf01ad0033c019c020700c90081c10ac02070d7b0081c13cc0207011d0081c040c020f022f0083c10b4020f01070143c07c4050f0a990143c151c050f08c30143c0fec050f03d90143c1994050f09050143c32d407a9022f8490808be11ae022f86bd808be01f2022f808e808be0186022f803c808be035a022f830e808be0356022f846a808be118a022f80e1808be0792022f81fd808be078a022f8381808be0782022f81ff808be0b06) (ReplayFast.packedGroup 2 0x40e078a0103830e8040e18fe010381ed8040e085a010381fe8040e0a5a08848033c04b400cf09930033c33341af9001380158004e12a6001380058004e11ae0013830e8004e078e001381e58004e079e001386fe8004e173e001380fd8004e0026006781eb8019e03c6))))
def a6 : List (Nat × Nat) := [(9,0xc6a0fe07803901c00d404e0240108080030808003a010), (51,0x73f07f03b81c80d404f826412008404081c40c2010), (100,0xd6065d2e883c01c80e006f035013809804802100e2031), (101,0xcba0e004001fc0e206e03080dc06002f0100074032014), (117,0x1ac42fc17808e040410007f038818407c03b017808003a019), (129,0xc6c0fd07d83e41c80d406682ec15c09f04801c40c20490180074032010), (225,0x197c1fc0e4070035017c0b8058020007c020), (316,0x5fa2e883501760b704f8210058028)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db0060c041c018308f10060c0f9c018300c100a3c28fc028f006905eb4041e104e0ddc8081c0eb40207090b0081c2414020700890081c33a402070cfd0081c1124020704570081c12dc020704330081c1104020708f10081c0e74020703970081c12bc08b9009b81d68026e120a009b81eb8026e09e6009b82158026e07a2009b81e68026e0792009b81e28026e078e009b85588026e0796009b81e78026e0dca009b81938026e1bfa009b846d8026e173e009b80d58026e0366009b865a8026e0136010381fd8040e011e010380468040e00be010383058040e0c360103815e8040e1966010380348040e08ea010380608040e11e2010384138040e1bba044a8060c1e640183054d0060c0ff40183004b01f84026e075a009b86fe8026e0356009b86748026e19fa009b825b8026e0896009b83cc823c20047042b0011c00ac17810013846c8004e00fe0013846d8004e078e001380968004e1242001383a58004e01360013804b8004e012a001380488004e0046001383058004e002600c1821c80306077e00c186bd80306017e00c180748030608ce00c182348030608de00c1800a80306123a00c1850080306079200c181fd80306078a00c1820080306078200c1811f803060afe00c182e982ad20137012d004dc24840137007f004dc028c01370511004dc1c7c013708db004dc1d2c013708d9004dc0f2c013703cf004dc24040137047d004dc042c01370a29004dc271c0137002b004dc004c01370a1f04214008e032e002384908008e00fe0023846d8008e025a002383a58008e11b2002381e38008e03660023804b8008e0122002385878008e00260023829b8008e0a72002386bd8008e017e002380748008e08ce002382348008e13a2002382378008e03220023800a8008e038a0023848e8008e1402002381e48008e07f6002381e28008e0046009b81ff8026e0c02009b84aa8026e077a009b81fe8026e0ca208768009c24840027007f0009c236c0027012d0009c1d2c002708d90009c271c002708130009c004c0137002b004dc2f0c01370971004dc2e44013703d50279400ae11b2002b846d800ae017e002b80748286a002703d10009c0f34002703c90009c0f14002703c10009c1a1c002703d90009c10c400270dab0009c2f04002700bf065940016078e000581e580016079e0005820b800160016000586fe80016173e000580d5800160c3a00058009800160a4e00058453800160cfe000581fc800161aae000581238001607a20005851680016144e00058514800161456000586918001613de0005838f8001609e6000584db80016079a000580cb800160056000584a9800161326000580648001600d6000586d2800161bde000580928001602520005848280016075a000586cf800161216000585a48001611e2000581ee8001619ce000584cb80016039a00058060800160206000581fd800160cfa000580898001601160005804d8001607620005843480016039200058210800160be600058541800161282000580028041e037604948081c149c020703d10081c0f34020703c90081c229c02070d230081c1874020701ab0081c31fc020703db0081c10b4020702150081c14b4110500c184a980306012a00c1804880306085a00c185fa808a200d703c70035c149c00d70a2b0035c0f2c00d703cf0035c091c00d709b70035c37f400d70a270035c229c00d709ef0035c28a400d70a2d0035c2e7c00d7006b0060c15b40183041d0060c1af4018305670060c11f4018301130235401ae033a006b8293801ae07a2006b81e6801ae1bfa006b81e3801ae144e006b8453801ae13de006b8691801ae048e006b80d5801ae1aae006b830e801ae077e006b85cf801ae0366006b804a801ae0122006b8216801ae0452006b846a801ae15fe006b845d801ae119e006b8033801ae1a5e006b869b801ae074e044a8033c22ec00cf03930033c235400cf05270033c0f4400cf03cd0033c0f2400cf0c7f0033c193400cf0d330033c1c6400cf00e50033c2cec00cf01470033c068c00cf06f90033c11d400cf07170033c069c00cf018700b4400ae0a4e002b81e8800ae079a002b81e4800ae078a002b8453800ae1a46002b80cb800ae0796002b81e7800ae0cfe002b838f800ae1bfa002b8513800ae13de002b8515800ae1452002b8123800ae082e002b81fc800ae0c3a002b85cf800ae0402002b821c800ae1a7a002b804b800ae00de002b806f800ae021a002b80158019e1b4a006786f78019e1ae2006780d68019e0f6e0067827e82ad2005702470015c37f4005700970015c149c005703d10015c0f34005703c90015c28ac00570a290015c229c0057061d0015c0f2c005703cf0015c06ac00570baf0015c09140057090b0015c00ac00cf01ad0033c1c0c00cf08bf0458400ae0a4e002b81e8800ae079a002b81e4800ae078a002b81e5800ae079e002b833f800ae0e3e002b8514800ae144e002b820b800ae07f2002b86fe800ae173e002b8665800ae1a66002b83db800ae156a0d708009c14ac002703bd0009c1874002703c70009c0f2c002703cf0009c105c0027050d0009c002c00270dfd0009c2e7c002701ab0009c235c0027002b0009c254c002709930009c004c00cf01d10033c369400cf0def0033c37dc00cf012d0033c0eb400cf090b0033c35a400cf03d10033c289c00cf0a290033c28ac00cf03d70033c23c400cf03dd0033c0f3400cf0a650033c1d7400cf06e50033c2bf400cf09970033c0f2400cf01cd0033c0f1400cf00670035c032400d701e30035c040c00d702330035c030400d70b7d0035c01b400d7006b0083c022c020f06910083c21a4020f06110083c165c084100c183ae80306121600c181d680306120a00c1829580306077a00c1830e803061bfa00c180d580306036600c1804680306119e00c18216803060182010783768041e037e0107822c8041e163a010783c68112a018300c30060c0304020f06910083c1a5c020f06110083c2ad4020f05970083c15240841) (ReplayFast.packedGroup 3 0x61b06594030611b600c184dc803060cf60ab4804dc002c013703c7004dc0f2c013703cf004dc105c01370dfd004dc2e7c01370005004dc0f5c013704f3004dc008c01370def004dc3694013701d1004dc10ac013708d9004dc01fc013708db004dc026c018301030060c0304028f07450653403061bfa00c1846d8030609e600c182158030607a200c181e68030607f600c1864880306079200c181e280306078e00c1855880306079600c181e7803060dca00c181938030600fe00c185cf80306035600c181df8030607fe00c180608051e08aa014782008051e14120147839c8051e1bba014780348051e147e03e68060c0eb4018303d10060c0f34018303c90060c0f1401830dfd0060c01fc0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fb81e6807ee079201fb81e2807ee078201fb846c807ee00fe01fb81e5807ee079e01fb8662807ee1af2077e80a3c0f5c028f04f300a3c10ac028f03d100a3c0f34028f03c900a3c0f14028f0a2b00a3c28a4028f0a2700a3c0f2c028f03cf00a3c13dc028f032900a3c1dc4028f06e500a3c236c028f00c100a3c01bc028f006900a3c1b7c028f) (ReplayFast.packedGroup 0 0x7ee09e601fb8215807ee07a2))))
def a7 : List (Nat × Nat) := [(2,0x31a83f81e00e40700350138090042008003a010), (9,0x31a83901c00d404f027012008403f81c40dc061017808003a011), (17,0xe0465d07002000e206e017808003a011), (21,0xd6065d0b082000e206e017808003a011), (51,0x1974bf20fe07e83901c00d405f02ec16e09f03881b80c003a01b00c005e00e), (53,0xc6a0fe07803901c00d404f82401080800388180060010), (77,0xc6a0fe07803901c00d404f027013209004201f804001d), (96,0xbf45d109702c40e406e03200f806e0300178048022004), (129,0x8003f81fa0f907803901c00d405d8270132084), (131,0x2000fd07c83c01c80d406682dc15a099), (163,0x1974ba20fe05882780fc06e02f00f806e030017808003a011), (253,0x3b51974130071037017807c03b017807c03a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa628002c0f1c000b03cb0002c0f3c000b04170002c002c000b0dfd0002c2e7c000b00050009c236c0027007f0009c2364002700130033c149c00cf03f90033c0f4400cf0a2b0033c10c400cf04f30033c0f3400cf075b0033c26dc00cf006700fdc074403f70da500fdc37bc03f7012500fdc04a403f703ad00fdc2d2403f7090b00fdc07ec044f09930113c35a4044f08f10113c0f74044f0cf10113c265c044f0deb0113c0734044f00090113c270c044f01090113c0374044f021d0113c26bc044f054f0113c0ec4044f01c90113c0de4044f0a830113c2b0c044f037f023940876120a021d86fe808760366021d804880876196a021d810080fea03f703c700fdc0f2c03f703cf00fdc105c03f7001300fdc0fe403f704f300fdc002c03f7043100fdc1d6c03f7006700fdc04a403f70da500fdc241403f7012500fdc2c2403f70def00fdc242c03f701d100fdc149c03f70b4900fdc1fbc03f703d100fdc0f3403f703c900fdc0f1403f70a2b00fdc26dc03f7067f00fdc1c7c03f70a2900fdc289c03f7000500fdc236403f70dfd00fdc01fc03f708db00fdc2e7c03f701fb010ec0874044f02270117c0fec045f0c910117c0ffc045f022f0122c37ac048b04390122c35c4048b0ab50122c32c4048b05d30122c1864048b00350543408be120a022f81e7808be082e022f81fc808be09e6022f8293808be1bfa022f803f808be0356022f80cb808be19d6022f830c808be150a022f81f3808be1092022f870683422044f090b0113c2414044f05270113c0f44044f03cd0113c0f24044f000b0113c2364044f0dfd0113c01fc044f0b9f0113c040c044f0deb0113c10e4044f08cd0113c35c4044f08bd010a408760c16021d83c3832fa042b03c5010ac236c042b03bf010ac1004042b00c1010ac1b14042b0069010ac2ad4042b00150233407ee1bfa01fb80d9807ee012e01fb804a807ea00cf03c70033c004c00cf05270033c28ac00cf03cb0033c0f3c00cf04170033c0fe400cf04310033c1d6c00cf09b70033c0f4400cf03cd0033c13cc00cf067f0033c1c7c00cf0a290033c002c00cf00050033c236400cf0dfd0033c01fc00cf08db0033c2e7c00cf0c530033c287c00cf01b30033c025400cf00910033c0fec00cf08bb0033c07ec00cf09530033c264c00cf0b170033c37ac00cf0dcf0033c019c042b03d5010ac1494042b0cb7010ac271c042b00dd04e14019e1bfa006781e58019e079e0067820b8019e07f2006782188019e0eb6006782938019e14520067833f8019e11b2006785158019e136e0067850f8019e01220067804a8019e03660067838f8019e00fe0067846d8019e173e0067803380856077e02158269808560f0e0215869880856195e0215852d8377a00cf05270033c0f4400cf03cd0033c0f2400cf00670200407ee1bfa01fb80d5807ee0c3201fb815c807ee1a4601fb86ab807ee12c201fb80cb810e20027000b0009c0014002708d90009c37f40027007f0009c236c002703c70009c0f2c002703cf0009c105c00270b9f0009c004c03f7099300fdc051c03f701fb010ac0f5c042b04f3010ac10ac042b0023010ac0f44042b0a2b010ac0744042b0da5010ac37bc042b03cd010ac2994042b0d69010ac0eb4042b03c9010ac0f74042b021d010ac01a4042b02150113c06cc044f08c10113c2314044f046b0113c0fec044f07390113c1004044f026d0113c0164044f0ddf0113c0cf41bc10215801480856006602158279808560856021581e880856078e021584c9808561ad2021581ee8085611e202158482808560796021581e7808561456021581f480856079a0215855880856144e021580ce8085611b2021586fe8085600fe0215846d80856196a021581008085607f60215810a8089e161e022783a28089e0d5e022783488089e0842022782cb82af2043b04f3010ec10ac043b03d1010ec0f34043b03c9010ec0f14043b03c1010ec236c043b03cb010ec0f3c043b0cb3010ec278c0efd02158279808560856021581e880856079a021581e480856078a021581d680856120a0215846c808561bfa0215803f80856017e0215810a8087607fe021d845a8087608b2021d84f480876037e021d80dd80eca042b0063010ac00cc042b0015010ac1f1411210201857e808061216020181d680806132e020184828080612a6020186fe8080603560201860a8080607b6020183a78080608960201822c8080611c6020184708240a03f703c700fdc051c03f708d900fdc01fc03f708db00fdc04b403f7092100fdc026c03f700a300fdc1d2c03f7002300fdc025403f7009100fdc144403f704f300fdc1c7c03f701fb0100c35ec040300bf0100c03a404030c2b0100c119c040304690100c11bc040303bf0100c00540403091d0100c2804040303c90100c0fec040303c50100c1004040302790100c366404030cf30100c31fc07a901fb8490807ee00fe01fb846d807ee025a01fb83a5807ee11b201fb8015807ee12e201fb85e2807ee07aa01fb85c880f62028f099300a3c254c028f03cb00a3c0f3c028f041700a3c2c5c028f01b300a3c026c028f03d700a3c13cc028f002300a3c0744028f0da500a3c37bc028f0d6900a3c242c028f03ad00a3c23c4028f0df500a3c243c028f08e302264026e11b2009b803f8026e025a009b84908026e0146009b80118026e0a22009b84808026e08fa009b850f8026e0e3e009b8085828a20027000b0009c0014002708d90009c37f40027007f0009c236c002703c70009c0f2c002703cf0009c105c00270b9f0009c06ac00270013004dc0f5c01370329004dc13cc01370771004dc10ac013703d1004dc289c01370a29004dc28ac013703cd004dc2994013703c9004dc0f1401370023004dc074401370da5004dc37bc01370905004dc242c0137009b00a3c10e4028f08cd00a3c35c4028f01b300a3c2f7c028f03bf00a3c051c03f7040100fdc22f403f703fb00fdc324403f70ab500fdc07ec040302650100c186c040305d30100c01a414e9) (ReplayFast.packedGroup 3 0x7f0033c019c044f00970113c07ec044f042b0113c17d4044f0a1f0113c24dc044f093b0113c1c2c044f07630113c1bbc044f00df0113c03741b5d01fb804b807ee00fe01fb8490807ee025a01fb846b807ee079601fb81e7807ee145201fb8515807ee1b0201fb8288807ee120201fb823e807ee143e01fb8369807ee018a01fb805f836ba00cf012d0033c15f400cf06150033c0f0400cf03c50033c0f2400cf03cd0033c370c07a1001384908004e0b0e001383f28004e03e6001380f28004e07820013838f8004e012e001381e28004e0792001381e68004e146a0013853f8004e185a001386128004e07a2001385c88004e0856001380628004e023a001384b98004e13460013823e8004e06e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b30113c0254044f00910113c2c5c044f042d0113c07b4044f01d70113c2a44044f00e90113c019c044f01ad0113c01f4044f00790113c07a4044f0d3b00f54019e0b0e006781e08019e078a006781e48019e079a006781e88019e08560067851a8019e03e60067838f8019e18c6006786d8807a2002709210009c04b4002708d70009c004c00cf) (ReplayFast.packedGroup 1 0x44f05870113c0f04044f03c50113c0f24044f09930113c254c044f012d0113c235c044f))))
def a8 : List (Nat × Nat) := [(2,0x18d41fc0f007203801a809c048021004001d), (9,0x32e83f81c80e006a027813809004201fc0e206e03080bc04001c), (51,0x170072027013009004202000e206e02800c0038010), (77,0x32e83901c007f03881b80c203e017808003a011), (163,0x19741fc0e4070035013e09904201c40dc061017808003a011), (253,0x6b032e83901c00d403f81c40dc061017808003e011), (256,0x8003f41f20f0072035019a0bb058827c12008e), (266,0x6362e882d816207203701900a003e01800bc04001d00c8048022004), (270,0xcbc63508003f41f20f0072035019a09f04802380fe03f), (275,0x3901a809f04e024010807f03881b80c203f0178080038010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ad00c2c37f4030b01ab00c2c1e64030b016d00c2c1534030b044b00c2c2ce4030b079100c2c1e5c030b0185038c4089e07ae022782798089e1b260227846c8089e11b6022781df8089e0e96022780118089e09a202278113808be016e022f82b0808be043a022f800a808be0e8a022f8306808be0cbe022f84ea808be1432022f84f2808be0c26022f855f836da016f00bf005bc0374016f048b005bc0ed4016f0b91005bc256c016f00b70117c0c3c045f08d30117c255c06090227846d8089e0e96022781eb8089e11b2022781df8089e011a0227810e8089e0e8a022783e18089e102609d4810ec1584043b0015010ec1354043b08d9010ec21dc043b0013010ec34ec09a5008d81eb8023609e6008d805f8023601ba008d82458023612b6008d84698023613aa008d820b802361ab2008d834681432002708d90009c1584002708770009c0054157d00058005800161bfa000585cf80016078e000581e580016079e0005820b80016000a001380098023607ae008d80fa802360546008d83108023609e6008d83728023611b6008d803f8023611b2008d82158023607a2008d8513802361452008d851580236079a008d853280236043a008d84c980236011a02278113808be03a2022f86d2808be1bde022f86b4808be11e2022f81ee808be0402022f81fd808be16fa022f8034808be013e022f82b2808be08ce022f859a808be066a05008100c2414040308c10100c08041969022780ce8089e07ae022782798089e0856022781e88089e079a022781e48089e078a022781e08089e078e022781e58089e079e022785158089e14ca0227846c8089e1bfa0227803f8089e11b6022783108089e0c12022781df8089e173e022786e58089e1b6a022786058089e04ba022784ed8089e050a022781448089e162a022786668089e12d6022782008089e1b060227806381ce2011b021d0046c264c011b09530046c004c011b03d70046c13cc011b042b0046c0f44011b03cd0046c0f24011b03c50046c0f04011b03c70046c0f2c011b03cf0046c0014011b02a30046c28ac011b0a650046c002c011b01f50046c2364011b0dfd0046c01fc011b08db0046c1884011b04170046c06ac011b01b30046c2c5c011b057b0046c372c011b0beb0046c0744011b0da50046c37bc011b00bf0046c2414011b090b0046c0eb4011b0cb50046c35a4011b08f10046c0f74011b02010046c1bb4011b03fb0046c06fc011b008d0113c1164044f0b1d0113c0a3c044f078d0225408760026021d81eb8087609e6021d82158087607a2021d81e6808760792021d81e2808760782021d81e3808760796021d81e780876000a021d8151808761456021d853280876144e021d80058087603ea021d846c808761bfa021d803f8087611b6021d8310808760506021d821480876173e021d830080876043a0227864d8089e18fa0227859981582043b0005010ec004c043b03c7010ec37f4043b0b9f010ec002c043b01f5010ec01fc043b0621010ec0f5c043b04f3010ec10ac043b0a29010ec2364043b03cb010ec0f3c043b02a3010ec28ac043b0a65010ec289c043b06e5010ec0f44043b03cd010ec0f24043b03c5010ec0f04043b0283010ec10a4043b0601010ec31d4043b0297010ec22ec043b0417010ec06cc043b0093010ec0a3c043b08d5010ec0874044f01d10113c3694044f0def0113c2334044f0103021c4087607ae021d8279808760856021d81e880876079a021d81e480876078a021d846c808760c42021d8304808761b6a021d860580876050a021d814480876156a0d3a8009c0014002706090009c0f1c002703cb0009c0f3c002704170009c002c00270dfd0009c2e7c002701ab0009c004c043b0527010ec19fc043b03f9010ec07bc043b03d1010ec28b4043b0a27010ec28a4043b0a2b010ec1c7c043b08db010ec01fc043b03cd010ec0f24043b03c5010ec0f04043b0839010ec348c043b0d57010ec2fac043b0035010ec01a4043b00dd010ec34f4043b0d33010ec32dc043b057d010ec0a84043b0993010ec35a4043b08f1010ec0874044f0c270113c19f4044f05030113c18bc044f02910113c09e40515001380028004e078e001380058004e1bfa001385cf8004e11ae001380968004e1242001380098089e044e022f846d808be00fe022f81178096e048a025b82158096e0bea025b850f8096e146a025b849b8096e127a025b83858096e0792025b82b78096e01ba025b80728096e078a025b83d38096e08ce025b85648096e0782025b81998096e0efa04208122c01fc048b08db0122c2484048b012d0122c235c048b03cb0122c0f3c048b0a270122c28a4048b0a2b0122c3604048b05110122c2404048b047d0122c287c048b06d30122c13dc048b00bf0122c03a4048b00c70122c1594048b04670122c2744048b046f0122c2b24048b0bd70122c0cb4048b03330122c22e4048b091d0122c018416dd022f86fe808be00fe022f846d808be1326022f84a9808be1242022f8096808be11ae022f85cf808be0366022f804a808be0122022f858b808be045e024581228096e1b86025b84548096e1522025b850c8096e01d2025b85008096e13a2025b8635811ba048b042b0122c13cc048b019d0122c04b4048b08d70122c1824048b03bf0122c0f24048b03fb0122c0f14048b04010122c2bdc048b03c10122c1df4048b09db0122c3684048b02790122c27c4048b0d970122c02fc048b0dd501ec408be1bfa022f803f808be11b6022f84c9808be033a022f846b808be0c12022f81df808be078e022f85cf808be07a2022f81e6808be0792022f81fd808be078a022f8200808be15ee022f81e0808be13b6022f86e5808be1432022f841b808be138e022f81ee808be151a022f840b808be1b3e022f813c808be07b2022f80688207a044f09210113c04b4044f08d70113c161c044f03c10113c0f14044f03c90113c089c045f0c2d0117c3094045f01f10117c2e44045f042d0117c0474045f0c7f0117c31bc09b5) (ReplayFast.packedGroup 3 0x1890117c2754045f022f012dc1c6404b703f7012dc154c04b700a1012dc252c04b701a7012dc11d404b701a3012dc2a0404b70165012dc072404b70195025e408be028a022f80c082d9a031308bb00c4c005c031307e300c4c066403130bc900c4c2f3c031304d500c4c069c031300db021e4061607260185845d8061611aa0185830580616030a0189823c80626032a018980b2806260df2018980d1806260e2e0189823a80626030e018980d3805a2030b08bb00c2c0664030b075300c2c2bcc030b018901f64041e0016010780998041e03a20107846a8041e1bfa010780d58041e0d1a010786f68041e12160107865a8041e12c20107821c8041e030a010784788041e020e022f84138112a030b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd930083c025c020f008f0083c133c020f03d70083c2354020f04f30083c10ac020f02270083c0744020f01310083c04cc020f010700c4c0f4c0313050d00c4c1f6403130ab100c4c0c940313041700c4c1344031300b100c4c2844031308bb00c4c0e4c0313021d00c4c10e40313003300c4c00d40313006300c4c01a40313018500c4c0c8c0313) (ReplayFast.packedGroup 1 0x83c06cc020f0dfd0083c0014020f03c30083c0efc020f061d0083c236c020f06090083c002c020f01ab0083c21ac020f0a7d0083c2e7c020f060b0083c213c020f))))
def a9 : List (Nat × Nat) := [(2,0xc6a0fe07803901c00d404e0240108020), (9,0x2fc15502200b1038818406002000f807402200e), (70,0x2e804441fc0f804001f80e206102f0140098030017808003e00e), (91,0x2220fe07c82000fc07103081780a004c01800bc04001d), (131,0x7f03c01c80e006a0278138090042018407e020), (194,0x3761b0cba012e08f03f41c80be05d82dc13c09c037017807403601800bc04000e), (256,0x4001fa0f907803901a80cd05d827c12008e), (290,0x35819741c807f03881b80c203e0178080038011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1581eb8005611b20015846d80056077e0015823380056147e001580c480056002a00f58309803d613b200f58589803d609aa00f58666803d6028e00f58267803d612d600f58268803d609a600f58655803d612f600f583a282752017b03d7005ec2364017b08db005ec0efc017b0099005ec00cc017b0069005ec02fc017b00dd005ec2eec017b0ac9005ec2f5c017b09ed005ec256c017b095d005ec181c017b0377005ec0714017b037f005ec0ef4017b0ac1005ec13fc017b0577005ec2844017b0651005ec02f401eb09d5007ac29c401eb08d3007ac1a3401eb07d1007ac121c01eb058d007ac2e3c01eb01bf007ac242c01eb03ad0226402f6159200bd80d3802f611b600bd840b802f60fc600bd826a802f6066e00bd84ff802f6084200bd85668134a0137074b004dc122c013708d304ea4026611b20099846d80266077e009982b28026608ce0099851f80266031e0099800a802661986009986328026612f6009983a28275200bf0dfd002fc2e7c00bf000b002fc001400bf01ab002fc21ac00bf03c3002fc0efc00bf061d002fc182400bf000f002fc014c00bf03d7002fc13cc00bf042b002fc236400bf08db002fc182c00bf0d93002fc017c013301d1004cc026401370035004dc01a401370749004dc157401370b85004dc2eec01370753004dc181c013703bd004dc194401370ca7004dc3274013704d1004dc28440137093f004dc105c013704c5004dc369401370def004dc040c16d1009986fe80266173e009981df802660c3a00998304802660c160099802f802660266009980e88026607ae0099846c8026611b60099858c802660ac2009982b2802660312009980c880266002a00998599802660c260099826a802660fb200998306802660f86009986f680266152a0ddc802fc0f5c00bf08d9002fc236c00bf03bf002fc1d2c00bf005f004cc02dc0119005f846d8017e0e96005f846c8017e077e005f82b08017e0aca005f800a8017e1666005f80c78017e0e8a005f86618017e13ca09d48029c236400a708db0029c0f0c00a703bf0029c04b400a709210029c026c00a7056d0029c00bc00a7060b0029c264c00a700490029c042400a700bf0029c037400a705110029c240400a7047d0029c27ec00a709670029c25c400a7089b0029c0ed400a7070b0029c256c00a7095d0029c03d400a703670029c1af400a701bf0029c071400a70a2302784012611b6004983a58012611b2004981e180126077e004980d5801260aca0049823380126031e0049800a801261986004980d28012618ca004982e98012612f6004985898012613aa0049826780126187e004983a2801261796004985c88369a005f08db0017c2484005f08d90017c04b4005f056d0017c00bc009300350024c0424009300690024c02fc009300dd0024c1d2400930c190024c2644009305110024c11f400930bbb0024c27ec009309670024c1c2c009303690024c1af40819002f8096800be11b2002f846d800be0786002f80d5800be0ac2002f82b2800be002a002f80c7800be09aa002f8661800be1166002f80d2800be005e004985eb8012600a6004984ad801260b960049806f832e2005f09210017c01bc005f00c70017c25bc005f002f01da4003e0016000f80028003e0786000f81df8003e0c3a000f846c8003e0c12000f86fe8003e0356000f84358003e173e000f80d98003e020e000f80ce8003e12a6000f84c98003e162e000f85878003e067a000f810e8003e07ae000f80c48003e0066000f80148003e00aa000f80288003e03a2000f81a58003e09aa000f85048003e09a6000f83cd8003e06ae000f83b98003e0fe6000f828b8003e08ca000f80ca8003e0c0e000f805e8003e1622000f81de8003e0332000f83288003e0ba2000f82308003e001e0049842080126069e00498024816e200a301ab0028c21ac00a303c30028c0efc00a3061d0028c182400a308d90028c06cc00a3019d0028c2c3c00a3021d0028c0f5c00a301890028c02fc00a300690028c00a400a300330028c13cc00a3033d0028c264c00a309530028c2c5c00a308db0028c008c00a30051002fc133c00bf0099002fc134400bf035d002fc017c044f06af0113c202c044f04750113c2e54044f033f0113c2844044f09d50113c2864044f00090113c02a4044f09310113c1144044f032f02744062611b6018984f18062200a303d70028c13cc00a3033d0028c06cc00a308d90028c236c00a303bf0028c0144044f03550113c1d04044f00f70113c24ac044f09310113c2914044f050d0113c0624044f00330113c00a4044f00550113c01a4044f00bf0113c3004044f0b950113c2754044f00b50113c1a4c044f08170113c1f8c044f0a4b0113c1634044f04d50113c0cdc044f00ab0113c228c044f0a0903ce40626147e018985f6806260e8a09d4807bc13cc01ef074b007bc0fcc01ef074504ea4026612f2009981eb8026609e6009980d980266077e009980ce80266161e009984c98026612a60099858b802660c3a0099846c8026611b60099830480266130e009980c480266108e0099801480266017e0099806e8026601ee0099804c8089e13f6022785ca8089e13da022785088089e044e025b84958096e1262025b85038096e0a1a025b81178096e0d1a025b863f8096e0b1a025b83f48096e0a4a025b852482442045f00ab0117c0d64045f07690117c144c08090227846d8089e0e960227850c82442043b01b3010ec0f0c043b03bf010ec0674043b0b0f010ec264c043b0953010ec2c5c043b061d010ec2364043b08db010ec1824043b01ab010ec21ac043b012d010ec2484043b0091010ec17c4043b074b010ec2864043b09d5010ec04c4043b09c7010ec1344043b0189010ec02fc043b00dd010ec259c043b0971010ec0ed4043b0b95010ec2574043b00ab010ec06fc043b04f3010ec07141445018981df806260c3a0189846c806260aca01898233806260f360189800a80626192e04d48098c182402630d7b0098c02fc1855) (ReplayFast.packedGroup 3 0x1d10083c264c020f04f30083c10ac020f03bf0083c1874020f08d90083c37f4020f08db0083c2e7c020f04170083c3694020f0def0083c35a4020f08f10083c0804020f00f50083c20ac020f04d50083c289c020f0a2903c0403d6075a00f58482803d608b200f580bd803d6037e00f5845b803d612aa00f581d9803d603760520805ac0f0c016b03bf005ac2eec016b0607005ac0ef4016b0ac9005ac0744016b0953005ac0674016b0a77005ac02d401eb07e3007ac0cec01eb0337007ac194401eb0421007ac2b3401eb004d007ac134c01eb04cf007ac22fc01eb08c5007ac334401eb0b13007ac282401eb034b007ac1fe405bd001581e18005600a60015805e8005603a2001584c980056033a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd0083c0054020f00330083c01a4020f08db0083c2f5c020f00b50083c02fc020f00290083c0f5c020f010700a3c0f3c028f0a1100a3c2754028f04d700a3c0f2c028f0147010ec2304043b08c5010ec1344043b030702674051e03a2014784c98051e12a6014780ce8051e077e014785878051e06960147834b8051e09aa014785048134a020f) (ReplayFast.packedGroup 1 0x20f0dfd0083c2e7c020f01ab0083c21ac020f03c30083c0efc020f061d0083c2364020f00530083c264c020f))))
def a10 : List (Nat × Nat) := [(7,0x3f81e00e40700350138090042018407e020), (10,0x63408803f81c80e006a027c108071037018407c030017808003a011), (23,0x65c31a01fc0e206e03080f806002f010007c03a011), (36,0x63408803f81c008e04001c40dc06102f00f806002f010007803a011), (40,0x18d01fc0e006a027c13809004202000e206e03080fc05e020), (41,0x18d01fc0e407002100fe071037018407c030017808003a011), (47,0x3f81e00e4070035013c09c04802100c2020), (76,0x76a2fc0440100071037018407c030017808003a011), (77,0x357058010006903081780a0030010007402200e), (90,0x31a04b82380fe06a027c11c08103f01b80c205002680f806002f013808003a011), (94,0x5f807f02000fc071037018407c030017808003a011), (122,0x16008003f41f20f007203341900ad03081780a0020), (123,0x76a2e802000c205e028012006002000e806402200e), (131,0x31a15501fc0f007203801a809f04802100e206102f00f804001d), (152,0x35897401c009c04c02000c205e02800c0040011), (196,0xed45d0088014006002f0100074032011), (279,0x5e027e11804001e40c205a02b0150040019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151819f805460682015185a8805460b7e015184be8054606da015183a982912020f05270083c2364020f0d230083c3314020f0d250083c1344020f08bb065e402ee001e00bb8005802ee000a00bb81e1802ee077e00bb830e802ee11b200bb86fe802ee11b600bb8304802ee035600bb8435802ee173e00bb80d9802ee0176010780e88041e020e015180ce8054612a6015184c980546162e0151858780546067a0151800a805460066015180148054601ba015180a8805ee07ae017b8279805ee07f2017b820b805ee0096017b8184805ee13aa017b84ab805ee100e017b834f805ee0632017b8172805ee1412017b816c805ee1bc2017b8069805ee075a017b82d180c6a009703d70025c13cc009703f90025c105c009709a70025c183c009703bf0025c1874009708d90025c0054009700dd0025c018c009700550025c00a4009700330025c236c009701b70025c16cc009701470025c23c40097031b0025c0b9400970d690025c2824009703190025c0b64009705ff0025c2e8c0097004b02d2405460366015181e180546077e015186fe80546035601518435805460122015182f880546024a0151809480546029e015183c3805460cc2015183c180546079e0151863f80546079604d080a7c2354029f0dfd00a7c0efc029f061d00a7c2364029f019d00a7c2c3c029f001500a7c018c029f005500a7c00a4029f003300a7c0cf4029f099300a7c254c029f0b1700a7c0744029f08db00a7c146c029f014f00a8c054402f703cf00bdc284402f709d500bdc135c02f703cb00bdc134402f708bb00bdc233c02f7017b010ec1354043b0abf010ec2ea4043b0357010ec1f7c043b034f02d6405ee067a017b84c9805ee12a6017b846c805ee1bfa017b846d805ee0356017b80d4805ee06c2017b834f805ee0896017b83ef805ee1b4a017b86f7805ee07b60b5c80a8c37f402a303bf00a8c187402a308d900a8c005402a3006300a8c00a402a3003300a8c0cf402a301d100a8c149c02a308db00a8c105c02a30da500a8c37bc02a3013300a8c0eb402a30c7f00a8c0bcc02a30de100a8c134402a308f700a8c376c1bbd014f819e8053e1326014f84a98053e077e014f853e8053e036e014f84788053e0266014f820b8053e079e014f81e58053e09a2014f80a38053e09aa014f85d48053e0332014f80a7805460abe03ec80a3c005c028f051b00a3c0cf4028f08d900a3c0d84028f06ab00a3c036c028f045f00a3c0dc4028f08610522404ce03a2013386d2804ce1ad20dee8083c06cc020f03c30083c0efc020f01ab0083c182c020f084f0083c025c020f0ce10083c0bbc020f060f0083c22ec020f09610083c348c020f0197021c402ee036600bb8007802ee001600bb8002802ee078600bb81df802ee0c3a00bb846c802ee1bfa00bb846d802ee0c1200bb80d5802ee10d600bb85cf802ee0176010781eb8041e0c1e010783ad8041e09e6010786918041e1aae010785f68041e064e010781fc8041e0046010780cb8041e067a010780198041e00520107806e8041e082e010784f68041e08de010782368041e098e010780e08041e017a010784a98041e13260107802f8041e0612010784ea8041e14e20107854b8041e12be010780698041e0d3e0107818c8041e07e2010781aa8041e05b20107835b80c52017b03c3005ec0efc017b060b005ec10e4016100bb80d9802ee001e00bb8005802ee000a00bb81e1802ee077e00bb830e802ee11b200bb86fe802ee11b600bb8304802ee035600bb8435802ee173e00bb804b802ee012200bb82f8802ee0c1600bb8587802ee12a600bb84c9802ee162e00bb819e802ee002a00bb8019802ee005200bb806e802ee13a200bb8237802ee00be00bb805d802f60f0e00bd84ea802f6001200bd8069802f6110e00bd869a8185a01770dfd005dc2e7c017703bf005dc1874017708d9005dc0054017700dd005dc11bc017708d5005dc06ac01770d57005dc02f4017700bb0083c1c7c020f067f0083c0bec020f09d50083c22ec020f00b50083c034c020f0abf0467402f611b200bd8237802f611aa00bd81fc802f6004600bd820b802f609a200bd84ea802f6117600bd805a802f601a600bd855f8233a01770dfd005dc06ac01770d57005dc0efc0177061d005dc23640177070b005dc264c01770953005dc2c5c01770527005dc236c01770b9f005dc13cc017700bb005ec1344017b02f5005ec373c017b0a5b005ec3744017b0d31005ec32dc017b0ce7005ec0b4c017b04d5005ec2afc09c500bb8279802ee12a600bb857f802ee11aa00bb846c802ee117600bb81c9802ee119e00bb805a802ee09aa00bb855f802ee175200bb8597802ee0b5600bb8679802ee02a200bb828e81712016b08d9005ac344c016b0c7f06884017e1326005f81df8017e0c3a005f846c8017e0c12005f800b8017e102e005f84928017e0ba2005f826a8017e08be005f80cc8017e1a6a005f81a48017e1622005f80ca81dda002b08db000ac28fc002b09e3000ac2fb4002b078704ea4003e0016000f80028003e0786000f81df8003e0c3a000f846c8003e1bfa000f846d8003e0c12000f80d58003e10d6000f85cf8003e001e001580298005607ae001582798005600be001584c980056017a001580e880056002a00b58034802d6010e00b58564802d6034e00b5805a802ee125600bb8498802ee0176010785228041e157a010786d28041e1bde010784858041e075a010786b48041e11e2010781008041e132e010782688041e1056010780e68041e06ba0107802e8041e02f6010783ca8041e10ca010782108041e13fe010785668134a016b0dfd005ac2e7c016b01ab005ac21ac016b03c3005ac0efc016b061d005ac2364016b0053005ac264c016b00bd005ac0054016b0033005ac01a4016b08db005ac2f5c016b00b50083c2eec020f06070083c0ef4020f00bf0083c04cc020f01d10083c041c028f07d900a3c1834028f07c300a3c1944028f0ded00a3c255c028f07f100a3c03d409a9) (ReplayFast.packedGroup 3 0x17b8304805ee0ebe017b8691805ee17da017b8650805ee032e017b819e805ee0066017b8014805ee0212017b8034805ee13da017b8237805ee08da017b802f805ee0832017b8564805ee17ae017b81bf805ee06ee017b831a805ee0c7e017b8204805ee07f2017b8509805ee13aa017b8502805ee14e2017b8004805ee12be017b8469805ee08fe017b81aa805ee08a2017b81b6812ca02a308d900a8c236c02a3060900a8c182c02a30d9300a8c054402f703d700bdc183c02f704f300bdc348c02f70bed00bdc0fe402f700350573405460c16015186c98054611b20151846d805460c1201518083805460f0e015183dd80546134e0151850f8054607f201518388805460ca2015181de805460c0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1786698005e099e001782688005e19220017832c8005e11660017800b8087613aa021d826b80876112e021d830b808761986021d855f80876031e021d833980876034e09ae800bc0d74002f08db000bc005c043b0a3f010ec00cc043b0109010ec01a4043b0757010ec2a84043b0a9b010ec2eec080d017b81df805ee0c3a017b846c805ee11b6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1781df8005e0f0e001781e78005e0796001785098005e0f82001783dd8005e0f7e001783b28005e033a0017846c8005e1bfa0017846d8005e1bd6001785898005e1196) (ReplayFast.packedGroup 0 0x5e0786))))))
def a11 : List (Nat × Nat) := [(7,0x1fc0f007203801a809c04802100c2020), (10,0x17402200e0030014006002f0100074032011), (11,0xc6855507803801a809f04702000fe071037018007c0300100074030011), (37,0x2fc04001fc0e4070035017c098048023810807e038818009a030017808003a019), (47,0x17e02e011c08c037813e09c04c024010808003881b80da04d018008002800e), (90,0x17007003501760b704f82000e206e03000c005a011), (93,0x1fc0f007203801a809c048021007e020), (94,0xcb8634080038013c09c04c024007e02f), (131,0xaa80fe07001fc0e206e03000f806002f010007c03a011), (153,0x6ed07f03901c00d40648238102071), (163,0x3761740aa812c08e046013007102680c005a02000e806402200e), (167,0x5f82aa03f81e00e4070035017c0b704f824010808103e01e00e206001d00c004001d), (168,0x17401fc0e4070027813808003881b80c003e01800bc040011), (189,0x5f82aa03801bc09f04e024010808003f81c40dc06001f00c005e020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x195025f4012e0856004b82798012e04ee004b845d8012e0726004b830a8012e036e004b84788012e0096005b813a8016e116a005b81398016e00b6005d813e801761312005d80b6801760b3a005d82cd80176039a005d84028193a00b700d1002dc164400b70699002dc132c00b703bb002dc200c0b35004b813b8012e1176004b813d8012e0e3e004b803f8012e0032004b806d8012e0b76004b821e8012e04fe004b80d38012e00b6004b80b48012e030e03e28019c14ac006705870019c07d4006701e70019c0fd4006703c10019c025c006700950019c180c00670aff026e4003e033e000f80218003e0082000f801c8003e002e000f866a8003e19ae000f81058003e085a000f856c8003e025a000f80d68003a002f01b3000bc254c002f0993000bc2bdc002f0b17000bc331c03bd000f801c8003e0062000f80208003e0086000f80d98003e11ae000f80cf8003e0356000f83998003e19aa000f866b8003e03b2000f81058003e0782000f845d8003e085a000f84658003e1242000f81e28003e148e000f856c8003e0792000f81e68003e14c2000f81e88003e0036000f80748003e0c92000f80dd8003e002e000f80fe8003e1402000f82cd8003e001e00338327800ce0712003381c582f3a003703cd000dc0f440037042b000dc13cc00370a8f000dc313c13110017845d8005e085a001784658005e172e001781c98005e0376001780508005e014e001782658005e040e001780a28005e0302001786f88005e17d204528007c0f34001f03d10007c10ac001f0a350007c0e4c001f02050007c1c7c001f08bb0007c25e4001f08d70007c06dc001f08f10007c003c002f01f9000bc22d4002f01f7000bc266c002f00e9000bc1924002f01bb000bc166c002f064f000bc2edc002f0157000bc154c0e31000f81e68003e07a2000f82158003e09e6000f851a8003e11ae000f86238003e1736000f800d8003e01b6000f80738003e01d2000f80828003e06a2000f82f38003e090a000f83248003e1b3e000f84a38217a000b000b0002c37f4000b0b9f0002c06ac000b00050007c0f0c001f086b0007c0efc001f061d0007c1824001f08db0007c2364001f000f000bc02ec002f00170019c0744006701070019c182c0067005d0019c0f5c0067060f0019c13cc00670d230019c2fb4006703f90019c01a4006704170019c269c00670a110019c00cc009702fd0025c15c40097055b02d2400ce035600338435800ce0786003381df800ce0c3a0033846d800ce0c1e00338691800ce11b2003385f6800ce00d2003385eb800ce07ae00338279800ce07f20033820b800ce0052003380198012e067a004b80cb8012e1326004b84a98012e1182004b80258021e13aa008784038021e0d3e0087818c8021e05ca008784828021e1412008786688172a00bb0993002ec074400bb03c3002ec0efc00bb061d002ec236400bb0dfd002ec06ac00bb086b002ec049400bb0129002ec0174010f07850043c1e1c010f06610043c1e0c010f03cf0043c242c010f03ad0043c367c010f03cb0043c23c4010f0ce70043c0804010f09970043c37d4010f04d10043c0734010f0deb0043c0d74010f00150043c021c0f29005d84c98017612a6005d80e8801760786005d81df801760c3a005d846c801761bfa005d846d801760356005d843580176173e005d86918017617da005d819e801760066005d80148017600d2005d85648017617ae005d80a880176082e005d81e7801761422005d81e580176028e005d84ea8017609ae005d834f8017609aa005d80a78017609a2005d81838017600ba021d8267808760842021d8462808761656021d85048134a028f03c300a3c37f4028f01ab00a3c21ac028f0d2300a3c0cf4028f03bf00a3c1874028f08d900a3c2fb4028f006900a3c0544028f041700a3c0f3c028f03cb00a3c2844028f09a700a3c1d84028f08db00a3c2f5c028f006300a3c00a4028f003300a3c065c028f012900a3c0494028f099300a3c2e7c028f01b700a3c051c043b08f1010ec1354043b014f010ec1344043b055b010ec15c4043b04e5010ec1304043b0d9f038e4053e0252014f80928053e03a2014f86fe8053e0356014f84358053e0786014f84bc8053e1182014f80a780876141205ca80a8c348c02a3099300a8c254c02a301d100a8c0efc02a3061d00a8c236402a30dfd00a8c236c02a30b9f00a8c369402a30def00a8c04cc02a3090b00a8c0eb402a308f100a8c378402a30afd00a8c080402a30151010ec20ac043b08b50634405460a4e015185148054617260dde8083c2364020f0dfd0083c236c020f03c30083c0efc020f06090083c364c020f010700a8c0f5c02a3060f00a8c13cc02a30d2300a8c2fb402a303f900a8c00d415cd010786c98041e03a20107846c8041e1bfa0107846d8041e0786010781df8041e0c12010785cf8041e024a010780948041e020e01518330805460f06015183c2805460f0e0151848580546120a015181e7805461612015181e58054602a2021d86f580876002a021d801a8087600d2021d865c808760c6204ce80a8c0f3c02a303cb00a8c241402a30d9300a8c37f402a308db00a8c06ac02a3010300a8c134402a30c9100a8c2a1402a3065900a8c135c02a3084900a8c383402a30afd06844005e0176001780078005e0016001780028005e0786001781df8005e0c3a0017846c8005e1bfa0017846d8005e0c12001780d58005e10d6001785cf8005e02a20017800b808760c1e021d86918087617da021d86508087600d2021d84f68087608de021d8236808761592021d85eb8087606fe021d81bb81692002f0993000bc254c002f03c3000bc0efc002f061d000bc2364002f0dfd000bc236c002f0609000bc06ac002f086b000bc05ec002f0787000bc1d94002f07bf000bc1eec002f07c1000bc269c002f0017010ec0054043b0069010ec0374043b0bbb010ec2b24043b0bd7010ec11bc043b046d010ec0dfc043b0377010ec1cb4043b040b010ec0fe40e21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d80078017611ae005d80cf801760356005d839980176040a005d84508017603b2005d8105801760782005d838f801761196005d8096801761242005d81e2801760792005d81e680176146a005d85308017614fe005d81e88017613de005d8215801760096005d80d68017600fa005d803c8017603ee005d80fc8017612d6005d81c8801761166005d8457801761b76005d8104801761a1a005d81b280176185e005d828c8017614f6005d847880176085a005d83398017600ae005d80d3819020097056d0025c106c009706bd0025c159c0097047d0025c044c08d5000f80cf8003e001e004b80198012e007a004b80228012e00b6004b81408012e025a004a802dc06cc00b70953002dc264c00b70af7002dc2c5c00b70cc7012c4012e033e004b80078012e0066004b80228012e007a004b803f8012e11b6004b80d98012e11ae004b83998012e0502004b812b8012e0c2a004b81e08012e1242004b804a8012e0122004b84658012e078a004b826e8012e04ee004b81e48012e15b2004b81c98012e1176004b81e68012e146a004b85308012e14fe004b85238012e07a2004b800d8012e0856004b80708012e01c6004b807d8012e020a004b81f78012e0096005b85008016e0006005b80a08016e0d46005b80b28016e04e6005b80d18167a0007011f0001c22ec000703930001c193c000703bb0001c2014000709410001c000c00b701cd002dc124c00b701c9002dc2e9c00b70163002dc068c00b7) (ReplayFast.packedGroup 0 0x398002800e60072005d8018801760082005d8021801761bfa005d85cf801760016))))
def a12 : List (Nat × Nat) := [(1,0xaa817105f02ec1700b7043021010007f037017809203a01b004401c004), (2,0xfe07803901c00d404e0240108020), (7,0x7f03901a809c04802100e206e03080fc05e021), (11,0x1fc0d4050027c12008401f80bc030010), (13,0x65f0b8040410007f03881b80a0030), (25,0x1fc0d4050027012008401f80bc038010), (28,0x3f81e00e4070035013c09c04802100c201d), (37,0x75638182000fe07103701900bc05001f00c005e00e), (45,0x1fc0d4050027c13808401f80bc038018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f0050c0284028300d905004034e119600d3857f8034e132600d384a98034e1bfa00d380d58034e07fa00d381ff8034e072200d3869f8034e116600d3805d8034e12ae00d383398034e141e00d384fa8034e18d200d384818034e082600d3821b827da0177096b005dc22cc01770391005dc264c01770953005dc2c5c01770aff005dc37f4017701ab005dc23c401770871005dc325401770811005dc34340177089503974029e085a00a780d58029e07f600a780ef8029e020e00a781098029e043e00a781e68029e146a00a785308029e14fe00a7802b8029e072200a784598029e07a200a7843a8029e13de00a780898029e0c8200a780d38029e0a4600a7820f8029e11e200a782118029e070608108043c2484010f0aff0043c10b4010f0af70043c264c010f09530043c0efc010f03c30043c0f1c010f0dfd0043c2e7c010f00bb0043c029c010f075d0043c1f2c010f0b170043c021c01a709290069c249c01a701070069c0d7401a703430069c050401a703c90069c0f1401a703c10069c034c028b073500a2c36a4028b091300a2c28a4028b00d900a2c0f54028b09c700a2c275c028b0c3900a2c044c028b011700a2c047c028b07a100a2c2eec028b054303a14050611ae014181e680506146a014186378050607a20141808b80506023e0141829b805060a72014186e08050612ba0141854780506188e014182018050601b2014183d08125a01a7042d0069c0d0c01a7075d0069c248401a703bf0069c0f0c01a703c70069c0f2c01a70dfd0069c2e7c01a703c10069c1cd401a70da90069c036c01a703ff0069c25ac01a703fd0069c036401a703e70069c271c01a70ddd0069c034c028303d500a0c25640283011f04eb40366036e00d98478803661b3e00d9806c830e2020f01d30083c0834020f04db0083c1b84020f03c50083c0f040c09008783ae8021e077e008781e18021e0176008784908021e085a008781e38021e11ae008782b68021e00ba008781ae8021e0686008780878021e0792008781e28021e07820087839a8021e1b52008785148021e0396008780438041e1312010782948041e13ae010785568041e01fa010785558041e02260107808b8041e10d20107819d8041e0ad20bd68043c2484010f08d70043c15b4010f03bf0043c0f0c010f005d0043c043c010f03c90043c0f14010f042d0043c021c020d010f85448043e18de010f80898156a020f042d0083c0d0c020f075d0083c2484020f03bf0083c0f0c020f03c70083c0f04020f07350083c36a4020f09c70083c036c020f03ff0083c25ac020f03fd0083c14fc020f00d30083c039412b100db81df8036e078600db81e38036e035600db84c28036e14ba00db81ea8036e1a1603fc8053c0efc014f03c30053c2bfc014f0af70053c02ec014f09210053c235c014f09ef0053c15b4014f005d0053c029c01b70583006dc0f0401b703c5006dc0f2401b70a89006dc31bc01b7011302ad402ee124200bb8216802ee078e00bb846b802ee14fe00bb849e802ee127e00bb8513802ee168a00bb81fd802ee0e0200bb808a802ee022e00bb808e802ee023e00bb81ae802ee093200bb8324802ee12ba00bb8276802ee0f4200bb81b4802ee06ce00bb82a0802ee009e05dc8053c264c014f09530053c2c5c014f0aff0053c2bdc014f00a7005dc247c01770907005dc24840177042d005dc0efc017703c3005dc0f1c017708d7005dc0174017700d1005dc0f24017703c5005dc02ec01b700db0083c0ffc020f01070087c24e4021f09330087c24dc021f093d0087c14f4021f056f0087c015c07f90107846b8041e01a2010781e48041e078a010781df8041e0786010781e38041e12420107806d8041e07fe010781e58041e079e010784178041e01ce010781fe8041e020e010f82158043e0a76004a8083c0f2c020f01ab0083c289c020f03e70083c015c020f06730083c1cf4020f09f506344039e0a7e00e7867b8039e022600e782828262201b703cb006dc0f3c01b70985006dc2e2c01b70a31006dc044c01b7082f006dc158c131100bb846b802ee01a200bb81e4802ee15fe00bb84a9802ee036e00bb8642802ee017608f08068c31bc01a3011f000d402ee077e00bb81e1802ee078e00bb81e5802ee079e00bb846b802ee124200bb84cc802ee105e00bb853b802ee078a00bb81ff802ee017600d1802b80346192a073c805dc0f14017703bf005dc0f0c017703c7005dc06ac017703fd005dc14b401770cf7005dc15bc017700d904c44029e124200a782168029e077e00a781e18029e078e00a7846b8029e014e00bb84f7802ee14fe00bb847e802ee127e00bb8513802ee168a00bb81e4802ee07f600bb8380802ee021e00bb8089802ee022a00bb808b802ee023a00bb808f802ee078a00bb859f802ee093200bb8324802ee12b600bb81fe802ee037600bb8312802ee038200bb84b5802ee131e00bb867280ffa014f03bf0053c0f0c014f00870053c0174014f00a7005dc0f14017703c9005dc0f3401770a35005dc29fc01770c6f005dc0f440177011305684029e014e00bb849c802ee126600bb849b802ee127a00bb8518802ee0a7a00bb82b7802ee07fe00bb802b80ff2014f03bf0053c0f0c014f03c70053c0f2c014f03cf0053c20bc014f00a7005dc10ac0177053b00254029e077e00a781e18029e078e00a784e38029e014e00bb81ff802ee12d600bb81fe802ee01a600bb829f802ee01ca09588053c0efc014f03c30053c0f1c014f01ab0053c2614014f0a5d0053c2e2c014f03d50053c0ff4014f00e50053c342c1911005d81fd80176146a005c8043c15b4010f03bf0043c0f0c010f03c70043c0f2c010f03cf0043c06dc010f09990043c23c4010f005d0043c20bc010f0c850043c021c014f03c90053c2a24014f0c6f0053c047c14f1008780d58021e078a008781ff8021e12d6008781fe8021e0a5a008786d38021e0ade0087806c8367a00bb03fb002ec08b400bb03cd002ec1c7c00bb03d1002ec012c0855) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c50043c0014010f08730043c0efc010f03c30043c0f1c010f0a290043c289c010f071d0043c37f4010f0b9f0043c002c010f000f0043c0f2c010f03cf0043c235c010f019f0043c29d4010f00e50043c2f74010f0dad0043c2ad401a500318002800c60086003180cf800c600720031857f800c6085a0031857b800c61326003180188021e0082008786fe8021e173e008780058021e001e008784398021e077e008781e18021e12420087804380286035a00a1803e8028600f200a1805380286068600a18050805060792014181e28050601a608ac8050c2484014308d70050c0f3401430a610050c31bc014303d10050c045c0143011d0050c10ac014304990050c1924014304f30050c13b40143) (ReplayFast.packedGroup 2 0x318002800c6033e0031801c800c615ee00318020800c6008600318439800c60016003186fe800c6006200a181eb8028604a200a180f180286046600a18279802860eba00a182158028607a200a181e680286079200a181e280286010e00a180d68028600fa00a1803c8034a010f03d70043c13cc010f042b0043c0f44010f03cd0043c0f24010f))))
def a13 : List (Nat × Nat) := [(24,0x3f81e00e4070035013809004202000c201d), (46,0x18d417409004001fc0e206e02f014007c03a01800bc02000e), (67,0x55407f03c01c80e006a027c138099048021010007e0390184076030), (93,0x1e00e407003501980b005682a414009f04e0264120084), (104,0xcbe10104001fc0e206e02800ec06002f), (105,0x17e8ba20f007203801a80b0050027c1380990480210058028), (108,0xed60f9072035011c08404001fc0e206102e013407602f), (109,0x3b59ac0bf45d108003e41a80bf04c81fc0e206e01d80dc05e02d), (115,0x76b32e95502020fe04001fc0e206e02f00f807603701800bc05200e), (131,0x55505d0240074010), (135,0xcbe08003f81c40cc03e01d80c005e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa150007c06e4001f0a650007c2e7c001f032b0007c35cc001f0b230007c0bdc001f08430007c3364001f00c50007c371c05d5000b850a8002e0372000b85328002e1466000b81e48002e078a000b81e08002e1362000b847c8002e11d6000b86fe8002e0c3a000b82c28002e077e000b848a8002e0786000b81e38002e144a000b85778002e174a000b82158002e0a76000b82a28002e1bee000b86bd8002e0e6a000b82798002e018a000b808e8002e07ae000b804b8002e13460a548002c37f4000b0b9f0002c002c000b00050007c067c001f000f000ec149c003b03d1000ec0f34003b03c9000ec0f14003b03c1000ec009c003b0993000ec2bfc003b0af7000ec1c8c003b001d0018c1824006301ef0018c0a8c0063029f0018c20e40063028b0018c0a44006303bf0018c236c0063007f0018c236400630cdd0018c1c7c00630d230018c0d0c006303c30018c065c006303550018c0f1c006304a30018c0f2c00630a270018c28a400630a2b0018c3554006303cf0018c2eb4006301cf0018c242c006304170018c0fe4006304f30018c287c0063062f0018c223c00630d9f0018c01c4006300730018c0214006309050018c35c4006303ad0018c0a64006306b10018c0e54006305a90018c195c006301a10018c155c1565001d800280076033e001d800780076004e001d857b8007615fe001d84c98007612a6001d8005800760062001d800e800e6007e003986f5800e61a460039858b800e60c1e0039801b800e60072006d80e8801b6024a006d8094801b60cc2006d844f801b61216006d81d6801b6154e006d8478801b61bea006d8487801b611c6044c801cc0d74007301b3001cc183c007308d9001cc37f40073007f001cc236c00730b9f001cc00e400db07870036c1d9400db07bf0036c1eec00db07c10036c0f3c00db09a70036c284c00db071f0036c0f2c00db03c70036c133c00db00410036c0fe400db05730036c287c00db06cb0036c24b400db092f0036c01b4010f00690043c0394010f04070043c1274010f05d90043c11bc010f046d0043c0cec010f091d0043c123c010f092504ea401060e220041832880106077a00418303801061596004180898010615420041854d82912007301b3001cc236400730dfd001cc01fc007308db001cc149c007303d1001cc0f34007303c9001cc0f1400730b9f001cc0efc007303c3001cc1004007303c7001cc0f2c00730a29001cc28ac00730cc1001cc3404007303cf001cc26dc00730ced001cc036c0db500378293800de07a2003781e6800de09a2003781fd800de0796003781e1800de079e003781df81e1a006300050018c067c0063000f0018c009c00630af70018c2bfc006309930018c254c006305270018c0f44006303cd0018c002c00630dfd0018c2e7c006301ab0018c1874006308a70018c091c0063042d0018c0904006307010018c08a4006303bf0018c348c00630d570018c33740063071f0018c0f0c006301970018c0f1c006300c90018c0f2c00630a270018c28a400630a2b0018c01ac00630d550018c0f3c006309ef0018c04a40063090b0018c105c006302430018c0fe4006301330018c0eb40063062f0018c23c4006309970018c044c0063008b0018c0734006304990018c277c09f5002782938009e07a2002781e68009e0792002781e28009e07820027831d8009e032e002786918009e0c320027841c8009e006e078a8007c0014001f000b0007c21cc001f03bf0007c0f0c001f03c70007c0f2c001f03cf0007c105c001f050d0007c00c4001f00390007c264c001f00270007c0114001f000f0020c07440083012d0020c37b400830da50020c04cc0083025d0020c242c008303ad0020c23c400830df50020c243c008308e302264003e000a000f80138003e008a000f86fe8003e0016000f803f8003e033e000f801c8003e15ee000f80188003e173e000f80078010610e6004180208021e055a008783108021e04ba0087804380a5a00830dfd0020c01fc008308db0020c2bdc00830aff0020c0efc008303c30020c0f1c008308d70020c24840083056d0020c0104014f010f0053c0f24014f03c50053c1004014f03c10053c0284014f0ac90053c26e4014f00590053c2ad4014f00d302bd4028611ae00a180898028601ca00a1860380286154200a1854d82af2008303fb0020c0a54008303cd0020c28d400830a1f0020c10ac07a1002780028009e033e0027801c8009e15ee0027857f8009e0e46002780188009e1bfa002785cf8009e0016002780078009e11ae002782c38009e0fca002780fa8009e03e6002782168009e03da002781e08009e025a002784908009e0e3e002781e28009e0792002781e68009e146a0027853f8009e18de002781e88009e13de002780898009e022a0027808b8009e0242002782158009e00960027829f8009e09e6002780d68009e00f2002780f48009e03d6002784b58009e0082002782518009e03ae002785218009e004e00a181aa80286038e00a182d08028618b609888020c22cc00830dfd0020c27bc008300570020c02ec008306410020c069c0ce500398018800e61bfa003985cf800e6001600398002800e6001e0039846b800e6033e003980d5800e60e66003981e0800e6078a003981e4800e6079a0039851a800e614c20039853f800e607a2003984c6800e608560039829d800e60bea003986fb800e609e6003981eb800e6143e003983f2800e603ca003984f7800e6007600398025800e603ae003980d6800e600fa0039803c800e61196003980f4800e603d6003981c8800e61166003984b5800e6115e003986dd800e61a1a0039853d800e60a320039822a800e611e200398654800e61302003980b9812ea006300050018c21cc006303bf0018c0f0c006303c70018c0f2c006303cf0018c105c0063050d0018c067c0063000b0018c010c006300410018c00e4006309930018c2bdc006300310050c04b401430ded0050c3694014301330050c078c014308f10050c2bf41af9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31804b8182a003b007f000ec236c003b074b000ec23e4003b08eb000ec2894003b0aef000ec008c003b05f5000ec319c003b0c5303cf4003e1466000f81e48003e078a000f81e08003e0e66000f850a8003e0372000f85328003e082e000f82868003e1362000f847c8003e11d6000f86fe8003e173e000f80d58003e0c6e000f82a28003e16e6000f83798003e15ba000f827b8003e144a000f85758003e078e000f81e18003e077e000f83058003e197e000f83878003e0cea000f81c88003e001e001d82f18007617a208528007c23e4001f08eb0007c2b74001f0dfd0007c1514001f0a250007c0f1c001f03c30007c0efc001f060b0007c025c001f0aeb0007c2d2c001f0b730007c18dc001f) (ReplayFast.packedGroup 2 0xec01fc003b08db000ec2854003b01b9000ec2994003b08f9000ec23ac003b074b000ec0074006303d70018c0b0c006303010018c2d04006304f30018c210c006300bf04e44007600fe001d850a800760372001d853280076003a003181e3800c6078600318029800c6077e))))
def a14 : List (Nat × Nat) := [(2,0x7f03c01c80e006a0270120084), (5,0x7f03c01c80e006a8278120084030808003a010), (7,0x3f81e00e006a8278138090038018403a011), (14,0x3f81c80e006a827810808003881b80c2050017808003a011), (19,0x1c009e04e02400c0021), (27,0x55507002e80c003a), (32,0x1bb0ba055504001fc0e203e01d80dc05e011), (80,0xcba12f04001fc0e206101f00ec06e030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d81e3800760406001d804b800760016001d8335800761616001d81c780076033e001d81e580076079e001d851480076144e001d8515800760a56001d81de800760fae001d82c480076003a00318478800c6146e00318021800c6045600318581800c609f2003180a5800c6085a0031838c800c60c9e003180188013611ba004d8539801360286004d8344801360e4a04528021c105c00870dfd0021c27bc00870b9f0021c2ff400870113039d40076000a001d82a28007607a2001d81e6800760792001d81e2800760782001d86fe80076173e001d8557800760f92001d8127800761242001d830e80076077e001d81e180076078e001d810180076012e001d8005800760cd6001d81c780076033e001d829580076077a001d83eb80076003a004382168010e0062004383448010e1a2e004383d78010e19f2004386a48088200630dfd0018c025c006305450018c0f44006303cd0018c0f24006303c50018c0f04006307c90018c1874006303bf0018c0f0c006303c70018c289c006309ef0018c28a4006302490018c0754006301ab0018c1fdc00630c350018c044c0063052d0018c015c0063067b0110400761bfa001d82a28007607a2001d81e6800760792001d81e2800760782001d83e4800760c3a001d81df800760786001d81e380076144e001d84f7800761096001d8110800761ac20d148005c37f4001705450005c289c001709ef0005c28ac001706370005c2f540305000586fe80016173e000580d580016000a000b850a8002e11d6000b847c8002e1362000b820b8002e0016001d8293800761356001d856d80076173a001d85a380076144a001d8691800761aae001d81e380076032e001d81e18007610d6001d81df800760c3a001d82fb80076002a001d806e80076003a003186d2800c617a20dee800ec23e4003b08eb000ec2e74003b0527000ec2bac003b09ef000ec06e4003b0a15000ec26dc003b067f000ec1c7c003b0a25000ec105c003b03f9000ec2d34003b08e9000ec237c003b004b000ec2744003b0091000ec0714003b04d1000ec2cc4003b045b069c4002e000a000b85198002e0792000b81e28002e0782000b84d88002e11f2000b84758002e11da000b84778002e142a000b80dc8002e1bfa000b85cf8002e14ca000b800580076003a00318304800c60b0e003181df800c611b6003181e1800c6078e00318512800c615de00318215800c60a76003182a2800c61bee00318279800c600fe003181eb800c6001e00318025800c601d20031804a800c609620031852c800c60af600318022820ca003b000b000ec0014003b0a15000ec105c003b050d000ec26c4003b0dfd000ec2e7c003b001d0018c00c4008700430026c37b4009b0bd106d24010e00fe004380218013611b6004d84c980136142a004d80dc8013614ca004d820b801360a1a004d847c8013611d6004d83a580136007e004d81e3801360786004d81df80136009a00538029801b61682006d8180801b61392006d8409801b6016e068c8029c01fc00a700430029c06ac00a705f1002940136033a004d84768013611de004d85898013614b2004d850c8013602620bda801fc2894007f000f001fc03a41af50031850a800c6082e00318286800c611f200318475800c60de60031856e800c60062003f82f1800fe17a208528018c151400630a250018c0f1c006303c30018c0efc006308f90018c23ac00630add0018c2d2c00630a150018c1f54006306f30018c264c0063019d0018c06e400630a650018c23a4006308ed0018c37f400630b9f0018c06ac00630031001fc06b4007f0675001fc3484007f08bf001fc22cc007f0a43001fc00e4007f003f0026c133c009b07230026c2304009b08af0026c2824009b09d90026c20b4009b0d630026c0474009b05c904c4400fe078e003f81e1800fe077e003f85a5800fe14ca003f820b800fe0a1a003f8589800fe10ce003f8416800fe09a2003f808e82ff2007303c7001cc23a4007308ed001cc06ac00730091001cc17c4007308670268400c60a8a00318512800c6078e003181e1800c6077e0031847c800c611d600318575800c616e600318021800c61bfa0031846d800c60356003183a5800c60bf600318591800c60c26003184ec800c61626003184e4800c61196003182f8800c600d20031854e800c60d82048c800ec2854003b01b9000ec2994003b0a33000ec0f24003b03c5000ec0f04003b09b1000ec23e4003b08eb000ec23b4003b08ef000ec37f4003b0b9f000ec1874003b03bf000ec0f0c003b03c7000ec2894003b0aef000ec2e94003b042b000ec14ec003b0545000ec37dc003b0735000ec13cc003b03d7000ec00740063019f0018c18cc00630a3b0018c232c00630b830018c1ea400630a590018c0654006303bb0018c10b40063004d0018c0254006308510018c0724006300ef0018c03b4006305c50018c0f640063017304e24007611f2001d8475800760c3a001d81df800760786001d81e38007615de001d8512800761466001d81e480076078a001d81e08007611d2001d84768007611de001d80dc800760356001d86bd800760186001d808e8007601d2001d807c8007610ea001d821680076118a001d852c800760b06001d80078007600f2001d83818007607fe001d85048007610ce001d81fd80076012200ea8007c2894001f042b0007c13cc001f053b0007c23e4001f08eb0007c2bbc001f08df0007c2574001f0aed0007c2ed4001f01c505114002e000a000b850a8002e0372000b85328002e1466000b81e48002e078a000b81e08002e1362000b847c8002e11d6000b86fe8002e0016000f83048003e0b0e000f82be8003e077e000f81e18003e078e000f85128003e15de000f82158003e0bea000f82a28003e1bee000f82798003e18a603d68005c001400170a330005c0f24001703c50005c0f04001707330005c2854001704170005c1434001709b10005c37f400170b9f0005c002c001f000f000ec007400630ded0018c2f441b49) (ReplayFast.packedGroup 3 0x3181e5800c6079e00318514800c6145600318295800c6077a003183eb800c6124200318580800c60456003185fe800c6021a0031808b800c6023200318091800c60062004d847880136046a004d851b801360332004d823d801360ffe004d80ca80136158a004d84a880136156e004d84a280136031e004d80dd80136092a004d806680136019e004d83448013616ee05928018c2c040063022b0018c1874006303bf0018c0f0c006303c70018c1514006301b50018c212c006308990018c088400630d610018c14bc0499001d8002800760a8a001d81e880076079a001d81e480076078a001d81e0800761bfa001d85cf80076155e001d83e480076049e001d8490800760c3a001d81df800760786))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42d0026c37f4009b00970026c1874009b05450026c0f44009b03cd0026c0f24009b01ab0026c092c009b0d0d0026c1fdc009b00ed0026c343c009b01150026c14b40bb900318127800c61bfa0031804b800c60a8a003181e8800c6079a003181e4800c6078a003181e0800c60f920031830e800c6077e003181e1800c6078e00318513800c613de) (ReplayFast.packedGroup 0 0x9b))))
def a15 : List (Nat × Nat) := [(2,0x3f81e00e40700270120084), (5,0xcba55407803801a808003801b80c205e02800f804001f), (7,0x65d0b80354100071037018406002f), (14,0xfe07803901c00d404f02401080800380184060010), (24,0x7f03c01c80d405b828013a0990480210100070030814003e010), (28,0x19701aa0ad05481fc07e02f), (31,0x65d070035410007103701840bc05001800bc04001d), (33,0xe8073f35795501fc0f004001c00c805401f00ec060004), (38,0x4041f00f007203801a80bf05d82d813a09904801fc0e006e030807c02c010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc190394402ee078600bb846a802ee121200bb80d5802ee035a00bb833a802ee1a4200bb81c8802ee14be00bb8390802ee02a600bb8327802ee027200bb80ad8107a016f03c7005bc0f0c016f03bf005bc182c016f08d5005bc37f4016f08db005bc1514016f03d1005bc0f34016f03c9005bc06ac016f00b7005dc3344017704d1005dc35d401770bb1005dc1b5c017700010234402de1bfa00b7846d802de00de00b78034802de018e00b784ce802de139600b784fd802de183205a68053c1514014f06370053c37f4014f0b9f0053c0f2c014f0ab10053c0f3c014f03d30053c1f54014f01830053c359c014f00870053c0474014f06890053c23c4014f0b7b0053c11f4014f03ad0053c244c014f01cd04cb4022e008a008b801e8098a010f03cb0043c0f3c010f07d50043c1514010f0ab10043c0f4c010f06370043c37f4010f0b9f0043c060c010f0d670043c0474010f06890043c2dec010f047f0043c0eb4010f09130043c072408b90053846a8014e000a005385578014e003a0053853e8014e1742005380188014e1212005386fe8014e03560053848b8014e1602005380298021e11e20087803a8021e078e008781e18021e077e008783348021e0c16008786f48021e1b22008780d68021e00f6008786908021e115e008786db8341200eb0005003ac245c00eb0aaf003ac007400eb0a7d003ac2e8400eb0031003ac151400eb03d1003ac0f3400eb03c9003ac0f1400eb03c1003ac242400eb0dfd003ac06ac00eb03cb003ac28ac00eb0a27003ac2ac400eb0a29003ac0f3c00eb03d3003ac105c00eb07d5003ac143c00eb006d003ac00f400eb0685003ac0b0400eb0601003ac010c00eb03bd003ac06b400eb0077003ac01ec00eb0dc5003ac22c400eb02b3003ac0ac400eb0dbd0682401b60796006d81e7801b60faa006d82a2801b61562006d81e9801b60c6e006d86fe801b6173e006d80c1801b61ace006d808e801b60d12006d868b82dea00a709170029c37f400a701b50029c212c00a7098b0029c358400a701950029c013400a703c70029c0f0c00a703bf0029c348400a706690029c36440c15004d82a2801361bfa004d85cf801361562004d84e38013616f6004d81e980136021a004d8088801360246004d82ba801361322004d828380aca006305450018c0f44006303cd0018c0f24006303c50018c0f04006306370018c066c00630dfd0018c06cc006300950018c0244006300970018c2d64006302bb0018c0b04006306850018c0abc006303bf0018c2c04006306010018c0f0c006304270018c0f1c00630d8d0018c0114006300bf0018c308400630bef0018c0acc006301ad0018c01ec00630e090158400760a8a001d81e880076079a001d8557800760c6e001d8002800761212001d86fe80076173e001d830e80076049e001d82c480076077e001d8490800760786001d81e3800761456001d851480076003a003184a9800c61192003184ca800c616b600318173800c615fe003180d9800c6045600318380800c6022a0031808b800c6023a00318216800c60062004d847880136046a004d80268014e03c2005382f28014e06aa005383588014e158a0053807f8014e0ffe0053861e8014e06e20abc8026c37f4009b0b9f0026c093c009b06370026c1624009b061d0026c0efc009b03c30026c2324009b05450026c0f1c009b0a290026c0f44009b03cd0026c28ac009b02e70026c0484009b01150026c2bfc009b09090026c254c009b0b5b0026c1c04009b09950026c06cc009b09930026c289c009b052b0026c0ef4009b07d70026c1db4009b09210026c0f24009b03c50026c0f04009b07c90026c2224009b0d6f0125400c611920031857f800c6085a003186fe800c6173e00318127800c60c6e003182c4800c60c3a003181df800c60786003182a2800c6078e00318514800c607a2003181e6800c6145600318173800c6023a0031808d800c61212003184a9800c616b600318380800c6132a003180d9800c61326003181e4800c6078a003181e0800c60f9200318513800c613de00318295800c6077a003183eb800c60eda00318490800c6036a003184e3800c60062004d80f0801360bca004d81aa801360166004d8057801361246004d86cf80136157a004d84738013606d6073e8018c1874006303bf0018c0f0c006303c70018c1514006301b50018c271c006303d10018c0f34006303c90018c0f14006303c10018c1f24006305890018c14ac006303bd0018c1f5c00630a2b0018c289c00630a290018c0f2c006303cf0018c2654006301b30018c2424006309530018c2d6c0063022b0018c010c006301ad0018c37f400630b9f0018c093c006306370018c2324006302e70018c048c006301210018c045400630aff0018c1c04006309930018c1db4006309210018c35bc00630a390018c21bc006309890018c14bc0441001d830e80076077e001d81e180076078e001d8127800761242001d82a28007607a2001d81e6800760792001d81e2800760782001d83e480076155e001d8002800761bfa001d85cf800760356001d810180076012e001d800580076033e001d833580076071e001d858580076003a003180d6800c61b8a0031851c800c60062004d822a80136009a005384788014e146e0053827c8014e02960053838c8014e0c9e0053846e8014e14e6005380a18014e08a6005384a88014e0e4a0053809a8014e1a0a0053810b8014e00ea02208026c1514009b03d10026c0f34009b03c90026c0f14009b03c10026c37f4009b0b9f0026c2abc009b07c90026c093c009b09210026c1874009b03bf0026c0f0c009b03c70026c080c009b00970026c002c009b066b0026c0074009b01ad0026c3714009b01ab0026c0014009b019f0026c00c4009b04550026c28e4009b038f0026c289c009b09ef0026c0f2c009b03cf0026c28a4009b02490026c083c009b098b0026c0654009b004d0029c345c00a707af0029c33e400a70b7b0029c085c00a702210029c044c1061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ad0067c19d4019f0d210067c17e4019f097f0067c29b4019f06730067c0e44019f039f0067c0e84019f01790067c12e4019f0ba70067c12a4019f0383021d403361bfa00cd846d803360c6e00cd850c803360f2600cd84ea80336018600cd801a80336017e00cd84ce8033613f600cd860c81312018708db0061c119c01870b330234402de078e00b781e1802de077e00b78305802de11aa00b786fe802de11b600b784ab802de017600b7805b8030e0f7200c383b28030e0f7e00c383dd8030e0f8200c385098030e018600cd86a880336091a00cd866880336035200cd80d18033609a200cd86bb80336031e00cd800382b8a01870dfd0061c236c0187006f0061c031c018707490061c26740187) (ReplayFast.packedGroup 2 0xa700050029c2abc00a7001d0029c29f400a70ba10029c00c400a709090029c37f400a70b9f0029c06ac00a709870029c235400a70053005bc022c016f00a7005bc0f1c016f03c3005bc0efc016f060b005bc184c016f00b70066c23c4019b01b70066c0334019f))))
def a16 : List (Nat × Nat) := [(14,0x3f81e00e4070035012008404001c00c2010), (24,0x1e00e006a027813a08404001fc0e006102f014007e011), (38,0xcba0fe07e03c01c80ac04f02000e006102400f802c011), (41,0xfe07803901c00d405b827812008404001fc0e0061), (54,0x19741fc0f0072035013a09904001fc0e006102f014007c020), (58,0x32e83f81e00e407003501740b804f026412008404001fc0e0061), (67,0xcba0fe07803901920b804001fc0e006102f014007c020), (69,0x3c013c0980380184042011), (83,0x32e83f81e00e406a02f017008404001fc0e006102f014007c020), (93,0xc680e406482dc13a09004200c405e011), (97,0x155022006e02f014007c030017808003e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9210000c37f4000308db0000c06ac00030d750000c029c000303910000c22d400030a5f0000c285c000301a30000c34b40003054f0000c12340003066f0000c05dc00030001005bc01a4016f030b005bc1a2c136900a781e38029e078600a786fe8029e11b600a784158029e09aa00a780348029e13e200a782f68187a00a7004d0029c248400a700050029c00c400a709950029c06cc00a708c90029c2bfc00a709090029c254c00a70b5b0029c007400a705450029c0f4400a703cd0029c0f2400a703c50029c0f0400a70aaf0029c37f400a70b9f0029c0f2c00a70a2b0029c289c00a70ab10029c28a400a7006d0029c0f3c00a703d30029c011400a706f30029c1f5400a7065b0029c09ac00a7026f0029c010c00a701ad0029c01dc00a7007b0029c09a400a702670029c34fc00a708bf0029c138c00a7073d0029c349c00a701a3052f401361242004d8002801360062004d84ca801360366004d84648013615fe004d84848013612a6004d85ad801361326004d86fe80136003a004d846d80136173e004d80d580136071e004d80268014e078e005382688014e099e005381a18014e00a600a784788029e111200a7851b8029e191a00a780cc8029e0cee00a782e58029e155600a7836c8029e0cde00a7843d80c7200a703c70029c0f0c00a709090029c254c00a70b5b0029c134400a7038f0029c248400a709950029c06cc00a708c90029c2bfc00a709930029c37f400a708db0029c06ac00a709570029c262c00a7086f0029c2fc400a70b2d0029c065400a7082b0029c064400a7081d0029c044c00a700730029c1eac00a709d70029c222c0639004d800280136071e004d8465801361242004d801880136132a004d80d9801361192004d857f801361326004d84a9801361bfa004d800e8013611b6004d82a28013607a2004d8557801360c6e004d848480136173e004d80d5801360796004d8515801361562004d851480136079e004d81e980136082e004d8379801360faa004d80268014e11e2005384cf8014e07ba005384448014e191a005382618014e0f4a005383a88014e0d12005380c78014e181e005380848014e02360053808e8014e0242005382448014e037e005381b78014e13f2005383d88014e11ce005380c88014e08960053849a8014e09020053851c8014e00ee0053856f80b72009b05450026c2ac4009b03d30026c2654009b01b30026c2324009b0aff0026c264c009b09530026c37f4009b0b9f0026c06d4009b086f0026c2fc4009b08990026c2dec009b05750026c02cc009b01110026c044c009b011d0026c048c009b05070026c1224009b02dd0026c06ec009b09b90026c260c059d003186fe800c6003a0031846d800c6155e003182a2800c614fa00318002800c61742003180188013607ae004d82c580136171a004d8166801360de6004d837a8013607a6004d801e801361562004d81e380136009a005380298029e04e200a786ae8029e018a0ae68029c0f0c00a7003d0029c242400a70dfd0029c06ac00a708cb0029c2c2c00a70b530029c245c00a70de90029c364400a701ad0029c01dc00a7007b0029c14cc00a706750029c22bc00a70c870029c341400a708f10029c36dc0629004d82a2801360b16004d81e9801361562004d81e380136059a004d801e8013607ae004d837a801360de6004d86fe801360356004d80d980136011e004d80498013619f6004d817f80136099e004d8138801361aba004d805f801361416004d84e68013605b6004d80d6801361a7605328018c29f400630ba10018c37f40063001d0018c236c00630aaf0018c18dc006300050018c242400630b9f0018c00c4009b00530026c0134014f008b0053c01b4014f03c70053c0f0c014f04cf0053c0efc014f060b0053c184c014f06310053c2874014f00c50053c0434014f04d30053c11fc014f047d0053c22fc014f06d30053c0f3c014f0d5d0053c1bd4014f00750053c20040999007580da801d613aa007584f082c9a00db05450036c18dc00db03cb0036c28ac00db0ab10036c28a400db00a70036c060c00db03cf0036c0f4c00db09050036c047400db07d50036c35ac0d11004d802980136000a004d855780136003a004d853e801361742004d8018801361bfa004d846d801360a8a004d81e880136079a004d81e480136078a004d81e080136173e004d80d5801361196004d81c780136122e004d8026801b611e2006d80db801b600da00758334801d6007a007581df801d60d0a00758157801d6139e00758300801d60576007581e1801d611fe007581de801d6078e0075803a802de191600b78618802de059200b783a8802de056200b78296802de01aa00b780c7802de00f607a28036c013400db08f10036c001400db09170036c2d4c00db0b0b0036c232c00db00530036c2abc00db001d0036c29f400db0ba10036c00c400db09090036c37f400db01ab0036c01b4016f03c7005bc0f0c016f03bf005bc182c016f0de9005bc3644016f01ad005bc01dc016f007b005bc3484016f08af005bc0c541a09004d802980136000a004d855780136003a004d853e801361742004d8018801361bfa004d846d801360a8a004d81e880136079a004d81e480136173e004d80d580136036a004d84c580136032a004d805b801360cd2004d801e80136077e004d834280136139e004d815d801360786004d84cc8013614ee004d81e380136009a00cd816480336154a00cd807680336019a00cf808a8033e0bba00cf803b8033e0a5a00cf802b80aca009b098b0026c0654009b01b50026c245c009b038f0026c345c009b07af0026c341c009900cd815d80336058e00cd8129803360d0a00cd82a28033607a200cd81e680336079200cd86fe80336035600cd85528033601da00cd808980336022a00cd82ee803360cf600cd82968033600ae02b2805bc245c016f038f005bc232c016f0dfd005bc06ac016f006d005bc0f1c016f03c3005bc0efc016f060b005bc3644016f0675005bc31741a41) (ReplayFast.packedGroup 3 0x530000c0f1c000303c30000c133c000303bf0000c21b4000306130000c287400030001005bc0334016f0d21005bc2864016d00cd84788033609a600cd86fe80336035600cd80d48033613d600cd845a80336062a0d26805bc0f1c016f03c3005bc0efc016f0793005bc1344016f0dfd005bc06ac016f02e1005bc173c016f080d005bc0d6c016f062b04f840006078e000181e180006099e00018557800061bfa000185cf80006077e0001850e8000609a60001800280006035600018000802de035a00b78690802de04aa00b78638802de1a7e00b781c8802de089e00b78696802de02ea00b7838b802de160e00b784fa802de075609028000c255c000308bf0000c0f1c000304cf0000c13440003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d84c9801361192004d86fe8013611b6004d85cf80136036a004d84378013617e2004d84ea8013605d2004d8415801360642004d803980136020205068000c0014000300310000c2654000301b30000c232400030aff0000c2424000309530000c2d6c000309930000c007400030aaf0000c37f400030b9f0000c24840003004d0000c2ffc0003) (ReplayFast.packedGroup 1 0x1360a8a004d82c58013607a6004d855880136078e004d81e18013607ae004d837980136132a004d80d9801361212004d84a98013616b6))))
def a17 : List (Nat × Nat) := [(0,0x3f81e00e4070035012008404001fc0e0061), (24,0x3f81e00e4070035013c09004202000e0061), (38,0xfe078035019209f04e826410808003f01c00c2011), (54,0x19741fc0f0072035017808404001fc0e006102f014007c020), (58,0xed66ae0b0032417007f03b818406e020), (83,0x19701e00cc05d02b010807003701840a003e0180080032011), (102,0x5f807803901bc0d406402d815a0980480238108028)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd384f38034e0f2600c2800cc0f1c003303c3000cc0efc00330613000cc182c0033008b000cc37f400330b9f000cc06ac00330957000cc034c003304cf000cc1bfc00330a1d000cc134c00330019006ac06b401ab0d21006ac1ae401ab0391006ac115401ab080f006ac166401ab031d006ac193c01ab08950389400661bfa0019846d800660c620019801a8006615a6001982df8006608ce0019806180066031e001980d1800660c3e0019800c82b8a01a709570069c0f1c01a703c30069c0efc01a706130069c182c01a7008b0069c18dc01a70dfd0069c235401a700bb0069c034c01ab00d5006dc008401b70a09006dc22d401b70a5f006dc058414050021846a80086078e002181e180086077e002183098008611b6002183cd8008609a6002182348008613ba002181ab8008600520021801a8008600d20021843f80086004200db82a58036e19a200db85088036e09a200db84d98131201ab0dfd006ac0c2c01ab068b006ac29dc01ab06d704e54034e078e00d381e18034e077e00d380458034e1bfa00d3846d8034e09aa00d386a88034e00d200d386228034e0bda061e8027c0074009f004d0027c022c009f00050027c0004009f012b0027c049c009f00310027c2484009f0dfd0027c236c009f01d10027c1514009f03d10027c0f34009f03c90027c18dc009f09090027c2e7c009f03cb0027c289c009f0ab10027c28a4009f03cf0027c0f4c009f04f50027c13dc009f05e30027c1a24009f03ad0027c013c01a708f10069c0f7401a705eb0069c05c401a709970069c18f401a70b1d0069c2ce401a701bb0069c111401a703970069c05f401a704a70069c29ac01a70b630069c05cc01a700cf0069c182c01a706130069c02dc01a709bb0069c10041a4100cf81e28033e077e00cf81fe8033e07fe00cf836e81002009f012b0027c1514009f0ab10027c0f4c009f06890027c2414009f05e30027c0eb4009f01270027c0744009f03cb0027c0f3c009f06f30027c37ec009f008b0027c2484009f03d10027c0f34009f03c90027c0f14009f09090027c37f4009f0b9f0027c06ac009f045d0027c0724009f00530027c013c019f0a8b0067c3464019f04550067c2594019f00b70067c0efc019f03fd0067c0f0c019f04010067c26f4019f03530067c011c019f03fb0067c02140bbd00b781e5802de079e00b782a2802de0c6e00b786fe802de0f720be6803bc0f1400ef01ab003bc0ff400ef052d003bc0d4c0dcd004f81d68013e120a004f822e8013e00a6004f82a28013e036a004f84e38013e12ae004f81e58013e079e004f83ea8013e064e004f85588013e1212004f86fe8013e0eb2004f80b78013e0e32004f868d8013e02d6004f80be8013e131e004f81f88013e0382004f8027801de00ee00b7803d80b3a009f03cb0027c0f3c009f05450027c289c009f0a2b0027c022c009f0dfd0027c236c009f03d10027c0f34009f03c90027c013c016f02bb005bc1004016f02dd005bc0b44016f03bf005bc21fc0bd9004f80d58013e009e00b78246802de00de00b78038802de0eaa0b808029c0eb400a709090029c05fc00a701810029c2c7400a7016f038c40136000a004d8000801360256004d8093801360062004d8490801361bfa004d800e8013611b6004d80e880136155e004d85cf8013616a6004d851c801361bf6004d80d6801360f9a004d837980136079e004d8508801360796004d81e3801360786004d81df801360cd2004d8305801360186004d801a8013610fe004d81f082afa00630dfd0018c06ac006301b30018c0254006300910018c025c006309950018c0aec006302c10018c0b24006302cb0018c235400630d1d0018c34640063044b065a400760002001d80e8800760a8a001d81e880076079a001d81e480076078a001d81e080076155e001d831b80076000a001d8484800761bfa001d85cf800760c3a001d83e480076041e001d8127800760492001d81df800761242001d809580076024e001d81e1800760496001d812680076078e001d868b800761bf2001d81d6800760796001d851580076144e001d85148007603c2001d80c9800761326001d81e7800760406001d833580076012e001d86018007617aa001d85de8007600de001d800e800c611e2003182f5800c602e2003184cb800c604420031831e800c6039a003185b6800c607620031810b800c603920031838a829aa003b0dfd000ec025c003b061d000ec0efc003b03c3000ec0f1c003b03cb000ec0f3c003b024d000ec345c003b01e1000ec1514003b0ab1000ec289c003b0a2b000ec0eb4003b0905000ec14ac003b03bd000ec1f5c003b076d000ec2484003b0589000ec0f44003b03cd000ec0f24003b03c5000ec0f04003b07c9000ec18dc003b0909000ec1174003b01c9000ec0ec4003b01cd000ec1124003b0447000ec06fc003b016f000ec0ecc003b0719000ec2c94003b0d1b000ec1cbc003b0217000ec320c044100018557800060a8a00018002800061212000186fe80006173e000180d580006003a0001846d800060062000184a9800061192000184ca800061326000185ad8000615fe000180d9800060002004d81eb801360b16004d85c68013605e2004d8379801360dea004d81e9801361426004d8503801361562004d81e3801360786004d81df80136009a005381388014e10da0053850e8014e1aba0053816d8014e017e005380638014e117e005384e68014e1056005380d68014e04aa005381c88014e019a0053869f8014e141a005386388014e1a5a005380d18014e089e005380ba8014e08ee005380d382c1a009b05450026c162c009b03d30026c2ac4009b03c70026c0f5c009b06f30026c0f3c009b09950026c06cc009b08c90026c2bfc009b09930026c254c009b0dfd0026c236c009b09090026c2e7c009b01ab0026c232c009b038f0026c013400a708f10029c0c0c00a7099f0029c222400a70c8d0029c04fc00a7031f0029c0b6c00a706770029c172c00a706270029c03540f45) (ReplayFast.packedGroup 3 0x31000cc248400330dfd000cc0074003308db000cc074400330aaf000cc2e7c0033004d000cc022c0033004f000cc0f1c003303c3000cc0efc0033060b000cc184c00330019003dc23c400f7007b0069c133c01a706310069c287401a700350069c134c01a700d3006ac22fc01ab01ad006ac348401ab05f9006ac29b401ab013d006ac05cc01ab0a95018e401ee078e007b81e1801ee1bfa007b80d5801ee01aa007b80d6801ee00f600db833a8036e1a4200db85368036e027a00db83da8036e152a031c806ac0f1c01ab03c3006ac0efc01ab0613006ac18dc01ab0909006ac37f401ab0021006ac034c01ab0069006ac354401ab0ac9006ac04f401ab08b5006ac0e4401ab01a7020f4034e1bfa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c90026c2bfc009b09090026c254c009b0b5b0026c264c009b0dfd0026c06ac009b038f0026c0134009f08f10027c2224009f0c8d0027c0c74009f087b06a6401361192004d857f801361212004d84a98013616b6004d84c9801361bfa004d80d58013610de004d85f8801361a9a004d844580c7200330005000cc00040033012b000cc049c0033) (ReplayFast.packedGroup 0 0x9b))))
def a18 : List (Nat × Nat) := [(0,0x1fc0f007203801a809004202000e0061), (12,0x3f81e00e4070035013c09004201fc0e0061), (14,0x1fc0f007203801a809004201c00c2010), (16,0x70232e035016e0a804c02400dc06102f014007c030017808003e011), (24,0x3c01c80d404e824010807f03e01e00e003f), (38,0xcb855407803901a809f04e826410807c03c01c0060011), (41,0x4001fa0f907b835016e09d), (59,0x31b174416c0a803b01b807c03701900c005e00e), (91,0x1974ba00f004f02600e006e01f00c0040011), (103,0xc6c5d105b02b015007f03901b80c8049017804801c004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f81df8023e0786008f81e38023e1242008f80968023e11ae008f80d58023e0ada008f802e8023e021e008f80508023e0792008f829682f5a00f70d17003dc10b400f7098b003dc065400f70917003dc0e3c00f70957003dc187400f703bf003dc0f0c00f703c7003dc0f2c00f703cf003dc242400f70979003dc29a400f707b3003dc193c00f7050b003dc052c00f70aa9003dc154400f70387003dc1bdc00f70167003dc06bc00f706cf003dc2d5c00f7023b003dc0f6400f70223003dc266400f70a77003dc1d74107d00738216801ce000a007384c5801ce032a0073848b801ce071e00738465801ce12ae0073830e801ce077e007381e1801ce078e00738484801ce1bfa007385cf801ce035600738466801ce14720073822a801ce0896007386f2801ce00e6007b80e7801ee165a007b8250801ee02ba007b81ca801ee035e007b8367801ee040e007b85ab801ee0432007b866481562003b0917000ec0e3c003b0957000ec2424003b0c87000ec218c003b0835000e401ce000a0073851c801ce122e007381c7801ce0c3a007381df801ce0786007381e3801ce1bfa007385cf801ce035600738225801ce1bca00738285801ce0c9e007383d9801ce10aa00738104801ce04360073848a801ce199205588026c262c009b09170026c0e3c009b08cb0026c37f4009b0b9f0026c0064009b09570026c04b4009b08d70026c2424009b01ab0026c2c04009b084b0026c3584009b05510026c2cb4009b01bf0026c0644009b001d0026c112c009b0a4f0026c22bc009b015f0026c0e54009b01c70026c013400e70d850039c03f400e7035f0039c275c00e701230248401360412004d810d80136044a004d811880136122a06a8800ec245c003b0909000ec255c003b038f000ec1544003b01bf000ec1874003b03bf000ec0f0c003b03c7000ec2484003b012d000ec235c003b0983000ec1ebc003b01bb000ec352c003b0489000ec03a41aa5001984ab800661242001980968006611ae001984848006619aa0019866b8006601220019804b80066085a001982c28006603fe0019846a800661602001981e08006611ea001980ec80066078a001981e480066079a001981e88006607d60019800480066148e0019800d8006601d2001982f2800660ede00198059800660caa001985af80822001305850004c0f04001303c50004c0f24001303cd0004c0f44001309570004c07fc001309210004c04b400130a8d0004c03c400130dbf0004c08240013004f010340006000a00018484800061bfa000180d5800060a8a00018557800060002000980e880026003a0009846d800260032000982c580026171a000981e9800261562000981e3800260786000981df800260012004d84a9801361192004d84ca801361326004d85ad8013615fe004d812a801360366004d817f801361772004d80348013600e2004d8026801ce11e200738181801ce0c5200738309801ce111200738646801ce063e0073816d801ce0b96087c8026c37f4009b08db0026c162c009b09950026c06cc009b09090026c254c009b0b5b0026c0bfc009b0bb90026c027c009b00730026c01a4009b09930026c2324009b05450026c0f4c009b0ab10026c0f1c009b03c30026c0efc009b03d70026c1bcc009b0a130026c1bd4009b0a070026c2844009b0b9f0026c06ac009b01b50026c2754009b09d30026c21b4009b086f0026c2fc4009b02e90026c173c009b07e10190400260a8a000982c58002607a60009855880026078e000981e180026077e000981eb800260de600098509800260dea00098503800261422000985c6800261bfa0009846d8002603a2000985cf80026035600098166800260cd2000980188002604e2000980048013615ce004d801a80136018a004d8061801360a66004d833a80136009a007b8478801ee0606007b809e801ee15aa007b854a80c82009b05450026c162c009b03d30026c2ac4009b03c70026c37f4009b01ab0026c19d4009b08bf0026c0744009b02550026c0f0c009b06b90026c14cc009b01ad0026c0b34009b03bf0026c236c009b019b0026c02ec009b0a5f0026c0bc4009b04550026c068c009b0a510026c203c009b0a530026c15ac009b00f3018f400261bfa000985cf8002603a2000981eb800260de6000985088002614260009837a80026140e000982a2800260b16000981e9800261562000981668002600620009813880026078e000981e180026077e0009833480026064a0009846d8002614fa000980d980026011e00098049800260d720009817f80026099e000984e68002607260009846a8002600520009802a80026013a0009805f80026009a00098181800260d3600098054800260012007b8376801ee148a007b81fb801ee08a2007b81b7801ee1be2007b8446801ee11ce007b80d1801ee05b6007b849a8110a009b05450026c162c009b03d30026c2ac4009b03c70026c133c009b08d50026c2424009b0b0d0026c0bfc009b03d70026c1bd4009b03250026c1bcc009b01d10026c29f4009b0dfd0026c06ac009b01b50026c2754009b004d003dc0c7c00f7004f003dc0c8400f700b9003dc293400f703f7003dc060400f7078f003dc28f400f707f5003dc37c400f70149003dc05dc0959004f846a8013e075a004f802981172009b02ff0026c0f5c009b06f30026c284c009b06f50026c281c009b09090026c02b4009b012f0026c0ecc009b03210026c02bc009b0b5f01f6400c6078e003181e1800c6077e00318334800c611b6003180d5800c619f60031848b800c614720031812a800c601860031801a800c610fe003181f082afa00330dfd000cc0074003308db000cc0004003301d1000cc001400330909000cc04ac00330127000cc00c4003300190026c254c009b08c90026c264c009b0b5b0026c37ec009b07cd0026c1bcc009b076d0026c0f3c009b07d70026c0f2c009b03c70026c1344009b03c30026c0954009b0bb90026c0efc009b00690026c0134009f04270027c21b41399) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12d0004c242400130dfd0004c06ac001309790004c22f4001303930004c2d7c001308cd0004c233c001307190004c067c0013044b0004c37c4001300090026c1dac009b01a30026c193c009b0b510026c0524009b01c900b1400761bfa001d85cf80076000a001d8000800760032001d84ab800761242001d8096800761212001d81c780076122e001d84c580076009a001d800e801ce00e6007b803d8024e165a009382278024e19f2009382a88024e086a0093821f8024e0706009381cb8129200f7001d003dc10b400f70019003dc187400f703bf003dc0f0c00f703c7003dc248400f7012d003dc235c00f70d17003dc01ec0127008f0049c245401270b570049c228401270cf700fb4023e0c3a) (ReplayFast.packedGroup 2 0x39c187400e703bf0039c0f0c00e703c70039c0f2c00e703cf0039c248400e7012d0039c235c00e7056d0039c017400e7010f0039c0f2400e703c50039c0f0400e703fd0039c160c00e7066b0039c013400e7023b0039c0f6400e70999036d401361242004d80968013611ae004d805580136075e004d8074817ba001308d50004c261c0013))))
def a19 : List (Nat × Nat) := [(0,0xfe07803901c00d404802100e0061), (4,0x2000fd07803501920bb05b82a013c09d04c024010807f0388184060010), (12,0x1fc0d4064827813a09003f81c40dc06101f80c005e010), (14,0x1fc0f007203801a80c904f026412008403f8184060010), (24,0x32e15502000d404f027413209003701840bc050017807c022004), (38,0x7f03c81c40dc06101800a4040019), (39,0x4001fa0f906a032416e09d), (57,0x7c03301740a804f026012007f03881b80c203e01800bc02000e), (71,0xba05402400fe071037018407c03701800bc02000e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f006ac0f2401ab052d006ac1eb401ab007105eb4034e124200d380968034e11ae00d3843d8034e0f6200d380df8034e091200d3808e8034e01d200d380638034e13da00d3862682de2013b0001004ec04b4013b0dfd004ec0024013b00ad004ec2484013b08d7004ec0014013b00b9004ec15b4013b08f1004ec28dc013b0917004ec0e3c013b061d004ec0efc013b03c3004ec0f1c013b0b9f004ec2c04013b005d004ec043c013b03c9004ec0f14013b03c1004ec1614013b009d0069c069401a7058f0069c193c01a7069d0069c04ec01a7038d0069c1cac01a709f90069c239401a701710069c27f401a70cc90069c0164153d009d8002802761602009d86fe802760172009d800480276015a009d8478802760032009d804e828e201730cd5005cc335c01730b010216402b6122a00ad80fe802b6114200ad847f827ba013b0005004ec245c013b061d004ec0efc013b03c3004ec2484013b0001004ec04b4013b08d7004ec2424013b0dfd004ec2e7c013b056d004ec0174013b010f004ec0f24013b03c5004ec0ff4013b001d004ec113c013b0c7b004ec33e4013b0191004ec1aa407fd001d848b80076071e001d80b88007610f6001d84fc800760c86001d81ff80076032205b6800cc2c0400330a37000cc245c0033038f000cc37f4003301ab000cc112c00330de5000cc04f4003307bd000cc2bc4003309a1000cc0e0c081d00098490800260002000980968002611ae00098002800261bfa000985cf80026036a000984ab8002600320009800e8002600f6000982b6800260012009d8216802760126009d8335802760782009d81e2802760792009d8500802761512009d835e8027601ae06ee8049c024c013b01a5004ec04b4013b0921004ec235c013b056d004ec07c4013b03c9004ec0f14013b03c1004ec1614013b0583004ec007c013b042f004ec18c4013b05bf004ec01bc013b00df004ec0434013b033f004ec2a7c013b09ed004ec256c013b0419004ec159c0829009380968024e12420093846b8024e0ada00938049802760cd6009d81e08027609be009d81e280276008e009d81e4802760ade009d85008027601ae0a888049c1874012709210049c07c4012703c90049c0f14012703c10049c0ff4012705850049c1b440b05000986fe8002612ae0009803d80026003a000985cf80026000a000980008002600320009830e80026077e000981e180026078e0009849080026025a0009846b800260012009380568024e013e009381e48024e078a009381e08024e0b0a009382c18024e0cd60093804980276015e009d802e80276013a00b984eb802e60b6200b98086802e617ee0d808057c261c015f03c30057c0f1c015f09210057c22f4015f0d4f0057c2dd4015f01bd0057c031c015f070906114024e013e009381e48024e078a009380d28024e11aa009384ab8024e0c3a009381df8024e0786009384908024e025a0093846b8024e1226009380398024e00ba00938049802be156a00af81ff802be1a8a0a5e8056c0694015b012d0056c0064015b09210056c235c015b09570056c01ec015b056d0056c1874015b03bf0056c0f0c015b09090056c02b4015f00af005cc01740173010f005cc0274017303c9005cc275c01730985005cc0f140173011f005cc34d407fd00af846a802be130e00af81df802be078600af81e3802be079600af81e7802be117a00af8466802be119e00af80cf802be185a00af81e4802be078a00af85ba802be156a00af80728333a015b01a50056c2354015b012d0056c2484015b08d70056c255c015b007b0056c15b4015b061d0056c0efc015b03c30056c013c015b00730056c0174015b010f0056c0f24015b03c50056c0f04015b05850056c160c015b066b0056c024c015b03ff0056c2ad4015b0d45052f4024e0c3a009381df8024e0786009381e38024e0796009384908024e025a0093846b8024e14620093802c8024e1932009382358024e07ce0093811d8024e01ca0c4a8039c235400e709090039c25e400e708bd0039c0e4c00e70b5f0039c1c6400e70df10039c1c8400e701530039c061c00e708050327400261bfa000984ab8002600f6000985cf8002600320009830e80026077e000981e180026078e000981e5800261242000980968002611ae00098004801ce00e60093804f8024e0792009381e28024e0782009382c28024e0b06009383358024e012600ad802e802b6013a00ad8546802b613ae00ad82d8802b607ce00ad808682fda012709870049c22f40125009f80968027e11ae009f81e68027e146a009f800d8027e07a2009f808f8027e01ca0c4c8049c1874012703bf0049c0f0c012703c70049c37f401270b9f0049c30b4012703c90049c0f1401270b750049c0f04012703fd0049c044c012700e50049c031c012705830049c2cf418450073846a801ce130e0073803d801ce124200738096801ce1212007380d5801ce1226007380398024e12f20093845e8024e16be0093838c8024e1be2009380d18024e17ae009380898024e12020093823e8024e0392009380e68024e0e9a009385b08024e029204ac8004c04b400130dfd0004c2e7c001300190004c2484001308d70004c255c0013007b0004c15b40013061d0004c0efc001303c30004c0f1c001303cb0004c2424001300090049c024c013f005d004fc043c013f03c9004fc0f14013f03c1004fc1614013f0583004fc19ac013f009d004fc2a34013f09d7004fc16c4013f03e7004fc043417ed009d830e80276077e009d81e180276078e009d81e580276079e009d811e8027607aa009d84cc81b6a012708d50049c261c0127061d0049c0efc012703c30049c0f1c01270dfd0049c2e7c012708bd0049c23340127019f0049c30b4012703c90049c0f1401270b750049c0f04012703fd0049c044c012700e50049c031c012705830049c2cf41845000986fe8002612ae0009803d80026009e00098004801ca00f70915003dc24a400f70927003dc228400f701ff003dc23cc0841) (ReplayFast.packedGroup 3 0xd780aa837c2013b0dfd004ec0024013b00ad004ec23c4013b061d004ec0efc013b03c3004ec0f1c013b0921004ec0004013b012d004ec235c013b0005004ec2424013b0b9f004ec06ac013b08cb004ec245c013b00b9004ec15b4013b009d006bc10b401af009f006bc035401af0455006bc017401af08af006bc028401af010f006bc22d401af0a9f006bc0f2401af0059006bc0f1407fd00d5851b80356122e00d5827c80356029600d58618803560e3200d58327803560e4a00d580a182ada013f0917004fc0e3c013f08cb004fc1874013f03bf004fc0f0c013f03c7004fc37f4013f01ab004fc1554013f008f004fc06ec013f0c1f004fc1d44013f018f004fc034c013f044b004fc28e4013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd81c98003611aa000d849080036025a000d846b800361212000d863c800361902000d80068035e033e00d782708035e144200d783b58035e0e0a00d782e28035e0c9e) (ReplayFast.packedGroup 0 0xd81e080036078a000d81e480036079a000d81e8800360856000d80548003611f6))))
def a20 : List (Nat × Nat) := [(4,0xfe07803901c00d4064827812008403f8184060010), (6,0x1d58ba60e406682f81760b704e82100fe071037018409203a01800bc052019), (12,0xf007203801a80cd06402dc1620a804f0274132090), (14,0x5fa2e883f419a0a804e82640dc03e01d80c005e00e), (57,0x7e83901a80bb05b82a413a084), (61,0x19809e04800bc02000f), (73,0x3f81c80e006a027813009003f81c40dc06102400f806e030017808002000e), (78,0xfe07803901c00d404f026412008403f8184060010), (79,0x3c01c00d4066832015009d04c824010807f03881b80c203e01b80c002000e), (86,0x19009e04800bc02000f), (87,0xc6c5f907f03f01c00d405d82dc15209d04202000fe06e030814007c030017808003200e), (92,0xfe06a027813a09904800fc05e010), (105,0x32e83e019a0ad050027412807f03881b80c205801f00c005e00e), (106,0x70035019a0bb0548274132084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f84908007e025a001f846b8007e173e001f80da8007e1316001f80ca8007e003e004782b68011e01b6004781e48011e078a0047801d8011e00c6004781df8011e07fa004781e18011e0802004784de8011e06a600478023801c6078e00718089801c601ca00718038801e6010a0079837d801e607960079820c801e608fa00798550801e612b6007983ba801e6079e0079850f801e60d7a0079858d801e6068a007981a3801e608560079843c801e61b3e007982d781ff200c706690031c36440c15003b84ab800ee122e003b81c7800ee1bfa003b846d800ee1212003b80d5800ee1602003b8425800ee0896003b86b0800ee0aa2003b851c800ee089e003b8596800ee037e003b80b6800ee0322003b84b4800ee09d6003b80c7800ee0cd2003b8240800ee00c60818800fc0014003f0917000fc0e3c003f08cb000fc2424003f0dfd000fc06ac003f01b3000fc0254003f0091000fc025c003f08af000fc2334003f044b000fc3794003f084b000fc113c003f02b5000fc29a4003f050b000fc1ecc0c9d0009800080026025a0009846b80026000a00098484800261bfa000985cf8002603560009830e800260012001f80d68007e00f2001f80498007e00fa001f845f8007e0152001f800f800ee11e2003b801d8020e01ae008382168020e010600c581e280316079200c580f880316033e00c5833580316116200c5827080316027a00c5862c80316152a044e8041c02b4010708bf0041c1874010709210041c04b4010708d70041c0f04010703ff0041c1614010705830041c19ac0107097f0041c17e4010706310041c0714010701c10041c037c08e1003b830e800ee0102003b80ee800ee03f2003b81ff800ee043e003b801d8020e078a008386c780f22010308bf0040c2424010303910040c29b40103013d0040c12e4010306470040c0e0c0875001f86fe8007e0012001f80d68007e0002001f803c8007e000a001f80498007e00fa001f80548007e117e001f830e8007e1242001f80968007e11ae001f84848007e173e001f80d58007e12ae001f803d8007e01de001f82168007e018a001f822a8007e115e001f80cf8007e03e2001f81e48007e0e02001f81e28007e0782001f81ff8007e0b0a001f82c18007e14be001f800f802060c62008181aa8020603460081804180202018b00050062c0004018b08d70062c04b4018b00090062c06b4018b0dfd0062c01e4018b00930062c01f4018b00a90062c03bc018b042d0062c22fc018b09090062c2e7c018b00c50078c0f1401e303c90078c07c401e3019f0078c19ac01e308b10078c138401e303910078c166401e3080f0078c193c01e3044f0078c22540e2500c584ab8031600f600c5830e80316077e00c581e180316078e00c5849080316078200c581ff803160b0a00c582c1803160cd600c5840780316085e00c583188031607b200c58062803c609e60b888077c187401df00d70077c037401df01dd0077c07e401df03ff0077c087c01df003b0077c0f1401df0d8f01e440376117e00dd848480376072200dd852f803760e4200dd80a9803760c9e00dd809c8037602b6041e806bc22fc01af08bd006bc2b6401af0d3b006bc070c01af03ff006bc0f24078900a980d9802a619aa00a9866b802a6012e00a98216802a61a7601f8803ec01e400fb007d0054c18740153012d0054c235c015301ab0054c1c0c01530d2b0054c137c015301db0054c0844015303c90054c19ac01530c2d0054c363c01530c250054c346409b5009386fe8024e00f20093803e8024e035a009380028024e1212009380d58024e1196009381c78024e122e0093851c8024e115e00938049802a611e200a9804e802a601aa00a9822a802a60b1e00a98327802a60d3a00a9809d802a60e5600a984fc802a602e2044e804ec2424013b01ad004ec232c013b0917004ec22bc013b0a39004ec37f4013b0079004ec01f4013b061d004ec06ac013b0703004ec0844013b03c9004ec31841a09009380028024e122e009381c78024e1212009384ab8024e001a009386438024e0f5e009384318024e106a044e8006c37f4001b01ab0006c0844001b0d030006c341c1a090009830e8002612420009800080026025a0009846b80026000a00098484800261bfa000985cf800260012000d847880036036e000d805680036013a000d80068024e01b6009381e48024e078a009381e08024e01ae009382c28024e0b06009383358024e01da0093806e8024e085a00938049802a60c6200a98054803be018a0974806ec235c01bb012d006ec248401bb00db006ec0f2401bb061d006ec0efc01bb03c3006ec0f1c01bb03cb006ec0f3c01bb00af006ec017401bb00dd0075403b6034a00ed81ff803b6156a00ed869a803b60ce600ed8072803b6034e0a9e8075c261401d70a310075c0f540db500dd846b80376025a00dd84908037601b600dd81e480376078a00dd81df80376078600dd81e380376079600dd81e7803761a3a00dd80558037607fe00dd809e82a52015709210055c04b4015708d70055c28c4015700590055c1b6c0157046b0055c0f64015700c70055c02ac075d00af8039802ba01b703cd006dc28d401b703d1006dc10ac01b7053b00254035e015a00d7830e8035e077e00d781e18035e078e00d784908035e025a00d7846b8035e078200d781fe8035e0b0a00d782c18035e0cd600d7863c8035e009a00d7811b8035e138e00d7811c8035e0e3e00d782158035e1baa00d780258035e12760d9c8006c23c4001b09210006c04b4001b08d70006c2424001b0dfd0006c2e7c001b01b30006c3354001b0cd70006c0244001b00970006c10b4001b05850006c07f4001b02050006c0764001b03930006c0f04001b08f70006c1c7c001b03c50006c0f24001b03cd0006c0f44001b042b0006c0fac001b000d006bc34ac01af0073006bc36c401af0209006bc03a401af00fb006bc179401af0623006bc2c7c01af05cd006bc195401af0717006bc053401af0553006bc0ea416b9) (ReplayFast.packedGroup 3 0x8d7000cc2e7c003301ab000cc007c003308f1000cc06dc00330047000cc06cc003300db000cc018c003303c9000cc0efc003303c5000cc0f0c003303fd000cc0f1c003300190038c100400e304550038c225c00e30c1f0038c271c00e30da70038c13cc0855001981df800660786001981e3800660796001981e7800661bfa001985cf80066008e001980d98006601b6001981e480066078a00198580800660032007181fd801c614720071800e801c6089e00718075801c61a0e03fe8023c245c008f038f0023c232c008f09090023c37f4008f01ab0023c22bc008f08cd0023c112c008f0de50023c21ec089d001f80028007e122e001f85a98007e1bfa001f80008007e0012001f803f8007e11b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f85aa8007e15e2001f80df8007e089e001f821a8007e0912001f84668007e0706001f808e8007e01d2001f80638007e0366001f82528007e0832001f823e8007e13da001f84ad8007e1596001f86a88007e0ada001f835e8007e182e0414800cc001400330917000cc37f400330001000cc00240033007f000cc236c00330921000cc04b40033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f84908007e025a001f846b8007e1212001f85cf8007e036a001f84ab8007e1316001f83d78007e190e001f84c18007e026e001f84318007e0732001f82a88007e0376) (ReplayFast.packedGroup 0 0x7e034a001f848b8007e071e001f84658007e1bfa001f803f8007e11b6))))))
def a21 : List (Nat × Nat) := [(4,0x3f81e00e4070035013c09004201fc0c2010), (6,0x4041e00e407003501920bf054027413209004200b0050010), (12,0x7f03c01c80e006a02a013c09904802100fe061), (15,0x3f81e00e006a032415209e04e826412008403f81c40c2011), (29,0x19781fc0f007003501920b7054027813a099048021010006102f0140060011), (35,0x3f81e00e4070035019a0be0540274132090), (49,0x2e8027813a09904802000c205e02800f8060011), (64,0x3341900ba05802b815a0a904e8260120084), (73,0x7f03c01c80e006a027813209004201c4062010), (78,0x1e00e006402a013a09904801c4062010), (85,0xd5e0f803f81c40dc06101f00ec06002f016808003200e), (87,0xc6c5f907f03901c00d405d82dc15209d04202000fe06e030814007c030017808003200e), (107,0x5d107f03901c00d405d82dc1600a9042020007c02c), (109,0x197c10007f03881b80bc05001f00c005e00e), (110,0x72032416e0b005682a413a084), (117,0x6af07e02000fe07102f014007c03b01800bc05a00e), (118,0xbf45d106682f0152098048021010007f03881b80a003e01800bc05800e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5984ab8016600fa00598012801660c16005982bf80166077e005981ff80166008a005981e180166102e005980578016607f6005983cf8016600b20c128012c01a4004b00710012c0f0c004b03bf0012c184c004b00790012401f6116a00dc8012c00f4004b007f0012c2484004b01ab0012c3544004b05cf0012c01bc004b00c70012c26bc004b09c10012c009412cd00718034801c6007a0071846b801c6025a00718490801c600fe0071846d801c601b6007181e3801c607f6007180fd801c6183a00718215801c60a76007186bf801c609e600718025801c607aa00718385801c61a3a0071806f801c601d20c32802ac255c00ab007f002ac236c00ab012d002ac235c00ab0095002ac025c00ab060b002ac0efc00ab00550038c336c00e304dd0038c0adc00e304010038c011400e303c90038c205c00e30a910038c0ffc00e300e9069a40156012e0055804880156012a005580d980156036a005580d28015600fe0055846d801561242005580968015603560055802a801c6078a007181e4801c609b6007181e6801c6140200718039801c607a200718215801c609e6007181ea801c6151a007185d9801c6008a0071856c801c601c600718082801c60b76094c802ac182c00ab03bf002ac255c00ab012d002ac235c00ab03c1002ac15fc00ab0045002ac015400e300290038c0f2400e303cd0038c2a4400e303d10038c03a41bad005581e0801560afe00558022801560c16005581df801560786005580968015611ae0055815f8015607f60055840b801561522005581ff8015601d20d348014c22fc005309090014c01cc005303930014c353c005303970014c0534005305530014c2bd40053018b0014c1c5c005307210014c05d4005306f90014c2694005304250014c0e0c0955001f800c8007e1bfa001f80008007e0012001f803f8007e11b6001f84908007e025a001f846b8007e000a001f85cf8007e003e00298478800a6036e0029803e800a601b6002981e4800a6078a0029801480156007a00558038801560c260055803c80156078e005581e1801560f3600558269801561836005581dc8015606ae005582678015602120055802a8020e00420083820c8020e169e0a1e803ec06dc00fb0dfd003ec01fc00fb0921003ec04b400fb0b9f003ec06cc00fb0095003ec024400fb0097003ec00a400fb03c5003ec0f2400fb04db003ec0f3400fb0a01003ec0f4400fb0a19003ec160400fb025f003ec370c00fb059f003ec068c00fb04dd003ec067c00fb0dfd003ec06ac00fb08d5003ec2b6400fb044b003ec37c40e0900298305800a6077e002981e1800a6078e0029803f800a6124200298096800a60782002981fe800a60afe0029850c800a60cba002986d08271a003f0019000fc37f4003f0001000fc0024003f007f000fc236c003f0921000fc04b4003f08d7000fc2e7c003f0957000fc007c0053056d0014c036c005303c90014c0f14005300070014c00f4005300710014c184c005300790014c0f1c005303c30014c1e6c005304d30014c2774005309af0014c0ee4005303570014c0ce4005305670014c00a400fb0035003ec042400fb0055003ec02fc00fb054b003ec306400fb0419003ec2d3c00fb0967003ec0da400fb03410206401e60c260079801e801e600fe00798096801e611ae007980fd801e61852007986ea82f1a00e3003d0038c37f400e30b9f0038c235c00e3012d0038c248400e3007f0038c236c00e300db0038c0f2400e303c50038c0f0400e303bf0038c0ff400e303c30038c0f1c00e301fb0038c368c00e30d9b0038c1f3c01850069846a801a6130e0069801e801a600fe00698490801a6025a0069846b801a612f200698668801a600de00698089801a600d200718063801c613820071820c801c612020071823e801c613f6007180ca801c60392007186d782d9a003f0957000fc06d4003f0019000fc37f4003f0009000fc236c003f0001000fc0254003f0091000fc025c003f0007000fc0f14003f03c9000fc136c003f0a01000fc1374003f03cd000fc0f44003f042b000fc13cc003f0a7f000fc37f4003f0097000fc0244003f0095000fc06cc003f0019000fc0004003f0009000fc01fc003f0921000fc04b4003f0005000fc2424003f0b9f000fc0e4c003f001f0038c1dac00e3064f0038c063400e30071003cc346400f303d5003cc2a3400f300b3003cc011400f30581003cc0f7c00f30515003cc250c0d99007181c9801c611aa007181e6801c607a200718215801c609e60071829d801c614c20071851a801c60366007186fe801c600fe00718484801c6173e007181ec801c60bb60071862f801c601c20071807d801c6008a00718523801c604be00718227801c616be0071838c801c61be2007180a4801c60346007180b1801c6039206b4800fc182c003f0dfd000fc01fc003f08db000fc04b4003f01ab000fc112c003f0db3000fc2b64003f081701304001e0c16000781df8001e0786000781e38001e1242000780968001e11ae000781e08001e07fa000782bf8001e000e001f80228007e0772001f805f8007e1b1a001f84118007e0f3e0da0800cc37f400330001000cc00240033007f000cc236c00330921000cc04b4003308d7000cc001400330b9f000cc232c0033038f000cc245c00330019000fc0694003f001f0038c23c400e30a370038c035400e301990038c01c400f300db003cc018c00f303c9003cc0efc00f303c5003cc0f0c00f303c7003cc0fec00f30079003ec193c00fb058f003ec04d400fb0401003ec1d4400fb00a1003ec2aac00fb0d17003ec0f540e71007981df801e60786007981e3801e60796007981e7801e6146e0079803f801e611b60079809d801e6071a007984fc801e611ca007980b8801e601d609fc8038c035400e309170038c0e3c00e308cb0038c242400e30dfd0038c06cc00e300950038c024400e300970038c233400e302b50038c163c00e3064f0038c1a7400e3013b0038c1cac00e309f90038c05c4089d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35001ec182c007b057f001ec0efc007b0045001ec0f0c007b03c7001ec0914007b042b001ec17d4007b0a1f001ec24dc007b070b001ec1bbc007b00e903bc400d600fe0035846d800d6124200358096800d611ae0035801e800d600e2003581df800d60c260035803c800d6078e00358267800d615a600358318800d6031e0035801a8018600de0061806f801861986006182b0801861592006180308257200e3003d0038c235c00e3012d0038c248400e3007f0038c236c00e300db0038c0f2400e303c50038c0f0400e303c30038c100400e303c70038c07ec00e30c410038c365400e307cf00614016611ae005980968016612420059803f8016611b60059806d801660792005981e2801660782) (ReplayFast.packedGroup 1 0x1181b18004600220cde801ec0694007b007f001ec236c007b0921001ec04b4007b08d7001ec066c007b0055001ec036c007b03c9001ec0f14007b03c1001ec0164007b))))
def a22 : List (Nat × Nat) := [(3,0xbf40fe070033015009e04c02100fe071030807802200e), (8,0xbe05d82c80fe07d03881b80a003001780b402200b), (12,0x3f81e00e4070035013c09904802100fe061), (15,0x3f81e00e4070035015009e04802100fe061), (18,0x1c80e006a02dc1580a904f027413008403f81c40dc06101f00bc03e011), (20,0x6362fc83f81c80d406482f81760b705702a413c09d04c0210074036), (26,0x3901c00d405b027813007f03881b80c203e01780a003e011), (30,0xfe07203801a80c9054827813a09804802100fe071037018405e011), (52,0x7003501760b703f81c40dc06101f00bc03e011), (62,0x3901920b705682a413a084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1803 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1803 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1803 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1803 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1803 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1803 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1803 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1803 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1803 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1803 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1803 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1803 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1803 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1803 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1803 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1803 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1803 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1803 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1803 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1803 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1803 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1803 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1803 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1803 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1803 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1803 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1803 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1803 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1803 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1803 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1803 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1803 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1803 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1803 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1803 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1803 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1803 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1803 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1803 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1803 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1803 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1803 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1803 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1803 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1803 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1803 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1803 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1803 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1803 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1803 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1803 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1803 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1803 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1803 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1803 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1803 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1803 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1803 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1803 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1803 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1803 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1803 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1803 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1803 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1803 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1803 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1803 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1803 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1803 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1803 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1803 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1803 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1803 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1803 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1803 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1803 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1803 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1803 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1803 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1803 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1803 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1803 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 8, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1803 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5256) : outRef i%2≠0 → outRef i/2<1803 ∧ newAt (outRef i/2)=i := by
  by_cases he0_41 : i<2624
  · by_cases he0_20 : i<1280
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
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
          · by_cases he17_18 : i<1152
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
    · by_cases he20_30 : i<1920
      · by_cases he20_25 : i<1600
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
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
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
      · by_cases he30_35 : i<2240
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
        · by_cases he35_38 : i<2432
          · by_cases he35_36 : i<2304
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
          · by_cases he38_39 : i<2496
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
  · by_cases he41_62 : i<3968
    · by_cases he41_51 : i<3264
      · by_cases he41_46 : i<2944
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
      · by_cases he51_56 : i<3584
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
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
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
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
    · by_cases he62_72 : i<4608
      · by_cases he62_67 : i<4288
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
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
      · by_cases he72_77 : i<4928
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
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
          · by_cases he77_78 : i<4992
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5256 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5256 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5256 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5256 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5256 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5256 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5256 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5256 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5256 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5256 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5256 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5256 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5256 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5256 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5256 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5256 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5256 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5256 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5256 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<5256 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<5256 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<5256 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<5256 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<5256 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<5256 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<5256 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<5256 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<5256 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 11, newAt (1792+i.val)<5256 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1803) : newAt i<5256 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
