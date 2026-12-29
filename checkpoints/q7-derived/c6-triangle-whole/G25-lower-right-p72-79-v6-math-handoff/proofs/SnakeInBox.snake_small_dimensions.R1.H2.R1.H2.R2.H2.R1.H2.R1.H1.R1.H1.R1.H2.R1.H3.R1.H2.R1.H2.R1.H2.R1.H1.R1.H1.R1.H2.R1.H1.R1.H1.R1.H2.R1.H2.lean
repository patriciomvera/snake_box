import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7ec8f370c3430c0c38e760a18e710a10e6d7f51fc77ec4e2d082820c33d4d420578d3a0570d3721e488e28988677f19fb00e483931c6838c246c3907ebc3030c1491d09d891909d091622c01fe07fc1561c741531c481511c3839504f425d0968309030c0bf093c24c080c0b404c012f else 0x4ff13f851913f04fbd4bc51843a880203160c543140c602904fe421808541647d9c0ec4ded36e449cb673fe60108015ff37f61fcb7ed492939f492247bc92639ea00f7fc9fd77f29fb41b9072b3520722351c7283514e163888f23382e0037fc5fd67f25fb30e88d4039d1ff07f55fc8) else (if page < 3 then 0x808a0188039ffb7f85fd37ef563d564d5945a3520f486d13f4512015802dff87f79fd07ee950441bd50558dd018406901b53696238114f483d2d46d3d414728140e3d3900e428051ff77f75fcf7ee4c0f53f558c2decb882e28b8b532d5472e2556e295d466297204d7dac8c923388d0 else (if page < 4 then 0x6835a1052854a2529d87e61f5e957a41e8f79853076fc5d457641b77488d22648812216bb114a45351474541a00680dc8573f187673dd87472a97bb66e19c767419cf6e198686c0d7ab5ea592964a9926649579a633d8ca63217315cc184d602d80e5c997255e3978d575208081da02a else 0x58355fb57695965609574558d54f54f150b50993ae41f4f533a0ce47353cd073060b8d298092f235c7311b1c5750ecc31b0a5021a05a40ef78edf267d35de377b5d967671d2d74c9d347addce4739dce97005ec06f15bc77ab5bc97abdefc6da1b6f6db1ee36db9e837bb9a116831a13))) else (if page < 7 then (if page < 6 then 0x27949b626d49b326c89b126c09af260897a25b4963256c94021208351fc87f11fb87ed1fac7ea1fa47e81efc7b51eb87a51e747921e1c7661d4864c4b8861f4b752d14b2861c4af061b3e085f93b105ed1794c882cc45d42b845c521245b41fd56e85ab96aa5a396895901633589d61a else 0x4a54fd33f24f803dfcf7d3df0f7b3de8f783c1cefe3bb0ec33b08ec03afcebe3af4ebc3aece903a20df13768dad36b0daa36a4da73694da4368cd723580cb6321cc863210c833178c503124c422cbcb262c74b112b78add2b6cada2b64ad72b54aa92a7ca972a30a8229e0a0427e89f2) else (if page < 8 then 0x3ce88bf38c4d061aec6c034086bf34000e333f40e133e40e033dcc3d1ae40d11acc0d01ac45b916a028a09e825e097024504fc13a04b80ad09a014d037c0ba028a0ca83160bc59e55b656ad5a44b6d2d04b3d2c74b192c24aed2ba4ae12b64ab52aa4aa52a44a8d2a14a8129b4a69297 else (if page < 9 then 0x72c9c457cb5b937c29e6d6c45eed6b7dee2690dab26ac5ee57b85dd06ee9d21773dd8e6b11ae17239e025d5dc875d557545d097406b4173f69717415cd97335c9d8645e9573e5cb572154d567859ccd034e18d0557d4d0457c960832a55f357bc92a55b55344e05531191d532027ca4b else 0x587961d00d804d4fad67159c9dcd4799d8a44616d75b160cb830e0c282ee0ba82e60b782da0b582d20b382ca0b182b803b199191770381a270e5dea23edaa669dcdfa66559a21b6cfec5c25c3c5bc82af1b58bd63ed129668d42b734612742f4926e50dd0404b21ae75bb9eea7d71f42)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xd4c6d10ce20bd30692f31b80658195c00623908fa1a1834723cc0030afc6d503602cb01a8bdc5c28044308858e162c0153098027006001608dc68c1a2c6951a5069a1a4c69e1a486901a44fe33c64dff4c78a6a30ecc3a574151752d4a1621655e857f560457b55ec55a152b51745a6 else 0x47e404a6a44cd823b101301a005e0cddd8468d97085b9c3616a69a747b755e682fce065dc1771725991c6458bdd012c0377ae4a2b628c6cf0400b680b0834a0d8867c1a00e135a54f314244b61396904b7285b530d7d0370351136579ce4a41188ff31a48f558ec8f222492761bc8f25) else (if page < 13 then 0x77bdda9626dd3c06858997881d3f77dd7f17261c7d6121cef08c011676e5db476c1b7977d9dfb6c7422f0725b9964157c964502e55f6d7e35f21db15f759096439cbc62c98b1743d027563833922b51331a091f469c16d021a89794bb9aba3334e5322660c63fe8b41387d5e23375a9d else (if page < 14 then 0x66fd2ed4bd1dde6d5c2e4666983e5c698385c5da7825b0bc02184a34196503b19d028209a8cdb5e1d2710660ed500100f336dc80149dc2b30d80bd52f5c1c2331ccda0b6c1c407002df0bb926f49c03350d1435c40fd04741090430cc835a0d9c2d2066865c06582b019e82b9748dda5 else 0x4fb4d6955901b606d4271346cb546eec8ea544d53e54686d91b282c16a0427063e4e0d334c6670390f270730d0e343c1a919e4df84ba01c64bc92e90378cc40480096349cd263984e5f3994ce41aa490739a0e5c1a880a634909051a8c9061bf067e49a42597381a853fdc14061880d9))) else (if page < 17 then (if page < 16 then 0x1fd09b70174ae000cd50e5431a273e0db4a05a81ce52b0cc0194d680831d6f1333d9132d40fe75775514547cb427691bad71b02d34bb12ef3824b8006c46cb21d08871b706d81a0434649c81d009ec6e109c99ad094cb6c2225515546d59a4c7d3ec52d945e517cf1b38055cf4c80fe5 else 0x4bd4bc3076c1115e90e7e28912cc0af41cf724477717a41a46b9419928181a557382c540bd6da74a0dae3e04b855479bf44b714a0220d2c957a9aef6d659121761d496ae5bf7215cb5e2d449451948f0922ac877594e0c468e912b017ddaa26e42b63f555e4395077028d8a0f33388a2) else (if page < 18 then 0x21c66c21886d72d7c656345414f0880269222041238812eb19cd97365d06681b0466922040d609bc26b056008d624dc7466346ce08888d91b246b405382230cc4e5506a08e5286c108662da2f65dc27d19755c402149bc19d8bc265e821d22799af624473e3ae95200224e073528d49 else (if page < 19 then 0x222c88a6920d3b21bce1e47dcb4b21f089f5b1c35134680fd5794773387476b03fc2290d902e26708e103340d633698e482d70cd21a20cd165ed97c5b788e16604b7f1bb4e18065ca672990e252998a62299598e385c882078c27f221066d1e2e0c0330465462e43cc1984da819b8bcf else 0x20ce2d588ba0f8886d22ecbe72f90a61227086c3850e1209b821f089027e225c88021fc87d2a48a91229889835b487221ad58344d088c21f889b4d255b72cc073f1cf00fe77648fe598c7380f9815957855b565d8f14035d8b328896b201300db40d00b83c4ca1d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x82a487982a4a0b29f20a982a4a1582a60a982a60a982a46ce82a486438160a982a46d682a60a982a60a982a60a982a48d082a60a982a4a1482a487582a487282a60a982a485482a60a982a4aca82a4cb829b20a921fa0a982a60a982a486282a60a921a010f21320a900019e159399ef else 0x82a60a982a60a982a60a982a60a982a60a982a408982a60a96b246f382a60a982a60a922620a982a60a982a60a91ab20a982a4855220a0a982a60a982a487382a60a982a60a982a4d0082a60a982a4e5621d0a0c2d220a982a60a982a60a982a60a982a60a982a524b82a599682a60a9) else (if page < 3 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a464444660a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a485e82a60a982a60a982a60a982a60a982a434482a4e3182a60a9 else (if page < 4 then 0x82a60a982a473a82a60a982a60a982a60a982a60a982a60a982a60a982a48d682a60a982a60a91ac20a982a60a982a60a921a485d82a60a982a60a982a60a982a60a982a487d82a60a9283470082a60a909686f482a60a982a60a982a60a93fd0bc1219a0a91b3e0a982a60a982a60a9 else 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a556182a60a982a4df9330e0a982a60a982a46f582a60a982a60a982a60a982a60a982a60a9))) else (if page < 7 then (if page < 6 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9235e0a982a60a92858a1282a60a982a60a96bda0a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a4a1382a60a9286890482a4a0f82a60a982a60a982a60a982a60a982a60a982a60a9 else 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9283956221460a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a927fa0a982a60a982a60a982a60a982a60a9) else (if page < 8 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else (if page < 9 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a937ea0a982a60a982a60a982a60a982a60a982a60a9 else 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9) else (if page < 13 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else (if page < 14 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9))) else (if page < 17 then (if page < 16 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9) else (if page < 18 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else (if page < 19 then 0x82a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9 else 0x20a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a982a60a9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4b4233c40da031016ed016809401b880b404a00dc405a02b006eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e5211d948467881a4062029c4052025004e202901380271014809c04b9c06e02f013ee02f013801f380dc052027dc052027003ee02f014809f0808403a019c202100f80670808403e01d8403e01d00cc7c23b1f08cdf00f806c01f7c04201f007df010807c02f0807c02e00fbe02100f806e100f806c01f1d08cc201d00a8036100e806c01b6c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806f08164042019b201900a8026100c805c0135c06e017003d701b807c02fb807c02e007ae03700c805f700c805c00fb807c0320179e02f00f803ef00f803c00f3c05e00f005de01f007802e680b403a00d9a02d0068016d00e803400b3405a00d005da01d006802e480a4032009a4032009002c900c802400f48064012007,0xabb0aa50a770a490a1c09ef09c1099409660939090c08f608e008ca089c086f0842081507e707ba078c075f0732070406d606a8067b0665064f062105f305c50598056a053d052704fa04cd049f04720444041703ea03bc038e03610333030502d802aa027d0250022201f501c7019a016c013e011100e300b60088005b002d0000) else (0x6102c815c093c40c2051024f1030814409bc40a204d024e10288134093c40c2051027f1028813c09b7c09e047007d3425b7409a045006d1026811401b34096045006d1026812c01bac09a04b005f10348144093a40a2049004d1024811c0135c092047003d14213940aa045002e502a813408b9409a049022ff01f80ec06ff80ec06e01ffc076037017cec25f3b096cec2533b08fcec23b3b08cdd81ec07601bbb03d80ec0577603b015806eec0f603d01ddd80f407601bbb01e80ec05737097cdc2533708fcdc23b3708ccd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc07e037013db80e406e017b701c80dc04fc406202d014f101880bc053c406202f016e202f01680a65e12d9784a65e11f9784765e119de031017803f780c405e027de03101780ae5a12996847e5a11d,0x9c70999096b093d090f08e108b3088508570841081307e507b70789075b072d06ff06d106a3068d065f0631060305d505a8057b0565054f05390523050d04f704c80499046a043b040c03dd03c703b1039b0385036f030b02dc02ad027e024f022001f101c301950167013a0124010e00f800e200cc009e00700042002c00160000)) else (if page < 3 then (0x17f09bdfc25f7f096dfc2537f08fdfc23b7f08cff03d81dc0df0207f03b817e040fe07b02fc081fc0f6077fe07b02d80eff81ec0d603bfe07702b80dff81dc0ce037b884bee212db884a6e211fb88476e2119e206d0348147881bc0a2031e206f0348146040fe071037ff037819c05ffc0de06b017ff03881bc05ffc0e206f027ff03881bc0d76d0a3f1036813405bc40da065016f1036819409bc40da06b016f103681ac09b690a5f10348124053c40d2065014f1034819c05361097d842536108fd8423b6108ce102f8144043840be059028c081fc0c205ffe05f027807ff817c0ae01ffe05f02d807ff81840be01ffe06102f813ff81840be057c205f02d807ff81840be05bc205d02a8077081740aa04dc205d02d8076b214bac842708164092019c205902a8067081640ae019,0x975095f09490933091d090708f108db08ad087e084f082007f207c4079607680752073c0726071006fa06e406b60688065a062b05fd05cf05a105730545052f050104d304a5047704490433040503d703a90393037d03670351033b030d02df02b002820254022601f801ca019c016e0140011200e400b600a0008a005c002e0000) else (if page < 4 then (0x68833c192091d10678334123bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e02775833c19608bdb067832c117d60db067832fac19e0cd065ed833c19a0cbe7067832418f820be05e02e01600a00205f82ec16e09fbf05d82dc15f820bf05d82dfe817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dde82ec13603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037b7053825c06fee0bf05b80df041620ad048e082c415e091ed05682ac14bd60bb05782aeec15e0ab045f582ec15a0abbb05682ac117ce0b7057829edc1520a7043f08284132091e10508274123c20a104f82470414209f048ed82ec13e09bbb04e826c117ae0b704f825edc13e097043db826412e087b1057824411f9e0af048823f3c13e091047d7827c12208fcf048823c10f9a0ad04882373413a091046d6827412208dad048823410b3a0910468216b412208d045d08264122089c904c8244113920910448216a4122089042e48244112087a9048822410f0207f0388186fe171bf8586fe13b,0xc5f0c300c010bab0b550aff0ad00aa10a720a430a1409e5098f09600931090208ac087d084e081f07f0079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba018b015c012d00fe00cf00a000710042002c00160000) else (0xe7033f28197840c3be05fdd02eed816f640b3ae057d502ae881472c0978e047b1018d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083f41f20c18083f41f20e18083f41f60edfd07d836c177fa0fb07582efe41ee0d705bfc83dc1ce0b7fd076833415bfa0ed07282b7f41da0eb056fe83b41d60cdf90748324153f20e907282a7e41d20e7054f0837c19e09fe106f835c19ffa0dd0668277f41ba0d504efe83741aa0cdfd06e836c13bfa0dd06d8336020f90708367e41b20c904cfc83841b2099f906c8354133f20e106c8357e41b20d704cfc83641ae0c9f907083641afc20d106682474419a0c9048f0834419e091,0x884086f085a08450830081b080607f107dc07c707b2079d07880773075e07490734071f070a06f506e006cb06b606a1068c06770662064d06380623060e05f905e405b405840554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x3f01c009c03e0180039fc0c004e01f808001cfc06002700f804000e6002700e604000e78030013807002000738018009c03001000399c0c004e013808001ccc060027009804000e6002b81380400170073f015809c03e00b0039800ac04e010005801cfc05402700f802800e6002a01380400140073f013c09c03e0078039fc0fc04c01f80f8018fc07802600f807000c7f030013007e0200063f018009803e0100031800980398100031e00c004c01c0080018e006002600c004000c67030013004e0200063301800980260100031900c004c0120080018fc05702600f802e00c6002b81300400170063f015809803e00b0031800ac04c0100058018fc05402600f802800c6002a01300400140063f013007c01180630013c0980200078031f809c04c01f0038018fe07e01f80f8013fe060024c0fc040fe06001f8080013fc060024c0f8040c004981cc081e00c004981c0081e00c00380100027c00c00498180081c00c00300100027800ae049810005d800ae02000b8027800ac0498100059800ac02000b0027f80a803e00a002780093020008ff013c09303e007bf013c07c00f004f0013c093020007bf013807c00e004ff013009303e0063f013007c00c004f00130093020006202081fb03dfc81e7dc0efea075ef037f681b7ac0d7d2069,0xf0e0ec50e7c0e330df70dae0d650d1c0cd30c8a0c410bf80baf0b660b1d0ad40a8b0a4209f909bd0974092b08e208990850080707be0775072c06e3069a065e061505cc05900554051804dc04ad0471043503f903bd03810345030902cd02910262022601ea01ae0172013600fa00be00a80093007e00690054003f002a00150000) else (0x3801900c00300120081fc0fc05701f80f802efc05701f00e602efe06002b80fc0400177e030015c07c02000bb0015c07302000bbc01800ae038010005dc00c0057018008002ece06002b809c04001764030015c04802000bbf81f80ac03f01f0059f80ac03e01cc059f80e005601f00c002cfe06002b00fc0400167e030015807c02000b30015807302000b3c01800ac0380100059c00c0056018008002cce06002b009c04001666030015804c02000b3201800ac0240100059f80ae05601f005c02cc005702b008002e0167f03f015007e03e00a3f01c00a803e0180051fc0c005401f8080028fc06002a00f80400146002a00e604001478030015007002000a3801800a803001000519c0c00540138080028cc06002a009804001464030015004802000a30015c0a802000b8051f80ac05401f0058028fe07e01f80f8023fe06001f8080023fc06001f0080023f006001c0080023e00600180080023c0057010005c023c00560100058023fc05401f0050023c00540100050023fe07e02780fc07c00f7e02780f807300f7e03c013c07c038007bf01c009e03e018003dfc0c004f01f808001efc06002780f804000f6002780e604000f78030013c070020007b8018009e030010003d980c004f013008001ec8060027809004000f6002b813c040017007bf015809e03e00b003d800ac04f010005801efc05402780f802800f6002a013c040014007bf013c07c011807bf81f809c03f01f0039f809c03e01cc039f80f004e01f00e001c,0x1156110d10c41088103f0ff60fba0f710f280edf0e960e4d0e110dc80d7f0d360cfa0cb10c680c1f0bd60b8d0b440afb0ab20a690a2009d7099b0952090908c00877082e07e5079c0760072406e806ac0670063405f805bc0580053704fb04b20469042003d7039b0352030902c00277022e01e5019c0153010a00ce008500490000)) else (if page < 8 then (0x7a03b016f203700cf2037014f5012ca015f402be8097900af2025ca025002e50168096d0128017280a404b4809400b680a404b2808ea807402bd00a8016a806402b900a8017a01900aec0277009cb015802e5806c0172c01e00bac01e00bf006802e7007801ee00f003dc012007d0048016600b9801e3002d80178017a01cb78b1c0f611abff81f807e03e01cff81f80e003f01f00c1f80e003e01cc0c1f80f007001f00e0060fe07e03000fc07c0207f03000fc0730207e03000f80730207f03c018007e0380103f01e00c003e01c0081e00c003981c0081fc0e006001f80c0040fc07003000f80600207003000e60600207803801800700300103f019c0c003e0138081e00ce06001c009c040e006703000c004e0207f033018007e0260103f01980c003e0130081e00cc06001c0098040e006603000c004c0207f032018007e0240103f01900c003e0120081e00c806001c0090040,0xab30a930a730a530a3f0a2c0a190a0609f309e009bf099e097e095d093d091d090a08e908ca08a9088a086b085908470826080507e407c407a6078607670748072a0718070606f306e206d206ba06a2068a064e060505c90580053704fb04bf0476042d03f103a8035f032302da0291024801ff01b6016d012400db009200490000) else (if page < 9 then (0xe9073829fc81d40e6072028bac1cbbe0db04dfd837c1b7be0d7063ec835c12fbe0d906bec835412bba0d906af903681ac0d40496d824f5c127b60d5d706afe82f41777a0bb04ede82ec15b820bd05dfc82e416fe80bc05c02c8148094f504afa8297d417bca0a5042f282b414b5a0a5042d4829410baa095042ce825410baa09904acc825410b36093c504a82169411a0859504682165411208593045c9821e4c10b1608587042f50328157d81cfa81cf2811404bd40ca045da065012f503681974819404bd40d2065d6067ca023d6065ce065b604b00dfb02e816fa81740ab740aa045ea05902af3009db02ad10188064026012008a004f407601d,0x7dc07ba077e076907470725070306e106bf069d067b063f062a0615060005eb05c905a705850563054104f804e304ce04b90497047504530431040f03ed03cb03a9039403720350032e030c02f702e202cd02b802a30282026e025a0239021801f701d601b501940180016c015801440123010200e100c0009f008b007700200000) else (0x1d58e5a0ea03574038b83a80d55f8114086042002800c004aa808a0420028009a20cba0c802476a3a083c80e5d5c1e4072e202eb8803ae202db88036ed60fe03f76b07e01f3ab1cbf8a1bb7811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa021810800600246013006102480e006e02000f8064029dc0bb05802bc14c08efe07e03c01c20de06e03401800a08c015409203800c80580110007c83d81e40ea06c02a41450007e83e81f20dc05dce80f403e01e00ec05401ae907282f0170093e405602a014a093a804980a2f815e09f04c824c1239e0bb05b828013e093048c780bc05b01f00ec04001f00b5c0100071036018409e030017d782881240910478213c81de0e406782bc145760a204f826c10c084bc03e01d808003e01d00b00500191e02f00f804001f00d005ac008003081780b80500104041820ae03e01e00c002ef006c83001320780380120081e40df06a033c13e0928003081700b005001e008003a0140064b80dc03e01800bc054026bf01fc0f407603881b80c203eb001840bc05c02c01400417e03f81e80ec06e02f00fbe01e00ea06403001740b404cb802000e206c0340140061e00c004502181080700206f02f814009f04d025a8812408a0430213e41ea0d5fd07c83d7bc1da0eb,0xf250ef30ec10e680e290df70dc50da00d8a0d740d5e0d480d230cfe0ce60cce0cb60c9e0c860c6e0c560c3e0c260c0e0bf60bde0bc60bae0b6f0af10aa80a3809e1097d093308dc08a00864084207f907a3073f06db0692064906000591053a04e3048c042903e00363030c02a8025101fa0198014100eb00a20066004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x9702b80dc03701800bc05201f0074601f20f607402e013007803a80e004001900b4641760ae04f01b807c03b01800bc04001f00b003b761abfc01c80d406903301900900280114001820be05e02e0122040a803b01a007c03701900c0052026012005a3e09803a00f007003201880a404001900b00523a09803a00f007003201880a404001900b0052600b0044012008003401400600271015c09e04001fc09e03b017808003e01a8003f81e80ec06e01f00f007602a00d5401d00d003c01c00c806002901300900295c07a01f00f007603001780a804c01a0077a03700f807803b01800bc05402600d420090018008002400c004ac036017807c03b01800b404001f00e80580190007f03d01d80bc03e010007c034016ac01e00c005a02a0100074034005ac04e01d407803001680a804001d00d0032aa021009e01f0078013801a00c0058027813809104702300419e0a2049024411e0848601300580100068028009e807c03c01d40e406a03301900a8022f403e01e00ea07203201680ac0540097203501980c805a02b0150044012e406a033019004401200500180090903901a80cc0640115b404401200500180090f01100480140060024240440120050018009d408a03d01b80d806b02500a803400e006002f900e806c034019408803c01c00c8048014d403a01700b005502200f007003201200525e07401e00e006402400a4b40e803c01c00c8048014b081d007803801900900292903a00f00700320120052fe07401e00e006402400a47c0e803c01c00c80480148c81d007803801900900291d03a00f007003201200531b17e415c02ebf45d105600b2fd1744150028cbc6350600102e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063971c0c1cc0e40330193a01c541d40e6035019b961c5c1cc066e5870307201938b1bb41c8064e046d906d016b6c1abc1a8054d606870660132bf1554124012,0x1700168f15f71552153a14cb147413ea135212ba124b11c0114310b9102f0fb30f5c0ec50e480dd80d4e0d020c850c3c0be50b680aeb0a7c0a0d09c30979092f08e5084e07c4073a06e3068c063505de0587053004d904820450041e03ec03ba036e033c030a02d8028c025a022801f601aa015e012c00fa00c80096006400320000) else (0xbf03f810007f03b01b80d603e01df2035019006e0290138048014004f907502f81780b705782b41272c02680f006002d01500923c09e03f815c07c037010007c035d00dda071037819005f55005e01f0078013ab1c0caa812e05701c40dc06401f00ec06002f0070012b813c06e02f00f806002f013008003e016007710167e40e106f835013e092a204f824812208f0427101260819700f806e03001780a805200ef907382f816e0af049fe83e41760b8052024f811abc1b40d606a74037681a80cc064e046b19701b807c03701800bc054029ec05d82c015a0a2049023010d5a0a2049024411a086ed07582f81600af0537702f81600af055023bb817c0af055029811dc00de06002f813e09c04d026012c020e405a02a00dc04401900b80280095500140060027f03801be0da06b033a3806102a80ec03e01ddc05e028013a09a0465f823c0fe05d82780fe071037018407c03b00f806402d55010a00a0035f81fc08003f81e80ae03e01b807ef00ec06e01f00e80640191e04f017807c03b010007c03a00eae05401a007c03b01c00dc06002f01680a401d1c04e01840aa03b010007c03a014e005d827010007f03b01840bc05c02c00f807602000e8052e20d005602a014009104701b00d003c01c00c005a029ed610106081f00f17004001c40dc04f02680c005bc4019f101c00ae04001c40c0030017807e5e07f03701b00d604a01d80abc01d00c005c02b81580a90530290061e40ea07202dc1520a7fd06a82f01700b20520266b810007103701b00a003e01800bc04c00eb802000e206e03401340615009801c00c0052026010006402c005bf02000fe07a038819c07c037eac70303501980c92c038819407803001680aae008003a81c40dc0650185b82000fe06e03580f807803b01b80c005e01a9701b807c030017808edc10007f03d01b807c03c01d80dc06002f015006bab1c5c1ca07f03881bfd01b007c03b01800b405402400d71026c07f03380bc03e019bf02000fe07303700fb8813603f819c07c038017805a5807103280ec05e02d,0x1798172716b8165515fe158d15411502144e13b713a11358130f12ec1288123f11f611b71178116010fc1099105010070fbe0f750ef80e890e570e0e0dc40d7b0cc90c970c260bd10b600ac90a58099a08e808a90845082f07be075a06dd0694063e05b4055d04e0047c043d03e6038f02f802ae020a01be014f00f800ae004a0000)) else (if page < 13 then (0x10007e83e81e80ec05dc001f20f607a0324171b80bc04e826812808cfe07803bc1d40ce0574600b002000c8058011780a004e826812808c8083f81f80f00700303f81e00ef075039815d0007e83d01d80dc05e7402e01600a90520223d81dc0e8073831814de80ec07403941880a4ca055026811c08c045fd03b81d80eb06502aa9406a027013009600aa3015809c048023801a000f907b03d01d00b88003e41ec0f406c02e3e41ec0f40740360171f40de06e036c19409afd07d03d01d80dc05e4001fa0fa07a03b0179c00d906b0350190098a5016809c04c025802a5006801800a404c008e006e83681a80cc04e6f02f813e09a04b023b4016009104702301117c0b005782a814c08e9601b006002d01500336017009904b0250111b00b8050026412c088d0050024411c08c0444001f20f40740360171b00b80500264128088de05f028013e0960476f02f814009f04d023bc01d20e60720320151d80bc05802b414808cec05e02b41540a40467803b41d40e406602b32f18d42800c004000f80780380186b106a81fc0c205f8f02780bc03b010007c02c00ee2024c040019bf02000fe07a030815c07c0378e02700c205b01d808003a014bf02000fe076030816c07c03be203f41f20e104f824f880fd060024c0fdc4030815403e01d00cf1012607c01600730417c0bc05c02bc13a0910206b1049f5638187102fe0a8038819005a0290127f02000fe07a03380f806e03001780aa3009802c00e00620290128080033d00e077e07f02000fe07a03380f806e02fba01c406f024c12201ee204b80e206b01f00c005e029d5e09303501980c92c03881ac07803b01800b4049c407e83ac15e093,0x134112f712ad1264121b11d11188113e10f510ab106210190fd00f870f3e0ef40eaa0e600e160dcd0d840d3b0cf10ca80c5e0c140bcb0b820b390af00aa60a5d0a1409cb0981093808ef08a6085d081407cb0782070f06d0066c063c05d80574051004c60489043f0402039f03870307028a021902010190014400e000a1003d0000) else (if page < 14 then (0x1fa0d505e0274134091c105f02a413a0910207102000c105c02440810007e83e81f20cd05df101f20c905802a41332c01d80bc05a0290067c8384132093048f502b81580ab0457202b01500a50426d027813809b0456a02701300950424001fa0fa07a039817c0bb0578294127d80dc05d82c015a09d04600ec05801c8003f81d80e206102c013c07c0208f017807c037010007c034019b002000e206102f013404001d8c012407002000c80580297004001c40d806802780c23006102b80dc04001900a4b80dc03e01800bc04c00b8e017007802000e80500172c03881b007602f01680933c1920a604b0238110087bf01fc0f4076038817807d1802c00e003201600a0022d807c03681a80c804c016420090028008002400c00487013803c010007802800d6803c01a40cc06402400a2b007802c81580a804800c5f810007f03d01d80dc03e8e017007801d00d00500192e03700f806002f013003ac008003081780b005001058010006102f01700b00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065300d805c028013408800cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc03e010007c03400e9701b807c02f015009801d7003881b80d806802800c2e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e8e017007802000e80680191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064001fa0f407582ec15bf20f607283601920b8,0x154d150414bb1471142713dd13931357131b12df12a3126711e9116c10fc109810340fdd0f860f2f0ed80e810e2a0dd40d7d0d260ccf0c780c210bca0b730b1c0ac50a6e0a1709c00969091208bb0864080d07b6075f070806b1065a060305ac055504fe04a7045003f903a2034b02f4029d024601ef0198014100ea009300490000) else (0xd0c0c80245fa05602a0058028db20e006d01800b5bb023006102d00dc04001900470235784600c205a01b8080032008e200c005e029010007c03200be205f825c0fe04001fc0ce03e01800bc04dc40bf047810007f02b808003f0007e83d01b60bb04ec780c205701f00dc04001f00d70235781680ac054e046c306a81680adc08d5e0d702d01523c07f03080f807602000f807402d1802c00dc04001d00c805a3803c01000740340190067c83d01780ad054824e3804d01e00ec04001d00c802fdc1e40e006a02f814009f04b024811d2805401a006e02f01680a65007103380dc0600290124600b0037010007c0320149401a009203801800a400bc409701c40ce03e01780b65003701800bc05a0290044a00d006501c00c00520269401c40ca03801800a404d1802c00dc04001f00c80223804d01e008003a01a00a7c83241520a60520220051820be05d82a41320910204a006e03001680a404c008c105f02ec1520a004881030417c0bc05682641220409600f006002d015007400b2802480e006002901300925e046013005801c008003c3414806401600a004a0049781d80dc068033811804d2903b01b80d0067023009a7607a03701b00d604a0154bc0f406e03601ac09402ab881e80dc06c03581280552903a01b00d00650220092e207402e01600aa04400a4a40f405e02e016c09401abf81e80dc06c03581280551903d01b80d806b02500aa3207402e01600aa04400a46408802400a00300100058e81d80dc068033811804d1d03d01780b805b025006a3a07402e01600aa04400a47c0f405e02e016c09401a8f81d80bc05802b811802d1c02e00ec04001f00e8052fc07f03b01c40c204f01f47004a02000e803c0170007c83d01b00c9054fc83941780b8054824fc01800ac04980c405f2803400c005200f003dd82c015a0a4048822e3802d0100074034005,0x156c1547150814c9146313f0138c1301129d125311ef11b01171113210c1106a10130fca0f660ee90e920e3b0de40d8d0d360cdf0c880c310bda0b830b2d0ad70a800a2a09d4097d092608cf0878082107ca0773071c06c5066e061705c00569051204bb0464040d03b6035f030802b1025a020301b9016f012600dd0093004a0000)))) else (if page < 17 then (if page < 16 then (0x2aa830014409804901000315541800a204e024808001ceac7032aa04b80dc06401f00c005e02d0070012aa830014409e049010003dabc1e407203501980c80220050018009abc1c006002d01580a9abc1c00d403001680ac054f907903681b20990495a706002b81440400177102000f90740360140099aa811802c00e006e02000c8028011da8d5e12803501a007003001780a4011e40ee06a034019e0cd06482bc13e09202776a357808f811abc027c08d5e073ed4703e202c015e0a6051027c1240860424a00d003801b80c005e0290127101f20f707903b81c80af051023b8817e08f02000fe06102d80f804001fe205f825c0fe04001fc0ce03e01800bfb51abc0e406a03301935881680ac054d6207f030817c0a974014409e049007be41ec0e806a8324171fc0fc07803841bc0cf066830014009de2028e3805c01e00ec04001f00e8033880c10580264122040e2030416009d0488103701b007603701800bc05a029e046af07001840be05400ff1023a0a803400c005202000c8023811abc23006102d00dc04001d00c805a3809c030816c07602000e80663006102a80dc04001f00cc780c205b01f00ec04001f00b4780bc03e01d808003e01d00b4e02000fe076030816c07c03b01000740291e03f818407c02000f806801d7e04001fc0e605e01f4a00e206501c00c0052008ac037013c07c03c01d80c005e02d0100074017c405401fc0e206701800a4048016e2047807c02f010007c03200be106782f813e096048f100dc03e01800bc04001f00c80380177e03f81d80e205b01f00ec03fc408f01fc0b602000f80677601680ac054d620d702d0153a003800d406603201831b830008197c190048d120ce02768906601335703300997e015802cbf00a80146db07001832e03000818d015c02e,0x149a144113e8134e12f51275122911d01187113b10e410710ff10f670f420f1d0ef80ee00e6f0e0b0d9a0d1c0c9e0c520c200be10ba20b590adc0ac60a620a1809ce096c091308a2082207be07670703069f061505b1056705100479040803a4035b02dd0279022201f001be0172014d0128010300de00b90094006f004a00250000) else (0xe203e41c20c10488103880c004c024c080020aa8027006802801355023803b01680ac04001d00d001b6016e0a004c824410f8d015c0ac01d80af8811e04f01fc0ae02000f8077a083c81e00c00380103a00f007003201800b405402400a0032000fe07a038819c07c03701800a4011f20e505c02c01520a6ba40a204f026003c018e061c407902000fe07a037019007803001780a4027c404e02000fe06102d808003a0190047c83541700a004c825b8807f02b809804001900a0022bf83f014409c03e0073811abc38812904e018404001d00c80235883800c1c408c80c005a024010007403200ce203801800ae04f02000e206002000c3f81f20f007383801b00c906002e016e080f907283341920adaaa0c0054028812404001455506002b814409202000bb811abc0fe05f02a007f811abc0fe06102f8153e41bc0d7067832416e09faaa0fc060028812407c0207903981c80de068033c19a0af051023809dc403f81e80b603c015008003e019aaa0f207803001440920380103ab1c0c0fe0710378193e41bc0d806b833c1920b704b7102000f906482a4133c407c83dc1e40e406782bc14408e8f03f01c007f03e00f804001f009fc839c19e0c905b82bf811abc127f40de06e036c1940bb04fdd0051026003136033815c07c03801b80c804c01fe205f823c08003f816c07c02000fdd2051027813801e00e554009d5507e02b014409203e00b2c008003f81840ae0500100066c008003081540a002000e80679f83f01e40f003e01c39f1bb6000f907903841b80d006782801257e04001fc0dc06b02f00ec06fd58e0655409702b80dc06401f00ec06002f0070012000f907b03841aa0b8e2030012604000e4700c204d01e008003a01400655507e02b814407c01776a35781a80cc0649701fc0ce03e01b80c005e02aba00fc07c83c81c20bb05b828812407c00f0062c008003f81840b60580100076e8028813809200e4a009203801b80c005e0290124601f20e805b82600ee07501c00dc040019,0x16fc16b21668162915b6156d152e14ca147e14021385133c12f0124911cb1182111e10d21052102d0fbc0f3e0eb40e780e1f0dc60d7a0d2e0cd80c7f0bf50b840b1e0ad20a6f0a2509b4094308fa08d5087f084d07dc076b071f070706ae064a05e6059a0582051104ad040603bc037f031b02cf0290022c0192012e00ef008b0000)) else (if page < 18 then (0x155023205c01e00dc060029012008003a01900275638187100e206102b80c005e0290100064029ac4388129030808003e01a00ceb10e204780c2054010007c034016eac7032aa071023a0ae03880c005e02900ff102000f907b01c40d803c01780b404802000c8058029d58e0611903880f807603001780b4054026eac7030e201c406002f0148080032014003d5408c0260070030014809804001900b0050015d58e061c405701c40b803c01c00c005e029010007402800bb002000c205c02b808003e019ba01c4079027412401e0085c0100071033814006002f014f101820af04c82440810006102f015c0a00370100064029c407c83c813a0990490247880f9079027c132092048f0235784600c205a01b808003e01900a7101fc0f9079030013e09204881f8080015e046af0e204b40c203e010007c032014e046af2aa07101c009e04c018406002f014808003e019e046af0e202700c2030014809804001d00c8017a01bb4c681c405702a00e205c01e00bc04001d00c802e5811e04f00f807803b01800b404802000f80580172801c00dc060029012006400fda8e806af2e8071025c0ae04901c40c803001780a403e004f207083581760a004e8248119f20e705b82c01520a4e203e41e40af0548248123c08d5e55407903841780a004e82480f407103600f807803b01c00b4054029010007c032016aa807103600f006e02d014808003a01a00c8058015c40d805c02680f005a02901000740355500e206c01e00ec07002d01500a404001d00c805b811abc1e40e105e028013a09a0490168032015e806ed03880f806e02f01500a404001900a001eaa02b007c03c01b80c005e02d015008003e01d00d0058015f00c005e02a013008003e01a00b003ba01bb4c6811d05702a00e203e01c00dc05e02aaa81c403f81a00b002f014809804001f00c80238811d03f81e80bc03c017808003e01aaa81c403f81e80ae03c01800b405202000f80763207402e01600aa04c01e00e006402c011008003a012008001a000f907903841b80cf0500248123e40e106e835813a0928003e41e40e106682e0132092048fa02e00f807602d010007401755038811903b017007c03c01c00bc05a02000e80580290007c83c81c20cd04f8248122060aa81c40bf82780fe05701c008003e01600265e0e2030013804000e74032e87102300f907a03c81b007f03b819007002000c8053880f9060024c1220600200083880f204f8274124091e046af2aa04600c205a02a00dc040019007802b8812808c01600920300148080033c4067827c134099048f9035819a0bb050027412408cbf40c105f02f014409c049024408002c00e006358071025c0ec060029012206e026010007c02ce0468706701fc0be054aa81c409b04b823c07f017808003e0190024b80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027,0x20cd20331f991f331ec01e331d811cf41c671bcd1b0c1aa81a4f19eb19a1193118da18831803177816f8164415aa14f6145113ed132c12c912801229110010590fdd0f360e9c0e020d410cc60c2c0b920b140a7a09ae093d08f408830821076d06fc066f0623056204fe04b4041a03a9035f02fc026201c8017c00ef008b004c0000) else (if page < 19 then (0xd621c40bf047823008003f818404001f00cf0235787102fc11e08c02000fe061010007c033c407e83e41e40e10496b10e205f81fc08003f81c40c803e014809f811abcaa81c408e046013806101e00a404001d00cf102fc12e04001fc0dc05e01f00c005e029eac6b10bf03f810007f03b01c40cc06401f00ef8817e08f01fc0e205e01f009c04001fe2058023811807f03f01e409c04001f80f807103080f005202000f00678812808c01840920300148080033c407c82440fbc08d5e1c408f03800c205a02a008003e00e9701c40d603e01d80c005e026d5e11807903800e406a03301900b4037011008003e019005001b5881a80cc064ba01c407c83c812409100f0062e012e09402f015c0ad052024410007103380f806e03001780a6e807101f20f2070024812206000f0062aa04a0070030014809803200a0035540e203d81dc0b8057826411c029013802a5c07103700f806e02f014803b701b007c03001780b40540260067102000fc070833c19809f04e02478806e03600bc05a0298003f81e80e206701f00dc05e0290125f80e203e41e409204880b0051c407c83c81c00c0056824812206002000a3971c0c38812e07c83c01c80c005602a4148071037019005e02d0155a62aa07102000f9079038415a0a004e824812206e01e00c005e029012007e000e206e03601a006e02f0148093ab1c0c38807403880f005e0290120052000f907b03d01c00c005c01c40dc06c030013408003701780a4049c407e03e41e40f007083341800a90500274124091e203f01f20f2078038419a0c0056828013a092048f101f20f207082a81400990488207581a1c3880e1057828013209204881e80d803e01e00b405402400e806b880f9079038419a0af04e8248123abc1c007f030017c0a801fe202000fe07a038819c07c02900b756381871010007f03d01c40ce03e01680a65a10007c82e007803801900c005202400c8058028008ba01c407c83c8138092048818404201ee203e41e40c00570270124091030810005c02100f6b10e202000e206c03301900a002f014e5e0e203e41e40c004e0248122061020008403dc407c83c81800ac04e024812206102000b004201eaaa1c407c83c818009c04902440c2040010807b880f207802bc15a092048d5404001c40d806502800f007002d014e5f0e203e41e40dc06b033413c09d04c025012408c04001c40d006102b80a404001f00cd540148064014009f406c01f00ec06002d012007c017c08d5e5540e2038013c08003081700b4054017808003e0198c04001f20f607a03c01800b803801000700290100064029c407c83c818009d049024408002c0140063ab9ac758808f58804f880f207603981600ad0465f80e203e41e40920140078030010c205701f00dc04001f00d0064029c407c83c81e00c005682641240910380100051ac438812e08c03c80e2064030816806002f0150080032014b002000e206102e016c09e020,0x218c20ff2065201b1f8e1ee71e5c1dc21d441c5e1bed1bbd1b301acc19fe19cc1966189a181a17a7171a16b6164715d6158c150f14a9141e1343124e11de115e10850fe00f3b0eca0de20d710d180ca70c1a0b680ae80a4309c30929088407ea0793071305f705b80549048803c9033e0326030e02f6029f022c01bd012500640000) else (0x1f20f2077039019e0c905d82dc15e0ab053028bab1c0c38808003f81c40cc06401680a404201fe204b01fa0f907903c01c00c005782a012208003f818007c0300168067ab1abcba057e2aa07101e40e0054024810007f038818007c03001680a404001900875638195f8aa81c409602a012407f03880c005a0290100074033c407f03f41f20f207803801800af054026012208003080f806002d00ceb10e205f82e008003f81c40cc06403080c005a021eac7030e202a010007f038819c0c203e01800b4052021d621c407e83e41e40c005782a013c09204001fc0e206102000f807003001680a404201ee203c81e00c004e02480e006102000c005a0290100067811abcaa81c408c02700c203001680a404001d00cf102fc12c09402bc12208003f81c40ca03e01c00c005a029bf82f815e08e04001c40ca03c01c00c005a0298e00ec05a02000e806401774038812c094046012407103780c005a029010006402400acba5d00e204a02300f907903801bc0cf06002f813e09c04c02480d406603201840b405601800a404802000e80640152c01d80c005a02400e802f880f907903801800be054027c13809804001fc0e2067030810007c03c01800a404802000cf403811abcaa81c408c038015007103080f806002d014808003e019e806ed2aa07102580a803881980bc03e01800b405202000f8067880a804001fc0ce05e01f00c0052024010007c033c407e83e41e40c0057827812408003881a80cc06102000e005a02900f7101fa0f9079030015e09e04902000e2065030810007002d014807b5887102fc11807f02000fe07103301900c203e0100067880fd07a030015009e04001fc0e2067030810007c03c01800a404802000cf5635887102fc11904001fc0f007103301900c205a01800b4051ac4afc1c408c02480fe065030817c05a02000e8067880f907903801800be054027c13809804001fc0e2067030810007c03001680a004001d00cf5635887102fc08003f81c40cc06402f5f810007f038819c0bc03e01beb12aa07102fe09e03f818404001f00cf56358955038809e04001fc0e206101f00b404a02000f80678814106002a0138092030810006002d0140080033c407c82440835541f80e005102480f8060aaa0fc051027812407c00f7101f80f907902b01240910160070031c407e03e41e40a8049024405001c00c5540e204a023003801800a4040019005001bf41e80eb06e03341773a03f81ac07c03c01d80b4035ac41e0070ba41c407c83c812409100f00700317403880f2049007803801094047807c03701800b405202000f806800fc0cba0555079028812406a03301937687101fc0f907902480fc07c0307101f20f207082a4132092048dfa2e887101f20f2054824812202c94047007803801800a404c02000e806800bc407e83d01b80cd05682901191c07903841b00d0067828012405501d808003e01de7e0fe07e03c80fc07cafc09201b806402e00a00271025811c01e00c005a02000e8016e008003881b80ce06102480c25803c01800b4054009002f101f20f205682a4124091016702357955038811e08e02700c203e017808003e01d,0x23e9235222b821d220c31ff51f0f1e681db41c981be61b3f1a8019e8199118d01759170215db15001432138d12a711ce111a10270f590eb20d8b0d0b0ca70c270b660ac10a910a3809df096108e30856080d07a90784071106b8062d05ba054704e3047003e5038102dc0290023701c60162010b00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1275 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8398 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x204401000008200088088440000000000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8399 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8399 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8399 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8399 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8399 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8399 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8399 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8399 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8399 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8399 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8399 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8399 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8399 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8399 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8399 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8399 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8399 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8399 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8399 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 59, refAt (1216+i.val)<8399 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1275) : refAt i<8399 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8399, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1275) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8399, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1275
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b033bc19dc0fbb084b03eec1dac0fbb016503eec21840fbb06a903eec097c0fbb02870262419de07ae067783c1819de09b20677826e819de09de067781ff819de09e206778276819de03ca06778275819de04de06778081819de021e06778342819de0d0e0677835d819de00220677812a819de04f20677808b819de0712067782e6819de0722067780e8819de035e06778323819de0bbe067780ee819de03da0677810b81962065303d70194c1e0c065304d90194c1374065304eb0194c25dc065306db0194c04a40653032903b540cfe09de033f80b480cfe10ca033f808580cfe114a091a8194c1e0c065304d90194c1374065304f10194c13b4065304eb0194c09bc065304050194c040c0653010f0194c1ddc065307b90194c1aec065300070194c0944065302790194c045c065303810194c1734065303910194c2124065301b302ef4063e07c6018f82758063e07fa018f82778063e07fe018f82d58063e0232018f80c780ca600920329809380ca602e6032983cd80ca60ee2032983b580ca60206032981ed80ca60d7603298206814b2031f04eb00c7c006c031f07b500c7c063c065301770194c05fc0653079b00304063e09d6018f83da8063e0036018f81f18063e07fa018f82778063e07fe018f82768063e08b2018f84be8063e00d6018f80588063e00c2018f80b48063e0c42018f84218063e0516018f80538063e00de018f848d8063e0d72018f833b8063e0502018f81398196a00c304eb0030c0ff400c305ab0030c1ddc00c3076b0030c0184031f016500554062e0b56018b82758062e00b2018b80b1802aa0197087d0065c13ac019703fd0065c1e4c019704d30065c13bc019703ff0065c0934019707c70065c0d1c019703290065c0d34019705250065c1e1c019708510065c1474019704d10065c132c019705230065c136c019704df0065c032c031709f500c5c09640317089700c5c267c031703d700c5c062c031f06db00c7c27dc031f008100c7c1edc031f09db00c7c1f44031f010300c7c043c031f068d00c7c1a14031f000d04c54062e0f0e018b82688062e0a46018b826d8062e09be018b81338062e09de018b82758062e0076018b80938062e02e6018b83db8062e0316018f83e78063e13e207d080c5c049c0317003b00c5c0f5c031701a300c5c21f4031704f100c5c13b4031701e500c5c1f1c031704eb00c5c040c0317010f00c5c20840317068500c5c1a1c031706bb00c5c09b4031700fd00c5c09240317025500c5c09e40317064900c5c0cfc031705cd00c5c062c031f018f03eec07440fb9059980b9816660076059981eb8166609e2059982778166609d6059984f7816660b3209f98087827e60182068684fbc0f5c13ef04eb04fbc0ff413ef04ef04fbc0ffc13ef06db04fbc27dc13f3017504fcc1edc13f309db04fcc1f4413f3010304fcc043c13f3068d04fcc1a1413f3000d04c5427de07ae09f78275827de0db609f7803e827de07fa09f78277827de07fe09f782d5827de13ee09f984e3827e6138209f9829a827e60fa209f980b4827e60f6e09f98085827e60d4e09f98094827e602a604a0829ac0f5c0a6b0103029ac043c0a6b042b029ac14d40d7509f781eb827de09d609f781fe827de09de09f781ff827de09e209f784f7827de0b3209f78081827de017e09f78346827de0d1e09f78359827de003a09f781e0827de001205c884fac1e1c13eb04d104fac148c13eb04db04fac137c13eb034d04fac099c13eb04f104fac13bc13eb04eb04fac0c2413eb001b04fac046413eb09b904fac27d413ef097f04fbc012413ef012704fbc1dc413ef05c104fbc1f4413ef015304fbc040c0d79097f808c825fe09d6097f83da825fe12fe09f783e8827de025609f084fac13c413eb04ed04fac079413eb04ef04fac05a413eb084304fac1a9c13eb026304fac0a1c13eb014704fac174413eb01a701a1427c602ca09f18411827c602a606a88065c1e1c019704d10065c148c019704db0065c137c019703490065c13cc0197087d0065c1f1c019708510065c1e4c019704d30065c1494019702670065c13bc019703ff0065c0934019705ed0065c13ac0197025d0065c0fdc019703eb0065c01e4019704570065c032c13e3025904f8c225c13e301a304f8c267c13e309eb04f8c1f3c13e309ef04f8c26f413e3017504f8c05cc13e307b704f8c1b6c0fa109ef83e7827be09de09ef8275827be02c609ef83d7827be0fa209ef84dd827be02e606da84f5c09bc13d7010304f5c043c13d706eb04f5c126413d7043704f5c10e413d7026d03244032e0f0e00cb82688032e0a4600cb826d8032e09be00cb84db80c22014704eb0051c0ff4014709b30051c1e0c014704d90051c1374014705790051c25ac014707c70051c13bc014704ed0051c032c014700d10051c034c014700a304f5c0aec13d702b904f5c0cdc13d7031f04f5c0d3413d7099904f5c13a413d7089704f5c0f8c13d707df04f5c0bf413d705db04f5c014c13d704df04f5c136c13d7052304f5c134413d704cd04f5c147413d704cb04f5c140413d709e104f5c00ec13d7006704f5c276c13d708cf04ad4032e136600cb83c18032e09b200cb826e8032e0af200cb82778032e07fe00cb82788032e09da00cb80f28032e049a00cb83e38032e09d600cb84f58032e066200cb81ca8032e073600cb828d8032e055e00cb81568032e072e00cb842d8032e068a00cb82798032e09be00cb81f18032e09b600cb82918032e09a200cb82668032e0a3a00cb82658032e0a0200cb84f78032e04b600cb84f88032e02f600cb80af8032e010a00cb8065827d60eae09f584fa827de107e09f782cb827de13e609f7840c827de134a09f7818b827de04f209f7812a827de0346063684fac13ac13eb03fd04fac13c413eb04ed04fac079413eb09b304fac1f1c13eb027d04fac04fc13eb013304fac1ea413eb074b04fac1b7413eb069d04fac001c13eb025f04fac0e3c13eb028704fac0dfc13eb01a704fac27d40b9d) (ReplayFast.packedGroup 3 0xcb80518032e0fba00cb80698032e0cee00cb81268032e0196097d8028825f600a6097d84098267a0fbb03a103eec02740699067783c9819de09a606778266819de0a4a06778268819de013a06778291819de13460677826f8136a019700a30065c099c019709b30065c1e0c019704d90065c1374019704f10065c1184019704830065c13bc019703ff0065c13b4019701e50065c0934019704590065c1f1c019704eb0065c21f4019700cb033bc02740cef03a1033bc268c0cef0841033bc21c40cef04df033bc18340cef04db033bc148c0cef04d1033bc13340cef018f033bc1f340cef099f033bc23a40cef01a3033bc0f5c0cef033f033bc0ca40cef003b033bc049c0cef0173033bc276c0cef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f1032cc13b40cb30687032cc1a140cb30255032cc00440cb305cd032cc0b4c0cb301af032cc11ac0cb30239032cc07b40cb30217032c4032e09e200cb82308032e09da00cb80f28032e08b200cb83e38032e118e00cb83848032e0bc600cb8300811f2014709b30051c028c019700cb04bec0e5412fb009d01a24032e09de00cb82758032e1366) (ReplayFast.packedGroup 0 0x32cc0b5c0cb3010f032cc0f7c0cb3026f032cc0a4c0cb304ef032cc0ffc0cb3))))
def a0 : List (Nat × Nat) := [(48,0x1c08d5e1c409b04600fe06102d015007c0310148080032016), (81,0x7101fc0fd07c83c81e00e006002bc150098048820005a019), (101,0x7101fa0f907902bc152091), (197,0xe204d80fe06701f00e0052016), (199,0x3811abcaa81c407c83d010007f03080f806202d014808003e019), (404,0x1c08aa81c408c03e41e00e006002f813e09c04c02000fe070030816808003c014808003a019), (415,0x5540e2027010007f030816c07c02d014808003a019), (666,0x4001940c205e02a80f0070032012008003a019), (716,0xd621c408c827010007f038819c0c203e01e008003a019), (812,0x38811c07e83c81c00de067830017c09f04e02600aa040016808003a018), (827,0x17441e00c0054010006202d), (1006,0x7f03c01800a803f010006202d), (1215,0xd621c40bf046010007f03881840b403e018808003e019), (1269,0x2c013809804a824411c080030815407802000e806402800c), (1271,0xd621c404e02000fe07103381840a803e0100074032014), (1272,0x17e0b002000fe07103081780ae03e01b80c4040019), (1275,0x35895f8aa81c409604601fc09c04902000fe07103080f806202d012008003a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41783e38105e04fa0417820b81236027e048d8099812360a3a048d8265812360456048d848f81236091a065982808196602b6065981e981d92045704df0115c1364045707c70115c13c4045704ed0115c03d4045700fb0115c03f4045705170115c140c045704f70115c12a4045708350115c11f4045702370115c071c0457022b032cc07bc0cc9034381f180d0e013a034380a880d0e02320343827780d0e09d60343806980d0e0f56034381ff80d0e07f60343818980d0e005a034382d580d0e0682034383f180d0e0ed60343801180d0e0eda034380b280d0e0c4a0343802580d0e01060343805880d0e02ce0343838080d0e13aa034382fe802aa02a3011900a8c13bc02a304eb00a8c034c02a303fb00a8c13b402a307d700a8c1e7402a3016900a8c042c02a3006b00a8c04ac02a300a700a8c1a9c02a304a100a8c05440d6d0341827580d0609de0341806980d0613760341841f80d06103205968189c16ac062704ef0189c1714062703df0189c043c062701290189c14ac06270409035d40bc609de02f1801680bc6023202f1827580bc601a602f1804e80bc60bb602f1848880bc6021202f180bb80bc612fa02f1812581a8a05b704eb016dc0fec05b704ef016dc0ffc05b707c7016dc13c405b704ed016dc0be405b707fd016dc227405b704f3016dc136c05b704df016dc1f9c05b7027d016dc04fc05b7091f016dc03d405b700fb016dc03f405b702f3016dc0bc405b70791016dc12a405b70835016dc11f405b70237016dc071c05b7022b016dc07bc0cc902d5827880b5609da02d580f280b56136602d5816a80b6e0966029a816ac13bc05ab04eb016ac034c05ab009d016ac0f8c05ab03fb016ac094c05ab00cb016ac26cc05ab0793016ac134c05ab04cf016ac120c05ab03ff016ac13b405ab0459016ac13c405ab08df016ac258405ab09a1016ac0c6c05ab09c9016ac133405ab04f3016ac134405ab0523016ac136c05ab04df016ac176c05ab07e7016ac20fc05ab0613016ac1f3c05ab0709016ac25e405ab03df016ac043c05ab0687016ac030405ab0931016ac125405ab09cb016ac0a2c05ab013b016ac180c05ab015f016ac021405ab069d016ac1ce405ab0281016ac0c4c05ab0213032d407f604a601fd84d9807f60f2601fd8269807f609de01fd81ff807f6051a01fd83e3807f609e201fd8275807f6096a01fd81a3807f6068a01fd81a4807f6069a01fd8292807f60f0e01fd8428807f611be01fd8470807f609e601fd8069807f612c201fd8268807f605ce01fd808c807f60a4601fd8027807f6005a01fd826d807f609be01fd8168807f6137601fd8084807f6137a01fd8133807f600fa01fd81f5807f6014201fd8169807f60fa201fd83b6807f602ca01fd8312807f6010601fd8095807f60e1e01fd805f807f60dc201fd81a1807f60d6601fd81a0807f6034e01fd80fe80b56049205548169c013c05a701190169c13bc05a704eb0169c034c05a707d70169c05a405a7010b0169c04ac05a706a70169c054c094102d1827780b46005a02d1802780b4609d602d1806980b4602ea02d180bb80b460b8a02d1838080b460eca02d1843980b46004202d183e880b460b9202d180b480b46021608a48084c13bc0213002d0084c013c021301190084c13ac021300d30084c0ffc021309bb0084c26f4021304150084c04fc021303eb0084c0284021302c50084c1f44021307d70084c05a40213010b0084c04ac021309190084c2404021307150084c1b84021304a10084c1aec021306630084c03f402130109036240b1609de02c5827580b1601a602c581ff80b1609e202c583b680b160c4a02c5804180b16017e05948050c013c014304ef0050c13ac014300d30050c16ac014304ed0050c1714014303df0050c10ac0143004b0050c14ac014300a103b24028e019600a382778028e07fe00a384d98028e0f8e00a382758028e014602c5816b80b1605be02c5816c80b16058a02d1816d80b46105e02d1806980b4607c602d1804e80b4609e602d1826680b4609a202d1829180b4609b602d1826f80b460bb602d1816880b4e0c2602d383f380b4e023202d3832c80b4e13ce02d384f480b4e12c602d380af8180a05a304eb0168c0fec05a307c70168c0a4c05a307ff0168c13bc05a303ff0168c13c405a304ed0168c09f405a3013f0168c247c05a300f50168c03ec05a300fd0168c0b5405a302d30168c0b4413eb04a904fac20d413eb047d04fac08dc13eb01c704fac08ac13eb01ef033241f9e0bb607e781f181f9e09de07e7827581f9e01a607e7830981f9e137609bc832cc26cc0cb307c7032cc20bc0cb304cd032cc13440cb30523032cc136c0cb304df032cc176c0cb302db032cc13cc0cb304eb032cc032c0cb302c5032cc0fec0cb304ef032cc034c0cb30293032cc1ffc0cb302d7032cc1e4c0cb304d3032cc133c0cb30483032cc0ffc0cb304f1032cc13b40cb302c1032cc26840cb301a3032cc25f40cb3065903f3c1f3c0fcf09bb03f3c26f40fcf027d03f3c04fc0fcf091f03f3c09b40fcf00f503f3c03ec0fcf00fd03f3c0b540fcf02d303f3c0b440fcf04a903f3c20d40fcf07e704fac11f413eb021b04d3425f6013a097d81f1825f609d6097d81fd825f609de097d81ff825f609e2097d8276825f603ca097d84ee8184a0cb302d7032cc043c0cb303df032cc0a4c0cb30897032cc1f1c0cb3082f032cc13340cb304d1032cc148c0cb304db032cc137c0cb305db032cc0b6c0cb304f3032cc0b140cb3009d032cc0f8c0cb304eb032cc0fec0cb304ef032cc034c0cb307ff032cc0ffc0cb304f1032cc13b40cb301e5032cc16ac0cb30709032cc1a1c0cb30685032cc1b5c0cb300c1032cc00340cb30931032cc17240cb30057032cc196412fb09bd04bec04cc12fb042b02b34196605ae0659813c81966022e0659832c80b520e13009d0384c0f8c0e1304eb0384c0fec0e1304ef0384c034c0e1303ff0384c01a40e1300810384c1d5c0e1309df0384c180c12c5) (ReplayFast.packedGroup 3 0x107812c8041e09de010782758041e01a60107804e8041e07c6010781fd8041e04a6010780658041e1366010783c18041e09b20107826e8041e07fe010781268041e051a010783e38041e09da010784708041e05b6010780168041e05e20107826f8041e09b6010782918041e09a2010782668041e06260107820b8041e091a010780ba8041e02ee010780bc8041e02f6010780c18041e0e02010783b28041e10e6010783ab8041e133a010784ea8041e0c06010780528041e0b92010783a08041e0e72010784cd8041e0ac2010783b58041e020e065983628201a091b01190246c13bc091b04eb0246c034c091b07ab0246c13cc0685041782778105e09d6041780698105e013a041781fd8105e07fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d5806980b56013a02d581fd80b56019602d584d980b5611be02d5847080b5613ca02d5849380b5609be04da8083c0f8c020f00cb0083c26cc020f07830083c1364020f04dd0083c0994020f04ed0083c1164020f04f10083c0b54020f01070178c178405e308130178c0ad405e308330178c12dc05e304f30178c09f405e3061301a14041e0232) (ReplayFast.packedGroup 0 0x2d5827780b5609d6))))
def a1 : List (Nat × Nat) := [(80,0x1c403f81940c205501e009003e01d), (81,0x1c407f03f41f20f207803801800af04c024410002d), (131,0xe203f81fa0f9079030015e09904882000fe07103080b4052020), (132,0xeac6b10e205f810007f03c01c40c2030016807c03a018), (168,0x1c40bf02000fe071030816c060029012008003e01d), (254,0x3880fe07c83c81e00e006002bc150099048820005a028), (277,0x1ac0cba1c407e83e41e40e405781c40c2051), (354,0x1c40bf02000fe07103281840ae030016808003e01a), (360,0xd625540e205fc13c07f03080b403e01d), (361,0x38817e04001fc0e206102d80c403e01d), (362,0x1c407e83e41e40c0057826412409104001fc0e206101680a404201e), (365,0x3880fd07c83c81800af054027012408003f81c40c205e02000b405201c), (393,0x71010006102f0154078038012008003e01d), (416,0x75638187102fc08003f81c40c805e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63900fec18dc03fb01af00fec06cc08d501d982788076609da01d980f28076608b201d983e3807660bda01d982778076609d601d9813c807660c7201d9831b8076603a201d980d780766035a01d980ec807f603b601fd80d9807f6094e01fd8235807f60b9e01fd8223807f604de01fd8242807f608ae01fd8444807f6089e04a8802cc13bc00b303ff002cc0a4400b309b3002cc1f1c00b304eb002cc120c00b3023f002cc08f400b30783002cc136400b304dd002cc15e400b300cb002cc028c00b301fd002cc0fec00b303e3002cc041c00b302b3002cc0e8400b30841002cc21c400b30395002cc237c00b308e1002cc034c00b3060d002cc0c6400b302f7002cc046400b3004f002cc00b400b30313002cc060400b3004b002cc01ac00b30083002cc02c400b300c7002cc05dc00b30701002cc269400b300590243c1774090f022b0243c0aec090f076b0243c05a4090f010b0243c12ec090f007703e240aee09de02bb801680aee009e02bb838080aee09d602bb806980aee07c602bb81fd80aee09e202bb823080aee07fe02bb82d580aee004602bb80b280aee0c4a02bb805580aee051e02bb805f80aee00ae02bb82e480aee001202bb835980aee0d2202bb814280aee04ee06568115c0f8c045704eb0115c0fec045704ed0115c11640457028d0115c16ac045704ef0115c2754045705c90115c0084045700570115c02ac0457074d0115c1ce40457028b0115c0a040457049d032d4016609de005982758016601a6005981fd801660b560059802c808ae02c6022b8416808ae0c42076a80c0c13bc0303002d00c0c013c030304eb00c0c034c030303ff00c0c1d940303087300c0c00840303076b00c0c1f5c0303016900c0c05d4030301810115c21e40975010782758041e0196010780518041e03fa010781fd8041e1366010783c18041e09b20107826e8041e0af2010782778041e07fe010784b58041e0f8e01078083808ae0576022b815c808ae074a022b819b808ae1332022b8274808ae11be022b8470808ae0fbe022b827a808ae063e022b817e808ae0bb6022b826f808ae09b6022b8291808ae09a2022b8266808ae0a3a022b8265808ae0a02022b80d5808ae0f7a022b81a1808ae04fa022b809f808ae0456091e81a1c1f7c0687009d01a1c0f8c068704ef01a1c0ffc068704eb01a1c0d0c090f006b0243c020c090f07570243c180c1019034382bc80d0e03560343827780d0e005a0343802780d0e09d60343806880d0e07fe034383d880d0e0eda0343801080d0e0ed60343808580d0e038a0343804080d0e0e02034383e280d0e001205c880e2c0274038b03e300e2c13bc038b03ff00e2c13ac038b09d500e2c180c038b05c900e2c1774038b098900e2c01a40ead01ab804e806ae07c601ab8275806ae07f601ab8277806ae07fe01ab82d5806ae0b8a01ab81ef806ae00d201ab8040806ae0a5601ab83ab806ae0c0601ab821581772020f00cb0083c028c020f01fd0083c0274020f03e30083c13ac020f03fb0083c26cc020f07830083c1364020f04dd0083c15e4020f04f10083c1184020f04830083c13bc020f03ff0083c25ac020f028d0083c1f1c020f010700d5c0cc40357051b00d5c0abc035702ad00d5c0e5c0357085b00d5c237c035708e100d5c13cc035704df00d5c0c5c035702f500d5c136c0357002d00d5c148c035704d100d5c13340357051d00d5c132c0357050100d5c12340357025b00d5c12cc0357034300d5c04fc0357091f00d5c102c0357026d00d5c06ac038b017900e2c05ec038b074b00e2c1ea4038b09d500e2c21ec0d5901ab809f806ae04fa01ab8277806ae09d601ab8069806ae013a01ab81f1806ae09e201ab8276806ae03ca01ab822c806ae082e01ab80d5807160fea01c5813a807160f3a01c580b4807160fe201c5814580716015201c58353807160b1201c5832d807160d4a01c581438071604c601c58125807160b9e01c580e880716037e01c58320807160322063480d5c105c0357013300d5c09f4035704ef00d5c13ac035700d300d5c0274035703e300d5c0fec035703ff00d5c13c4035704ed00d5c07940357045900d5c1f1c035705ed00d5c16ac0357002300d5c0594035705bd00d5c1a94035706a900d5c15cc035700bf00d5c092c0357028700d5c097c0357059500d5c1f64035701d700d5c173c0357008500d5c06ac038b01c50243c1ea4090f0487032cc09140cb30441032cc18fc0cb3043b022b412ce0af204b3828d812ce013a04b381f1812ce126a04b38021812ce081604b383d2827ca091b04ef0246c00b4091b05790246c146c091b04eb0246c034c091b009d0246c0fec091b03ff0246c13c4091b04ed0246c0794091b02f10246c0d0c091b040b0246c1234096701770259c27740967024b03514123609de048d82758123601a6048d820b812361056048d83b881fd2082f04ef020bc13ac082f00d3020bc0274082f03fb020bc01ac082f008304ef4102e09de040b82758102e01a6040b804e8102e07c6040b81fd8102e07fe040b82d58102e07be040b82158102e0a62040b829b8102e0a6609de81a1c0f8c0687061301a040bc60af202f1828d80bc609de02f1827580bc601a602f181f180bc607f602f181ff80bc60b5602f1808d80bc6126a02f181ef80bc605aa02f1813e80bc6027e02f1809980bc6085602f1829e80bc60a5602f1820581c4205ab03df016ac027405ab03e3016ac13ac05ab03fb016ac13bc05ab03ff016ac16ac05ab02db016ac1c4405ab02d50178c10340a5d02db804e80b6e07c602db827780b6e07fe02db827580b6e00d202db804080b6e0eae02db83018165a05ab04ef016ac00b405ab03e3016ac13ac05ab03fb016ac0ffc05ab05ab016ac1c0405ab0711016ac1a2405ab0747016ac123c05ab0009016ac14cc05ab099d02e44041e0196010784d98041e020e02d5816a80b6e023202db802780b6e102602db847080b6a05ab04f1016ac13b405ab01e5016ac26cc05ab02d50178c12cc0535) (ReplayFast.packedGroup 3 0x1d982778076607fe01d982788076609da01d980f280766049a01d98146807660b5601d9818e80766133e01d980d180766036e01d981eb8076603b201db80fe8076e04de01db82428076e03b6022380a28088e02f2022380bd8088e0a62022383ab8088e0c06054e80edc06dc03b701a300edc0d2c03b7009d00edc13ac03b703fb00edc1f1c03b702b700edc211c03b704ef00edc0ffc03b7026500edc13c403b704ed00edc079403b7013f00edc04cc03b7091f00edc09b403b705b100edc1a7403b706dd00edc0a1c03b7039300edc088c03b707a100edc18dc03b701d100edc076c0b9d014582778051609d601458069805161376014582ee80516028a081880fec13c403fb04ed00fec17ac03fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d981a580766013a01d981f18076609d601d981fd8076609ce01d983ef807660bb601d9826f8076609b601d982918076609a201d9826680766074601d9827a80766066a) (ReplayFast.packedGroup 0 0x1d984d9807660f0601d9826c8076609ba01d982bc8076612d601d9815b80766118e))))
def a2 : List (Nat × Nat) := [(44,0x38810107f03f41f20f207802bc12202d), (131,0x1c407f03f41f20f207803801800af04882000e202d), (162,0x74037687102fc08003f81c40c805e), (192,0x702357955038811e04f02000fe06102a00b403e01d), (213,0xe806ed0e201c40c205501680a403e01d), (226,0x3a01bb4aa81c409601c40c802d014808003a006), (236,0x3880fc07c83c81c20c0057824410007f03880b403c019), (254,0x1c407903841a80be050027c12408e), (277,0x2aa071026c12c09403e41e80f006002640e006502000f806002d014807c03a004), (349,0x2aa07102fc13609604701fa0f404001fc0c205701680a403e01d), (362,0x756381955038807c03c01c40c806002d015407c02d014808003e01d), (365,0x3ab1c0c38811d038819005a029), (376,0x3ab1abcaa81c407001fc0f807803881800be02d014808003e01d), (417,0x76a3a01abcaa81c403881900c205e01680a403e01d), (517,0x71015e09104001fc0e206502a80b405201d), (523,0x7102fc11f057824410007f038819405a029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9807c8046e103e011b81d48046e05c2011b81808046e103a011b808c8046e0c36011b81eb8046e005a011b83718046e120e011b80258046e0f6e0798807cc03e4023703e3008dc13ac023703fb008dc13bc023700d3008dc0644023704e7008dc0ffc023707c7008dc16ac0237009d008dc07140237002d008dc0854023704dd008dc1364023704d5008dc1344023704cd008dc20bc0237001b008dc0f5c023707a5008dc046c023b05bb008ec1b8c023b0009008ec012c023b0049008ec05dc023b0417008ec14bc023b0711008ec1a2c023b07ab008ec1034023b091b008ec13d4023b09b1008ec0514023b0907008ec1edc0f31011b82758046e0036011b81fd8046e09ce011b83ef8046e09de011b81ff8046e0f8e011b808c8046e023a011b808d80a5e0a36029784d880a5e0756029783cc80a5e09ea0297820580a5e0f2a0297809d80a5e00e208be810ac0274042b04ef010ac13ac042b00d3010ac1f7c042b0579010ac1f84042b051b010ac13d4042b0119010ac06ac042b0221010ac088c042b041703b24071601f201c5804e8071607c601c582778071609d601c5806980716032201c58273807160fbe01c583e38071605fe01c5815f8071610be01c5840280716060601c5814c80716023201c5828080716099a01c5827a80716139a01c582688071609aa01c5826c8071609ba01c582bc8071613a201c5803f8273a03230627014b403e609de00f98275803e601a600f98273803e60fbe00f981a7803e6058e00f98174803e60f0e00f9800d803e607ae00f98268803e60eca00f9826a803e6009600f98024803e609b200f983db803e611ba04dc801fc13bc007f04eb001fc034c007f096b001fc139c007f07df001fc176c007f04df001fc136c007f04d7001fc134c007f04cf001fc0ffc007f07c7001fc21a4007f0323001fc0b94007f029f001fc26bc007f0325001fc0c1c007f029d001fc0c84007f03fd001fc231c007f07cd001fc0c2c007f04cd001fc0f8c007f009d001fc1344007f04d5001fc1364007f04dd001fc2784007f003b001fc019c007f007f001fc05cc007f09db001fc2624007f08cf001fc1d5c007f0603001fc277c0a91003984b5800e600b200398273800e60fbe003982ed800e609be0039826d800e609de003981ff800e604ca00398148800e609e200398276800e603ca003984d9800e608b2003983e3800e60b5600398275800e6056e003981d1800e6074e003983c1800e6073e00398423800e60ce600398291800e6118e0039827a800e601a60039826c800e6042a00398268800e606960039826e800e6099a003981fd800e607c60039804e800e60af20039801f800e605ba003984b0800e611c2003980dd800e6100a0039843b800e6005a003980e2800e601f200398110800e604fa0039809f800e602660039848f800e6081600398136800e604460039820b800e60f6200398352800e60496003982d8800e60d3a00398143800e60fb200398223800e6010a003984ea800e60b2a00398356800e612b200398131800e604920039801c806460b9e0191831f806460ace019180df806460322044f81448113e0c6a065a8223c092c088f01330223c13ac088f03fb0223c1d2c088f07a90223c1c14088f09590223c0914088f03b90223c18ec088f044102644105e02ee04168111c13ac044703fb0111c13bc044700d30111c13b4044700a90111c0294044700230111c1d2c0447076b0111c05e40f390221804e8088607c60221827580886028a022180ed8088602f20756807cc1e0c01f304d9007cc137401f30579007cc0d2c01f3009d007cc0f8c01f304ef007cc13ac01f300d3007cc139c01f303a3007cc13d401f307c7007cc0adc01f30847007cc1f7c01f3084d007cc047c01f3040b007cc0e4c01f3080d007cc080401f307a5007cc010c01f101c580dd8071609de01c582758071601a601c581ff80716027601c580388071602ce0938807cc13bc01f3002d007cc027401f304eb007cc263c01f3004b007cc01a401f30081007cc26740389003f84d9800fe0f06003f826c800fe09ba003f82bc800fe12d6003f81cf800fe056e003f8463800fe0696003f804e800fe07c6003f8273800fe0fbe003f82ed800fe09be003f826d800fe0a46003f8268800fe099a003f81d1800fe09ea003f83e3800fe108e003f81d3800fe09de003f81ff800fe09d6003f80ec800fe0036003f83d2800fe007e00f980ed803e601f20221809f80886100a0221802680886005a022182dd80886001208c2807cc105401f3027d007cc26cc01f30783007cc136401f304dd007cc15e401f304e3007cc25ac01f302b7007cc231c01f3034b007cc027401f303e3007cc13ac01f303fb007cc139c01f303a3007cc13d401f307c7007cc211c01f307df007cc176c01f304ef007cc0ffc01f304f1007cc13b401f301e5007cc06e401f30937007cc140c01f30141007cc247c01f300f90110c03cc044303830110c0e4c044308350110c069c044304a90110c143c044301c70110c173c0443025f0110c07440443074b0110c0214044306ad0110c0924044308cb0110c0884107901db82778076e07fe01db80a28076e0bba01db80bd8180a007f04eb001fc006c007f0783001fc1364007f04dd001fc15e4007f03fb001fc139c007f07df001fc176c007f04df001fc136c007f0523001fc1344007f04cd001fc0e8c007f04f5001fc1f1c007f02b7001fc211c007f039f001fc0e9c007f04ef001fc0ffc007f084d001fc047c007f0393001fc00fc03b7080500edc013403b7040b00edc177403b7013b00edc01c4117d003f83ef800fe09ba003f8426800fe07b6003f813c800fe09d6003f800d800fe07c6003f81fd800fe09de003f8069800fe0bb6003f81ff800fe0b56003f8278800fe08be003f80dc800fe0f92003f8281800fe0282003f801f8076e101a01db813e8076e026601db82158076e01ae053c801fc0274007f03e3001fc0ffc007f0071001fc059c007f0589001fc00fc1189) (ReplayFast.packedGroup 3 0xf98275803e604a200f980d7803e60ec600f98235803e6024e00f9811c803e6104200f9807d803e606b200f980f6803e6042e0830802cc1df400b304b50490400fe0f26003f8269800fe049a003f8409800fe1242003f82938267a00730291001cc13c4007304ed001cc0794007309b3001cc25ac00730459001cc13bc007304eb001cc016400730039001fc116c007f087f001fc2394007f01cb001fc185c007f01e9001fc096c007f01b5001fc00fc01f303ad007cc263401f302e3007cc0c1401f30327007cc186c01f3081d007cc006c01f303d7007cc00b401f300d1007cc241c01f30799007cc1edc01f3004b03d9400fe12d6003f80c8800fe118e003f8277800fe09d6003f8069800fe007e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x523008dc136c023704df008dc0f5c0237035d008dc13bc02370401008dc095c023704eb008dc0fec023704f1008dc13b402370279008dc1f3c0237062b008dc045c02370103008dc043c0237035b008dc03e4023705cd008dc0954023701b3008dc1a1c0237046b008dc00ec02370849008dc1a3c0237000701ab403e6020600f98278803e609da) (ReplayFast.packedGroup 0 0x2370789008dc13440237))))
def a3 : List (Nat × Nat) := [(28,0x1c408083f81f20f207802bc12202d), (31,0x3880f2078030015e09102000b003c01c), (44,0x5fa0e203c81e00af0540244058028), (124,0xe203f41e40de06a033c1800ac04f825c12408003881840aa040016008003a019), (141,0x1c407e83e41e40e006002f815809f04c024810007f038817c08002c014808003a019), (200,0x3880fc04c024c0f8020), (237,0x3a01bb438808003f81c40cc06402f00c005a024), (272,0xe806ed0e202000fe071032017805a029), (273,0x1c08d5e1c403f81c40ca05401800a403e017), (523,0x38811f057824410007f038819405a029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c70014c13bc005304eb0014c00e40053002900e5c116c0397087f00e5c2394039701cb011ec185c047b023f011ec16bc047b01e9011ec1f7c047b025b011ec06d4047b0191011ec231c047b0921011ec2094047b0789011ec0c3c047b036b011ec0cec047b0367011ec0b2c047b02ed011ec1344047b00d1011ec006c047b0401011ec1354047b0765011ec1364047b004b011ec0124047b0977026e400a60072002984d9800a612d600298014808f606c6023d815b82482005300390014c26cc0053011b0014c2484005303650014c26cc005300390014c046c005309210014c1e24005304d10014c148c005304db0014c137c005305db0014c0a940053032d0014c1f1c005307930014c134c005305270014c1474005304cb0014c1404005303610014c13cc0053035f0014c08f40053035d0014c13ac005300cb0014c0164005303fb0014c0a44005304ed0014c1164005304ef0014c034c0053003f0014c0964005300290163c0bac058f004f0163c0854058f02c90163c0a64058f029f0163c09f4058f03e70163c04cc058f01510163c05dc058f01790163c1d94058f08730163c0944058f00a90163c0294058f07d10163c1ebc058f06b90163c09d4058f024f0163c0914058f07f10321405461366015181b08054609e6015183c48054609a2015182918054609b60151826f805460bb60151814c80546009e0151827780546005a015182758054607f601518163805460fa20151816980542058f01190163c13bc058f04eb0163c034c058f04f10163c13b4058f01e50163c26cc058f07c70163c16ac058f00230163c1db4058f01650163c02c4058f012b0163c02ac058f06a90163c1c3c058f025f0163c0a1c058f035b0163c069c058f05cf0163c071c058f047d0163c20d4058f03570163c03f4058f00ff035e40a7e009e029f827780a7e005a029f820080a7e0232029f812c80a7e09d6029f806980a7e0bb6029f827680a7e107e029f81a080a7e02ee029f83b280a7e10e6029f82dc80a7e0152029f801080a7e0fa2029f80b480a7e0f5e029f82b480a7e07ba029f81e5817220533004f014cc13bc05330401014cc0464053304eb014cc0fec053305c5014cc0c4c05330175014cc0f9c0681021580278085609de02158016808560232021582758085601a60215830d808560dc60215802580852005302910014c00e40053023d0014c26cc0053011b0014c00fc005309210014c0d74005301190014c0964005304ef0014c13ac005300d30014c1e24005304d10014c148c005304db0014c137c005305db0014c0a940053032d0014c1f1c005307930014c134c005305270014c1474005304cb0014c1404005303610014c13cc0053035f0014c032c005300590014c0fec005304f10014c1184005304830014c13b4005301e50014c1164005308e10014c0b24005300510014c26e4005303410014c09f4005303e70014c04cc005300b90014c0a74005308fb0014c1b8c005300490014c04ac00530029014cc25fc05330267014cc05a40533079d014cc1a9c053300a7014cc0a1c05330147014cc054c053306b9014cc0d6c053306bd014cc001c053301a7014cc09cc05330357014cc174405330855014cc071c08f900298275800a6059200298028800a6023200298277800a601a600298371800a60256002983c4800a609a200298291800a609b60029826f800a611f6002981fd800a606c200298279800a60bb600298152800a6065a002983e3800a60f2600298269800a60a4e0029828e800a6099600298280800a604b2002984dc800a60682002981f3800a6017200298099800a604fa00298276800a608b2002982f6800a60532002983a5800a60f5200298127800a6014e0029801480a7e0d7a029f835d80a7e08ae029f83ce80a7e01f6029f813b80a7e0dde029f821d80a7e0fa2029f83cb80a7e123a0358814ec13bc053b04eb014ec034c053b04f1014ec0304053b0035014ec16f40fa10299827580a6607f60299827780a6601a60299808c80a6607ce0299805c80a6600a20299827680a6611f60299848380a660e96029983e880a66014e079c805cc0144017305ab005cc13c4017304ef005cc13ac017303db005cc1ed40173042b005cc01240173052d005cc02e40dc5011b82788046e08c2011b82768046e03ca011b81538046e0c0205fa801fc26cc007f003f008dc095c023704ef008dc13ac023700d3008dc1e4c023704d3008dc032c02370059008dc13c4023704ed008dc079402370921008dc0d7402370925008dc149c02370789008dc0d7c02370361008dc0c3402370961008dc1344023704f3008dc237c023703d7008dc148c023704db008dc137c023705db008dc046c0533011d014cc071405330341014cc08540533003b014cc04a405330297014cc1b6c053307d1014cc05a40533010b014cc1a9c053301530250408560f1202158268808560a460215826d8085609be021580e28085604ae021582778085609d6021580698085609e2021583db80856042a029983e880a6601820624814bc0f5c052f0257014bc13bc052f04eb014bc034c052f03fb014bc13b4052f003b014bc01a4052f06db014bc1d2c052f07d1014bc029c0f5d021581b08085609e6021583c48085609a2021582918085609b60215826f808560bb6021580e28085606820215813e8085607ae021582778085608020215812b8085609d602158069808560906021583e38085609e202158276808560f6e02158343808560e8e021583e88085604ee021581ac808560202021580b28085611c6021584d3808560dca0215807e8085608fa021581ad80856106a035680e2c0f5c038b025700e2c13bc038b04eb00e2c05d4038b017300e2c1edc038b06db03e84051607ae0145812b8051609de014582758051601a6014582768051601520145800f805160f5e07d0808ec0f5c023b0257008ec13bc023b04eb008ec034c023b04f1008ec13b4023b0103008ec043c023b06bb008ec16cc023b0127008ec02a40ec5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2cb827880b2e09de02cb827580b2e0c7202cb831b80b2e03aa02cb80ef80b2e0cba02cb8236812f2047b04ed011ec1164047b04eb011ec08f4059702c70165c07540eb502c7833e80b1e0cba02c782388194a047b04f1011ec13b4047b0639011ec18dc047b01af011ec06cc08d501cb804e8072e07c601cb82758072e07f601cb82778072e13da01cb80408072e00fe01cb80428072e13b601cb8467826a20147097b0051c26cc014704ed0051c1164014700290051c1bec014700a300e5c041c039708df018c400e60196003984d9800e609da0039822c800e600520039837d800e6068e003981a2800e6030e01068014c13c4005304ed0014c0794005309b30014c25ac005304590014c0a340053) (ReplayFast.packedGroup 2 0xb860af202e1828d80b86013a02e181f180b8609de02e1827580b8601a602e1830980b8605c202e983fa80ba602d202e9836880ba602c602e982cb80ba6027602e9803880ba6006205888170c13bc05c304eb0170c034c05c3001f0170c059405c307a50170c1b4405c3016702cb40b2e090602cb827680b2e08b2))))
def a4 : List (Nat × Nat) := [(20,0xe204041fc0f907903c015e091), (28,0xe203f81fa0f907903c01c00af04881fc05a028), (31,0x3880fd07c83c81e00e006002bc12409104001fc05801e), (81,0xe203f81fa0f907903c015e092048820005a01e), (92,0x38806503081780aa03e01c009003e019), (141,0xe203f41f20c0057824c08002c), (142,0x3880e004001fc0c205e02a808003a019), (162,0xd621c404001fc0c20540100074032017), (168,0x38817e07c83c81c80c005782b012208003f81c40c202c014809003e01d), (226,0x35887102fe06102a008003a019), (229,0xeac7032bf15503880a804901fc0e202d014808003a019), (266,0xe203f41f20f206002bc15808003f81c40c2040016007c03a019), (286,0x1c408003e41e80f2070035017c0a004f826012408e), (331,0xd621c408e82000fe07103281840a8030014808003a019), (332,0x1d58e061c404001fc0e206102a80a403e01d), (334,0x6b10e205f81fc08003f815003e01b), (335,0x756358955038809c04001fc0e2064030815003e01d), (355,0x10007c83d81e80e006f8350170098), (357,0x38810007e83e41bc0d505f028013e08e), (368,0x1d58d5e1c407002a00fe07103201800bc05401680a403a019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d5016ac1ab405ab087b0358405ae07c6016b804e805ae030e016b816d805ae0f4a016b81ef805ae0f06016b826c805ae09ba016b82bc805ae0a36016b8277805ae09d6016b8069805ae05aa016b82cb805ae02d601dc816dc0f7c05b7009d016dc0f8c05b704eb016dc0fec05b704ef016dc0ffc05b705ab016dc13b405b700a9016dc029405b702d5016dc04cc05b7042b02b340b560f0602d5826c80b5609ba02d582bc80b560a3602d581f180b5609de02d5827580b5601a602d581ff80b5609e202d5816d80b560c2602d5836880b56051e02d5837c80b56097a02d581c380b5604ee02d5800881b02023f09b3008fc061c023f0397008fc13cc023f0783008fc1364023f04dd008fc15e4023f051b008fc0274023f03e3008fc13bc023f04eb008fc034c023f04ed008fc1164023f07c7008fc16ac023f011f016ac05b405ab016f016ac010c05ab038f016ac1e9405ab01a7016ac077405ab0597016ac09f405ab013f016ac04cc05ab0839016ac12a405ab0919016ac25640ae501dd809d8077600e2058880c9c26cc032704ed00c9c1164032706fb00c9c2384032702f500c9c0ab40327033100c9c1f1c0327085b00c9c137c032704db00c9c148c032704d100c9c13340327051d00c9c132c0327050100c9c0e5c032704f300c9c1e0c032704d900c9c13740327057900c9c146c0327078500c9c25ac0327028d00c9c13ac032702f100c9c0774032702d500c9c1fd40327027500c9c1fc40327065d00c9c07540327023500c9c14640327044300c9c218c03270193032140b56013a02d5812c80b5607c602d5827780b5607fe02d5827880b5609d602d5801180b5610e602d5845780b560f4a02d5804180b56017e02d580b380b560b2a059680eec027403bb03e300eec13ac03bb03fb00eec13bc03bb00d300eec0ffc03bb05ab00eec101403bb03df00eec0b5403bb013300eec10ac03bb053100eec14bc03bb097102b34072e136601cb82768072e08b201cb837d8072e12f601cb842d8072e09be01cb826d8072e0a4601cb82688072e099a01cb81cb8072e09e601cb83c18072e09b201cb826e8072e0af201cb828d8072e076601cb804e8072e07c601cb82758072e07f601cb80658072e090601cb82778072e07fe01cb82788072e03ca01cb83e38072e0bda01cb800d8072e0f4a01cb80e580776009a01dd8402807760ede01dd80ef8077608d601dd811a807760cfa01dd832f807760cba01dd81bf80776050201dd823980776000e01dd80eb807760d6201dd80df80776010a01dd8286807760c6a01dd83018077608f604fe80e5c13ac0397001b00e5c26cc039704ed00e5c1164039706fb00e5c25ec039702ad00e5c0cc4039707c700e5c216c039704df00e5c136c0397052300e5c1344039704cd00e5c1474039704cb00e5c14040397039700e5c13cc0397078300e5c1364039704dd00e5c15e40397051b00e5c0274039703e300e5c0fec0397048300e5c13c4039701cb00eec201403bb076f00eec077405c301df0170c141405c3046b0170c1dec05c302350170c1e6c05c3067d0170c197405c300490170c01ac05c3037f0170c09cc112501df82788077e08c201df82778077e043a01df837f8077e03be04bc80eec116403bb026f00eec0f6c03bb046b00eec08d403bb067d00eec197c03bb037f00eec0a0403bb000700eec1b7c03bb006703584028e12f600a3801c8028e07c600a382758028e07f600a382778028e01a600a380658028e090600a381ff8028e136600a382768028e08b200a380148028e0df600a383c18028e09b200a3826e8028e12d600a381468028e0f8e00a382d58028e014601dd817080776073a01dd84d180776066601dd84208077610e201dd81ca80776063201dd826f807760c1a01dd809080776112e01dd846f80776034601dd826d8077605ee01dd816c80776124e01dd81eb8077613c601dd8133807760cee01dd828e80776099601dd81748077605fe01dd83b58077603ba02ed800f80bb602ca02ed836d80bb605da030184ed80c06015a0301829680c0612360301805580c0608460301802b80c060b920301800681c7205ff02f7017fc0f5c05ff04eb017fc0fec05ff04ef017fc034c05ff04f1017fc13b405ff01e5017fc116405ff0031017fc05a405ff07b7017fc00ec05ff00c5017fc245405ff04bb017fc074c05ff0263032340bb609d602ed81fd80bb609de02ed806980bb60b5602ed827880bb6003e02ed80b280bb60db602ed805680bb602e602ed829680bb6031602ed805580bb60a9e02ed812f80bb602ce02ed826280bb6050e04908174c0bdc05d303d70174c0f8c05d304eb0174c0fec05d304830174c13bc05d303ff0174c1e0c05d304d90174c137405d304ed0174c116405d305ab0174c101405d3010f0174c077405d309db0174c25dc05d306850174c246c05d300670174c02b405d3000d0174c262c05d305c90174c015c05d300ab0174c1ae405d3028b0174c0a040cbd01dd81eb8077607c601dd82758077607f601dd82788077608c201dd82418077609de01dd81ff807760f0601dd826c8077609ba01dd82768077603ca01dd822c80776007601dd804080776122a01dd83bb8077603a601dd848d807760c8e01dd803780776001201dd80ee80ba60d6602e981428195205c300a30170c25ec05c300390170c032c05c304830170c26cc05c304ed0170c116405c300290170c1bec05c307830170c136405c304dd0170c15e405c304f10170c079405c307c70170c13bc05c301870170c0cc405c3051b0170c0ab405c303970170c216c05c303170170c13cc05c304df0170c225c05c308df0170c068c05c304db0170c0bd405c302d70170c148c05c304d10170c133405c3051d0170c132c05c305010170c072c05c3025b0170c08f405c304630170c119405c3026f0170c0b2c05c302790170c171c05c302e10174c09f405d304a90174c20e405d3067d0174c197c05d3065d0174c18d405d3046d0174c06fc05d304bd0174c07740b9d) (ReplayFast.packedGroup 3 0x193008fc047c02d7016b00d4c0b6c035302d500d4c09f4035302e100d4c06a405d301d30174c06fc05d3067d0174c18d40cbd02e1824180b8609da02e1822c80b860f8e02e1827880b86046e02e1811c80b8608fa02e183f880b860466065c80d4c11840353048300d4c1954035306f900d4c18bc035301c700d4c174c0353048100d4c06a40b9d02d582bc80b560a3602d5804e80b5607c602d5830980b560b2e02d5816a81e9205b7016700ee40b5609de02d5827580b5601a602d5827680b56015202d5801180b560f3a07f480b5c027402d703e300b5c13ac02d703fb00b5c13bc02d703ff00b5c16ac02d703df00b5c05ac05ab013f016ac04cc05ab042b016ac14dc05ab0533016ac159c05ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b30083c13b4020f04590083c00a4020f06fb0083c1e0c020f04d90083c1374020f04f10083c0794020f07c70083c041c023f009d008fc061c023f0331008fc0ab4023f0397008fc216c023f04f3008fc137c023f04db008fc148c023f04d1008fc1334023f051d008fc132c023f0501008fc072c023f02d7008fc2384023f02f5008fc00b4023f) (ReplayFast.packedGroup 1 0x20f00a30083c25ec020f00390083c0f8c020f04ef0083c13ac020f00d30083c032c020f04830083c0994020f))))
def a5 : List (Nat × Nat) := [(81,0xe203f81fa0f907903c015e09204881fc05a01e), (131,0xe203f81fa0f907903c015e09204881fc0e202d), (238,0x7a03881ac07c03b01800b404801a), (239,0x7102000fd07c835413a091), (365,0x7f03881ac07c03b01800b404801a), (368,0x1c408003f41f60f90790390132092)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a30064c06dc019308a10064c0764019301fd0064c254c019305030064c053c019304850064c0834019303930064c0504019300110064c18f4019300f30064c1ab4019302810064c057c0d3d00a384d98028e09da00a3822c8028e0df600a384b58028e09ce00a383ef8028e0bb600a3826f8028e09b600a382918028e09a200a382668028e056e00a384638028e069600a3804e8028e09d600a381fd8028e074600a3827a8028e0f8e00a384238028e09de00a381ff8028e0f0600a3826c8028e09ba00a382bc8028e09e200a380f28028e0bda00a380c38028e00ee00a3808c8028e044200a3813e8028e027e00a3848f8028e04da00a3807a8028e01f600a3807e8028e072600a382818028e070600a380d38028e107200a382548028e106a00a3833e8028e08fa00a384228028e08a200a382428028e038e00a380f78028e03f200a3823a8028e0bbe00a3823b8028e08f201e0801cc0994007309b3001cc13b400730459001cc00a4007306fb001cc1e0c007304d9001cc1374007304f1001cc0794007304ef001cc13ac00730483001cc1184007300cb001cc00e4014705e10051c1874014705e70051c0ad4014708330051c0acc014704b50051c178c0147025d0051c12dc014706e90051c034c014704f30051c0ecc0147027d0051c12e40147028f0051c162c014706130051c197c0147028b0361400e6019600398277800e607fe003984d9800e609da0039822c800e600520039837d800e60f060039826c800e609ba003982bc800e60f8e00398278800e612f60039801c8028e057200a381d28028e066e00a381d08028e069a00a382748028e073600a383ee8028e09ea00a383ef8028e0bb600a3826f8028e09b600a382918028e09a200a382668028e0a3a00a382658028e0a0200a3803b8028e014600c9844e80326005a00c9802780326035600c983de80326068600c9813e80326082600c9809f8032601920107816f8041e05c20107837c8041e097a010781c68041e04ee08c08064c013c019304ef0064c13ac019300d10064c15e4019303d70064c2364139d00a382778028e09d600a384d98028e09da00a3822c8028e0df600a383c18028e09b200a3826e8028e069a00a384bd8028e073600a382748028e0fbe00a382ed8028e09be00a3826d8028e0a4600a382688028e099a00a3815c8028e066e00a383e38028e0a3a00a382658028e0a0200a3803b8028e01a200a3812c8028e07c600a381fd8028e074a00a3827a8028e090600a381ff8028e09e200a384708028e0ede00a380ef8028e105e00a382ef8028e003600a380288028e13a200a3811a8028e009200a380338028e00fe00a3833e8028e0cbe00a384678028e11a200a381c28028e050200a383a98172200ef03e3003bc13ac00ef03fb003bc13bc00ef03ff003bc093400ef0961003bc23a400ef099f003bc014c00ef09e1003bc00ec00ef0067003bc01fc00ef09db003bc233c00ef098902e4400e612f600398241800e609de003981ff800e6136600398276800e608b200398014800e60df6003983c1800e609b20039826e800e60af200398278800e603ca003983e3800e609d600398069800e60072007781fd801de07c600778051801de020e00778420801de10e2007781ca801de0c1a0077808f801de05ee00778016801de009e0077803b8032605b200c980c980326019201cb81338072e035201cb83b28072e009601cb80588072e018e01cb80c58072e134a01cb82ee8072e04fa01cb81708072e0df201cb825e8072e071201cb813b8072e0022069080d4c013c035304ef00d4c00b4035304eb00d4c034c035303ff00d4c26cc035304ed00d4c1164035306fb00d4c1e0c035304d900d4c1374035304f100d4c0794035307c700d4c008c0353002100d4c1dac0353027500d4c05a40353010b00d4c1fc4035308a500d4c1974035305c900d4c16fc035301d300d4c1c04035304ab00d4c191c035300c500d4c098c097500c980278032609de00c980168032609d600c9806980326019201a98025806a600d601a98041806a6016201a980d48072e0e02022a8064c013c019304ef0064c00b4019302590064c0f8c019304eb0064c0fec019300d30064c0ffc019307830064c1364019304dd0064c13b4019304590064c1d94019308730064c0294019300210064c1dac0193016b0064c05a4019300690064c032403970879025d406a6056201a981ce806a607c601a98275806a607f601a98277806a601a601a981ff806a609da01a9822c806a6009601a98035806a6010601a98063806a60e0201a980b5806a613aa01a984d2817f2032709b300c9c13b40327045900c9c1bec0327039500c9c0bdc0327004f00c9c13bc0327002d00c9c04640327025900c9c0f8c032704eb00c9c0fec032700d300c9c120c032703ff00c9c13c4032701e500c9c16ac032705c500c9c0f7c0327010f00c9c012c0327006900c9c0204032700c500c9c04a40327017500c9c14ac0327076500c9c16e40327040900c9c02a4032700a500c9c092c0327049300c9c09b40327016b00c9c099c0327055500c9c09240327019300d4c1244035304bb00d4c0a1c0353026302e84064e09e2019382308064e09de019381ff8064e051e0193805f8064e0caa0193814281aca02d7028d00b5c1adc02d7073900b5c0a0402d7049d031e401de05ee00778027801de09de00778016801de023200778438801de0c1a00778275801de01a6007781ff801de0f060077826c801de09ba007784f1801de0b76007781eb801de0c360077803b805ae120e016b83b5805ae02d20842808fc26cc023f04ed008fc1164023f06fb008fc21c4023f060d008fc25ec023f0395008fc13ac023f03fb008fc120c023f0783008fc1364023f04dd008fc17b4023f04f1008fc2384023f076f008fc077c023f02d9008fc177c023f0051008fc08d4023f067d008fc197c023f065d008fc0e04023f0281008fc09cc023f0473008fc001c023f01d7008fc1d24023f025f008fc019c0d71) (ReplayFast.packedGroup 3 0x10781f18041e09d6010781fd8041e09de010781ff8041e0b56010781ed8041e01ea010784068041e026600d6807ac13ac01eb001b007ac027401eb03e3007ac0fec01eb04ef007ac034c01eb03ff007ac13b401eb0459007ac16ac01eb0167007ac180c01eb0919007ac246c125d00d7813e8035e07b600d782158035e01ae053c8064c26cc019304ed0064c1164019306fb0064c1e0c019304d90064c1374019305790064c25ac019304e70064c1f7c019300a30064c146c019305db0064c137c019304db0064c148c019304d10064c1334019302b70064c231c0193034b0064c0274019303e30064c13bc019303ff0064c13c4019301e50064c09340193031d0064c2584019308e90064c267c0193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x583e380016108e000581ff8001609e20005805f8001602d20005835a800160ece0005804180016010a0005845480016119600058352800160f520005845580016032e000580028053e0aae0392807ac13c401eb045f007ac027401eb03e3007ac13bc01eb04eb007ac034c01eb0167007ac077401eb00f500a7c0954029f0035045e4041e0282) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5837d800160f060005826c8001609ba000584268001609d60005815b8001611c20005816e800160036000580dc80016013a000581f18001607f6000582778001601a6) (ReplayFast.packedGroup 0 0x584b58001609ce000583ef800161366000582768001608b2))))))
def a6 : List (Nat × Nat) := [(2,0x38810007e03e41e40e104e82440fe07b03881b00ca05401680a403e01a), (28,0x1c407f03f41f20f207802bc12202d), (59,0xe046af2e815503880f9079024812206101800b405201e), (81,0x7102000fc07c83c815e09103f81c40c202d), (100,0x7102000fc07c83c815e09103f81c405a01e), (107,0xd8068032815409a03c01c00c8048019), (122,0x1c08d5e5540e204001f20f2070828013a09203f81c40d806b01680a403e019), (131,0x1da8d5e5540e204001f207f03881980aa04d01680a403e019), (143,0x38810007e83e41e40f005f027412409103800a404801f), (181,0x4a02000f907a03c01800b804c81c008003801800a404c024), (212,0x1c08aa81c408003e41e80f205802bc13209204881fc0c2054016807c03a017)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb80f08032e047200cb811d8032e08d600cb811a8032e035e00cb80eb8032e0b4600cb8113819a2019309b30064c2274019304db0064c137c019305db0064c0be4019304f30064c13b4019304f10064c079c019301490064c13bc019304eb0064c034c019302510064c02a4019300a50064c125c0193017d0064c0584019303410064c25cc0193070f0064c261c019302790064c18ac019302f30064c1e44019308490064c06940193046b0064c06cc0c9500298277800a609d600298069800a612f6002984d9800a60f2600298269800a6099e002981ff800a6090600298002800a6049a002983e3800a60b5600298276800a604ae0029844b800a611d2002984d0800a606220029818b800a60636002983fc800a6099a002981fe800a6029200298036800a6013200298279800a609a200298291800a609b60029826f800a6005200c9801f8032600b200c98051803260b0200c980bd8032602be00c9804a803260b2600c9824b803260a6e00c980538032607b600c983e781aa2014704ef0051c13ac014700d30051c0ffc014709630051c180c0147007f0051c05ec0147015f0051c27a4138d003f8277800fe00da003f8275800fe01a6003f81ff800fe09e2003f8230800fe09da003f8054800fe014a003f824b800fe02fa003f804a800fe0d86003f835a800fe0bf2003f8147800fe050a003f818a800fe043e06568014c136c005304df0014c176c005304e50014c26cc005303110014c0264005304ef0014c01b4005301490014c0c24005304eb0014c034c005302650014c13b4005304590014c0974005303eb0014c00a4007f07cf001fc0d04007f017d001fc2524007f0497001fc089c007f025f02d2400a609da0029822c800a609e200298230800a60bda00298241800a604ba0029822b800a6088a002981f4800a607d6002981fc800a607ee0029826d800a609be0029804c800a609de00298036800a6029200298275800a607fa002984d9800a6061200298069800a607fe00298146800a6080a00298081800a6007200298014800fe04b6003f801f8028e00b200a384b18028e027600a380b38028e0b2200a3812a8028e010a00a3818a8028e01f600a380868028e0d3200a380af8028e0e5600a383938028e01d206448042c0674010b021f02e14016609de005982758016601a60059840580166016a0582801fc136c007f04df001fc0264007f04ef001fc01b4007f0149001fc13ac007f00d3001fc13b4007f00a5001fc0074007f0497001fc1324007f017d001fc0584007f01bd001fc0624007f09e9001fc1d14007f098703c8400a609d6002981fe800a60052068c801cc0264007304ef001cc13ac007300d3001cc023400730173001cc1f5413850029826d800a609be002982ed800a6013200298277800a600da002980a4800a609d600298069800a609da00298128800a6015200298052800a6003a00298372800a6092e00298479800a60992002983c7800a602fa002980b0800a6138e002980de800a60312002980d0800a60da6002984c381e42000b09b30002c25ac000b04ed0002c1164000b00290002c1bec000b0005001cc00e4007f0363001fc0adc124100398002800e6136600398276800e608b200398014800e60df6003983c9800e609a6003983e3800e609e200398065800e602360039802c800e61242003984bd800e606ba003981b2800e60f12003981af800e606c200398196800e6054a00398293800e6030e0039801f800e609a200398279800e60a3a0039808c800e60a4600398265800e609b600398280800e609be003982ed800e600720085817580216042a008580278021605320085816480216053e0085813e8021607ce008581708021602a20085837c8021603060085837080d62007309b3001cc13b400730459001cc1bec0073011b001cc248400730789001cc134400730523001cc136c007304df001cc176c007302a5001cc0cb4007307c7001cc1e4c007304d3001cc149c0073051d001cc132c00730501001cc25ec0073035d001cc0d7c00730187001cc00fc00730119001cc096400730361001cc13cc007300cb001cc120c007304f1001cc0794007305ed001cc23840073076f001cc077c007302c9001cc11ac00730051001cc26e400730235001cc0d040073067d001cc197c0073065d001cc09f400730635001cc11cc007301bf00eb400161366000582768001608b200058014800160df6000583c18001609b20005826e800160af2000584b5800160f8e000582778001609d6000581ff8001600720005827380016056e000581d380016073e00058423800160fbe00058463800160bb6000581a58001607f6000581f180016013a00058051800160a360005806480016000a0085817d8021601da0085816e80216114e0085810880216037600858281802160fda008580a080216002200858140802160d5a00858042803d60d6200f58122803d60c8200f5831d803d603aa00f5822a8197201db04ef0076c027401db03e30076c13ac01db00d30076c00b401db02db0076c0fec01db03ff0076c006c01db004d0076c1e9401db080d0076c04fc01db08c30076c01bc117d00058064800161366000582768001608b20005837d800160f060005826c8001609ba000582bc8001612d600058273800160fbe00058051800160a360005815b80016118e000581a580016013a000581f18001609d6000581fd800160bb6000582708001609de00058069800160f8e000584238001607fe000584708001603720005849b8001605ba00058281800160036000580a0800160f4a0005808380016109a0005807a80016101a0005809980016000a00ed848c803b6032600ed848d803b602ca00ed80a7803b60d6200ed83b5803b6051200ed8042803b6006a00ed8394803b60d5a00ed80768065e01d207248002c13c4000b04ef0002c030400090193804e8064e07c60193848c8064e0da20193848d8064e02f206b080a7c0a2c029f016500a7c2054029f065d00a7c081c0a31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xed826f803b612c600ed82c8803b6006200ed801c803b6120600ed80be8271a01d303e90074c0fac01d3025d0074c13ac01d303fd0074c094c01d302910074c13bc01d300d30074c26cc01d307930074c134c01d304cf0074c0ffc01d302650074c1f1c01d304ed0074c0bbc01d308290074c227401d302e70074c0be401d301490074c01b401d304db0074c13cc01d304df0074c176c01d300c90074c016401d309630074c0a0c01d3013b0074c059c01d305910074c095401d300cb0074c18ac01d303410074c05f401d307230074c125c01d303cf0074c016c0b9100cb82768032e09e200cb80f38032e08b200cb82308032e0bda00cb82418032e08ae00cb83758032e085e00cb821e8032e0de2) (ReplayFast.packedGroup 2 0x3b600a600ed81f5803b607ee00ed8275803b607fa00ed8129803b609de00ed8069803b607fe00ed8146803b609e200ed8276803b6067a00ed8184803b60f0e00ed81a4803b6136a00ed80a4803b600da00ed80f3803b609a200ed8279803b60c5a00ed84df803b609b6))))
def a7 : List (Nat × Nat) := [(2,0x7101fc0f907903c015e091), (20,0xe203f81fa0f907903c018009d049024410007f03880b405001e), (28,0x1d58d621c408c83f810007f03c01c40c806102d00bc05a028), (31,0xe203f41e80c004f027410007f037010006002f016809003c017), (44,0xe201fc0ce03801800bc054016), (66,0x3f419a0bc0500274134091), (81,0x6b10e203f810007f03881980c806101800b4048019), (100,0x7101fc0f9079030013e09c049024410007f03881900c203001780a8038017), (101,0xe204041fa0f907903a81a80ae05602a414809f04e0268130092), (116,0xaa81c408083f81fa0f9079030015c09c04902440fe07103080c005a0280128078038019), (118,0x3880fe07c83c81c00c005702a013809204001fc0e206102000c005a028012807803a019), (167,0x1b68d5e10007c83d01c20b803f81dc0a8037)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98002803a6136600e983e3803a601d201f980ec807e6013201f9803e807e60fde01f981ba807e60f0201f98495807e6062201f98177807e6099601f98279807e60a4601f981eb807e609b601f9826f807e603ca01f98311807e603de01f98083807e600e201f980e9807e6039601f983e7807e6038a01f983e8807e613ee01f98093827c200e307810038c148c00e304db0038c137c00e305db0038c13bc00e3083f0038c165c00e3007100fcc07dc03f307cf00fcc0714068101f78277807de02ce01f78141807de09d601f78081807de023a01f783b1807de04f201f7808b807de024e01f78390807de06de01f78410807de04d601f780d2807de04da01f7807e807de03f601f780fb807e606da01f980f5819c203df04ef00f7c276c03df03d700f7c0ffc03df04eb00f7c051403df098b00f7c043c03df000d03424079609de01e582758079601a601e5801d80796010209f680ecc13ac03b303fd00ecc13bc03b303ff00ecc26cc03b305ab00ecc064c03b303d700ecc06f403b301c700ecc076403cb014900f2c160403cb015f00f2c164c0a6d01d982778076607fe01d980e980766027e01d981eb8076600a601d982758076607fa01d981298076601a601d982768076608b201d98146807660b5601d9827880766067a01d983c0807660a4601d9826d8076609be01d980e5807660b2a01d984ea807660d5a01d9805f80766001a01d982e4807660f9e01d980e2807660da201d9831280766051601d983e8807660f6e01d9843280766007601d9829580766000601d982be807660452036c80e9c0f5c03a7005300e9c13ac03a703fd00e9c16ac03a7010300e9c10ac03a7052d03b14072e07ae01cb80298072e09d601cb81fe8072e0b5601cb82778072e010201cb803f8072e0a6e01cb83118072e0db601cb821581f42038f005300e3c13bc038f04eb00e3c034c038f01bf00e3c0524038f006d00d0406fe07ae01bf8029806fe09d601bf81fe806fe09de01bf81ff806fe0f8e01bf82d5806fe0fde01bf83c0806fe099601bf8291806fe09b601bf826f806fe028a01bf829a806fe085601bf829682702037b019300dec0f5c037b005300dec209c037b04eb00dec0ff4037b04ef00dec034c037b03ff00dec0994037b09b300dec25ac037b028d00dec16ac037b04ed00dec0674037b04df00dec136c037b052300dec1e04037b087500dec0524037b01a100dec0544037b01a300dec069c037b049700dec029c037b005b00dec1ebc037b05c900dec0034037b085900dec21bc037b06db00dec109c0a9901a781eb8069e00a601a782758069e07fa01a782778069e01a601a782d58069e011e01a780468069e02fa01a7829c8069e0c4601a7836d8069e0b0a054c80d1c13bc034703ff00d1c0994034705ab00d1c00240347002f00d1c156410dd01a182778068607fe01a182768068609d601a1805280686003a01a1824b80686011e01a1804a8068613b601a184c481722033b03d700cec014c033b025300cec13bc033b04eb00cec034c033b03ff00cec13c4033b05db00cec2444033b00a300cec20fc033b016300cec27bc033b010700cec09bc033b010300cec043c033b011d00cec0944033b06e500cec09e4033b019700cec01b4033b080b00cec1844033b008f00cec03040d0d019782788065e09da019781888065e06de019780f38065e0b9a0197812a8065e0366019783438065e08d6019780ac8065e1092019784c380db2032704eb00c9c0ff4032704ef00c9c034c032709b300c9c1e4c032704d300c9c133c032703ff00c9c1f1c032705ab00c9c13b4032702ef00c9c20a40327089d00c9c05240327006d00c9c136c032704df00c9c064c032f058100cbc05ec032f015f00cbc0254032f059300cbc125c032f053700cbc029c032f03db00cbc1f3c0d51019384d98064e113a0193826d8064e09be019382778064e00da019382758064e07fa019380518064e019200588074c094c01d302910074c13bc01d303ff0074c13c401d304610074c120c01d309b30074c093401d304ed0074c116401d305ed0074c13ac01d3025d0074c0fdc01d303f90074c0fac01d303e90074c115c01d300e900c9c099c0327009900c9c0cf40327037500c9c1e04032702ef00c9c2324032704f300c9c148c032704e500c9c136c032704df00c9c176c032700db00c9c041c0327051100c9c089c0327086b00c9c19b4032701d300c9c06340327065b00c9c11bc0dd500e98276803a608b200e98278803a608c200e982f6803a6090600e9812e803a608ae00e981f4803a607d600e981fc803a607c200e981fb803a6052200e98277803a609d600e98069803a612f600e984d9803a60f0600e98132803a6049a00e98146803a60f8e00e980748064e00a6019380768064e02360193826f8064e09b6019382918064e09a2019383c08064e10ea019382668064e02920193828e8064e09960193807a8064e03120193801d8064e011a019384ed8064e092e0193802d81722031303f700c4c0974031304eb00c4c0ff4031304ed00c4c11640313068b00c4c1d8c031306df00c4c09140313027300c4c13dc0313022900c4c1d14031301d3032d4054600a6015182758054607fa015182778054607fe0151827680546020601518087805460ec60151845180546011a015180538125a02370053008dc13bc023703ff008dc176c02370911008dc036c02370107008dc0434023707cf008dc07140681010d84888043600a6010d827580436080a010d8081804360ec6010d80b98270a020f00530083c13bc020f04eb0083c034c020f09ef0083c1664020f010303b14036e00a600db82758036e07fa00db81298036e09de00db81ff8036e003a00db80a28036e0b9200db81378036e020600db80878036e001200db84ed8036e0dd600db824c8036e007600db838b8036e087a00db807d8036e01fa00db83478036e080600db806d81b2a01eb04ef007ac01b401eb04ed007ac13ac01eb00a5007ac262c01eb0497007ac023c13b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14900fcc13ac03f303fd00fcc034c03f303ff00fcc120c03f304ed00fcc0fac03f303e900fcc07e4043f0215010fc0164043f0597010fc04ec043f0591010fc00bc043f0037010fc1724043f005b04aa4085607ae021582778085600da021581ff8085609e2021582308085609da0215827580856014a021584c580856092e0215800480856005e021580478085612aa02158360808560ac6021581428085604ee021581478195a03f303eb00fcc026403f304ef00fcc01b403f3014900fcc13ac03f303fd00fcc034c03f304ed00fcc068403f3005900fcc062403f3059700fcc05cc03f308f300fcc029c0bfd00e98148803a6005200e98277803a609d600e98069803a612f600e981ff803a60906) (ReplayFast.packedGroup 2 0x43f0099010fc13bc043f006d010fc0524043f04eb010fc034c043f03ff010fc13b4043f0603010fc05ec043f0095010fc17fc043f00a7024b4085609de021580368085607fe021582768085609d60215805280856042a021f824b8087e012a073a80fcc026403f304ef00fcc01b403f3))))
def a8 : List (Nat × Nat) := [(56,0x1d583880fe07803801800ae04f824410007f03881b00cc064030810005c02d0100074032016), (109,0x1ac4aa81c404e025410007f03a01c40c806101680a003a01900b8050020004), (116,0xaa81c408083f81fa0f907903c018009204881fc0e206101680a003c019), (122,0x57e0e202480dc03e01800bc05a02000e806402e004), (131,0x6b10e2027010007f038819c0c203c00e806402c014), (134,0x358871010007f03c01c40cc064030815406002d0140074032016), (141,0x358955038809c04a82000fe07803a01c40c806101800b405001d00c8050020004), (168,0xaa81c403701840aa03e01800bc05a02a00e806402c014), (196,0x68832e87102300f907a02a40500250100074032016), (201,0x7101fc0f9079030015c09c049024410007f038818406002d0120078038019), (203,0x7101f20f207003781a80c0057027013009604902000e206e03381840b804e02000f006002e010007803a014), (206,0xd621c407f03e41e40e006002b813809204001fc0e2064030810006002d012007803a019), (208,0x2aa07100dc03e01800bc05a02a0100074032017), (209,0x71013803801800b4054024010007402800b), (211,0x1c409783d013808003f81f00f006e03201840a803c0120074032012), (222,0xaa81c407f03e41e80f2070030015c09c049024410007f03881900c2030016809003c019), (223,0x7101800ae04902000fe065030810005c02d0120074032017), (227,0x5540e2030015c09204001fc0e2065030810006002d0120074032017), (229,0xd621c409682700ca06101e009003a019), (233,0x1c403281840aa03c0120074032016), (236,0xaa81c407f03e41e80f2070030015c09c049024410007f038818406002d014009003c019), (242,0xd6257e2aa071023a0fe04e024810007f038818406202d012008003a019), (247,0x6b12bf071023809204001fc0c202d0100074032017), (251,0x7101fc0f0070030015c09f04882000fe07103701b00d606102a810005c02a0100074032016), (252,0x7563819a20cba57e2aa07101fc0fd07c82a412408003f81c405e02d014009403a019), (266,0x57e0e203f41e809203700f806002f0168074032017), (271,0x1c407f02000fe07103580bc05a024)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173040c4064e029a019380a58177201d302910074c25ec01d309b30074c1e4c01d300050074c13bc01d304eb0074c03a40327026100c9c0f8c0327009d00c9c064c033b003f00cec2584033b04cd00cec1344033b052900cec148c033b014900cec087c033b04db00cec1efc033b013700cec137c033b013f00cec1e94033b05db00cec24440b2d0193804e8064e07c6019382778064e09d6019380698064e0f060193826c8064e09ba019382bc8064e0a36019381cb8064e06e2019382798064e0292019380368064e043e019384428064e0f7e019380498064e027e019383ab8165a007f009d001fc0f8c007f097b001fc120c007f09b3001fc25ac007f028d001fc1f1c007f04ef001fc13ac007f003f00c9c095c0327005300c9c064c033b084f00cec0524033b01f900cec1efc033b013f00ce4064e00a60193812b8064e013a019381f18064e09d6019381fd8064e09de019381ff8064e1366019382788064e037a0193809f8064e038e0193845f8064e017a019380378230a007f009d001fc0f8c007f0261001fc26cc007f0793001fc120c007f024d001fc13bc007f04eb001fc267c007f0193001fc1334007f0897001fc1344007f0529001fc148c007f0149001fc136c007f07bf001fc00fc047704df011dc04fc047707a50051403a6052200e984bd803a6136600e983c9803a609a600e98267803a6000a00e98126803a6051a00e983e3803a601d2023b84b0808ee1342023b8484808ee0a4a023b8268808ee0a52023b8291808ee09b6023b826f808ee10b6023b804f808ee00f6023b83fc808ee11be07fe804fc25ec013f04db004fc137c013f085b004fc0264013f04ef004fc01b4013f0149004fc13ac013f00d3004fc0ffc013f05ab004fc13b4013f021f004fc08ec013f0963004fc1604013f017b004fc057c013f0095004fc164c013f0497004fc027c051300a70144c14dc051306a90144c0f7c0f9d023b84bd808ee09b6023b826f808ee10b6023b804c808ee09de023b8036808ee0292023b8275808ee01a6023b81ff808ee09e2023b8230808ee0906023b8276808ee08b2023b80b1808ee1016023b8308808ee02fa023b80b0808ee012a023b8147808ee0d52023b84c3808ee0daa023b82fc808ee0c56023b83c8808ee050a023b83c6808ee0452023b832b808ee042e023b8235808ee046a023b81048196a026f097b009bc136c026f04df009bc216c026f0911009bc176c026f0099009bc13bc026f006d009bc0524026f04eb009bc034c026f03ff009bc13c4026f0461009bc120c026f04ed009bc0944026f00a9009bc0294026f0497009bc05f4026f0161009bc0254026f070f009bc1b0c026f06a9009bc1654026f06d5009bc17e4026f078f009bc0a3c026f0279009bc18ac026f0597009bc0a14026f078d009bc261c026f0657009bc1e44026f0217009bc11ac01c70209041e401ee0132007b8277801ee00da007b80a4801ee09d6007b8069801ee07fe007b8276801ee07de007b81f5801ee07d2007b803d8038e00b200e384b18038e027600e382c88038e006200e380178038e0b9200e3802d8038e092e00e384aa8038e02c200e382d38038e002200e382568038e0d3a00e3834c8038e0ca200e38071804de026e06c6803dc0fac00f703f7003dc244400f705db003dc026400f704ef003dc01b400f70149003dc13ac00f700d3003dc0ffc00f704f1003dc13b400f700a9003dc029400f70497003dc023c00f7017d003dc058400f70341003dc1b0c00f707cf003dc030400f7010f003dc1b0400f70687003dc01ec04770125034c403a6052200e98014803a612f600e98241803a6000a00e984d9803a60f8e00e98074808ee0456023b8198808ee055a023b842d808ee0a02023b826f808ee0996023b826d808ee0a3a023b8291808ee09a204cc8115c1f1c045709b30115c213c045700990115c0524045707fd0115c0f5c045708510115c13ac045703fd0115c1e0c045704ef0115c0ffc0457096b0115c0a34045705ab0115c248c0457010d0115c07e40457019d0115c16040457015f0115c164c0a6d019d83e380676109e019d82758067607fa019d82778067600da019d804c8067600b2019d810f806760292019d83fe8067607ae019d8069806760f06019d826c8067609ba019d80ce808ae09be022b826d808ae0a46022b8268808ae099a022b84cd808ae0fc6022b8280808ae0996022b828e808ae0b1e022b8047808ae011a022b831181ee203f3009900fcc13bc03f3006d00fcc052403f303d700fcc13ac03f303fd00fcc034c03f303ff00fcc16ac03f304f100fcc13b403f303d300fcc02a403f300a500fcc007c03f307af00fcc125c03f3008f00fcc05f403f3009500fcc14e403f3058500fcc1b0c03f3059500fcc153403f300c100fcc043c0d0d010d804c8043609de010d8036804360292010d82758043607fa010d80698043609b2010d826e80436051a010d82768043607c2010d81f58043607d2010d80fc8043600b2010d8086808ae09be022b80c4808ae0076022b8046808ae02e6022b84ed808ae092e022b82c2808ae014e022b802d808ae0bfe07f68086c176c021b09110086c0434045707cf0115c0714068101f981f4807e607c201f98277807e600da01f981eb807e609d601f98069807e607fe01f98278807e609da01f98054807e6014a01f983d7807e6092e01f98047807e602fa01f984ed807e60b0a01f98361807e60b9601f98060807e6021e06868074c13ac01d303fd0074c0a4401d300290074c13bc01d300d30074c25ec01d309b30074c1e0c01d304d90074c137401d305790074c0ffc01d304830074c001401d307c70074c16ac01d300e900fcc0cc403f3051b00fcc0e5c03f3085b00fcc0d1403f3037100fcc0bd403f304f300fcc137c03f3014900fcc01b403f3009900fcc0f5c03f304db00fcc148c03f304d100fcc133403f3051d00fcc132c03f301f90115c0854045700590115c087c045705970115c16040457015f0115c164c0a6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd300dec1364037b04dd00dec15e4037b03ff00dec13c4037b046100dec120c037b04ed00dec1164037b05ed00dec0974037b03eb00dec0fa4037b045700dec064c037b019d00dec099c037b007900dec06f4038f018900e3c00ec038f017300e3c1d84038f068500e3c0304038f010f00e3c212c0d4d01bd81eb806f609de01bd8036806f609d601bd8069806f607fe01bd8276806f6015201bd8052806f6003e01bd84c5806f60f5e01bd84ed806f60ed601bd8047806f613d601bd812581a82033b04d900cec1374033b057900cec0fac033b019300cec13ac033b03fd00cec0f5c033b04ef00cec01b4033b060d00cec034c033b01a100cec0164033b015100cec0624033b05dd00cec212c033b) (ReplayFast.packedGroup 2 0x1a782758069e07fa01a782778069e00da01a781eb8069e034601a783068069e01a601a782bc8069e07fe01a782768069e032601a780d08069e00b201a780a88069e0bba01a780d38071e109601c782c88071e0d2601c7840c8071e006201c780b982252037b03d700dec1834037b04ef00dec13ac037b))))
def a9 : List (Nat × Nat) := [(31,0x1c407f03f41f20f206002b812409104001fc0e206101680a403c019), (61,0x6b12aa071010007f03c01c40c202f01680a004a01d), (79,0x197c3880fe07e83e41e40a904902000fe07101780b404801d), (113,0x3e41bc0d7067832416e096), (116,0x38810107f03f41f20f2078030012409103f81c405a01e), (134,0x19743880fe07c83d01e40a904e02000fe07103080bc05a028012808003a019), (155,0xcbe1c407e83e41e409204001fc0e206a01780b4048017), (201,0xe806ed03f81bc0c802f), (206,0x1d00d1065d2aa07101f20f405482000fe06101800bc05a028012808003a019), (211,0x3a01abcaa81c407a027010007f03e01e00c806101800bc05a0240100074032012), (222,0x1d00d1065d2bf15503880fd07c82a4138098049024410007f03080bc05a028012808003a019), (277,0x2aa87101fc0f907a03c81c00c0057027012409104001fc0e206101680a003c019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8069801be12f6006f84d9801be09e2006f800d801be00de00a380a48028e0146010582c0804160106010580bd81702014704ef0051c0ffc014700510051c01b4014701c70051c13ac014701490051c06c4014707b50051c04140147021f0051c0ff40147001b0051c0264014700590051c0464014700d30051c1e0c014704d90051c1374014707c70051c028c03f304df00fcc136c03f3052300fcc134403f304cd00fcc07e4045300e90114c266c045307e30114c1dac045305010114c0594045304cb0114c1aa40453051d0114c05f40b1d01f98275807e607fa01f98277807e601a601f982d5807e6076e01f981dc807e6077601f981ec807e6028e096480e3c13bc038f01690421406c609d601b1800d806c604b201b18277806c601a601b18278806c6009201b180b981702028f042700a3c14c40b09010582758041607fa010582778041600da0105800d8041601320105802c8041602920105802880416023201058069804160f060105826c8041609ba010581ff804160f8e010582768041607ee010581f08041607d6010581f48041601d2010580828051e09be0147826d8051e0a46014782688051e099a0147828e8051e0996014782808051e077a014781df8051e07aa014782038051e0b2207f68082c13ac020b03fd0082c006c020b00590082c0144020b01190082c2444020b09bd0082c05cc020b01770082c05f4020b079b0481403a609d600e9800d803a604b200e982f9803a60bde00e983cf803a600b605c88037c014400df04eb0037c0ff400df01190037c096400df04ef0037c034c00df09b30037c1e4c00df04830037c1f1c00df02a90037c0dd400df07810037c14a400df084f0037c13cc00df05230037c136c00df04df0037c176c00df09b70037c26e400df03410037c02e400df029d0037c1b8c00df004b0037c012400df012b0037c03a400df02c50037c01bc020b07d10082c1edc05dd00e9826d803a609be00e98028803a6023200e98277803a609d600e98069803a609da00e9822c803a6013a00e984bf803a60f0e00e980b4803a60f3a00e98353803a6051600e980a9803a60d7a00e98139803a6020a00e9832d803a6045207908037c13ac00df01190037c13bc00df00d30037c014400df06e30037c020c00df00490037c136c00df04df0037c23ec00df03fd0037c02e400df013f0037c096400df09b90037c133400df03ff0037c13c400df04610037c120c00df04ed0037c116400df07c70037c17b400df02c50037c165400df06ad0037c1f4400df02630037c02fc00df006f0074c092401d3079d0074c1a9c01d3028b0074c051c01d309d90074c1e3c01d307870074c03a40363024f00d8c0f640363045700d8c11240363055300d8c13e4036301b100e3c199c038f067b00e3c09ac038f0277038a403a6009200e98028803a609d600e9800d803a607fa00e98129803a609da00e9822c803a6051a00e982d5803a60a5e00e98263803a60afa00e9811481e420197097b0065c26cc019707830065c1364019704dd0065c0014019707c70065c03a4019709a30065c2104019708710065c0e54019703190065c0dcc019704df0065c1834019708970065c136c019705230065c249c019704d10065c1334019700cb00e3c025c00ed00cb82778032e07fe00cb82758032e01a600cb84bd8032e136600cb81ca8032e112e00cb81b98032e00da00cb817b8032e11be00cb816c8032e018a00cb81998032e0f8e00cb84d18032e09be00cb826d8032e0a4600cb82688032e099a00cb828e8032e099600cb81fe8032e10e200cb83068032e108200cb81588032e052200cb83c18032e09b200cb826e8032e090600cb84b58032e051a00cb82d58032e068e00cb80de8032e034e00cb80658071e01c201c780e98071e0f7201c784258071e0ed601c780568071e02ca01c780558071e011201f88070c13ac01c303fd0070c0f5c01c304ed0070c13c401c301e70070c16ac01c302510070c007c01c3076b0070c043c01c305350070c10ac01c302790070c14ac01c305cd0070c09540d0d00cb82778032e07fe00cb82758032e01a600cb84bd8032e072a00cb81b98032e00da00cb817b8032e05b200cb80628032e07fa00cb81eb8032e09da00cb82788032e03ce00cb84388032e0c1a00cb83e38032e108200cb81488032e0f0600cb826c8032e09ba00cb82bc8032e076200cb81328032e032600cb806f8032e0f7200cb801d8032e015a00cb80618032e02e600cb84ed8032e0b0600cb82ee8032e050600cb80b38032e134a00cb840c8032e0c4a00cb812a8032e04f200cb84258032e022e00cb83b48032e0b9a00cb80878032e072200cb806580386035e00e1834280386089200e1823580386001a00e180088038609f200e1811c8038603e600e181c480386042e0830806fc13bc01bf04eb006fc034c01bf0395006fc0bdc01bf02d9006fc031401bf03d7006fc13b401bf04f1006fc079c01bf060d006fc1e0c01bf04d9006fc137401bf0579006fc0ec401bf0251006fc02a401bf00a5006fc007c01bf076b006fc1da401bf010f006fc047401bf0279006fc045c01bf05cd006fc0e4401bf0255006fc06cc01bf0687006fc15a401bf05df006fc00ec01bf0129006fc059c01bf0849006fc1ddc01bf0821006fc177401bf0381006fc038401bf00df038d4069e09de01a781ff8069e09d601a780698069e00da01a780628069e07fa01a781eb8069e0c1a01a782d58069e034e01c780e380a96051207b88062c00c4018b01690062c1edc018b00c5025d40a2600fe0289829680a26083e06b4811dc212c047704ef011dc13ac047700d3011dc13b4047701f9011dc029c04770165011dc125c0477076b011dc023c0f6d01f981eb807e609de01f98275807e601a601f983d7807e60d5201f980b981ee2038f04eb00e3c0ff4038f03d700e3c068c038f04ef00e3c034c038f03ff00e3c16ac038f04ed00e3c02a4038f001f00e3c262c038f07af00e3c0034038f076b00e3c10ac10dd) (ReplayFast.packedGroup 3 0x10983e38042609da010981f08042607d2010982f9804260ffe01098470804260ffa01098016804260b22010982c680426085207f68082c202c020b017d04dd4028e04b200a382778028e09d600a380698028e09da00a383498028e012200a380be8028e0c5200a3805481aa2013b0119004ec0964013b04ef004ec0ffc013b09b3004ec0a34013b07c7004ec0dd4013b0781004ec213c013b02cd004ec13cc013b0523004ec2384013b04db004ec0bbc013b04df004ec013c013b02d1004ec176c013b0109004ec0d04013b0267004ec0274014702d30051c0fac014700a10051c0cf4014707d10051c1bdc014708730051c0db40147012b0051c03f4014700ff035e401be04b2006f8277801be09d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4db00fcc148c03f304d100fcc133403f3082f00fcc238403f3089d00fcc00b403f3055b00fcc163403f305f300fcc10a403f3016900fcc266c03f307f700fcc163c03f3008f00fcc024403f3017d00fcc171403f3077103b54042600260109800b8042609de010980368042609d601098069804261366010983c18042609b20109826e8042607fe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x170084c13ac021300d30084c0414021309b30084c1e0c021304d90084c1374021303ff0084c0994021307c70084c13b40213010900fcc087c03f3096300fcc137c03f3) (ReplayFast.packedGroup 0 0x51c0464014701490051c13bc0147006d0051c0264014700a30084c004c0213))))))
def a10 : List (Nat × Nat) := [(55,0xe203f81fa0f9079030015c09204882000fe07103080b403e019), (78,0x7101f20f206002b812409104001fc0e206101700b403e018), (81,0x1c407f03e41e40c0049024410007f03881900c202f016808003e018), (98,0x2700fe06102d80f807803b015008003a019), (101,0x1c408083f81fa0f907903c018009204881fc05a01e), (111,0x1d003880f9078038018009f04e026010007f03801b80c804001e00a8040017), (112,0xe046af0e2038018009f04e026010006503081680780240100074032017), (116,0x2aa071015c06e02f00f806002f010007c032004), (130,0x10007f038819c0bc03e01b80c005e02a), (163,0x10007f03981b807c03c01c00c8048014), (211,0x74035795f8aa81c407a027012408003f81f00f006101800bc05a0240100074032012), (216,0x1c408c83f80fe071037018403e019), (227,0xe201fc0b603c015008003e019), (285,0x3811abc38809c04001fc0dc06102a00c005e02a0100074032016), (324,0x23206501e00e006403001680a8048014)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a5001fc2544007f013f04b1400e6030e003981f1801ea005709b30015c1f1c005707f90015c237c0ffd00298038800a6013200298277800a600da002980a4800a6000a002980c3800a6007a00298275800a601a6002984bd800a61366002983c9800a609a600298267800a607fe00298241800a60f8e00298278800a609da002981fe800a6007e00298014800ae0456002b80ec800ae07ee002b81f5800ae0072002b812d800ae00a6002b801580276124e009d84148027605f2009d826d8027603ce009d80648027609e6009d826f8027600b2009d82ed8027612c6009d809d8027602ce009d82c88027604aa009d803e802760682009d80b98027602f6009d80be802760e46009d8367802760c8a009d824b80276079e087a803ec09e400fb0117003ec18dc00fb01a50179400e6030e0039804c800e60456003980ec800e607d6003981fb800e609d6003981fe800e609de00398036800e6029200398069800e61366003983c9800e609a600398267800e607fe003983e3800e609da0039803e800e610520039844e800e601920039826d800e600b20039826f800e60072009d84b18027602d2009d8088802760276009d82c8802761032009d820881c8a007309b3001cc2274007304db001cc137c00730099001cc13bc0073006d001cc00e4013b0173004ec05f41205007d804c801f6030e007d83c1801f6021a00ec801cc13bc007304eb001cc034c00730187001cc052400730585001cc13cc007303fd001cc02640073006d001cc26cc00730793001cc134c007304cf001cc0a34007307c7001cc20a40073089d001cc0324007304db001cc0164007304df001cc00e4138d00718002801c6030e0071801e801c609de00718275801c601a6007184bd801c61366007183c9801c607fe00718241801c6049a007183e3801c60fde007183c0801c60a5200718427801c6062200718265801c60a4600718266801c6112e0071826d801c612c2007184cf801c6125a0071826f801c6007e00718038801f607d6007d80df801f603a6007d80e5801f603b2007d83e7801f6038a007d84fb801f603ca007d8093801f60f6e007d84f881f4200e300050038c061c00e3003d0038c26cc00e307930038c14a400e304cd0038c258400e3024d0038c267c00e303d70038c00fc00e307810038c148c00e304db0038c137c00e303110038c225c00e3092d0038c0dd400e304f30038c1f1c00e307ef0038c132c00e3084f0038c25ec00e304f10038c118400e304830038c13b400e304590038c17b400e3009d0038c01f400e300710065c07bc019701e50065c0974019703f90065c0fa4019700db022b401c607ae007183c0801c60a460071826d801c609be007180c3801c609de007181ff801c6020e0070804ec061c013b003d004ec26cc013b0793004ec14a4013b04cd004ec2584013b024d004ec267c013b03d7004ec00fc013b0781004ec148c013b04db004ec137c013b0311004ec225c013b07c7004ec213c013b097b004ec13c4013b0461004ec120c013b04ed004ec1164013b028d004ec17b4013b01d9004ec0974013b03f9004ec0fa4013b011b022b4022609de008982758022601a6008984bd802261366008983c18022609b20089826e802260af2008981ff80226090600898002802260f8e008982d5802260522008980658022604b20089801e802261346008984208022610e2008981ca8022606e60089826f802260c1a0089808c8022600da0089826d80226013a0089816c8022603f20089847080226009e0089801680226054a008981358022607d600898050802260302008980258022601060089805880226018e00898380802260976008980b4802260ed6008980118022602ca0089815d802260d52008981a380226056a0089813380226011200dd837b80376015600dd81c08037607e200dd807f80376094a00dd838980376001200dd806e81722056b04ef015ac00b4056b006d015ac0ffc056b0265015ac13ac056b09d5045c40a96009e02a580ba80a9602ee0980804ec13bc013b006d004ec0464013b060d004ec13ac013b00d3004ec15e4013b03ff004ec16ac013b03fd004ec006c013b0051004ec071c013b009d0152c028c054b017f0152c09ac054b00b90152c1dac054b01650152c1dc4054b06a90152c02c4054b00890055409ae0326022880bfc014402ff04eb00bfc05cc02ff017700bfc05f402ff017f0135c237404d703d90443408a609de02298275808a601a602298354808a61032022980b181772014700510051c13ac0147001b0051c0964014704ef0051c0fdc014703e90051c2374014705f30051c01240c51009d82778027607fe009d80368027600a2009d80e38027609d6009d800d8027607fa009d808c802760c1a009d812c8027601a6009d802c8027600de009d81f5802760172009d83b580276122e009d813b80276013a00a380b98028e113e00a381ec81b6a013b04ef004ec13ac013b00d3004ec0ffc013b04f1004ec1184013b0625004ec1dc4013b028f004ec020c013b0657004ec0a140d69006f8028801be0232006f8306801be09de006f8275801be01a6006f82bc801be0326006f82ee801be01d2006f840c801be07b2006f80b982372007b0259001ec25ec007b09b3001ec00f400df03710037c026410ad003d8277800f609d6003d8069800f607fe003d8276800f60232003d8037800f6013a003d80a4800f600da003d804c800f6020a003d8051800f6009e003d8084800f6007a022982c8808a603f20229826d808a609be022984b1808a60b02022980bd808a6012a02298354808a6014e049680fcc26cc03f307c700fcc148c03f3089d00fcc134403f308e100fcc1334105d010982778042609d6010980698042609e201098276804260d26010980488042602fa01098353804260d520109806080426015206a48051c0264014704ef0051c01b4014701490051c0464014704eb0051c034c014700a30084c1604021300830084c05ec021300950084c25c4092d) (ReplayFast.packedGroup 3 0x3982bc800e60a3600398069800e607fe003981f1800e607d6003981f4800e6068a003982cb800e60276003980b3800e60072003f801e800fe005e003f801b800fe0b92003f802d82552007b04ef001ec13ac007b0563001ec12ec007b005b001ec0334007b072f001ec1724007b03cd02f8400e607d2003981f1800e6013200398277800e600da00398275800e603120039801d800e611e6003984ed800e600b605c88014c26cc005307930014c134c005304cf0014c00140053028d0014c061c0053003d0014c01c4005301490014c026400530029001cc2584007309a1001cc1334007304d1001cc148c007304db001cc137c0073002b001cc00e4007f021f001fc027c007f0137001fc1494007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3001fc0ffc007f013b001fc059c007f02db001fc180c007f0255001fc05ec007f0095001fc125c007f0693001fc029c007f024b001fc1b44007f0279001fc18dc007f064b001fc096c007f01d5047a400e606e200398277800e600da0039804c800e609d6003981fe800e600b2003980a4800e610b60039826f800e60f060039826c800e609ba) (ReplayFast.packedGroup 1 0x7f04ed001fc13c4007f01e7001fc0264007f04ef001fc01b4007f0149001fc13ac007f))))
def a11 : List (Nat × Nat) := [(20,0x1c407f03f41f20f2078030012409103f81c40c202d), (21,0x5550e203e41e40c0049024403c018), (28,0x7562aa07101f20f4070030015c07f038818008002d0128074032016), (30,0xeac7032aa071015c07a03881b80d806b03200f807803001780a8034004), (31,0x1c408003e413e07f03881ac05e02d012006402c014), (55,0x1d00d5e5540e202b810007f03301900c205a01800bc03e019), (62,0x6002f814009f04e026812207f030817c08001c), (68,0xe204041fc0fd07c83c81e00c004902440fe02d), (81,0x3811abcaa81c403081780b402f016809403e019), (132,0x38808003f81b80bc03001780a803e00e), (191,0x1c08d5e5540e205fc0fe06102d00bc03e019), (252,0x65e0e203e41e40c00490244038018), (276,0x74037687102fc08003f81b80c805e), (309,0x74037687102fc08003f81900bc02f), (338,0x1c08d5e5540e205fc13806101f00bc03e01d), (346,0x2aa071025803e01800bc05a024010007c03a016)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7184d2801c604aa00718038801ee0922007b8145801ee0cbe007b8113801ee044a047c8038c13b400e304f10038c079c00e304590038c13ac00e302790038c045400e305cd0038c1da400e301d50038c06bc00e3067d0038c194c0cb9004782778011e07fe004782758011e01a6004781ca8011e018a004781eb8011e0666004783e38011e13460047826f8011e09b6004782918011e09a2004782668011e0a3a004782658011e0c1a004783c18011e09b20047826e8011e09da004780548011e003e0047806f8011e0ed6004780908011e021e0047801e8011e0922004784528011e02ea004784c58011e001a0684801ec13bc007b03ff001ec13c4007b0461001ec120c007b028f001ec0304007b0655001ec1be4007b0687001ec0a14007b0389001ec0204007b00110359400e6012e00398133800e609de003981ff800e609d600398069800e600da00398062800e607ae00398306800e609b20039826e800e60af200398278800e608c200398241800e609da0039822c800e60bda0039812e800e607d6003981f4800e600f2003980de800e608ae003980c9800e602420039801c800f60f72003d801d800f602e6003d83b0800f60d0a003d8060800f6021e003d8248800f602ca076a801cc13bc0073006d001cc0ec4007304ed001cc13ac007300a5001cc007c0073098b001cc1dac00730769001cc276c00730103001cc043c007306eb001cc023c00730129001cc124c0073018d001cc10e4007306a1001cc09b40073024b0324400a609de002981ff800a609d600298069800a612f6002984d9800a6072a00298126800a613460029826f800a609b600298291800a609a200298266800a611d200298036800a6133e002984b0800a6125a00298062800a607ae002981fe800a60666002983e3800a60a3a00298265800a610e200298306800a6108200298158800a60f060029826c800a609ba00298241800a612d600298146800a60b560029803b800a6068e00298014800e6034e003980d1800e602420039801c800f60512003d83dc800f60eee003d836d800f61316003d84c2800f60782003d83b5800f60102003d808781a12007303d7001cc13ac007303fd001cc13bc0073006d001cc1834007300d3001cc15e400730193001cc085400730151001cc0164007307b9001cc1dac007305dd001cc05cc00730165001cc059c0921002981eb800a609d6002981fe800a609de00298036800a60c1a00298069800a609b20029826e800a60af2002981f5800a607d2002980ce800a603260029807a800a60242002980a8800a600b2002983dc800a60ed6002982ee800a602e6002980b2800a602ce04908001c0224000704ef0001c13ac000700d30001c25ec000703ff0001c0994000700050001c26cc000707c70001c13c4000704ed0001c00a4000703310001c0ab40007085b0001c0dc4000704df0001c05240007006d0001c0264000704db0001c148c000704d10001c13340007051d0001c132c000705010001c01c400070003001cc07e40073002d001cc00e4007b0497001ec1a4c007b00a5001ec029c007b0013001ec17cc007b08b9001ec0f74007b073b001ec0034007b0045001ec0204007b017b001ec1b04007b06d1001ec09dc007b028f025e400e609de003981ff800e609e200398230800e609060039804a800e6019a0039825d800e6051e0039832a800e60df200398142800e6070e0039800881912000700710001c25ec000709b30001c0ab4000703310001c1f1c0007085b0001c137c000704db0001c148c000704d10001c13340007051d0001c132c000705010001c0dc4000700990001c13bc0007006d0001c0524000703970001c13cc000707830001c1364000704dd0001c15e40007051b0001c13ac000700d30001c0ffc000705ab0001c13c4000704ed0001c0ff40007001b0001c016400070003001cc00d400730597001cc160400730083001cc05ec00730095001cc125c00730693001cc029c007305f3001cc1e74007303d9001cc14dc0073042b001cc24d4007307f5001cc1b4400730971001cc09c40073028f001cc0134007304bd001cc0bd400730219001cc087408d50035804c800d609de00358036800d6029200358275800d601a6003581ff800d609da003580b3800d605b600358301800d602f60035804a800d6092e00358349800d6014e0035802381b42000709b30001c25ec000703710001c13ac000700710001c006c000704ef0001c01b4000700990001c0ff4000700590001c0ab4000703310001c1f1c0007085b0001c137c000704db0001c148c000704d10001c13340007051d0001c132c000705010001c0524000703970001c13cc000707830001c1364000704dd0001c15e40007051b0001c034c000703ff0001c120c000704ed0001c1164000704f10001c0fac000703e90001c00e4000705970001c17cc000702f50001c04ec000701670001c1fec0007076f0001c077c0007003d0001c02340007046b0001c00cc000700350001c09c4000702350001c1724000707f30001c19f40007037f0001c000c0981007184bd801c6136600718156801c60662007183e3801c610b60071826f801c609b600718291801c609a200718266801c60a3a00718265801c60a02007181b8801c6013200718277801c600da007180a4801c6072e00718279801c60f060071826c801c609ba007182bc801c60a3600718275801c601a6007181ff801c6090600718126801c60b5600718278801c609da0071818b801c612ba007184cf801c611be007180f3801c607fa0071810a801c607ae0071802c801c600720071801f801c60b2e0071809f801c60b0200718144801c60f7e00718040801c602f60071804a801c6068a0071824b801c60d2600718053801c6049600718038801ee04b6007b811e801ee0596007b813c801ee0da2007b8147801ee0182007b837c801ee097a007b81c3801ee04ee007b800881b0200e303d70038c0ff400e307630038c1b7c00e302730038c1c2c06fd) (ReplayFast.packedGroup 3 0x7b8055801ee001a007b802d8172200e303d70038c13ac00e303fd0038c0ccc00e307c70038c268c00e304df0038c136c00e305230038c134400e304cd0038c147400e304cb0038c1e0c00e304d90038c137400e303b10038c13bc00e303ff0038c16ac00e3001f0038c1dac00e307690038c040c00e3010f0038c10ac00e3003d0038c14ec00e308a50038c03641315004782778011e07fe004782758011e01a6004784bd8011e072a004780368011e018a004781fe8011e10e2004783068011e0f060047826c8011e09ba004782bc8011e0762004782418011e09da0047822c8011e0f8e004780c98011e008e007183dc801c6015a00718061801c602e6007182c1801c60bba00718141801c602ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2983c1800a609b20029826e800a607fe00298126800a60b56002983e6800a612c200298474800a6133e00298496800a611be002981fe800a607ae00298062800a600520039804b800e6068e0039801c8011e008e00718038801ee0f72007b80e9801ee0076007b803f801ee015a007b8296801ee0ed6007b84ed801ee083e007b80b2801ee0d66) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29826f800a609b600298291800a609a200298266800a60a3a00298265800a609de00298036800a610e200298306800a612f6002981ca800a6108200298275800a601a6) (ReplayFast.packedGroup 0 0x2984d9800a60666002983e3800a61346))))))
def a12 : List (Nat × Nat) := [(1,0xe203f81fa0f907903c018009204881fc0e202d), (20,0x38810007e83e41e40f0060024812207f03800bc05a01e), (26,0xe201fc0e206b01780b404801f), (30,0xe204001fa0f907803000f607002e010005a02a012008003a014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ef0040c1004010303d70040c1f1c010307ef0040c132c010301870040c13ac010300d30040c13b4010302510040c02a4010301450040c262c0103026f0040c040c0103010f0040c04740103002f0040c1b94010306870040c09e40103003b0040c05d40103019704e3401ee09e2007b8230801ee1366007b8276801ee08b2007b80f1801ee047e05748001c0994000700050001c26cc00070003003dc187400f70813003dc0acc00f702ab003dc1c1c00f70149003dc01ec010302af0040c2264010306f30040c187c010302930040c01340535007b8150801ee0f8e007b830a801ee09be007b826d801ee0a46007b8268801ee099a007b828e801ee0996007b8277801ee00da007b8409801ee0bce007b821a801ee0866007b8218801ee07fe007b8132801ee04f6007b8014801ee0232007b8016801ee009e007b8084801ee0ab6007b800b801ee002604fa8014c1854005304df0014c136c005305230014c1344005304cd0014c11a4005304670014c10fc005304f10014c13b40053029b0014c1824005305c70014c12c4005308910014c096c10f9000384d98000e0f060003826c8000e09ba000382bc8000e09de000381ff8000e04ca000382418000e000a000384b58000e051a000383e38000e09da000382758000e12f600038001800a60572002981d2800a6066e002981bc800a6074200298274800a6073600298067800a600da0029804c800a60fbe0029827a800a60bb60029826f800a609b600298291800a609a200298266800a60a3a00298265800a60a0200298014801ee0072007b816f801ee03f2007b8470801ee009e007b8016801ee0ab6007b82f9801ee00e2007b8349801ee0d2a007b82fa801ee014a007b82c0801ee010606968038c013c00e304eb0038c13bc00e300cf0038c023c00e3009104c0400e609d600398277800e6019e0039800d800e600a20039801c801c60b020071803f801c60106007183da801c60f66007184b4801c60f460894801cc00f400730051001cc13ac0073001b001cc0ff400730099001cc13bc0073006d001cc033c00730579001cc0ffc007305f5001cc01c4007307bd001cc03a4007303d9001cc236400730039003dc26140d1500718028801c6013200718275801c609de00718067801c60af2007181ff801c607b6007183da801c611b200718046801c60c06007183a881772007b0051001ec13ac007b001b001ec0964007b0099001ec13bc007b00cf001ec15e4007b04f1001ec0fac007b03e9001ec17d4007b05f3001ec03a4007b057b001ec1ed40f79002984d9800a605720029819b800a60f8e00298274800a60fbe002982ed800a609be0029826d800a60a4600298268800a6099a0029828e800a6099600298280800a6074a0029827a800a6013200298277800a600da002984bd800a60736002983c1800a609b20029826e800a607fe00298241800a612d600298126800a6051a002982d5800a609d60029818f800a612c200298474800a6133e00298496800a600ee0029846d800a607fa002981a6800a60052003d801e801c60b0200718144801c601020071829b801c60db6007183db801c60856076a801ec13ac007b03fd001ec0264007b04ef001ec01b4007b00cf001ec15e4007b03ff001ec16ac007b05f5001ec0854007b0151001ec00e4007b07b9001ec188c007b0081001ec023c007b052b001ec180c007b075102a7400e6013200398275800e609de00398067800e607fe003982d5800e600fe00398046800e60a5a00398301800e60ea2054e8014c0264005304ef0014c01b4005304eb0014c033c005304d90014c1374005305790014c0fac005303e90014c17d4005300f50014c06240053003b0014c0234005309db0014c1a4c005304970014c0f1c0b91000384bd8000e1366000383c18000e09b20003826e8000e0af2000382778000e07fe000382788000e08c2000382418000e000a000383e38000e09d6000380698000e011200038001800a6134600298420800a610e2002981ca800a606e60029826f800a6076a00298306800a600da0029826d800a600520039801c800f605b2003d80fc800f611c2003d8016800f6054a003d8038800f600f2003d804b800f6068e003d841d800f60702003d801e801ee04fa007b8170801ee0caa007b837c801ee097a007b8142801ee0712007b813b801ee0022007b807b801ee01aa007b8359801ee01de06aa801ec13bc007b03ff001ec1e0c007b04d9001ec1374007b0579001ec13ac007b00d3001ec01b4007b002d001ec01c4007b004f001ec0464007b060d001ec064c007b003d003dc1d9400f7004b003dc024400f700c7003dc1c0400f709a5003dc17cc00f705dd003dc01740d41003d8277800f609d6003d8069800f60f06003d826c800f609ba003d8278800f609da003d8054800f60046003d8248800f6051e003d80b4800f6097a003d83b5800f604ee003d81ef800f200f304ef003cc00b400f3004f003cc01b400f304eb003cc034c00f303ff003cc099400f304ed003cc156c00f305f3003cc1eb400f30083003cc024400f302b5003cc02940d2900718027801c607ee007181f5801c607d2007180c9801c60be6007183d6801c6009600718048801c60d120071803c81a4a00730119001cc26cc007309a3001cc137c007304db001cc148c007304d1001cc13bc0073006d001cc13ac007300d3001cc1e0c007304d9001cc1374007303ff001cc120c007304ed001cc1164007304f1001cc0144007301c7001cc028c00730047001cc0bdc0073076f001cc077c00730507001cc177c00730505001cc08d4007307b5001cc197c00730067001cc02b400730281001cc161c007300390038c1d640f0d004780288011e09de004782758011e005a0047830d8011e07ae0047848381daa007304eb001cc0ff400730579001cc120c007304ed001cc1164007304f1001cc1dbc007301df001cc141c007305df001cc141400730235001cc02e40073065f001cc089c00730225001cc14340a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4df0044c176c0113083f0044c13bc0113024d0044c1e4c011305290044c13340113099f0044c1004011309610044c0f5c011303110044c225c0113092b0044c237c011300030044c2534011301870044c25ec011303f90044c0f94011300810044c041c011309630044c0224012f07cf004bc0714137900898277802260802008983c0802260a460089826d8022609be008982758022607f600898197802260552008980c38022601a600898126802260b560089808180226021e008980fb802260ec60089809c8022600ce008980938022602e600898456802261042008984bc802260002008980aa8193a010303750040c13cc010307810040c148c010304db0040c137c010305db0040c20fc0103) (ReplayFast.packedGroup 2 0x9783c08025e0a460097826d8025e09be009782758025e07f6009781ba8025e09e6009783e38025e109e009780c38025e09de009780698025e09da009780548025e003a009780408025e12e6009781dc8025e02e6009780bc826a2011309b30044c01ec011300050044c0dd4011304f30044c1e04011305230044c136c0113))))
def a13 : List (Nat × Nat) := [(1,0x1c407f03f41f20f2078030012202d), (20,0xe203f81c00c0049824408001e), (28,0xe8070235795503880f407002b80f807803901c40c202f016808803e019), (30,0xe8070235795503880e005701c40c202f016809403e019), (35,0x70235787100c205a01f007c03a019), (56,0xe046af2aa071025e09c03080bc03e01d), (60,0xaa81c403f818406002f016809003e01d), (61,0x1c407e83e4182091), (64,0x7101fc0f907903801800ae04e026012407f03881900c204001800b804001e00e806402e004), (68,0x1c407f03f41f20f2078024812207f03881900c203001700a804a01e), (75,0xe203f81f20f2070030015c09c04c02480fe07103301900c204001800b805202000f0074032017)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb802a8032e07c200cb812e8032e07ae00cb82778032e080200cb812b8032e07fa00cb80a48032e030e00cb80698032e09e200cb84138032e123600cb84328032e0d1600cb84308032e007600cb80338032e011a00cb80ab8032e02e600cb84af8032e092e00cb83038032e0b0a00cb82a58032e017a00cb808781a1a019303d70064c13bc019304010064c00bc019306d90064c023c019306d70064c1d74019306890064c09dc019305030064c09241321005f82758017e00aa005f81eb8017e04ae005f80a48017e030e005f82778017e01a6005f82ed8017e121a005f84888017e0112005f84788017e11fa005f80b18017e13de005f802f80326020600c9836c8032612ae00c98372803260a8606c8805dc26cc01770793005dc134c017707c7005dc2534017704d1005dc148c017704db005dc137c0177090d005dc02040177051d005dc132c01770501005dc2444017703d7005dc13bc01770401005dc095c01770253005dc052401770187005dc13ac017700d3005dc13b40177009d005dc041c01770963005dc027c01770075005dc16440177026f005dc040c0177002f005dc1bac01770763005dc16fc0177008d005dc016c092d009d81eb8027609de009d82008027604ae009d81298027609d6009d80698027609da009d805280276003a009d80a28027604de009d8087802760dd6009d82df802760db2009d804781b5a01030995029240196030e006582778019609d6006580698019613660065803d801960f26006582698019612d6006581268019609e2006584cf80196099a006584ca8019609a200658292801961102006582918019609b60065826f8019600ca00818040802760186009d804480276013a00bb805d8253a0187009b0061c13ac018703fd0061c0524018701870061c13bc018700d30061c04cc0187074b0061c019c018701790061c0574018700930061c25d40187069b0061c1b64018701230061c246c0fd5009d804d80276030e009d82778027609d6009d80698027600f6009d8241802761366009d8278802760112009d84a780276138a009d83d280276017e009d844b803220113009b0044c061c011304ef0044c13ac011300d30044c258c011306070044c02340113017d04e3402061222008182ed802060136008180a48020609de008182758020601a6008181fb8020607ca008181f38020611e20081847e802060b920081802f81b6200cb07c70032c1ff400cb089703fc4017e1222005f82ed8017e030e005f82778017e09d6005f80698017e011a005f80be8017e02c2005f80498017e12da005f84e38017e0682005f820c8017e0262005f80b18017e022e005f83998017e0d3a005f82ce8017e0cc2005f80a181b32006301870018c13bc006304eb0018c034c0063097b0018c01ec006300030018c26cc006307930018c120c006300050018c0934006304ed0018c1164006307c70018c0dd4006307810018c14a40063084f0018c0c44006303530018c13cc006305230018c13340063094d0018c225c006308df0018c136c006309610018c267c0063092b0018c137c006303d70018c1004006300810018c01940063005f0018c0224006301070018c0274006301d30018c1f3c006300970018c1f44006301690018c2194006306230018c03140063010b0018c00c40187091b0061c0f440e31009d8277802760802009d81eb8027609d6009d81fd80276030e009d806980276013e009d808180276021e009d83b1802760076009d80338027602e6009d836b8027612f2009d848d81ae2011304ef0044c1004011303d70044c1e04011305230044c136c011304df0044c13ac011303fb0044c13b4011304f10044c079c011301870044c034c011302510044c02a4011301450044c09bc011301030044c043c0113011d0044c1b94011302790044c0dbc011305cd0044c0954011301b30044c1a1c0113046b0044c00ec011308490044c1a3c0113000701b64017e04ce005f82778017e0802005f81eb8017e09be005f82758017e07f6005f82788017e08c2005f83e38017e0bda005f812e8017e07f2005f80318017e00be0089822b8022610ca00898430802260fa20089813780226020600898087802260dd60089830780226085a008980cc80226007600898093802260e3e008982eb802260d0a008984108022601d60089811881e32010304ef0040c0934010309b30040c01ec010307930040c0014010305290040c13340103099f0040c1004010307810040c148c010304db0040c137c010303110040c225c0103092b0040c2584010300030040c0d4c010309830040c2534010301870040c25ec010304830040c0204011303e70044c04cc01130089004ec074c013b0297004ec025c013b07b703e84025e09be009780e28025e0f9e009781eb8025e030e009782778025e09d6009780698025e09e2009782308025e0202009780b28025e11c6009783128025e0b660097807d8025e051e0097813b8025e0f1a009781188195a011303e70044c13bc011304010044c0f5c011304eb0044c0fec011305ab0044c13b4011300a50044c05140113042b02b34020609de008181268020613660081803d802060f2600818002802060a520081826680206133e008182008020612c2008181eb802060f02008182918020609b60081826f8020606220081844b802061256008180018020606a6008184c18020611be008184a68020606ea0081827980206030e008184bd8020609e20081827580206012e008181f28020601120081804080276017a009d808380276013e009d808180276021e009d83b18027600760686804bc13bc012f0401004bc1e04012f0523004bc136c012f04df004bc13ac012f03fb004bc13b4012f04f1004bc0c44012f01e7004bc0dd4012f04f3004bc1f1c012f084f004bc061c012f00d3004bc274c012f0097004ec027c013b0103004ec0274018707630061c166c0187017304bc4027e030e009f83e78027e038a09bc804ec040c013b010f004ec23fc0ec5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d8268802760a3a009d80ac8027602ae009d8291802760996009d83db802760db6009d826d8027609be009d8486802760fa2009d8280802760206009d804e81d8a00bf04ed002fc116400bf04f1002fc118400bf05ed002fc120c00bf025d002fc115c00bf03e1002fc13bc00bf0065002fc100400bf04eb002fc0ff400bf0149002fc061c00bf00d3002fc26cc00bf007b002fc1e0c00bf04d9002fc137400bf096b002fc093400bf07c7002fc02ec00bf0055002fc0f9400bf005f0065c137c019704db0065c148c019704d10065c1334019707890065c1474019704cb0065c03240197098b0065c032c01ab0501006ac0f5401ab07e3006ac164401ab0867006ac266c01ab00bf002c4032e09d6) (ReplayFast.packedGroup 2 0x5f82768017e08b2005f82788017e08c2005f82f68017e0906005f812e8017e08ae005f81f08017e00ca005f81eb8017e04ae005f80a48017e030e005f84d98017e00f6005f83c98017e09a6005f83e38017e09de005f82758017e00be009d81f380276083a009d821080276129a009d8040802760d3a))))
def a14 : List (Nat × Nat) := [(24,0x1c407f03f41f20f2078024812207f038818405c01e), (47,0x3880fe07e83e41e40ae04902440fe07103080c005e02c012808003c019), (50,0x1c407f03f41f20f2057024812207f038818405e02c0100078038019), (64,0x5fa2e887101f20f20490244058028), (68,0x35887101fc07f03881980c806101780a4040019), (75,0x1a243880fd07a038015a09c03f81c40c205702a008003a019), (79,0x3ab1ac438807f03881980c806102a008003a019), (97,0x155038807f03881940c202f0148098040019), (100,0x3581a1c3880fd07a02b414806e01f00c005e026010007403200b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f82308017e0f8e005f81608017e0882005f827c8017e0382005f83188017e050a005f81178017e045a005f81188017e08fa005f818a8017e04fe005f807d824a2004b09110012c176c004b04ef0012c1004004b02570012c0524004b01870012c13ac004b00d30012c13c4004b04ed0012c02a4004b07af0012c0f14004b0025002fc205c00bf07d1002fc023c00bf017d002fc043c00bf0687002fc03040929001f81f38007e07ee001f84888007e0bb6001f804d8007e09d6001f81fd8007e09de001f82008007e0292001f80c38007e01a6001f836c8007e11da001f80be8007e021e001f83e780d02000301490000c061c000304ef0000c13ac000300d30000c25ec000309b30000c01ec000307930000c134c000307c70000c01940003005f0000c0004003f0267000fc026c003f094d000fc0204003f04d1000fc1f34003f0523000fc136c003f04df000fc007c01130089004ec1f3c013b01c5004ec1a9c013b06a9004ec05a4013b016503e84022609da008982788022603ce008981eb8022609de008982008022604ae0089812980226030e008983e38022609d6008981378022602060089808780226023a008983b18022604f20089808b80226007600898093802260f1e00898343802260d0a008984108022604aa008981248022601f6008982e6802260f1a008980d68022601f2008981188175a003f04db000fc137c003f04ed000fc13c4003f01e7000fc0f5c003f04ef000fc1004003f0257000fc094c003f0187000fc13ac003f00d3000fc0944003f00a9000fc0514003f026f000fc040c003f010f000fc0474003f06e5000fc09e4003f078f000fc1734003f0255000fc06cc003f0687000fc11ac003f0129000fc2124003f0821000fc03f40f21000182d58000609de000182008000609d60001806980006030e000181fe800060292000181eb80006028e000182798000604ae000181298000612f6000184d98000600f6000183c1800060906000184b5800060f8e000182788000609da0001804f8000604c20001802a8000601120001826f8000609b6000182918000609a200018266800060f9a000180f38000613a6000180008007e0266001f84a28007e083e05668000c13ac000300550000c0984000305ab0000c13bc000304010000c034c000301870000c0ff4000301490000c0f5c000301470000c094c000304d90000c13740003001f0000c166c00030001004ec019c013b008d004ec233c0139000181308000609d60001802a8000604a6000181fe800060b36000182d58000609da0001834580006000200bb804e802ee012600bb805a802ee0a7200bb83ed802ee015600bb814082002013b04eb004ec0154013b058f004ec181c013b06d903fb4007e0b56001f82778007e0802001f82758007e01a6001f80c38007e07fa001f80a48007e07ae001f80a38007e09e6001f812b8007e09b2001f826e8007e051a001f82768007e07a6001f80548007e003e009d83d780276013a00bb83b5802ee0a9a0942804ec061c013b04ef004ec13ac013b00d3004ec095c013b03d7004ec13b4013b00a9004ec1ebc013b001f004ec0944013b04f1004ec079c013b0055004ec1004013b0253004ec0524013b04d9004ec040c013b010f004ec0474013b06e5004ec09e4013b0517004ec1734013b0255004ec1644013b0687004ec00ec013b0069004ec023c013b06d904eb4022607ae00898277802260802008980a480226030e00898275802260bb6008984a1802260112009d809980276083e09448044c0984011304ef0044c1004011301870044c13ac011300d30044c0274011309c500444027e0b56009f82778027e0802009f82758027e01a6009f80c38027e07fa009f80a48027e07ae009f80a38027e09e6009f84d98027e0f26009f82698027e0f8e009f84a68027e0102009f82688027e0f9a009f82918027e09b6009f826f8027e013a009f804f802ee03a600bb83e7802ee038a00bb8353802ee0d5200bb80b4802ee02ca07d0804fc13b4013f04f1004fc079c013f03d7004fc13bc013f0401004fc095c013f04eb004fc0ff4013f0253004fc16ac013f0251004fc0514013f010f004fc14d4013f042b004fc09e4013f052b004fc1734013f025503434027607ae009d8277802760802009d812b802760292009d80c38027609d6009d80698027609da009d804e8027e020e009f84b18027e013e00bb8081802ee0ec600bb8046802ee02e600bb84b3802ee014e05fe804ec13b4013b04f1004ec079c013b03d7004ec13bc013b0401004ec095c013b0253004ec13ac013b00d3004ec0944013b00a5004ec0514013b010f004ec0474013b0279004ec1734013b0255004ec1644013b0687004ec258c013b008f004ec05d40ee5005f80328017e0292005f80c38017e09de005f82758017e01a6005f84d98017e00f6005f83c98017e09a6005f82788017e08c2005f82418017e049a005f82768017e08b2005f83e38017e0bda005f812e8017e07c2005f81fc8017e08ae005f802f8027604ce009d804d80276129a009d80408027609a2009d828e802760f9a009d8291802760996009d826d8027609be009d8486802760a02009d804e802ee017600d5821280356019600d583e780356038a00d58353803560d5200d580b48035602ca07d08065c0f5c019701030065c043c0197071f03b1402ee09de00bb8200802ee07ae00bb812b802ee030e00bb8083802ee122200bb81fc802ee04ba00bb8129802ee09d600bb804f802ee04de00bb8081802ee021e00bb8375802ee0ec600bb8120802ee007600bb8093802ee0e3e00bb839a802ee0dae00bb8342802ee104200bb807581542013b04df004ec0f5c013b04ef004ec1004013b0257004ec094c013b0149004ec061c013b04eb004ec034c013b04ed004ec02a4013b00a5004ec0074013b0145004ec09bc013b0103004ec043c013b06eb004ec1b94013b05bf004ec1e3c013b0073004ec1b5c013b01a5004ec023c013b09eb004ec0f240d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9f84b08027e099a009f82688027e0a46009f826d8027e09be009f84888027e0136009f82758027e07f6009f82778027e01a6009f82418027e09da009f822c8027e0f8e009f84b18027e013a009f81418027e0c0e009f83c68027e02fa009f80498027e12e6009f84de8027e0fb6009f84018027e0516009f813c8027e022e009f83158027e0502009f83c88027e0f1e009f832d8027e03fe009f84298027e0412009f81098027e08fa009f82358027e0582009f80f58027e03da009f80d2807ea004b009b0012c0524004b04ef0012c13ac004b00d30012c13c4004b094f0012c1d5c004b00bf0012c024c0bb1001f84d98007e00f6001f84b08007e099a001f82688007e0a46001f826d8007e09be001f84888007e0136001f82778007e0f26001f82698007e099e001f84d08007e0802001f812b8007e0056001f80a48007e030e001f82758007e01a6001f84bd8007e09e2001f82308007e0906001f82768007e08b2001f83e38007e0bda001f812e8007e07ee001f81f28007e07ce001f822b8007e003e002582e4800960486002580128027e0baa009f802f8027e11be009f80f38027e00ca009f84b18027e0c0e009f82c88027e02fa009f812a8027e137a009f813c8027e0b9a009f80d78027e013a009f83158027e08d6009f804481e32013b0963004ec04e4013b00fb049440226042e09908032c026c00cb04eb0032c0fec00cb04ef0032c034c00cb04f10032c24cc00cb00bf002c4017e09e2) (ReplayFast.packedGroup 0 0x9f80c38027e004a009f84d98027e00f6))))
def a15 : List (Nat × Nat) := [(0,0xe203f81fa0f907902b812409103f81c40c202f016008003c019), (15,0x3880fd07c83c815c0ad04902440fe07103080bc052026012808003c018), (18,0xe202000fe07103380bc052024), (47,0xd625540e203f41e40c0056829013c09504602000e2064030810005e02900f0060014004), (50,0xe202000fe07103380bc052016), (68,0xe203f41e80db06682b414808c), (78,0xd621c404001c40cc064030813405e029), (79,0x1c407f03f41f20f2056824812207f03881900c202f014809003c018), (101,0x7403081540880370100074032016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c9003ec07cc0ccd006383c18018e09b20063826e8018e05ee0063816c8018e0062006382778018e0802006382758018e00aa006382768018e09e2006380f38018e01a6006380398018e005e006380628018e0d42006381948018e07920063801d81d8200bf060d002fc00c400bf03d7002fc13bc00bf0401002fc13ac00bf0055002fc0fec00bf00d3002fc15e400bf05ab002fc017c00c7091b0031c01cc00c7002f0031c1b6400c706950031c064c00c703c90031c1d8400c700690031c14ac00c7041b03ed4017e09d6005f81fd8017e10ba06ae8018c13bc006304010018c023c0063008d04bb4007e0666001f83e38007e1346001f826f8007e09b6001f82918007e09a2001f82668007e0a3a001f82658007e05b2001f817b8007e07ae001f82778007e0802001f82758007e00aa001f83068007e01a6001f83c18007e09b2001f826e8007e0af2001f82788007e08c2001f82f68007e04ba001f81fc8007e07ca001f81f38007e08ae001f80c98007e003e00318133800c600c600318381800c610c200318015800c602420031802f800c600e600318018801f6018a007d804681dda00bf0267002fc0ccc00bf07c7002fc268c00bf04df002fc136c00bf0523002fc134400bf04cd002fc147400bf04cb002fc0b6400bf02f7002fc0f5c00bf04ef002fc100400bf04eb002fc0fec00bf0783002fc136400bf04dd002fc16ac00bf04f1002fc262c00bf05c9002fc13e400bf056f002fc1a2c00bf0243002fc10e400bf07b7002fc049c00bf05d7002fc1dac00bf0231002fc040c00bf010f002fc1c7c00bf0389002fc124c00bf00eb0342400c609de00318200800c609d600318069800c600e600318062800c60d42003183bb800c60076070c8015c0b64005702f70015c1e0c005704d90015c1374005703b10015c13ac005708650015c1ddc0057076b0015c1da4005701270015c0474005708210015c1bac005701170015c09b4005704370015c10e4005703910015c06940c91001f826e8007e0af2001f81f38007e0326001f81f28007e04ba001f81eb8007e09d6001f802a8007e07f6001f82778007e01a6001f80648007e1316001f84778007e011a001f80568007e0bb2001f80c58007e00ea05dc8000c13bc000304eb0000c034c000309b30000c01ec000307930000c134c000304cf0000c000c000304830000c0014000304ed0000c1164000301870000c00c4000301490000c0004003f001f0015c2584005709a10015c00ac00bf0995002fc149c00bf0081002fc095c00bf0881002fc0fec00bf009b002fc249c00bf04db002fc017c00fb009f003ec04cc00fb074b003ec05e400fb015d003ec024c00fb069b003ec049412e9005f826f8017e1222005f804d8017e09de005f82008017e04b6005f80a48017e030e005f82758017e01a6005f82788017e08c2005f83e38017e0bda005f82768017e04ba005f81f28017e07ce005f822b8017e00fa005f82e48017e0486005f802f802260baa008980f3802260176008980328022612c60089804e802260c0e008982c8802260f1a008980be8022604aa008984c880226011200d584de80356043600d582358035604f200d580d78122201770911005dc176c0177009b005dc0524017704ef005dc13ac017700d3005dc13b4017700a9005dc0f14017703c3005dc205c0177017d005dc024c01770973005dc04c40c9d005f81608017e0882005f827c8017e032a005e803ec244400fb05db003ec026c00fb04ef003ec100400fb0149003ec061c00fb04eb003ec034c00fb04ed003ec00bc00fb06d9003ec164400fb017d003ec058400fb0963003ec0d0400fb012504734007e0002001f812d8007e0292001f80c38007e09de001f82758007e01a6001f84d98007e00f6001f83c98007e09a6001f81268007e07fa001f80298007e133e001f84ca8007e0a4e001f80408007e1102001f804d8007e003e007d803e802ee026600bb83a5802ee02f200bb80ae802ee012600bb834d802ee024a0974803ec061c00fb0025003ec26cc00fb007b003ec093400fb099f003ec133400fb04d1003ec148c00fb04db003ec137c00fb0911003ec026c00fb04ef003ec13ac00fb00d3003ec1e4c00fb04d3003ec133c00fb0483003ec13b400fb0459003ec1f1c00fb04f1003ec258c00fb009d003ec181c00fb078d003ec05f400fb0093003ec067c00fb0973003ec26f400fb07db003ec200c00fb06af003ec0a2c00fb0117003ec0a0400fb0791003ec091400fb078f003ec196c00fb01ff003ec082400fb063f003ec223c00fb01a504144007e0f8e001f83c98007e09a6001f82678007e049a001f80298007e133e001f82668007e09a2001f82918007e09b6001f826f8007e121e001f828f8007e1222001f804d8007e04b6001f80a48007e030e001f82778007e09d6001f80698007e09e2001f82768007e07e6001f81f38007e0176001f844b8007e03ce001f828a8007e003e007d8032801f612c6007d8303801f60b22007d80be801f604aa007d803e826f2017703e7005dc0fcc017704df005dc243c0177009b005dc014c0177025b005dc052401770187005dc13bc017704eb005dc034c017704f1005dc1184017707c7005dc13b401770521005dc20a4017704cb005dc007c01770065005dc258c0177009d005dc16440177078d005dc09540109001f81f38007e07ca001f84888007e0136001f80a48007e09de001f82758007e01a6001f82768007e0152001f80138007e1316001f836c8007e02fa001f80498007e12e6001f80988193a000301490000c061c000304ef0000c13ac000300d30000c26cc0003007b0000c1e4c000304d30000c133c00030001000fc2584003f09a1000fc1334003f0995000fc149c003f0081000fc1004003f04d1000fc2204003f03fb000fc026c003f0523000fc136c003f04df000fc176c003f0911000fc007c0177009f005dc04cc0177074b005dc251401770179005dc024c0177041f005dc25d401770943005dc0f7c0f9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15812580056002a006381e48018e0722006383b08018e00760063836d8018e0f720063848a8018e0ed2006381288018e046a0063824d8018e0c96006380d98177a005709b30015c01ec005702d90015c0bdc005703d70015c13bc005704010015c13ac005700550015c13b4005704f10015c079c005707830015c1364005704dd0015c0ec4005704610015c120c005704590015c1f1c005705ed0015c018c0057091b0015c2194005708610015c1ddc0057002b003ec1dac00fb0769003ec00ec00fb0457003ec043c00fb011d003ec112c00fb0685003ec1a1c00fb0279003ec045c00fb05e9003ec092400fb0255003ec173400fb0391003ec06bc00fb01ad003ec177c00fb05d7003ec122c00fb) (ReplayFast.packedGroup 2 0x560f060015826c8005609ba001583e380056108200158438800560c1a0015817b800560062001581eb8005609de001582008005609d60015802a8005607f6001582768005609e2001580f38005601a6001581d88005608b20015803980056005e00158062800560d42))))
def a16 : List (Nat × Nat) := [(0,0xe203f81fa0f907903c012409103f81c40c201e), (10,0xe204001f20f407903c018009f04e02480fe070037018408002f014808003200b), (15,0x1d00aa81c407e83d01e00e006002e015a09f04e026012409103f81c00c204001780a404a020), (21,0xe045540e203f41f20f007002c015a09f04e026012409104001fc0e006e03080bc052020), (24,0x1c08d5e5540e204bc138061014808003a019), (47,0xe806af2aa071013807f03080c005e029012008003a019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1004ec260405ed009782758025e00aa009782768025e08b20097832e8025e0cfa0097832f8025e04e6009781c08025e050200978003822ca00c304eb0030c006c00c303fd0030c094c00c302590030c16ac00c304ef0030c0fcc00c303f70030c0fe400c303e50030c15c400c305f303144012604ce004984d98012600f600498438801260c1a004981d0801260232004980028012606e6004980018012606be004980288012609d60049800d8012607fa004981298012609de004980688012604b2004983c18012609b20049826e801260af2004982768012608b2004983e38012604d60049813e8012607ce0049805c8012601120049804380126011600498314801260092006180588018600c2009780e38025e07ea009782008025e0eaa009782638025e05ee009781398025e0702009780cd8025e10aa0097823e8025e045a090a8044c13bc011304eb0044c1a9c011306a90044c05a40113016503b5401f600a2007d8275801f60036007d8277801f601a2007d80bb801f60f66017e800fc0004003f0051000fc094c003f0259000fc25ec003f09b3000fc01ec003f0783000fc1364003f04dd000fc000c003f07c7000fc007c00fb002b003ec0ae400fb0337003ec13a400fb0365003ec1f7c00fb0983003ec176c00fb034d003ec137c00fb009b003ec235c00fb04db003ec140400fb0523003ec132c00fb04d1003ec13340a39002b8028800ae09de002b8275800ae01a2002b8278800ae0232002b80c3800ae0292002b80d8800ae0f6a002b8015801f60136007d8031801f6110a007d84ba801f6017a007d80bb81b8a00c704eb0031c006c00c704ef0031c034400c702590031c13c400c700910031c05f40b81005f804d8017e0292005f82778017e09d6005f83038017e02fa08188015c0464005700510015c13bc005704eb0015c0344005702590015c26cc005707930015c134c005707c70015c2534005700810015c1344005705230015c136c005704df0015c24340057090f0015c1474005704cb0015c1404005709b90015c1a9c005706a90015c05a40057016503e84007e0002001f80288007e09d6001f81fe8007e09de001f80688007e04b2001f84bd8007e00f6001f80018007e1366001f83c98007e0906001f80028007e0f8e001f81ba8007e0f02001f82948007e06f2001f84278007e06a6001f82798007e0a46001f84a68007e0232001f80c38007e09b6001f826f8007e0bb6001f84dc8007e0682001f81f38007e0172001f814e8007e0dc6001f80258007e003e002b812b800ae012e002b83db81f42003f04eb000fc0004003f007b000fc26cc003f0005000fc0de4003f0119000fc13bc003f00d1000fc0144003f0187000fc1e04003f0523000fc136c003f04df000fc1f1c003f084f000fc0964003f09b9000fc0ff4003f05db000fc0dd4003f04f3000fc0d04003f0003000fc1e4c003f0529000fc2534003f03e7000fc02e4003f029d000fc1b8c003f012b000fc04cc003f0353000fc094c003f097b000fc13b4003f02ef000fc066c003f001f0015c029c0057079d0015c1f44005707970015c241c005708eb0015c208c0057024f0015c09dc005700fb0015c24740f19001f82758007e0232001f82778007e01a2001f80288007e030e001f826d8007e09be001f81fe8007e07ce001f805c8007e053a001f83718007e0256001f80248007e11f6001f80998007e04fa001f82768007e08b2001f83e38007e09e2001f83a58007e0d72001f81338007e12fe001f80038007e02d2001f83c88007e0d4e001f80a98007e0d7a001f82508007e04e6001f813b8007e10aa001f83738007e045a047c8000c26cc0003007b0000c1e0c000304d90000c1374000300030000c0014000307c70000c13bc000304eb0000c0004003f02b9000fc0e94003f0337000fc0de4003f03a1000fc13a4003f0365000fc0c7c003f07df000fc13d4003f0983000fc225c003f08df000fc176c003f034d000fc0bf4003f02df000fc137c003f03fb000fc026c003f0055000fc1004003f0053000fc136c003f0523000fc1344003f04cd000fc1474003f04cb000fc1404003f0015000fc1d2c003f0069000fc019c12ed001582758005609de0015806780056013600158029800560fbe00158018800560c0e0015802a8005611aa001582bc800560bea00158406800560db20015835f8005602620015848d800560b920015842e81c120003097b0000c26cc0003007b0000c1e0c000304d90000c1374000305790000c138c000300030000c120c000300050000c13b4000304590000c1f1c000304f10000c13bc000304eb0000c034c00030001000ac268c002b0841000ac21c4002b035f000ac0dcc002b0319000ac137c002b060d000ac260c002b0897000ac237c002b04db000ac0d1c002b02f7000ac0b64002b0927000ac0fec002b0055000ac1004002b03d7000ac007c002b005f000ac00540057014d0015c021c0057014b0015c064c005700c50015c00ac00c702910031c1a0c00c7050f0031c08cc00c709150031c197c00c7067d0031c019c00c702810031c0e0400c70007035c400ae09de002b817b800ae0802002b8275800ae07f6002b816c800ae09da002b8278800ae03ce002b8069800ae0f06002b826c800ae09ba002b82d5800ae01c2002b8194800ae03a6002b8056800ae0ed6002b80b2802aa002b09b3000ac01ec002b0783000ac1364002b04dd000ac1f1c002b0841000ac21c4002b0897000ac0d7c002b0983000ac0d1c002b02f7000ac237c002b02d9000ac13b4002b0459000ac120c002b097b000ac007c002b005f000ac099c002b060d000ac00c4002b03d7000ac13bc002b0401000ac13ac002b0055000ac0fec002b09a3000ac034c002b04f1000ac1184002b002b000ac0a44002b0683000ac005400c7091b0031c217400c706b90031c0a0400c7065f0031c18f400c702330031c09cc00c7047d0031c1fac00c7022f0031c113400c7003b0031c222c00c706330031c09241021) (ReplayFast.packedGroup 3 0x765004bc1574012f012b004bc0a3c012f0169004bc1b84012f0797004bc1e34012f0231004bc195c012f021b004bc085c08d5004982778012609d6004980688012604b2004980358012602f200498415801260bee07d0800fc13bc003f04eb000fc0004003f00d1000fc0964003f097b000fc26cc003f007b000fc1e0c003f04d9000fc1374003f0003000fc120c003f0005000fc1f1c003f05ab000fc13b4003f0253000fc0ff4003f001b000fc0144003f001f0024c0e84009308410024c21c40093035f0024c0dcc009301190024c1834009309830024c0d1c009300550024c235c0093007d0024c0124012f0291004bc0184012f0097004ec0a2c013b01cf004ec02ac013b011f004ec02bc013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x459004fc23e4013f05f7004fc0944013f00a9004fc1f44013f0275004fc1ebc013f07f1004fc093c0c85009d80c3802760232009d82778027609d6009d80688027605a6009d83548027602ca07d0804bc013c012f04ef004bc00b4012f04df004bc061c012f0119004bc13ac012f00d1004bc13c4012f0461004bc13b4012f00a5004bc029c012f) (ReplayFast.packedGroup 0 0x4fc013c013f04ef004fc00b4013f04eb004fc0344013f0259004fc13b4013f))))
def a17 : List (Nat × Nat) := [(0,0x3880fe07e83e41e40f004902440c201e), (10,0x76a3a01abcaa81c404e01c40c806101780a403a019), (15,0x3880fe07e83e41e40f004902440c2019), (21,0x3880fe07c83c818009204881fc0e206101780b003e019), (36,0x6b10e204a410007f02a008003e01a), (47,0x1c404001fc0e206b02f00f805e029), (48,0xaa81c402f00c405e029012808003e019), (49,0x1c409783f80fe071037018403e019), (62,0xe046af2aa07102fe07f03080bc03e019), (68,0xe046af0e205f810007f03701780a803e), (75,0xd121c407e83d01e40ad04901fc0e206102a009c03e01d), (78,0x1ac438817e03f81c40dc06102a00c403e01d), (79,0x1ac438811e07c83c8138099049022010007f030815003e01d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1824180006000a000182768000608b200018146800060f8e000182788000609de00018275800060002001f812c8007e01a2001f800f8008e012e002381d08008e1082002384388008e06be002381b98008e05b20023808c8008e0c1a002384708008e120a002382708008e05ee002381fd8008e00aa002382008008e009e002381528008e013a002380578008e04fa002381f38008e0142002380118021e0112008781488021e0d06008781708021e0df20087825e8021e08fa008781c48021e04ee008781198021e0cba008781398021e041e0087824e8021e04160087807b8021e0a32008782498021e025608728011c13bc0047002d0011c1004004704eb0011c0344004702590011c16ac004700870011c022c004705b90011c02c4004700c70011c12ec004701690011c05c40047076b0011c008c015500af8277802be09d600af8068802be0c1a00af8152802be009e00af8016802be080200af808c802be0af200af80c9802be045200af8148802be014a00af8057802ee097600bb8458802ee018e09808057c13c4015f06830057c13bc015f028f0057c059c015f067f0057c13f4015f022f028440296032600a582788029609de00a5827580296017e00a5803a80296092200a580b181772013b0783004ec1364013b04dd004ec13bc013b04eb004ec0344013b060d004ec0dcc013b02f7004ec0a94013b0041004ec01c4013b004f004ec00b4013b0401004ec0154013b03fb004ec0e84013b0119004ec0964013b0579004ec138c013b04f1004ec1184013b0483004ec13b4013b0459004ec0a34013b05ed004ec0274014b04130052c1054014b03e70052c1d34014b07390052c0284014b016b0052c0a04014b03810052c1274014b02910052c2154014b065b0052c15ac014b00890052c143c014b01cf0052c0e44014b02870052c08dc014b022d0052c070c014b06650052c0784014b01f10052c07d40dd9009d82758027606e6009d802a8027607f6009d83c18027609b2009d826e802760af2009d82768027608b2009d80c9802760452009d82bf802760522009d82f98027607ca016a804bc13bc012f04eb004bc0344012f09b3004bc01ec012f0783004bc1364012f04dd004bc1f1c012f0097004ec004c013b02b9004ec0e94013b0337004ec13a4013b0365004ec0b7c013b07df004ec13d4013b0983004ec2384013b05db004ec0d34013b02fd004ec137c013b03fb004ec026c013b0055004ec136c013b0523004ec1344013b04cd004ec1474013b04cb004ec1404013b0071004ec181c013b0041004ec1d2c013b07d3004ec2334013b03e503ab40106009e004182778010609d6004180688010600d20041803582602002704ef0009c13ac002700d10009c0464002701870009c0524002700130020c013c008301f90020c136c008304df0020c0274008303fb0020c026c008300550020c0104014b074b0052c05e4014b009304ba4010609de004182758010601a20041802f80106013600418488801060bb6004180a48010612c6004181a08010600ca004180be801060082057e804ec26cc013b0793004ec134c013b07c7004ec244c013b008104024004e0292001380c38004e0232001382778004e09d6001380688004e013a001381fd8004e01360013802a8004e002600a583a58029602f200a58049825d2002704ef0009c13ac002700d10009c0464002701870009c05240027009d0009c026c002700550009c02b40027005f0009c0fec002702590009c26cc0027096b0009c0934002707c70009c13b4002700a50009c1ffc002708e10009c1ff4002704010009c00b4002707650009c16e4002703d30009c02a4002700210009c004c015f06a90057c05d4015f01790057c05f4015f01830057c0614015f09930057c163c015f06e10057c1514015f05410057c15b4015f06cd0057c1a24015f069d0057c0fdc015f01350057c15840d5d00a582778029609d600a5806880296023200a580c380296029200a5804d8029600aa00a580568029600be00a581fd8029604b200a5827680296013e00a584b18029609be00a5826d8029603f200a5820080296005a00a583b2802960b7200a58054802960be600a583548029602ea00a580bc8264a013f009b004fc13bc013f04eb004fc0344013f0065004fc0094013f0105004fc0084013f03e5004fc01cc0b91009d80a480276030e009d84d9802760f26009d8269802760f8e009d8277802761226009d84a6802760102009d84028027609a2009d8200802760a46009d826d8027609be009d848680276121e009d828e802760996009d828080276013e009d8052802760176009d805080276015e009d80bb80272017700a5005dc027c01770149005dc0464017704ef005dc13ac017700d1005dc0964017703f7005dc0fb4017705f3005dc16e40177004b005dc05dc017705b5004e40296013e00a5827780296080200a580a480296030e00a5808c8029609d600a580688029609da00a58052802ee014200bb8057802ee02ee00bb8056802ee014e06a88057c13bc015f002d0057c0464015f04eb0057c0344015f02590057c13b4015f08f90057c16e4015f05f70057c02a4015f05f30057c1f44015f03dd03d7402b609e200ad8277802b6012200ad80bb802b6092e00ad805f81a9a014b02590052c1074014b04210052c0fb4014b069d0052c17cc014b015b02dc4027e1222009f82ed8027e030e009f808c8027e09de009f814f8027e0682009f80ba81712012f04ef004bc13ac012f00d1004bc26cc012f007b004bc1e4c012f0483004bc1f1c012f05ab004bc0dd4012f0781004bc14a4012f0379004bc213c012f0353004bc0b34012f04f3004bc148c012f094d004bc061c012f08e1004bc136c012f03fb004bc0bbc012f04df004bc00b4012f004f004bc176c012f0299004bc0a7c012f03e7004bc04cc012f0049004bc025c013f06b9004fc1d2c013f0245004fc027c014b00b10052c05dc014b02d30052c1f44014b00230052c05940155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2380118021e0522008783418021e010e008b80478022e0126008b84ad8022e00e6008b80178022e0eba008b84768022e0ac6008b82078123a010f03d70043c13bc010f04010043c13ac010f00550043c026c010f04f10043c181c010f08850043c1b64010f05970043c13fc010f00bd0043c246c010f01310043c142c010f07bb0043c08bc010f044d0043c1d1c1115002381eb8008e0136002384788008e09de002382008008e09d6002381fd8008e0292002380698008e09da002380128008e0b2e002383038008e0b22002380468008e012600238017826a2003f04eb000fc0154003f025d000fc0f94003f00c902e44000612f6000184d98000600f6000183c18000609b20001826e800060006) (ReplayFast.packedGroup 2 0x8782758021e00aa0087804d8021e0262008780328021e004e064e8011c026c004704ef0011c13ac004700d30011c181c004707d502cb4007e07ae001f82778007e0802001f82758007e00aa001f804d8007e07f6001f80a48007e01a6001f83c18007e09b2001f82788007e11e2001f800f8008e1286))))
def a18 : List (Nat × Nat) := [(0,0x1c407f03f41f20f20780248122061), (9,0x3880f9079030015c09204881fc0e206101780b003e018), (15,0x7563819ac0aa81c407e83d01800ae05682a012207f03e01e00e2064030010005e02c014808003a019), (17,0x3ab1c0c38817e09703f810007f038819005e029), (32,0xe046af2aa071025209c03080bc03e01d), (67,0x38812804001fc0e206701780a4042019), (79,0xaa81c404001fc0e206702f00bc05201f), (82,0xe806ed0e205f80fe06402f00f805e02b), (86,0x38811f04001fc0dc05e01f00c005e026)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10003c139c000f07df0003c176c000f04df0003c136c000f00050003c26cc000f07c70003c1e0c000f03a30003c0e9c000f08470003c0ddc000f05230003c1364000f04f50003c1344000f04dd0003c001c0027001f0009c00ac0025001f808c8007e1366001f83c18007e09b2001f826e8007e0af2001f80a48007e030e001f82778007e09d6001f80698007e0bb6001f826f8007e09b6001f80368007e0132001f80828007e0212001f82f98007e07d2001f803c8007e03b6001f80fc8007e0b02001f80288007e07b208d88003c1334000f07df0003c0934000f04eb0003c2584000f08e90003c267c000f092d0003c000c000f094d0003c0154000f00c3000a4000e07ae000380a48000e030e000382778000e09d6000380698000e00da0003804c8000e0342000380a8808ea000300050000c26cc0003096b0000c13b4000304590000c13c4000304830000c11840003007b0000c000c000300010003c1784000f061d0003c1864000f05e70003c0acc000f02ab0003c0a9c000f075f0003c0974000f04b50003c0094000f0007000fc0abc003f0899000fc1bcc003f061f000fc0a4c003f004d014d4001e09d60007802a8001e0136000781fd8001e0292000782778001e01a6000782f38001e0f060007826c8001e09ba000782768001e04f6000780148001e0232000780168001e009e0007802f8001e015a000782518001e0c0a000780548001e0e96000780bc81aa2000309b30000c01ec000307830000c1364000304dd0000c15e4000300030000c120c000300050000c13b4000304590000c1f1c000304f10000c13bc000304eb0000c25ec000300010003c0cc4000f03950003c0e6c000f051b0003c0ab4000f03970003c216c000f035d0003c0dc4000f00d30003c0524000f04f30003c137c000f094b0003c136c000f009b0003c148c000f04d10003c1334000f051d0003c132c000f05010003c007c000f05a90003c23dc000f02910003c1a0c000f00070011c0b5c004701f90011c2384004700230021c09f4008703e70021c11f4008702e10021c08cc008706f90021c19fc008703870021c0a141281002382778008e005a002382008008e05220023804d8008e0292002382758008e01a6002380118010e02fa0043805a8010e019a004380438010e0086008b803a8022e02ce04ba8021c13c4008706830021c13ac008703fb0021c13bc008700d30021c1184008705970021c13fc008701630021c062c0087050b0021c010c0117022f0045c1b440117028f032a4021e0126008780488021e09de008780168021e08020087812c8021e09d60087802a8021e07f6008780698021e1326008782f98021e0b720087834b8021e02da008780108021e0ac60087803981722004704f10011c1a0c0047009b0011c1184004705ed0011c13ac004706070011c2214004704ff0011c098c0047050b0011c08bc0047044d0011c19540047066f0011c18c4004705a10011c08e40047019f03264001e09d60007802a8001e0136000781fd8001e09da0007822c8001e0b560007800d8001e000e002380338008e0126002380598008e12ae0023836c8008e0156002382f98008e1236002381458008e07b20023832e8008e04e606ce8003c13ac000f001b0003c0154000f009b0003c0fec000f04ed0003c1164000f05ab0003c001c0047028b0011c02ac004700b50011c255c004706d90011c005c12b50007833e8001e0cbe000781bf8001e0502000780038193a003f007b000fc25ec003f09b3000fc0ab4003f0331000fc1f1c003f085b000fc137c003f04db000fc148c003f04d1000fc1334003f051d000fc132c003f0501000fc13ac003f0371000fc0d74003f094b000fc0154003f009b000fc0fec003f0397000fc13cc003f039b000fc0524003f04ef000fc034c003f0783000fc1364003f04dd000fc15e4003f051b000fc120c003f024d000fc13b4003f0459000fc17b4003f04f1000fc0c5c003f095d000fc267c003f01e7000fc1004003f03d7000fc007c0047027d0011c0f9c0047074b0011c250c004700670011c0574004700930011c164c004706d90011c0a440047091b0011c1a0c0047047d0011c08cc0047065d0011c197c004702730011c11fc004706cf0011c094403ad001f84d98007e12f6001f803d8007e062e001f846f8007e049a001f842d8007e09be001f826d8007e0a46001f82688007e099a001f84cf8007e12ba001f81568007e0662001f83e38007e0a3a001f82658007e0a02001f82758007e06e2001f81ae8007e1296001f802a8007e0136001f84c18007e072e001f82798007e0736001f80a48007e09de001f80698007e0f06001f826c8007e09ba001f82bc8007e0a36001f82418007e12d6001f81468007e003e0023812d8008e0046008781488021e0116008783038021e0db2008780438025e0b2e0097848d8025e02f2009780988193a011704ef0045c1004011704eb0045c01540117009b0045c0fec011701490045c034c011704ed0045c1164011705ab0045c024c011700b50045c009c011705970045c01d4011701670045c158c0117002f0045c246c0117095b0045c193c0117001d0045c0a04011700ab0045c0a2c0cbd0027805a8009e0126002782758009e00aa0027804d8009e07f6002782778009e01a6002780988009e0b06002780138193a010f04ed0043c13c4010f01e70043c026c010f01490043c13bc010f04eb0043c034c010f097b0043c120c010f06070043c2214010f09570043c165c010f00bf0043c092c010f01630043c1244010f023d0043c09e405950023804d8008e09de002382758008e01a6002380118021e02f2008780be8021e0c0e008780438165a004703d70011c13bc004704010011c13ac004700550011c026c004703fb0011c0524004700d30011c13b4004704590011c008c0117008d0045c024c011700870045c165c011705910045c17fc0117002f0045c0a2c011700a90045c246c011706cf0045c193c011702730045c0a040cb5) (ReplayFast.packedGroup 3 0x5702e44008e0232002382bc8008e09de002382758008e01a6002382668008e09da002382788008e03c60023813d8008e00a20023800f8008e0f820023837e8008e04ce002383c38008e0442002384e88008e08260023803f8273a003f0051000fc13ac003f001b000fc13bc003f00d3000fc1f1c003f0805000fc0f5c003f0047000fc1d94003f004b03114004e0f020013826a8004e09b20013826e8004e12d6001382738004e0fbe001382ed8004e09be0013826d8004e09ae001382948004e099a001383e38004e101e001382768004e09e2001380f18004e08b6001384d98004e08b2001383e68004e036a0013839f8004e03d2001383c38004e04ce001380e68004e00ee03548003c25ac000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cd0006c13b4001b04590006c13c4001b01e30006c116c001b09b30006c15d4001b02910006c1f7c001b07c70006c0994001b00230006c20bc001b08e10006c1d0c001b07c30006c2014001b07870006c099c001b004f0006c0fec001b03430006c06ac001b013f0006c088c001b01810006c157c001b006b0006c0024001b000d0015c1d2c0057) (ReplayFast.packedGroup 0 0x1b01190006c0964001b05790006c13bc001b04eb0006c034c001b))))
def a19 : List (Nat × Nat) := [(0,0x7101fc0fd07c83c81e0091), (1,0x702357955038809c03f81c40c202f016808003a019), (3,0x3880fe07c83c81e00c004902440e2061), (6,0x3b51d00d5e5f82aa07101f20f2060824812207f038818405a01f), (9,0x7101f80f9079030415c092048818405c01e), (15,0xe046af2e8071013809203f818403e019), (19,0x1c409781fc0e206701780a4042019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b90015c1e8c0057004b04ed4004e001a0013804c8004e09de001380368004e0002001380038004e0006001382758004e019e001382768004e08b2001382788004e03c60013822d8004e1366001382ba8004e0522001384b58004e09ce001380028004e02920013808c8004e020a001380848004e049600138009800ae0056004380218011e07f60047802a8011e07c6004784a88011e0bb20047802f8011e015a004780a08011e027e004780be8011e01260047804a8011e101a004783548011e0d4e004783a78011e0e720047837a8011e09ba004783c58011e0152004780608011e048a004783bf8011e0492004781018011e09460047812d818fa008704ef0021c01b4008703ff0021c09940087096b0021c139c008707df0021c176c008704df0021c136c008704d70021c134c008707c70021c0cac008702a30021c1494008709ab0021c14740087002d0021c013c008704cb0021c156c0087050102f9400ae09de002b8036800ae07fe002b8132800ae09da002b8278800ae03c6002b8273800ae0fbe002b82ed800ae09be002b826d800ae09ae002b8269800ae099e002b83e3800ae0dfa002b83a1800ae0e7e002b815f800ae052a002b8161800ae04b6002b8016800ae0a3e002b82ad800ae0a26002b8280817ca002704eb0009c13bc002700cf0009c01b4002700990009c0464002701050009c0524002703ff0009c13b4002704f10009c078c0027027b0009c139c002707df0009c176c002704df0009c136c002704d70009c134c002704cf0009c1f1c0027001b0009c0144002700630009c071c0027058f0009c125c0027051f0009c029c002706a90009c05dc0027017b0009c20dc002707650009c1604002700130015c1474005708050015c132c005706fd0015c1404005708830015c01f4005704d50015c137409b1001382768004e09e2001380f18004e09ce001383ef8004e0bb60013826f8004e09b60013826b8004e09d6001382668004e1102001382688004e0dfa0013826a8004e06060013828a8004e09b20013827a8004e0a020013803781372000704ed0001c13c4000701e30001c116c0007096b0001c139c000707df0001c176c000704df0001c136c000704d70001c134c000709b30001c1164000700030009c00ac002700130021c0dac008703270021c0734008701b500f4400ae09da002b8278800ae03c6002b822d800ae099e002b84d9800ae08b2002b83e3800ae12c2002b8293800ae0e7a002b80e6800ae10d2002b80da807a2002704eb0009c25ac002704e70009c1f7c002705db0009c137c002704db0009c135c002704d30009c004c005700550015c13b4005704f10015c078c0057045b0015c26cc0057024d0015c1164005707c70015c00ac008707cd0021c23a40087099f0021c24b4008701b50021c07a4008701cd0021c1e24008703690021c2094008704d10021c13d4008700c30021c1354008700150021c137409b1002b8275800ae00aa002b8276800ae09e2002b80f1800ae08b6002b8273800ae0fbe002b82ed800ae09be002b826d800ae09ae002b8269800ae0f8e002b8266800ae0a4e002b8268800ae039a002b826a800ae03d2002b83e0800ae09b2002b812d800ae036a002b826e800ae135e002b8192800ae05ca002b8061800ae09ea00148009c13b4002704f10009c078c0027045b0009c26cc002704590009c1f1c002700810009c1f34002701b50009c1cfc002701e90009c07340ef9000382768000e08b2000382788000e03c60003822d8000e1366000382ba8000e0522000384b58000e0f8e000382778000e09d6000381ff8000e00da0003804c8000e0006001384c68004e06720013815e8004e064e0013840e8004e112e0013846f8004e036a001382bc8004e060a001381718004e0e7e0013826e8004e07ae001380298004e07fa001381a88004e09b2001381f18004e09aa001380d18004e09a2001382668004e0a3a001382658004e0a020013848d8004e0e9e001380348004e00ce00138096825ba000704ed0001c1164000704f10001c078c0007045b0001c26cc000705750001c0a440007096b0001c139c000707df0001c176c000704df0001c136c000704d70001c134c000704cf0001c0524000700030009c2584002704cd0009c1344002704d50009c1364002704dd0009c004c005705250015c2544005703e30015c04fc0057013b0015c00941019001382768004e09e2001380f18004e0f8e001383a18004e0e7e001380da821a2000701490001c0264000704ef0001c01b4000703ff0001c13ac000700cf0001c13b4000704590001c13c4000701e30001c116c000709b30001c15d4000702910001c25ac000704e70001c0934000703fd0001c000c002709510009c0f8c002705d90009c04fc0027013b0009c00940027017d0009c024c0027012f0009c2034002705850009c1f6c002704dd0009c13d4002701550009c1364002705dd0009c1354002704d10009c1334002708e90009c267c0027092d0009c0314002708210009c208c0f31000382768000e09e2000380f18000e09ce000383ef8000e0bb60003826f8000e09b60003826b8000e09a6000383e38000e00260003812b8000e00a6000380118000e09a20003826a8000e09b20003826e8000e0fca000383f18000e0006002b84d7800ae0a02002b80da800ae0996002b839f800ae0a4a051c8011c13b4004704f10011c078c004707c70011c1334004707870011c1f34004701b5039f4004e09da001382788004e03c6001382678004e049a001383e38004e133e001382928004e0dfa0013839f8004e036a08288006c13b4001b04f10006c001c001b01e30006c116c001b096b0006c0004001b04e70006c1f7c001b05db0006c137c001b04db0006c135c001b00050006c26cc001b07c70006c1e04001b05290006c0dec001b080f0006c0df4001b04d50006c1334001b04f50006c1364001b04dd0006c004c001b000d0011c1e240047073d0011c0734004702cf0011c1f04003d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4dd0010c1364004304d50010c1344004304cd0010c1474004304cb0010c1404004300430010c0b8c004308e10010c1d0c004303050010c0d44004308830010c00b40043004f0010c0fec004303e30010c156c004305f30010c1794004305b70010c22dc004300930010c0254004301350010c04cc004301310010c0084008f074f0023c180c008f054702b04010e09de004380368010e09d6004380678010e09da004382788010e03c6004381298010e07fa0043800d8010e00a2004380158010e060a0043837e8010e06a2004384418010e0eea004382cd8010e1236004382f98010e0e9e0043804981792005704eb0015c006c005704ef0015c01b4005703ff0015c0994005700cf0015c00b40057) (ReplayFast.packedGroup 2 0x2700010009c001c0027000d0009c000c002704eb0009c13bc002700cf0009c13b4002704f10009c078c002700050009c26cc0027096b0009c0934002707c70009c0994002703ff0009c01b4002700990009c004c0043098d0010c0ce4004302bd0010c0ebc0043081d0010c15e40043))))
def a20 : List (Nat × Nat) := [(1,0xe203f81f80f90790304124091038818405e01e), (6,0x3880fe07c83c81e009204881c40c202e), (9,0x3880fe07c83c81e009204881c40c202d), (17,0x2fc0710182092048810005001e), (21,0x5540e200c005e02d010007c03a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7830004c1364001304dd0004c0e9c001301490004c034c001304e70004c16ac001304f10004c0024001b00bf0006c01d4001b00730006c246c001b086d0006c2034001b03e70006c04cc001b09450006c107c0acd000982758002606ee0009802a800260136000981eb8002609de000982008002607fa000983c18002609b20009826e800260af2000981d3800260292000980698002609ce000983ef800260bb60009826f8002609b60009829180026110a0009845a800261176000980be800260126000984ad800260e9600098469800260eba000981148002604ee000981c58002604f2000981028130a000f09b30003c1e0c000f04d90003c1374000f00010003c25ac000f00050003c0ddc000f03a70003c0524000f04ef0003c13ac000f00d30003c139c000f006d0003c0264000f00070004c0f8c001309510004c22140013013f0004c04ec001300930004c1d5c1019000784d98001e0002000784b58001e000a000781bb8001e0132000782778001e00da000781328001e0006000781cc8001e063a000780db8001e09da000782788001e03ce000781268001e09ce000783ef8001e0bb60007826f8001e09b6000782918001e09a2000782668001e133e000784748001e0f8e000784048001e074e000780a48001e09d6000780698001e07460007827a8001e0f060007826c8001e08b2000781a58001e000e00098004800360522000d84508003612a6000d8281800360726000d80a0800360022000d80798003612aa000d83228003604be000d80af80036012a000d834f800360d26000d8140800360496000d82d28003603fa000d822980036041a063c8004c0f5c001304eb0004c0ff4001307830004c1364001304dd0004c1f1c001308470004c0e9c001304e70004c0024001b005b0006c017400190009804c8002609de00098036800260802000982758002607fa000983c18002609b20009826e800260af2000981d3800260292000980698002609ce0009827680026092e000980478002602fa000980b080026012a000982c0800260e76000981148002604f2000980048004e00b2001384068004e0276001382c88004e006e09548004c0f5c001304ef0004c1004001301b70004c13b4001304f10004c079c001303350004c1f1c001304e70004c1f7c001305db0004c137c001304db0004c148c001304d10004c13340013051d0004c132c001304eb0004c09440013098b0004c1e84001300090009c00bc002703930009c1b04002705ad0009c09dc0027038b0009c081409850007804c8001e09de000780368001e04ca000783e38001e1366000784b58001e09ce000783ef8001e0bb60007826f8001e09b6000782918001e09a2000782668001e09e2000782768001e0732000784048001e049a000784cf8001e07ae000782008001e09d6000781fe8001e11d20007818e8001e0f060007826c8001e09ba000781d38001e0292000780698001e066a000784238001e0746000781468001e0b56000780d08001e00b2000780038004e00b6001380068004e0522001384508004e12a6001382818004e0726001380a08004e0022001383d38004e01e6001383228004e0b920013803f8004e02be001381f48004e0dbe0013834f8004e007e001384378004e083605768006c0264001b04ef0006c1004001b01490006c16ac001b000d0009c2034002703eb0009c16040027015f0009c164c0a6d000d804c8003609de000d8200800360292000d82758003601a6000d827680036043e000d82c88003607d2000d801781722000f04eb0003c0ff4000f04ef0003c01b4000f00990003c0164000f096b0003c26cc000f034b0003c0f5c000f07830003c1364000f04dd0003c0524000f00d30003c139c000f03a30003c13d4000f04ed0003c1164000f05ab0003c125c000f008d0003c0254000f00b50003c1d8c000f068b0003c1b7c000f05810003c02ac000f02730003c0914000f03830003c2034000f028b0003c226c000f06810003c0a0c000f04530003c168c0e89000380008000e1366000384b58000e09e2000382778000e09da000382758000e000e0003822d8000e03c6000380068000e019e000380018004e0026002180108010e06d6004384c68010e0e7a004380e68010e103a004381718010e0f820043800d8010e00a2004381828010e005a004381eb8010e0c36004384838010e0f32004380898010e095e004380258188a004300030010c13ac004304ef0010c033c004304ed0010c1164004304f10010c078c0043045b0010c26cc004305750010c0a440043096b0010c139c004307df0010c176c004304df0010c136c004304d70010c134c004307c70010c0524004301190010c0084008700430023c026c008f00550023c02b4008f00470027c20bc009f073d0027c2384009f07890027c2094009f09ad0027c1344009f004f0029c1d9400a704d50029c02a400a704d90029c1aa400a702a5026e4011e0232004782758011e09de004780678011e09da004782788011e03c60047822d8011e0aea004781488011e09ce004783ef8011e0bb60047826f8011e09b60047826b8011e09a6004782678011e0f8e004782668011e0a4e004782688011e0e7a004780e68011e09aa0047814a8011e0586004780f48011e0f820047826c8011e0a3e0047812d8011e111a0047826e8011e0a26004783b28011e0a02004780548011e054a06a88021c13b4008704f10021c078c0087045b0021c26cc008707c70021c02040087082f0021c1cf40087074303be400860232002180a48008609d60021827780086019e002182768008608b2002182788008603c60021822d800861366002182ba800860522002180288008600c6002180108010e01360043802a8010e110a004380568010e017a06e28010c13b4004304f10010c078c004305db0010c137c004304db0010c135c004304d30010c26cc0043094d0010c0204004304d10010c1354004304d90010c13740043001f0010c1f04004306fd0010c07340ef9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd82008003607fa000d818e80036036e000d80f3800360f06000d826c8003609ba000d81d3800360292000d806980036108e000d822c800360b56000d844280036011a000d804980036016a000d8013800360e96000d8406800360506000d80b3800360ac6000d812a80036005e000d848d8003612b6000d832780036003a000d814080036026a000d8055800360d9e000d81c1800360516000d8139800360f96000d8340800360bd6000d80fe8003608fa000d8244800360496000d80d28003603a2000d839b800360cf2000d8134819aa001304eb0004c26cc001300010004c25ac001300050004c0ddc001304e70004c1f7c001305db0004c137c001304db0004c148c001304d10004c001c0013094d0004c01540013009b0004c0d8c001309830004c1f1c001304cd0004c13c4001304ed0004c000c001303990004c20240013024d0004c267c001303d70004c13bc001304010004c0ff40013031d0004c06dc001308df0004c1e0c001304d90004c1374001305790004c0e9c001301490004c034c001303a30004c13d4001308470004c0024001b02910006c2284001b05030006c0034002300bd0008c01cc002307470008c00ec002300690008c23bc0023001d04ad4003609d6000d802a800360136000d81eb8003609de000d82008003607fa000d844280036116a000d845d800360126000d83ae8256a001304eb0004c0ddc001300550004c026c001303d70004c13bc001304010004c0ff40013) (ReplayFast.packedGroup 2 0x360012000d8275800361366000d80008003612d6000d80028003606ee000d8273800360fbe000d82ed8003609be000d826d800360a46000d826880036000e000d84a68003600aa000d804d800360f8e000d82668003609e2000d8276800360006000d81cc800361012000d812680036133e000d81eb8003609de))))
def a21 : List (Nat × Nat) := [(1,0x1c407f03e41e40f004902440e2061), (3,0x7101fc0f907903c018009204881c405a01e), (4,0x7101fc0f907903c018009204881c404001e), (6,0x7101fc0f907903c018009204881c405401e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9826a8002609a200098004800460b520011804c800460136094c8004c1334001301490004c13b4001304f10004c078c0013045b0004c15d4001302910004c1f1c001300230004c1f34001301b50004c07a4001301cd0004c1e24001303e30004c25440013021f0004c00940013013f03ca4001e0006000784b58001e0002000782738001e0fbe000782ed8001e09be0007826d8001e000a000784d98001e09da0007822c8001e0f8e000782d58001e09e2000782778001e09d6000783c18001e074e000784238001e06ee000782918001e07320007826c8001e01a6000780a48001e09ba000780038002600120011816e8004603f2001184cb800460422001180dd80046080200118016800460696001184418004607f60011804d800460022001381b18004e0026001781318005e017e0017803a8005e12760017800b80066101a001981f3800660266001983a580066128a0019804980066083e001984ab800660a66001981ee817ca002f04f1000bc1174002f009b000bc13bc002f04eb000bc034c002f060b000bc0094002f0179000bc05f4002f0185000bc097412bd0013804d8004e09d6001381fd8004e0292001382778004e01a6001384428004e0ac6001380498004e02ce001383a58004e101a001380988004e00b2001383f48004e04a200138122819020023009b0008c0524002304ef0008c13ac002300d30008c01b4002303e30008c2544002308850008c00d40023013f0008c024c002307570406400261366000984b580026066a000983e38002609ce000983ef800260bb60009826f8002609b6000982918002609a200098266800260a3a000983c18002609b20009826e8002606ee000980a480026108e000982788002609de000982768002609d6000980048004606c6001184a68004608ba001184c1800460136001180078004604b6001180268004605f60011849e800460336001182818004611960011811a80046040e001180088004e016e0013803a8004e00e60013848d8004e0026001784068005e07ce001780998005e027a001784a38005e052209448009c026c002704eb0009c0ff4002701310009c161c002700b303f44004609d60011802a8004601360011800d8004607fa001180a48004609de001180698004609da0011822c8004600b200118442800460126001183a580046101a001180b3800460272001183968004601ca0011848d8004612b600118357800460c9e0011800b8004607e600118140800460aca0011832d8004604aa0011822a819d2001f04eb0007c0154001f001b0007c0ff4001f02530007c0964001f04ef0007c034c001f04f10007c1dd4001f059b0007c03a4001f05f30007c2134001f057b0007c0f6c11dd00098275800260036000981fe800261366000983c18002609b20009826e8002612d6000981bb800260292000983e380026108e000982738002609de000980368002601320009802c8002600160009817d800260012000f81a58003e07c6000f84a88003e006a000f809f820320017004d0015400261366000984b58002606ee000982758002607fa0009800d800260132000982778002600da0009802c8002607fe000983c18002609b20009826e80026029200098069800260f8e000984238002609ce000983ef800260bb6000982d58002609da000980dc80026127e00098281800260012000b80078002e014e000b802d8002e0016001184068004607d6001182c08004602f60011804a800460f3a0011834980046003200118022800460be6001181c9800460d52001181ec80046040200118148800460a6e0011840d800460856001183b3822a2001701410005c13bc0017006d0005c0524001702830005c059c001700350005c0fa4001705f30005c1724001702470005c00cc0017000b0008c03940a7d000f80a08003e0132000f82778003e00da000f802c8003e0292000f82758003e01a6000f83e38003e0b56000f82788003e092e000f84aa8003e02c2000f804a8003e016a000f81248003e0b02000f80558003e1196000f84068003e0516000f81038003e0506000f82d38003e097e000f80738003e052206988004c13ac001303fd0004c006c001300990004c13bc0013006d0004c0164001303ff0004c0524001300d30004c1f7c001305ab0004c0024001f005b0007c0044001f03e90007c0f64001f000f0009c00d4002705f90009c21bc0027080d0009c020c0027017b0009c10ac0027084d04b8400460be6001183cf81722001b00990006c13bc001b03ff0006c0524001b04eb0006c034c001b04ed0006c087c001b05910006c0fa4001b003302e4400260282000982758002607fa0009800d800260132000982778002600da0009802c80026029200098069800260b560009824b8002612aa0009804a80026016a00098007800260b02000980558002601d2000982f980026101a000980b7800260b3e000980738169a000f09b30003c25ac000f00010003c139c000f07df0003c176c000f04df0003c136c000f05230003c1344000f04cd0003c1e0c000f04d90003c1374000f00050003c0ddc000f03a70003c0524000f03a30003c13d4000f00030003c0e64000f07c70003c211c000f024d0003c13c4000f04ef0003c13b4000f04eb0003c0c74000f08090003c23a4000f099f0003c0ff4000f04010003c0f5c000f00070004c0d8c0013094d0004c260c0013009b0004c0154001300090006c0034002300bf0008c01d4002300730008c246c002300110009c0a44002708a10009c254c002705030009c0e4c002700f30009c004c003b0133000ec1d2c003b013d000ec05740d3d001382778004e00ea001382758004e00aa0013804d8004e07fa001382bc8004e0292001380698004e101a001380988004e02c6001380138004e0fd2001383988004e12ae001380bc8004e01e200a48008c13ac002300550008c026c002301490008c13bc002300d30008c16ac0023086d0008c2034002303e70008c04cc002309450008c107c0acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8750003c0f8c000f033f0003c068c000f091b0003c1d3c000f006703bc4000e12d6000380008000e09ce000383ef8000e000a000384d98000e09da0003822c8000e051a000382788000e0006000780038002608b6000980f1800260aea0009843f8002605220009824f800260a36000981d580026075a000982bc8002609ea0009826e8002609b2) (ReplayFast.packedGroup 1 0x3c008c000f07cd0003c2584000f08e90003c267c000f092d0003c0fec000f01b50003c0f5c000f01e90003c099c000f01cd0003c1e24000f))))
def a22 : List (Nat × Nat) := [(1,0xe203f81f20f20780248122071), (3,0xdd86342fc1740aa81c407c83c81820be05e02e015c0a2049024410007f030810007c03b01b80bc03c010), (5,0x2aa071006002f016807c03a019), (6,0x15503880fe04001fc0e206b01780b403e006), (7,0xe046af2aa071015c0a803f81b806002f014808003e019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1277 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1277 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1277 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1277 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1277 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1277 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1277 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1277 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1277 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1277 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1277 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1277 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1277 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1277 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1277 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1277 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1277 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1277 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1277 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1277 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1277 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1277 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1277 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1277 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1277 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1277 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1277 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1277 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1277 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1277 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1277 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1277 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1277 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1277 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1277 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1277 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1277 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1277 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1277 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1277 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1277 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1277 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1277 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1277 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1277 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1277 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1277 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1277 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1277 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1277 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1277 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1277 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1277 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1277 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1277 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1277 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1277 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1277 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1277 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1277 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1277 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1277 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1277 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1277 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1277 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1277 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1277 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1277 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1277 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1277 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1277 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1277 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1277 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1277 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1277 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1277 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1277 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1277 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1277 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1277 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1277 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1277 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1277 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1277 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1277 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1277 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1277 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1277 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1277 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1277 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1277 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1277 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1277 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1277 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1277 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1277 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1277 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1277 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1277 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1277 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1277 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1277 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1277 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1277 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1277 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1277 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1277 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1277 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1277 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1277 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1277 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1277 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1277 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1277 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1277 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1277 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1277 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1277 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1277 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1277 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1277 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1277 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1277 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1277 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1277 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1277 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1277 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1277 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1277 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1277 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 41, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1277 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8361) : outRef i%2≠0 → outRef i/2<1277 ∧ newAt (outRef i/2)=i := by
  by_cases he0_65 : i<4160
  · by_cases he0_32 : i<2048
    · by_cases he0_16 : i<1024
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
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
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
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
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
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_28 : i<1792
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
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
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
    · by_cases he32_48 : i<3072
      · by_cases he32_40 : i<2560
        · by_cases he32_36 : i<2304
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
        · by_cases he40_44 : i<2816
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
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_56 : i<3584
        · by_cases he48_52 : i<3328
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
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
        · by_cases he56_60 : i<3840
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
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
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
  · by_cases he65_98 : i<6272
    · by_cases he65_81 : i<5184
      · by_cases he65_73 : i<4672
        · by_cases he65_69 : i<4416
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
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
      · by_cases he81_89 : i<5696
        · by_cases he81_85 : i<5440
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
        · by_cases he89_93 : i<5952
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
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
    · by_cases he98_114 : i<7296
      · by_cases he98_106 : i<6784
        · by_cases he98_102 : i<6528
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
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
        · by_cases he106_110 : i<7040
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
      · by_cases he114_122 : i<7808
        · by_cases he114_118 : i<7552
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
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8361 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8361 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8361 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8361 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8361 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8361 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8361 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8361 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8361 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8361 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8361 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8361 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8361 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8361 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8361 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8361 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8361 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8361 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8361 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 61, newAt (1216+i.val)<8361 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1277) : newAt i<8361 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
