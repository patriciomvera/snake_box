import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3a7ce9a3a5c28b3a5a008087c16e35c416d35a0d6723405051410523227489c13c053014bc8ac22ac4f6291ca46145888a801dfec8019feb09fc27e24ec93a09edfea1cf41641ccc7301cbc16007e03940e8015009903920e3038b0524260097c2fa095825108502080804200050813d else 0x4ee13b681e6071819e05c812e030808e00d7fc8bcf4b051a44a2cb902e5902a2e34b9a40c0b8e45790272e7d0332e3d16d2e5502948dcb9940bd15d7fc4e81251a00b7fc07021c5874115bce5415b857815dce3e158457b15e8e49159cf4b15ccf4a38ce059812200a7fbc3a6811dfee) else (if page < 3 then 0x59d4f783decf773e054b43de96463e00f7f59cce6939a0e6d51160862ea0bb52e955112e995132ee151456554aa2a1c8f623ad43e8236054166859250e54a4165c59050d54a1821606980cdff54f583880e1c29a7fcc22508913b7088d3b44ecd3ad05c93dd4f70104040d3c44efc0fe else (if page < 4 then 0x5fa17e55f897e14da136d58893694db962358996b84da936f58916275ae537658a16ba5bda0d682d208a81ba06480e1ffa4b2e0d5822606d818e0517fe55cb495924949655c159e159882c608781ae061813e035809e0117fdd55240f903b4121521412903d412d524411d520596d522 else 0x451d13a44d11366d3dcfe68d9a427479d1d6915d2275add196665cf8735993963498d075318ce75258cd7521881604dcfc6041cef6869b9267e1bf96819b786ddd9f470ada0f6e1d9f66fadb6e6f398c4630d8c26305bc76ce98005ff9b3b65e57f65fc997d64d592964918ac62a9866))) else (if page < 8 then (if page < 6 then 0x7141f1b7151c0e7035bb87d11a507b51a537c01ed16949ef97b354e553adefe6511ea9650dea77a999427a95ea37b91ee67b9581a4f2d3d34f49ea84f3dc5b4e553994e4139d4e793934e6139c7685c3a70fdd9b7125da370edde97101d9c78a9c437681de7484921c48612156cbd133 else (if page < 7 then 0x593162a57955d057095b1567558a55654b551252d146dd0503e08ead39c8d7e34e0bba2a2895423e87521b9867816743be0c8029b08ac1780415e8a7de5e8e7de9e8c7dede917eddf6a78e5f547d55f577e55ded77cddf67e41f2376adf9b7605d8074ddd3e71ddc7b71f1c4e7155c56 else 0x10a4425120c422106041710504131048410103040a106c3fc0fe83f90fdc3f50fc83f010003ef0f983e50f8c3e20f843e00f783dc0f6c3d90fa43d70f544ce132c4c312e83cd0f304a412483c911c84190ff83c14d79e974ead7365ca57195c016fc5b816db5b056925a1567959b165f)) else (if page < 9 then 0x2c24ad917c8ac728b4a27285ca0c28009e8276c97a25a486f21a85dc218485a213c82d17588041fd07e11ea07921dd04b912e04bd12b84ad12a84a3128849f1278491124048d123048a11c447011b446c11ac469117845d1164458115c455112c44a10f843b10e843910dc43313304bb else (if page < 10 then 0x1e547721dc476e1d8075e1dd970119ac66a583466658195fb57d466353694cf532465952694885099422506d416193140e192c64a4be92dc48251f947bc6394791127448c633445063218c50fd43a50033fccfe93f046213e88f913ccc6193c6460733a4ca52d88b5c2d4cb4d2cfcb1a else 0x256c959255896b21a485f215c856215084d2130847210083f20f083b20ac82a20a082720948201ffc7fe1fec7f11fbc7ee1fb47eb1f7c7de1f6c7d81f5c7d51f487ca1f207bd1ef07b81ed87b51ecc7ad1eac86c1e9885c214483820b87a020607d01e6c7901e3c78c1e2c7891e0477f)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2b7cad82b5cad42b4cad22b40ace2b34ac02afcab22ab8aad2aa8aa62a90b5e2d38b1c2a50ab52894a14284ca112824a08283ca0527f89fb27e49e327889e1272c9c626ec9b926d49af26b89aa26a49a626909a32684999265c9882614984260c97e25f4a2928609f825949642584960 else 0x581d5f633554db33394275091417330140f32fccbe4c792e647c0ca33288ca143d50094014ff43fa8c943f34c913eccf38321cf1a3218ebd3878e0f381cc752d68b492d20b462cf4b3c2cd8b302cb8b2a2ca4b182c5cb142c4cb122bdcaf62bccaf22bc4aef2ba4ae80000ae42b8cae1) else (if page < 14 then 0x3f5cfd63f4cfcf3f00fbf3ef0fbb3ee8fa03e7cf9b3e68f983e3cf8e3e2cf893e1cf213c78f183c58f143c4cf093c20ef43bcced73b28eb53830e113814e043800dff37e4df637d4df437a0de73790de0377cdcc3720dc536ecdb736d8da43684d9e3674d8b5aa0ce05a90cdf583ccd8 else (if page < 15 then 0x53154bd52f14ba52e548a51bd4215055414504940d503140a502540350094004ffd3fe4fd530b48151f847b91ed47a91e347891df47791d0473d1cc472d1ca44891134449106441510344090fc43ed0f843dd0e8439d0e343890d0433d0cc432d0c74008ff13fc0ff63fa0fe63f88fe1 else 0x4f0866202c8a7b3db8a724a3ca793db522d29d0f6948ac8e639788de469c8e5397515a2388e5b45612961b80d3346d06df34c46de42f8d2e34a8d2831c0c6f1b646d118b05e1173c2800960255093c16505300e803640ce845d7055a856aa5a9960457e95f957cd5f257b94d553214c7))) else (if page < 19 then (if page < 17 then 0x7021d78789dc0475d5e266ea9d306e79e156ea5d2f7795ba474b5b076c91cdf6c69e586c79cdb7769b1c7365dd7774dcd272adc997261b116b8da9f6a458c562d98b360097f05f91ab562f580d5fe97ab5e0d58759290c35b296c53ab0eab3aa96724f19645590545f1d4474f1b853c3 else (if page < 18 then 0x44b9afa45c19567b41759723175e40617402cd4b383f80e013f8da7535212ad41c564b6ca923d5bc573c7a01f887ecddd97eb1fab7565d5c7e71d057b15f8e7411f897255cbb7e75cba7e3df8c72e5f837dfdbdd6f71f606d5df486d59f456a19af46bcdaf27cedf375dc5c0975e5c01 else 0x31b4c6c588156556414fc28e487a58e55790f005ce5a516b75ad966f59c4036013542c5b0d6c47891223453d7275c5e121847e11e8462111844210f843610c842e10a8426108841e105841003b0d605791391afe1a2523215050326e89c946a2417a65c1a9e6a95f0b388dab26a61958)) else (if page < 20 then 0x722829d0b4917d1b9c880242090772057c805ec03e63680535d380730b397f454684425d68e63220518f0230a4d2ff4f717accc5516d8014169c0a302205b30054c65169808b02245cb004400c002802724849181c206a81ab02411a6c24002e46ab08fc0b845310113d00e274880a8f else (if page < 21 then 0x1d8ba22e4518c0664ea37214ede58ccf6c2ea86975c746fd35141cf064467d1a8905c0b9c36613554280dbcd3b298c91d043c90635106ff0cb80da1a9c10e0034d410d4c0db34f437a5c6890500e43983d3022c0b402c50b542d70b3da6b1cd400f03b4e7334202a00b582d10b502d3 else 0x2e30e2c416073c3cf0f3b57a0874595033334f90430da836b5c6c4a90cf83231fe527703a916c58dc00b0434dfd3cc4923326c359145cb9c07581ad39e04e70df121d3d1d88e1c3c35f34e98f9234c1ba06b850b0de171c0ca08e00a9c3751bbc3400de40eb1680326155c32d844c59f))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x249d189457cb7c2fbc88806801162e506ee45948c52430d9802801ea2f7806b2734336454071421f4a3404780510d25e886934bc80b0c2cc0b200470d59e7d5d2c36e06e4bcb22dd8e307142ed0e008c616c4be31a7068021f88ee392cf443940e3c33e8f451aa46c01348b890124f5a else 0x661170838c163684558564f545126a048fd28ec87c0b888e923a12245f3934b720c3551465d5f4a09d9d654d8af1c654f465d196e38d0692298068a39e4a411e64f58012c6c1454d2284548a5800dccf158ac0587ec18fd53a029e1bb42e338804e045ad22713503343970688415058e) else (if page < 25 then 0x41548d45da869f0dc437f72351f42374b68018c0655d48d51342975165542a80d0d59f297836209714f30cfc0381ef82ff4994b6a0e34a317239a7606959005c38992264d7581c5c1575ce920c4a3175d13a9a3406f09660cb032722242ab29313500c944e80db4bbe2074514157089e else (if page < 26 then 0x1b749483da0d1013e9ad36ab80e223841bf053452e39e9229455890d6d791886cb57020601a596bf56b33418060586805e5c796a33c8846549c0466586c0a14174b695da5b8069a0f704641ddc0a980af403139458716175f7d7206a1d6164de40710d2d0754034bd82f65a846a29754 else 0x33c06a1045cb6f2dad33f5c1daad4cb5ad44cf1afc0ab13590b2419522e211c3414d39462902e29c47390e40e7640b48b613d050e39f419833e138d40a0d3c33d4e4d48d01e109c8d4313645323918d0f403d01448d56ac4098e5a28ccb7024002715ac4c563d9c2540a252365c95aa3))) else (if page < 30 then (if page < 28 then 0x6285d446465e117831e0a570dbc26d8c1d76579ce570842eb719583960758df6071820782573860cde5f65899675d117395f6d8417305d0f643d90c642dd6a7971d5a643817f4a852a20538e220dd01db671c1ca06590f307241d10d0418d5bc014722f5d2922e8bbf01a4a590b6c1cc else (if page < 29 then 0x264171f3708dc309d8e772f081b750a4b7b2fd8bf358616ad652da69144d7cc1a5852419f926e082428a09d1c5f3bf848607a528127ac36c33e4d0b07481ce0b952a94aa83420d4507741cd0740ce8373065c1810a901aa069c2b706251a9657d8f35f11c177641d8e7c941af6129847 else 0x5c2996565c875808e558e6a018ee471daa96a6590712c9892678d0bd777989b5f59e236241f5a5db5b4e0abc35702282b306c45b20bbc2b514a81c40d3c8ae13dc8c22f803471a612720d1050705f81b833dd6e62fd4c051428be92f382df300505b636d9ef2e5daba06b04e1240cee0)) else (if page < 31 then 0x45442a216a85ab16a45ad16a05b016bc5ac02b40a902980a502b00a802ac0ae02900aa029c5ae55d557155c156f55d157755d957355c808e024c091024808f025409402404d32e6c6a348f0f526b1dbc37381c680560ed26038dc05c54c8d5c5119a49458e46805c075c4ca0b6ffc1b2 else (if page < 32 then 0x6b0561944383722c391311a4d21046b5aac6e8da9c6b0c07450a96b00cbcc530c9178509e17be06519526a41107432910c0d1539f35086ec6ca5354565ce352f05f1e3daca83223572c146090221dc1da75801b538842bb38dd91275d8f3d3cf93285bcc0f321cd38f33d9e2d21fc884 else 0x55ed61f488914e404d42e55995eb56c99b5465934a066dc9b156dc314d45b1967f9caa41e5a25491522666d08d8455573e689133d4c9538572fce616da9ca61c3556123ed1541bdd18d0465cbe15b467c2ec1c9c2954a4003ec0403f79b184038ff5107cfdb6aa91ac40e520f0bb0a3f)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0xb6532b423532e67e909e4cd0e364ccd3531509ce638c45502eb418a2df850f1ba96f2225c8a772753450b3417d0ae533a51cd33957a9b9536c13414d4851007806fe097426e2e6026c072ce550d3107802c405d558c57055e037e2f195e97cd0f9521ed14d404942d53f4f4238a54fe else 0x53c417c509426f037015a8474c544a815075cfdd0807544e94a912253d65ef853754e234003291590563452c55d5d7175655791432d994e440544fb3d54b6d66f1ca8729ca354d91cb50788bff76dc35a6fcdc58490c11a1c604e514444a70cc913f44f923b72c01886d6dcbd4cd5072) else (if page < 36 then 0x1b4e1d40214990ad10043f2c02c58d0e7e156855e6e6c8c95aacfa33f31a62698d903147c4ee21ac08728c883727dccff15944de404151f20549da2d9c0624a68b0869b055901a8f4874b8bee557022f2fc955a2fc054469a8fb214ec5370ca817913e5a7469e160b09c0a2c21b80e1 else (if page < 37 then 0x21d57500c8885b65a53a85abdb27698011029e1a5f28555f42d2c85828588593fc86615f748ca3cc8ded519d474041805023346901780d9b44dd5d54a7913c383889a557d6a569bd423384007b07fa11a06985b57b70a3669e42e963f057640c51622fc406134c92e560f012c27701f3 else 0x731ce25721d80877885857431d1837658cb5d80fb07208e2a72252f171084ef4c6d2db419105f15fc500418da6d096c13b58f106214741c0224c1f107f411c5ff01a32c3c56c15ac5660ab85216bed27f3585c454ff13fd21e0ca84a015e72f7c9f0559c96a546c7da16894f01f8082c))) else (if page < 41 then (if page < 39 then 0x25a130a1dcc7911df9a611494a046979b7553b455f53054111dd4598745dce26fb47d931407941e68a8d2828e060afcc526cb020469c8f4939d58c96ca0a6e2cf885028a051c5878793064019f1420ebb2c64ab42c6c5024a7458b16002dd397c2ad417835c54345150cd452c0ac0be2 else (if page < 40 then 0x1a2c19d063018f1b9068d21c8168675d8ec6871cc565288fc65442c60ce59cd67399c8699d61328dd9ca08d929f639c4bc40b19b74cbd33030019cb63a59044948e6a4ca5a2c68a556e6725a5a10684050fa03ff35e12332fe01ec63ad8ed6a0c4d6294c4821370a452969b606e2db70 else 0x9dd5d122a8ec43d94ec367596052d6c9225ad57de28f963123f970403c0d2f2d088ff4281a05681035d30094ac39096a958d481c295c11326607c90dc0d01074ca705fb0bb32eb0e3238e4e3f39001f467621161a14d0d220d65222a041d391d32a36c4e5815d41a40684b6113c4338)) else (if page < 42 then 0x4d853a04878be66120bd31d7174a14a514963e87066db48c006480b013f5b0570e1c3e06eca2b14e8553536407c020148716645272db052874d179d633176b4ad0e3a4acc57258e984b3cd8967696131922c02e62a38aa72940b072944a4f39f08924118d0e67fca4b250c89b2948a4e else (if page < 43 then 0x11d840e019c0702be8b0c20688db0d384855d5405b01dd7652e811ab4dc0bdd6ccc066020c56002040520dd95191eb0f43237009e67f084e6829c03077019e4495a7f445468654944f313c850d06d08be585083a711879722d08b546987982a2c6a63d8913b4d80bc32e2d3665385365 else 0x21240d188bf103409d026809b229034a01d44f5228cb9202705a42f708c11e2961228996152218f5c09acf5b53780fa4720a76227cf5013b08952cb44092b7407a4dc4bcd14f4ac614fc463))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x11cca8433ad2916032159071d71f44b80768566159230c5040aac5201b5c86307f018b14ac89a19d819c0b28a27096c19d13bd2b713dcbb92e000998566159856418d1c84bc34ad41b32f161592e0838b856413509e43908566159050826d2f0111a6914bc44ad92b22f04000058c201 else 0x2afe1592d7173a85650b8856615969f2159856615975253742e0c8e90e5ce6621943534044340401c90785644e58566159856615985653646a1615985661590d5847213912bc01387f30bf4e4c14081a2142c1dc15682ac15b8e360c98f2c14d02dd0d91a8a6dc21591e0d7390dcc0d8) else (if page < 3 then 0x2ef85713d088e08564a4f38a61593871b8a856489b85661592b18baa856435a85654fb28c80ad2e50bec2f29267025c1c385640ab106e159165a1590720bc6856615941142b485647f2020009a85655ff4ae44fd4448a104ae215975b94d406804753f3876d64f9737466a15955ca159 else (if page < 4 then 0x5f4086b29a8f272334e4845f4bce85642db4571059238e15928a08a9562a15922c2159460c0df389a15909c17c42e31e0428d8d028564d007a3c89e11821590b908788565d0c670595c692e1593d30f4b397c8c71e12159856503f85648c0408837e0b8615985661594ddcd523949166 else 0x8565af17349a271a3a15915b2159729a1594c983418565725856419248ce15947ed6ee630e159065e159856573e014520e7ea1d33856615985661594cb5b9a63a0112856560014f19e233f5b8885659da85641d14cc02545d45c8113a0e4267617c35fc920d38d57445d161592d5e159))) else (if page < 8 then (if page < 6 then 0x6e9810a0424f2d37a6159856517277a5a2671e5cdc0d7615953348c43cc832d85661598566159856587c45a2159227cf518564e4a85661598565d3085661594e000ea8564be423b2159856517c7435b4044b512185661596c421594dee1591378b5a8564bde2f6e15905da1596af6159 else (if page < 7 then 0x3a21590b8010c85661591bd00878566159602a159466c32b483215922da15902a215921de1598566159022e1590c86159856423f856489802d615933a56e66ae5c5e287035769ada970d4a1590bacb6d14442c985658261549da568ac4ee68a18bb7562159398468f0de1c627199c12 else 0x9c6159120845f856452a402db3128f6159856468c10101b922dc34801b6159856582b10043438564872138c6784568bd78564b7785652380fa615948e458a45457f61ab4093386c29e8566159136468123c0a3f856615985643343888f298566159312155f5bb61590d249058564d42)) else (if page < 9 then 0x2bac4da239caa7282d24f49389ed6a3215926ed169253085845a827539808445ca61598564ba606d47ca65059bb4a65d530ab84ba6b91b0f33d92241c944f54106159856615906561598565b2a6dcc52d160e1598565c8685648f185661595cfca504895226064d24985661592271562 else (if page < 10 then 0x1e0615934b82c12348bb11d94e8c34b059c57e572a2e1993b039c68534acd3438cc2e5520d4718566159856615985640d606f21594bbd2da739c2d40b4c2d1286ca2a0b49bee3cbcc4730ec09f856403200a402e85661591698c3a3c6408a19e61592fa503c2d10b7a6b201aa2c86159 else 0x8565a7d07809508564e3785645091b248e11db0152856572f580c4e1856615985661591556159656974d856535e1439afb452e15928e0e628565b8b856615962a921f1c1615922a019e4514a1d8564bfc04688563d1084220ec823205a15920007b31ea21595c9215901258ec8566159)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x856615934c85086a1835085661598564b5b0de8b720a9c90385661590b34b3d2cb8afb0658a9623a81770b302cf0a742ce278c8eb1a60697273e15902d215985643461a1926885661590b4035505ea15985641b625e4f6615d0bdd0d110421418bd16b54a0827d49d885641cb2288289 else 0x57c15df14414c22330c46503cb4a0ca836848021594c612e5384886d0cf8369436cfee3fa8fd6391cfcb3ec21593e48f1c144ce153c00ea4382cdfc40e615985661596a1cb6a2f2c6ac06e215928c17af1a4e1598566159290a1598564f63035c377856615985646e934b46fb8566159) else (if page < 14 then 0xcc02a00904089856615985640118566159856434c224215985644f12294bc8856417b2e8c11533dd753237c03f6519a8b69fc92c45e10b1228cdfd3fd0cfa0179a8f0520d3633a8dd98566159856572c85656f705f21595d281a3018c36085661590c90ba22200ed75cb488249e0704 else (if page < 15 then 0x6fc8e433a120b1b6945d51421598564700856432540d433f1f8a15985661598564a2931153093864bbd0cb117706ae1590db01d519be15985661590cce15921897ae063803834c41ac0dba15919b03231b761598566159073e1591bbda880b2e1596a261595d08fda0dd02c31380e5c else 0x8564657588019f5884186856450c40641ca0460ba785641910d6ce2a2eb6159856513c05d4e2d1a506898564d2507841c6488d2988564e5b41214db22b572b44da15930f82d9075171385661594dd850a458833214f61592d7d6e34d3568f5a2c2d606642ea40d82a60dbdcaa34a900f))) else (if page < 19 then (if page < 17 then 0x23f21596cad8b9699c1af699089267be15909013387879a6522ee159856615916882ed017174b8564b498564e63856615958cd6d0658038e7814ce56a8903e34cc3272d20f210aa1a610df57098565250624d9472eace657634bb7242cb5d08da1598566159166d73d59ea159856561a else (if page < 18 then 0x27b84d25a486f92848b4e285000a45e808602743360dc83540df003d85640850625a5303e21593f021598565d614174ff00211cac44ec046003443e0ac806101606d98564e2569dcbda08be15943d9aa915a8695168437685646d38565de5219dacf08b15487cb5a7242919f573019f4 else 0x856615969419f277561596f2da048565c6d8566159856615985641178565baf67b61596f2a159326853f43be15970a215943d21595b3e159856615985661598566159856615985661598565cca72f9ad76d05d063ae8dae85661597cfca2c8565f3e4ce59f863c1c2f85661596e35eb2)) else (if page < 20 then 0x8565e60219115730fcc3d3104c3c3110c4331000a702900a302880a602800a902840aa0294c42556d55a556555e5585560557555c024008e023c08c024809102357df28258395b7da0f67c59f06e15a0667f44182fe8afe1e09d08750db3c6ed4f973ebd829856615953c615971f5a52 else (if page < 21 then 0x6ddc41a67259fc1661bb685657ef37c8dc56e7c4ed75015515040a0e743990253dd0972e49081225912844a454b0525b8048d5cbf688d9ab66a5c515da534e8565708783cd351b61b3d4d055823875da347e5f553d70a6121c45122399b3a0765d8e60c590368bda3f4c91d5b03c17ec else 0x21a885b6e6ca2122641644251a70147dd5a29b05031588e4515705684ff1c0e39794aa49d55d2161c26f05e0556399c561856488563a44ea33c4cf075642d748ac26a09b0e201375056220d33f1c0cb7c0d14a3909dc557486133e29819fa67ed9c752558364211b175e052118565134))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x13d09273ab0b6c148c95103b561833fc5706709a0563b44ec388467b19d4338043d00e29a02af6f10e140810514063055407f4f383ca1217156c53514c456069ec55f2f5851b69bcbd85c506ea2f99b820d2832e1b8c68213cc269241854e2218d2029b4be82a4c6f24a58be767f98ee else 0x856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856489728b4a2b28b88e269b8a2f56f0a3328d4cf2066d8f4491067c074832069d82bd2934569145cf433fd4bd945202e7) else (if page < 25 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else (if page < 26 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159))) else (if page < 30 then (if page < 28 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else (if page < 29 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159)) else (if page < 31 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else (if page < 32 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159) else (if page < 36 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else (if page < 37 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159))) else (if page < 41 then (if page < 39 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else (if page < 40 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159)) else (if page < 42 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else (if page < 43 then 0x85661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159 else 0x21598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159856615985661598566159))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6b01d80bc057ac07602d015eb01780b4057780b405600bec05e02d015ca4233a4052027004e7017809c00f9c06e02f013ee02f013801f380bc052027dc05e029013e1020808403384042019008c101080640238404201d008e101080740330404201d00cc201d00c80470808403e0118202100f80470808403e0198202100f8066100f80640238404201f00ec1010807c03b0807c03a0118403e01d00cc7c2331f088c742331d088db00f806c017d807c03600bb601f00e806fb00f8074037f00e806c01719088fe03700f805eb807c02e007ae03700c805eb807c032017dc03e01900bfc032017003d100880340134409e011007cf017807c01f3c03e00f003de01f007802e780bc02200f9e01f008803ef00f804401ff008803c00f7804401e00bf804401e00bb403a011006da01d006802ed008803401724052019004c9014804401324032011004d2019008802648064012007c8044012007,0xad30aa50a770a490a1c09ef09d909ab097d094f092208f408c70899086b083d080f07e107b307860758072a06fc06ce06a106730645061805eb05d505bf05a9059305650538050a04dd04b1049b046e0440041203e403b7038b035d032f030102d302a60278024a021d01f101c40198016b013e011100e300b50087005a002c0000) else (0xc5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020c1040810407f8204101f80e70408203f01eff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc0760379d8446740ba03d00f807803b01900abd80ec05601b9b84666e1119b02d807c03801b80c804c0169b02d80ec03e01c00dc064016fc06e02700bf101880a4023c4082031014c101880a4023c406202d008c101880b4023c406202d014e202d0148047880c405e011820310178047880c405e029c405e029008f101880bc05b880bc05a0118203101780b7101780b40532f096cbc2532f08ccbc223f80bc04e00f9684a65a111,0xaa40a750a460a300a1a0a0409ee09d809c209ac09960980091c08ed08be088f08610833080507d807aa077c074f072106f406c60698066a063c060e05e005b2058405560528051204ae0480046a045403f0038c035f0331030302d502a70279024b021e01f001c2019401670139010c00de00b1009b0085006f0059002c00160000)) else (if page < 3 then (0x7f03881bc0d7f40da04d016fd036819405bc40da04d016fd03881b405bf40e206d026f1036819405bf40e206d032fd03681ac05bc40da06b016fd03881b40d7e40d2049014f10348124053c40d2067014f1034819c093610a0ff02f813c03ffc0be05700fdf02b813c03ffc0be057027df02d813c03ffc0be05b027ff030817c03ffc0c205f027ff030817c0aff40c205d026fd02e816c03be40c205900cd902b8124033e40b2057024d4428b51095f10308144023c40a2049008f10308144093c40c2051026f1028813c0234409e049008f1028813c093c40a204f026d3c2834f097d3c23f4f088d3819c06e02f014009e04a02353819c06e02f014009e04a00753819c06e02f014009e0460076b027812c01749088e9024811401364092045004e902c812408b44092045004e9028812408b640a2049022d9024811c08b3c092047003e7027812408f5c09e049023e2819408a005c502a811400b8a06502a8117140aa04d022e2812408a005,0xb670b390b0b0add0aaf0a810a530a2509f709c9099b096d093f091108e308b5089f08710843081507e707b9078b075d072f070106d306a506770649061b060505ef05c1059305650537050904db04ad047f04690453043d042703c3035f02fb02cd02b70289025b022d01ff01d101a301750147011900eb00bc008d005e002f0000) else (if page < 4 then (0x1920a9044821ea4132089043d4824411208799048822410f020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20618103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe171bf853efe141bf84befe12dbf847efe111fe07b03780fefa171be8506fa12fbe84b6fa129be8447e81ec0da05dfe07b03580efe81ec0b603bfe07d03d80eff81f40f605bfe07d03d81afc81dc0ce057b8853ee2141b884bee212db884a6e211fb88476e2119b88447881b40d2051fe06f02780bf7819c09e02ffe06f03380bff81bc0ce04ffe06f03580bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d604f,0x9850956092708f808c9089a086b083c080d07de07af07800751072206f306c4069506660637060805d905aa0594057e05680552053c0526051004e204cc04b604a0048a0474045e0430040203d403a60378034a031c030602f002da02c402ae02980282026c0256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0xf605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036bf05b82cc12f7e0b7059829f041620a9048e082c415a091f105882b4153820b105682a7041620af048e082c415e0a9c105882bc15b620af05682a6fc15e0ab047f782bc1560a7ed05682ac14b5a0ab0528237ac1760ab045dd82bc15608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157d20b105482279c15e0a7043f382dc15e0a7b7054829c10f6e0af054829f841820a1048f08304142099c10508264123c20c105082770414209d048f0828413a099c105082741334209d04c8247841820a104fe0828413e091c1050827c1334209f04c82470414209f04ed0827c13a099db05d827c137b609f04d822eec13e09b045ed827413608bbb04e826c117b609f04e826e8413e09904bdb827c12e087b704c825c10f6e09f04c825e8413e091047e782bc11e087af04f823c10f9e09f048823f3415a09d046e682b412208dcd04e824411b9a0ad046822f3413a08d045d48264122089,0xc5c0c060bb00b5a0b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0xe106f833c13ffe0e106f833f841be0db04ff0837419a09ddd06d833413bf20e106c8267e41c20d906bf08344192091f10708344193c20d10668247c41c20d1066f0834419e0c9d10678334123c20d106783374419e0cd064ef034019e0ca063023809ddc0de068033c19408e0277083741a20cddd066831411bda0dd06683174419a0c5046f6834419a0c5dd068833418b9a0cb0628237b419a0cb062e883341960c5d10678334197d60cf066832f6c19e0cd065f3833c18e087cd062821408bca0cd06281175419a0c5022f2835419a0c5cd064831408b0006082f81780b80580282020c10508106020c10588107041620a1020c041820bd020c041820bf020e082fc142041c105f82c4083820bf05e8107fc17e0bb057df82ec15e09fbf05d82dc13f7e0bb05b82bffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7be05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403af605f02e016e0b2053025af81700b7059029812c036,0xd240cf50cc60c970c680c390c0a0bdb0bac0b7d0b4e0b1f0af00ac10a920a630a0d09b709880959092a08fb08cc089d086e083f081007e107b207830754072506f606c706980669061205e205b205830553052304f404c5049604670438040903da03ab037c034d031e02ef02c0029102620233020401ae0158010200ac00560000) else (if page < 7 then (0x728197840c3be05fdd02eed816f640b3ae057d502ae881473409b92049bf01fdc80e6bc05f5a02dab015d480a69c04f4a0259f00fce80766c037320199700bca80564c027220118f007c680362c0171200987003c28016020f90708306020f90788386020fd0788306020fd0788386020ff0708306020ff0788386020ff07c8306020ff07e83e6020fd0768377ec1d60db05dfc83d41d20d9f907b83a41b3f20f707a8367e41ee0f5074fc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f7073ff83bc1d60cff1077833c15ffe0f107783afc41da0cd056f683ac19a0ade90738324153f20e907382a7841b20d1050f083741b20a1e106f8364143be0d7067827ffc1be0db04fff83841be09f,0x86f085a08450830081b080607f107dc07c707b2079d07880773075e07490734071f070a06f506e006cb06b606a1068c06770662064d06380623060e05f905e405cf05ba058a055a052a04fa04ca049a046a043a040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7802400e002300864024009002300860028c12004000857024005c0230087f027812007e00f0043f013c09003e0078021e009e04801c003c010e004f02400c001e00867027812004e00f00432013c09002400780217409e04800e803c010ae04f024005c01e00851827812001e0087e027012007c00e00427012007300e0043c013809003800700219c09c0480138038010c804e024009001c00857027012002e00e0042a013809001400700214609c0480070021380900118070021fc09804801f8030010fc04c02400f80180084c02400e601800878026012007000c00438013009003000600219c0980480138030010c804c02400900180085d026012003a00c0042b813009001700600215009804800a0030010a304c02400300109e04c024003c0180084e026012001c00c0043f812609003f0043f012609003e00424c12007300878024c1200700087802400e00130087002400c001300867024c12004e00864024c1200480086402400900130085d024c12003a0084f024c12001e0084e024c12001c0084c024003001300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067,0xdff0dc30d870d4b0d0f0cc60c7d0c340beb0ba20b590b100ac70a8b0a420a0609bd0974092b08e20899085d082107d8078f0753070a06c10678062f05e6059d0554051804cf0486044a040e03df03a30367032b02ef02b30277023b01ff01c30187013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000))) else (if page < 9 then (0x60027812604000f57027812602e00f57027805c01e009d6027812602c00f7f027012607e00e7e027012607c00e78027012607000e70027012606000e67027012604e00e64027012604800e60027012604000e4e024c04601c9e04e024c03c01cfe04c024c0fc018fc04c024c0f8018fc04c01f00300139804981cc031e009804981c0031c009804981800319009804981200319009802400600277409804980e80316c09804980d80315c09804980b80313009301180627813009300f00627013009300e0063f81e009003f01c0021f80f004801f00e0010f307802400e0010fe07002400fc0600087e038012007c0300043c01c00900380180021fc0ce04801f809c010fc06702400f804e00878033812007002700438019c0900300138021fc0c804801f8090010fc06402400f804800878032012007002400438019009003001200219c0c80480138090010fe05d02400fc03a0087e02e812007c01d0043c017409003800e8021c00ba0480180074010ce05d024009c03a0086402e812004801d0043f815c09003f00b8021f80ae04801f005c010f005702400e002e0087002b812006001700433815c09002700b8021900ae048012005c010f005602400e002c0087002b01200600160043f015009003e00a0021e00a804801c0050010e005402400c00280086702a012004e01400432015009002400a00215c0a804800b8050010fc05182400f8010f005182400e0010,0x10931057101b0fdf0fa30f670f2b0eef0eb30e770e3b0dff0dd00d940d580d1c0ce00cb10c750c390bfd0bc10b850b490b0d0ade0aa20a660a1d09d40998094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153010a00c10078003c0000) else (if page < 10 then (0x51827813001e00c7f027013007e00e0063f013809803e0070031e009c04c01c0038018ae04e026005c01c00c54027013002800e00628c13809800e0063f81f809303f01f3f81e007e038004ff01e007c038004ff81c009303f0183f81c007e030004ff01c009303e0183801260730307803801260700307803800e0060009ff033812607e02767024c0e604ef0067024c0e004ef006701c009c013fe066024c0fc04cf0066024c0e004cfe064024c0fc048fc064024c0f8048c804981cc091e00c804981c0091e00c80380120027c00c80498180091c00c803001200279c0c80270120027c00c00498180081900c00498120081fc0ba04981f8075e00ba04981c0075c00ba0498180075c00ba03000e80279c0ba0498138075fc0b604981f806df80b604981f006df80b603e00d8027e00b604981c006de00b603800d8027c00b603000d80279c0b6049813806d900b6049812006df80ae04981f005de00ae04981c005dc00ae049818005d900ae049812005d900ae02400b8027740ae04980e805d6c0ae04980d805df80ac04981f0059e00ac03800b0027c00ac0498180059900a802400a0027f809303e008ed8126036011ff027812607e00f7e027812607c00f4f024c0e601ef004f024c0e001ee004f024c0c001ec804f024c09001e,0xef30eb70e6e0e250ddc0d930d4a0d0e0cd20c960c5a0c1e0be20ba60b770b3b0aff0ac30a940a580a1c09e009a40968092c08fd08c108850849080d07d107950759071d06e106a50669062d05f105b50579053d050104c50489044d041103d50399035d032102e502a9026d023101f501b9018a015b011f00e300b40078003c0000) else (0x2e813c09c01d00780395c09e04e00b803c01ca804f027005001e00e51827813801e00e7f03f013007e03e0063f013007c0398063f81e009803f01c0031f80f004c01f00e0018f004c01cc0e0018fe07002600fc06000c7e038013007c0300063c01c00980380180031fc0ce04c01f809c018fc06702600f804e00c78033813007002700638019c0980300138031fc0c804c01f8090018fc06402600f804800c6402600e604800c78032013007002400638019009803001200319c0c804c0138090018f005d02600e003a00c7002e813006001d00632017409802400e8031f80b604c01f006c018f005b02600e003600c7002d813006001b00633816c09802700d8031900b604c012006c018fe05702600fc02e00c7e02b813007c0170063c015c09803800b8031c00ae04c018005c018ce057026009c02e00c6402b81300480170062d815c09801b00b8031e00ac04c01c0058018e005602600c002c00c7f02a013007e0140063f015009803e00a0031e00a804c01c0050018e005402600c002800c6702a013004e01400632015009802400a00316c0a804c00d8050018ae054026005c02800c7e028c13007c00c7e02600f802300c78028c13007000c70028c13006000c66028c13004c00c64028c13004800c64026009002300c60028c13004000c56028c13002c00c54026005002300c7f027813007e00f0063f013c09803e0078031e009e04c01c003c018e004f02600c001e00c67027813004e00f0062b813c09801700780315009e04c00a003c018,0x118a114110f810af1073102a0fee0fa50f5c0f200ed70e8e0e450dfc0db30d6a0d210cd80c8f0c530c0a0bc10b780b2f0ae60a9d0a540a0b09c20979093008e7089e0855080c07c3077a073106e8069f0656060d05c4057b053204e904a00457041b03df03a30367032b02ef02b30277023b01ff01b6016d012400db009200490000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0xba05b027807403600f7f02b813c07e017007bf015c09e03e00b803de00ae04f01c005c01ee005702780c002e00f6702b813c04e017007b2015c09e02400b803d740ae04f00e805c01eb6057027806c02e00f7802b013c070016007b8015809e03000b003df80a804f01f005001ef005402780e002800f7002a013c060014007b2015009e02400a003d740a804f00e805001eae054027805c02800f7e028c13c07c00f78028c13c07000f64028c13c04800f57027805c02300f54028c13c02800f7f03f013807e03e0073f81e009c03f01c0039f80f004e01f00e001cf004e01cc0e001cfe07002700fc06000e7e038013807c0300073cc1c009c0300073c01c009c0380180039f80ce04e01f009c01cf006702700e004e00e79833013804c00e78032013807002400738019009c03001200399c0c804e013809001cfe05d02700fc03a00e7002e813806001d0073f016c09c03e00d8039e00b604e01c006c01cc805b027009003600e7f02b813807e0170073f015c09c03e00b8039e00ae04e01c005c01ce005702700c002e00e6402b81380480170072e815c09c01d00b80396c0ae04e00d805c01cf3056027005801cf005602700e002c00e7002b01380600160073f015009c03e00a0039e00a804e01c005001ce005402700c002800e6702a013804e0140072d815009c01b00a00395c0a804e00b805001cfc05182700f801cf005182700e001ccc051827009801cfe04f02700fc01e00e7e027813807c00f0073c013c09c0380078039c009e04e018003c01c,0x11a4115b111210c9108010370fee0fa50f5c0f130eca0e810e380def0da60d5d0d140ccb0c8f0c530c170bdb0b9f0b560b0d0ac40a880a3f09f609ba0971092808df08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c042003d7038e034502fc02b3026a022101d8019c0160012400db009200490000) else (0x7e038014607c0307803801460700307803800e0060011ff033814607e0277803380e004e011ff032014607e0247e032014607c0247803201460700247803200e0048011f003201460600247003200c0048011e7032009c048011fe030014607c02066030014604c0207002e814606001d7e02d80f8036011f802d80e0036011f002d80c0036011e602d814604c01b7f02b814607e0177e02b814607c0177802b81460700177002b81460600177002b80c002e011e602b814604c0176402b809002e011e002b81460400177f02b014607e0167802b00e002c011f002b01460600167002b00c002c011d702b014602e0167f02a014607e0147802a01460700147002a01460600146402a0090028011ff03f013c07e03e007bf81e009e03f01c003df80f004f01f00e001ef004f01cc0e001efe07002780fc06000f7e038013c07c030007bc01c009e038018003dfc0ce04f01f809c01efc06702780f804e00f78033813c070027007b8019c09e030013803dfc0c804f01f809001efc06402780f804800f78032013c070024007b8019009e030012003d9c0c804f013809001efe05d02780fc03a00f7e02e813c07c01d007bc017409e03800e803dc00ba04f018007401ece05d027809c03a00f6402e813c04801d007bf816c09e03f00d803df80b604f01f006c01ef005b02780e003600f7002d813c06001b007b3816c09e02700d803d900b604f012006c01e,0x105f10230fe70fab0f6f0f330ef70ebb0e7f0e430e070dcb0d8f0d530d170cdb0c9f0c630c270beb0baf0b730b370afb0abf0a830a470a0b09cf09930957091b08df08a30867082b07ef07a6075d071406d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 14 then (0x1fc0ce05701f809c02efc06702b80f804e01778033815c07002700bb8019c0ae030013805dfc0c805701f809002efc06402b80f804801778032015c07002400bb801900ae030012005d9c0c8057013809002efe05d02b80fc03a0177e02e815c07c01d00bb801740ae03000e805d9c0ba057013807402ec805d02b809003a0177f02d815c07e01b00bbf016c0ae03e00d805de00b605701c006c02ece05b02b809c0360176402d815c04801b00bbf81e00ac03f01c0059e00ac03981c0059fc0e005601f80c002cfc07002b00f80600167002b00e606001678038015807003000b3c019c0ac0380138059c00ce056018009c02cf006402b00e004801670032015806002400b3801740ac03000e8059c00b6056018006c02ce005702b00c002e0167e03c015007c03800a3cc1e00a803800a3f81c00a803f0180051f80e005401f00c0028e005401cc0c0028f007002a00e00600147e033815007c02700a3c019c0a80380138051c00ce054018009c028f306602a0098028fe06402a00fc0480147e032015007c02400a3c01900a80380120051c00c80540180090028ce06402a009c0480147e02e815007c01d00a3801740a803000e8051900ba0540120074028fc05b02a00f80360147002d815006001b00a33816c0a802700d8051c00ae054018005c028c805702a009002e0145d02b815003a01700a2d815c0a801b00b8051c00ac0540180058028fe078028c0fc070fe07801f80e0023fc078028c0f8070fc07801f00e0023fe070028c0fc060fe07001f80c0023,0x11b11168111f10d6108d10440ffb0fb20f690f200ed70e8e0e450dfc0db30d6a0d210cd80c8f0c460bfd0bc10b780b2f0af30aaa0a610a1809cf0986093d08f408ab0862082607dd07940758070f06c6067d063405f805af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10168012c00f000b40078003c0000) else (if page < 15 then (0xf006701cc0e004efe07003380fc0600277e038019c07c030013b8019c073030013bc01c00ce038018009de60f006601c0099e60ce0660138099fc0fc06401f80f8048fe07803200fc0700247e03c019007c0380123c01900730380123f81c00c803f0180091f80e006401f00c0048e006401cc0c0048f007003200e00600247f033819007e0270123f019c0c803e01380919c0c80398138091e00ce06401c009c048e006703200c004e0246603200e604c0247983c01800700207f03f017407e03e00ebf81e00ba03f01c0075fc0e005d01f80c003afc07002e80f806001d78038017407003000ebf819c0ba03f0138075f80ce05d01f009c03af006702e80e004e01d70033817406002700ebf81900ba03f0120075f80c805d01f009003af006402e80e004801d70032017406002400eb381900ba0270120075fc0fc05b01f80f8036fe07802d80fc07001b7e03c016c07c03800dbf81c00b603f018006df80e005b01f00c0036e005b01cc0c0036f007002d80e006001b7f033816c07e02700dbf019c0b603e013806de00ce05b01c009c036e006702d80c004e01b7f032016c07e02400dbf01900b603e012006de00c805b01c0090036e006402d80c004801b7f02e816c07e01d00dbf01740b603e00e806de00ba05b01c0074036e005d02d80c003a01b6402e816c04801d00dbf81f80ae03f01f005dfc0f005701f80e002efc07802b80f80700177983c015c0700177f038015c07e03000bbf01c00ae03e018005dc00ae039818005de00e005701c00c002e,0x11a41168111f10d6109a105110150fd90f900f470efe0ec20e790e300df40dab0d620d190cdd0c940c4b0c0f0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00867081e07d5078c074306fa06b10668062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153011700ce008500490000) else (0x2c815408b6c0274403201500980480228013e80f403bf407a02df405a01dfa04101ec101e8076080f405bf407a03bf407601df407602d8203d01df901c8067c80e4053c80a4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea03df402be8097a80e7900af2025cc02bd80dc0679405a025ca029012da029012ce023940475403a015e806402b9804f6013a804eb00d802eb006802f600d005f80340173805c00f7007801e2805400b1401a0058a009002eec36cff03f01e607e03e7f03f01e007e03e01c3f81e60f003f01c3f01e60f003e01c3f81f80e003f01f00c1fc0e003f01cc0c1f80e003e01cc0c1fc0f007001f80e0060fc07803800f80700307803800e60700307f03f019c07e03e013bf81e00ce03f01c009df80f006701f00e004e,0x95e093d092908d208b108900870084f082e080d07ec07cc07ac078b076a07490729070806e706c606a50685066506440630061d060a05f605e305d005bd059d057c055b053b0528051504f404d504c204b0049e047e045e043f0421040103e203c103a0037f0367032b02e202a6026a022101e501a90160011700db009200490000)))) else (if page < 19 then (if page < 17 then (0x6082f413b820bd056fe82f41777a0bb04ede82ec15b820bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153e80bc05c02c8148094f504afa82969412bea0bdbd04ade8297d416766095b3052de82ceec16e0b3ad0548296cc1474e0a3a5051ce826412b660939b049cb824eac13608bab047822e6c11e08ba704b821e5c11e08797044821e8c1272608ba3043c9821e8c10b16085fa07502afd03a8197980cfd81cfa81cfd81ac057bc0d602bda06b015ef03681af4819408bac0cb9c0cb740b604bee05700bd902b805ea811402b740aa045,0x737071506f306d106af068d066b06490627060505e305c1059f057d055b053904f004db04c604b1049c04870472045d04480433041e03fc03da03c503b0039b03790364034f033a031802f602d402b20290026e02590244022f021a020501f001cf01ae019a0186017201510130010f00ee00cd00b900a500840063004200210000) else (if page < 18 then (0x17c0b805b82b815009301b554049e082dc082037be050027c12608ee283341935e0a2049024411e084f2077839019e0af0516782bc1440920478212e008003881a009e04901800beec14409f04d82181090106082780f0070030007a020c104f01f80f006000f4041820ae03c01c00c002e80830415007c03c01800510106082b80f807803000bbc81be0d4067827c1252e03700f806002f015009afc08003f81e80ec05e01f5c010007103601a00a0030e283e0146078032ef02f814009f04d025b0417604101df141f00d505181e28812408a0430213841bc0dc06c0340183fa0f5072fe83e41ebe60b3f7079fa83cfac1960abef07582afec1de0ebef073829fbc1ce0c7f7077839fa41ce0a7ef074839fc81d40e6072028bac147e60ebe7051f9839fac1cfca0a3eb072f38397ec1b609bdf06d826fec1be0dbdf06b825fdc1be0d7d906b825fdc1b20d7f206d03581a8092db049eb824f54127b60d5d706af203501980c80628213f417a09dfd05e82b6f415a09d,0xbb50b5f0b470b180adc0ab90a700a2709de097a093108da0883082c07d5077e073506de0687063005f305aa057b053e050204b9049704750460044b0436041403f203d003ae038c036a0348032602ea02d502c002ab02960281026c02570242022001fe01dc01ba0198017601540118010300ee00d900c400af0066004400220000) else (0x5d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb8e060e607201980c9b60d5e0d402a5802aa824812001200857e2aa8248025da0e7a0f207801c80e1d58e820f003872f07801c3a01c5c1d406ae5e0ea03557e045021810800a0030012aa022810800a00268832e8320091da8e820f203975707901cb880bae200eb88036ed60fe03f76b07e01f3ab1cbf9f1c5f9e1c57811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d41606d315feaa02181080060025b82b813c05e02080dc06002f010007c01df808003e81e80e8071037014007802d008c001840b004d01e008003a014008f983a41b00bc05c02a414009904a46013006102480e006e02000f80640297e04001fc0fa06e02f00f80774004001c408203e01e00e0040011bf01fc0fa07a038817807c02f8003841820be05e02c0133fe0f2077839019e0a2f907903841b40d9049440120050010007402200e0058023b817c0b0057829811df20e10608264127b80bc0500274127c50728336a0126028ff070830413e093d80608280132093de050027c12608e,0xdcb0d990d670d350ce90cb70c850c530c210bd50ba30b570b250ad90aa70a820a500a2b09d209930961092f090a08f408de08c808a3087e0866084e0836081e080607ee07d607be07a6078e0776075e0746072e071606fe06bf063505ab053b04cb044d03e90378031402bd0274022b01ba0171013500f900d600b40078003c0000))) else (if page < 20 then (0x1e40ed073033415a0a29002800f006002000e806802801100700323e0ac04e00f006002d015008003a01a0067402e016e0b0054828013208801bcec1a00b004e026012208e01e00e004001d00d006402d1d04f01d807c03701900c405e02000f80680331e04f01fc09e03e017808003e01afe04f02000fe07602780f805e02000f806bc81de0e707202e01600ab05482901459a0ad051024811a086ac0480140076030016809002200e0058022aa033415809d048023410805001d80c005a0240088038010004d006682a41440a0049024411c08caa811004802100a004901800b40400110070013b81a00cd05f02c015e0a2050024812208e042554042013c03e00f0025d02b007c03b01800b4054024010007403400cb805802a414808f043f5638183900e206f032013ee20d005602a014009104701a007803801800b40540290086782881240910478212e00f004001c40dc05002481040533c09804001840bc058024811407c037010007c034019bc03e010007d03c81c40b004901c5f825c0fe06782b810007f039019009e03e01b80c005e02d01300880240049d01fc0fa03e01e00ec05e02d00f8076c00e004001fc0c205802781240417007802000fa071034014008202de606b03381900c7f403e01e00ea07203501980c80540117a01f00f007503901900b405602a004bd00f807803a81c80c805401100480140060025901c80d406603200e806c033011004a900e406a033019005802801280880092807203501980c805401100700300150090013901a80cc06402d01580a80220097203501980c8022009002800c004ae81c80d4066032008ac80e405a02b015007403601980880254807203201680ac05401600a004a0220090012500e405a02b015003801800a80480097703901680ac0540095901c8074036019808802400a0030012900c802c01400940440120050018009280540110070030015009002800c004b6808802400a0030013a81b407a03701b00d605e02e016c09402a00d7303680f407603701a00ce05e02e016c094046013006b981ac07603701a00ce05e02c015c08c02600b7301d80e806e034019c08c03c01c00c804c02400a7201d00d806803281100780380190090029b408a03d01780b805b02500a803400e006002f680f407402f01700b604a01e00e006402400d00535011407402e01600aa04a02200a80340140070030017a808403a01700b0055022009002800c0040017500e805c02c015408803c01c00c80480148a03a012807803801900a804801a00a003801800b8403a0110078038019009002800c00400171b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403aba45a7051027804401e,0x1ef51eac1e221d971d271c751bdd1b6c1ae21a651a1c199218c4185417ba172316d7164015f7159e14df149614251374130312101192112110b010740ff70f7a0ee30e660de90d520ce30c740c2a0bad0b160a990a4f09d2095508d8088e07f7074606af060b058104ea0446039502fe027401d00146011400e200b0007e004c0000) else (if page < 21 then (0x2aa021009e02f00780138019a0be05c02b813c09c030010003fc00cd05f02e015c09e04e018008002f00fff03e01e40f107703901a00cd058028810007f03c81d00e006e033817807c0389e04c01780b003e010007c0320160070022000fe07103701ac0bc05001f00c0057e40e607203341820bb05682a4145fc0fc07903b01d40be05e02ec1600ad05500e8059d58e060e403501980c9d58e5a17c07f83ec17608003e81d007802ddd86c302f813c03f3008003c81d00a20490228080032014ff07c83c81dc0e406f03501820be05102480fd5007603400f806e03201800a404c02400b5fc1f00a804001e40ec07101c00c0052026f805402000f207603a01a007002901300900115009001c00c005a029013008003a01100700223e09803a00f007003201880a404001900b00527010007d03a016c07602000e8052000fa07a03a01c40dc06c03400f00615006801e00e006002d01500a404c00cae05401a007c03b01c00c005e02d014809801da00cd0580288140099049024411c010f207603a01a00cd064831013209204602200915c0a804001fc0f207101f00dc06002f014803aa00fa07103400ec07002f01680a404d2f03a00ec07003201800bc05a0290108077f010007d03d01d00d803e01e00ec05401ae406a03300b404a022009002800dc4057027810007f02780ec05e02000f806af012807c02a010007903b01c4070030014809be010007903b01d00d003e01c00dc06402600b44012004f02480c0052020008803a400a003c018008003a01a008803800b5007403400f007003201800a404c02400a7203501980520250110048014006e407103501a4052022009002800c004f805402000f207603280e00600290135701e807c03c01d80c005e02a013006801d5009001c00c0052026010007402200e002d402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00e8003fc1e40e406a033c17c0b705102480fd5c09e03f813c07c03001780a804001f00d46021009801c00a004001d00c80580200060025f816e08003f81e807c03700f805c01f7c09602000fa07a03880f007602f016c700fa07201e00dc04402000f807403401700900300155807a01f00ec06002d015008003a01a0065601b00bc03e01d80c005a02000f807402c00c9d82b007803001680a804001d00d0032fe0ac01e00c005a02a010007403400cac04e00f007203001680a804001d00d0033880ff079037c1a80be05c0298136092bf02dc0fe07a03700f806e01f00d805e580ac03901c40d406601e00c005a02a01100480140060025600f006002d015008003a01a002f802b010007903881b00ca05001e00c005a02af805602000f2076038819407803801800b4054024ac048012407803001680a804802000880380197905600f006002d015008003a01a0065602700ea03c01800b405402000e80680192f05600f006002d015008003a01a0064b02380ac01e00c005a02a010007403400c,0x21da218e211120871f881efe1e811e111d6d1d211c941c551bd81b411ab71a2c199518fe186617f6177916fc166515e8155114ba143d13b2132812b9122e119610ff108e10110f870f180e9c0e1f0d950d0b0c810c100b850afb0a6309e5096708b5082b079407160698060e05900512045303e3034c02a8021101930109008b0000) else (0x7101c00ae04001c40c0030017807eb80dc06c01f00f006e03001780b40540298003f81f40ec071037014009a03e01d80c3901a80cc06402d015006e02200f805fa01760b805682a41480a2049024410c02ce805e02e015a0aa05482901440920488218059e60e003501980c8060e806c02e01520a604c8258110018f607703a01ce0cf06482dc152066ae036013407c03c01d80c005e02d013004401d5008003881940a004d01c00c0052026eac70303881bc0c802fae04001c40dc06802680f806002f013003ab810007103701b00a003e01800bc04c00e8003fc1fa0f5079033c17c0b705102480fdc009003501980c806000871015c07601c00c005e026010007c02c00e88030417009d04d026412c09001800800300110075e02b00f804001e40ec07403001580a803800c5f010007d03a01b00b803ca804c00e00600290130080032016002df810007f03d01c40ce03e01bf5638181a80cc064bc04701f009c04001e40ec07202d0158078038011008003a01a009002800c004e405a02b0088032015009002800dc80e005402480d40660320180051c407e83b01b80bc056826c11807c0165b82000fe06e03580f807803b01b80c005e01a9701b807c030017808f8814105701ec06002f010007c01dc4057027006002f016807c03a011bf02000fe07d037017807601f8c82a010007d03d01b007803801800a404c008bf826010007d03d01b0078038010006402c008bf82000fa07a03600f006002d0154a02300a804c00e00600290130080032016008d702000fe07103381780a003e01800bc01de60be05e02ec15403ae202000fe07d03880f806002f016f283341920b8054828813a0920455701e40dc06701f00dc06403001780a802d2e05701b806e03001780a403e00efa07103700f807603001780b4052026c104e826813208cbe83e015008003c81d00d003c01900c005202400cf102fa0a803400e00600290100064011f009804001f40f207102480e004001900b0023e010007d03c81c40d804901c00c0032011bb05702000fa07403881b80d806801f00ec06002f0077f83e41e40ee072035019e0c105f028812407eae04801b80a003e01b80c005e029010006402200e8003e81e40e206e0280124060019ae03700f807803b01800bc05a0240070032b810007d03881b80a003e01d80c005e02d0074601f20f607402e013007803a80e004001900b4641760ae04f01b807c03b01800bc04001f00b003ab810007d03a01c40d603e01d80c005e00ee404c01d00d806803280f0070032010006402c005fc07903901800be05a02c81380320129804801e40a004901b80c004001f00c804401d5008003881b809203001480980235c090037014007c03b01800bc05a02000e804401dbb0d5f7804001e40e807203401800b405402400e0030012,0x20131fa21f181e8e1e121d881cf11ca81c381bc81b311ab41a6819de195418c9187317e8174316ab165415d715731534143413c5135512d7124011f61185111410b010180f800f0f0e770ded0da40d330cc30c390bc80b4c0b100a6b09ed095608cc081b078406e0067005e6054f04b70412038802e4026801d1016100bd00a50000)))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then (0x3f81b408003f81d80bc05c02d813c09a03e01d806bf81f007f03e81e40ec05e02c010407c03b01c7f03e00fe07d03c817809204101d80defc11e07f02ec16e08003f81c409e03b01b808003f0007f03e81c40c205e02680ec0413c09802f012407c03b01b808003e01d00ccf01780b004f01f007c0320160088022aa07101e60be0500274132091005001afc0fe04001fc0f405701f00dc03f7c08c026010007d03d0154078038010006402d0007f03e81e80f205c02780f8078037e004001f40f406102a814007802000cc001fc0f405701f00dc04001f00d7983c419a0c506082c015e0ad05480b005155019c08404001c40dc05e027812408e04501f00c004001f0026c03201820a804e82641200840045041e008003881b80c205e028013408a030010554042013c02200f0027982f01760ad052828013a09a04a00e80391f07f033810007f03901b80c805e02a014009e04d01f008802400ebc04d81e20c905c02d81600a904c82000f207601f00e006ffc0b604001fc0ec06e02f00f8070037019005a7009e04d02080f006e02000f8074034019e204041e60e105c028013a09904a0072aa03841700a904c825803a01800a801aaa0440120084028012406002000e804401c0048f02780bc04101b808003e0190077f83cc1dc0de060f98304123c008003f81c40c2058027810407803801800bc0410007d03081780a004101e007402800c8003e81840bc05001e007403200cbc03b01b807c03a0190064b815c072032013c07c03701800bc05402200900380140048f02780bc03e01d808003e01d0077e83cc1c20cd060e803201600a8050026012208c0425702a00d003e01d80e006e03001780b405200ea082a013006802c00e00600290100064011e40e204f024810407c03c01c00bc0415008003c81a009203801800a404802000cee030413a0990488233e010007903401840bc05802800e004001900450415807d03081340820300168032c20ce04001fc0dc06702f014009e03e0074001fc0fa07a03c81840bc05c01e00800337e07f02000fe07d03901b80c805e02a00f806e0220097c038010007903a01840bc05c02b80dc0411c04e01840aa03b010007c03a014f804c02000f207603a016007002000c80580293c09803c81840bc03e01b808003e01d00d0067e41e60f007002e01500980308124033760a804001fc0f207101d80dc05e029f006782000fe07d038813c07603001780b6e00f003c81c40d804f02080c00537106802b01500a004882380d806801e00e006002d014ca415806b01f00f006002f01680a804c0248003c81c40dc06501d80c005e02df004001f40f2071036013c07803801900c005202400a5d02b80fa06e01d80dc06002f01680a4029e60d006482c015a0a00488238108010fe03f81f40ec06e02780f806002f013007f901a80c8037017809c0440120050012f812c04001f40e206f03580f006002d,0x212620821feb1f6e1ec91e591dcf1d521cd21c611bc91b4c1acf1a5f19d51907189717ff17b317291650159114fa147013f2137212d81267122b1209116510e8107810230f640ef30eb70e470db00d250ca90c1f0bd60b3f0ace0a4309b90907087d080c077506de066105e4055a04e9043703ac033c028b0201018400fa007e0000) else (0xce057027812608fe204001fa0f907b83d01c80bc04981f2a00fe06802780f807603801b80c005e02d014f4037681a80cc064e046b1c505482881240910450227880c5022cf01840b805802780f804001f00d0047fc1f40f9079038417c0b70496601c40b8050026812805a02000e806ad302700396981300189602b00d804101e00bc05a0240067c030010007903a01a00c204101f00f0033c00c004001840bc05c028010407c03c00cc001fc0fa076036017009e03e01e00ef5813c09804b821b8a0cc0640300146040f207883b41700b005682a414c0a29e04001fc0fa07602780f807602000f807401d5809c03f81e40d805c02080b403e01d008ff03f01f00f107703b41d40e807203801800b00565f01f80f8070027012608003e81e80d803cce05f82dc15ff40f2077039c1bc0dc06a034019e0ca04d024811d760b705802bc14c08e045f102fc13607f02000fe07a033810402d820bd050813bb817c0b005782a811ddc0be05782a814c08efa07103400ec07003701780b40531804c01600ae03801b8080032014b0038010007d03081780b002000ec6013005801c00dc04001f00c8052f812c04001f40f407102080f005a02afc04001f40d805501e00ec04001f00ef003601800bd04f027013209601000638814104001f40d806501e00c005bc80b405401b808803201700500128207d03280f00700320168052f00f804001f40f206102b80e006f7c07e02000fa074030816c07803bbc03e010007d03c81600ae03801bdf023809c04001f40b603c01d808003b550014006002703079808fcc1e007003501980c92e05701c80dc06401f00dc06002f016808802400e0026b1079ee02f014009d04d0233b81bc0cf066831811c04e8802400e2061018007c02200e0065f823c0fe05d82780fe071037018407c03b00f806402de00ac04001c40dc06c02800f006002d0120033cc17c0b805b82c01520a404380a23809c02d813404001d00d00500237e07f01fc0f2071037017807c037be03f010007d03601840b603c01df9834017c0bc05d82c014009104580425c0ae037010407c02f015004401d8008003c81c40dc05002080f8078038014d0417608003e81b009a04101d8074032014f006002000e206e036014008203e01e00e00614006002ec10004101f00ec070011,0x1a581a1c199e190718c818b0185a183717ba175716da16b51690161f1595150b148e1452140813981301127711d3114811191075101f0fa10f720f290ee00e710e000d8f0d1e0ca00c230ba60b350ac60a6209f10980090f0891085f083a07f1073f072706de06880617056504ce045e03ed037c030b028e021d0193010800710000)) else (if page < 25 then (0x7f030010007f03b01b80bc04101f00f00700309402a00ce04901c00c005202400cf9035019e0be051028013e09d04902123809c03e813407802d0100074029800ae04001b808203e01e00e006002f015003a9c0ce04001fc0fa06e02f016c09e04d02280f801de40f1077839015e0a2fa07703b01d60be05e02ec15408b03500ea000f2076037019c0ae04f01780a4033bc0d705f02ec1440a004f823810801eeac7032aa04b815c071037019007c03b01800bc01c004aa812e05701b80ce03e01d80c005e00e0027903b81c80be05782a414e0a20490238109f00e604001e40ec06e034019c0b00460135601c40dc06c034014007803001680a8049e40d4067830417c0a204f827412408e04279036c1a80cf06082f813e09d049023ae815c07a03700f807803b01800bc05a02a00700323c09e02f016c08203b00f805801dd58e0617807c039010007f03c81c40d406402c5801c007d03881840b005001000770015c080037010407c030017809804000eae04801b80a003e01800bc05a0200088038017c5058828409d5c09e037017807c030017809804001f00b003a5806c02200d806002e00f0030013e41ea0a905302801320880140062e012804001c40d806501c00c005202400880378a0bb01df9035019e0be050027c134092047007aaa04401200500278114060020008803fc81c80d606a032018a0bc050027c13a0940490073fc1e40ef07202bc145e40e106f835013e092aa811004802100a004f02280c00400110047a837014009d0464001fa0dc066032018a0bc04a81f3f419a0c105e02b413a07c02080b0039ea0ec06e03041780ad04e823008202c00e51027c1240910478212e20f805b02000f207602c00f807003700b4e016c09a03800e8068032016008801f201500980448218109c507282e814408a04300ebf019009c024010407b9e0a204f824811e0848f02780c204f01f008003e016008f7033c17c0b705782a41234905401a00b00300148080032008e203fc1fa0f2050027c13a092047007803950090034018409203801800a40320110075402400d005001c00c0052024010006402200e8e02700b804101d808003e01d00ce002400a004101f00f0070029010006402200cc005d010407c03c01d80e0064030015007c03bc408003c41820b80568102780bc05801f00dc05202000f806402200ee202b80ec03001780a404001f00b00465c03e01b80c005e02a014803b8810007883401580a802080bc05a0290107f03f013009304081040315807a01f00ec06002d015008003e01d008f102c20ae05400c005e02d0148047000e804101f00f0070032018009003a019,0x1e2b1d941d231ca61c351b9e1af91ab01a2619a9192c187817eb176116d7164d15c3154614a2143113971326129c120511d5113e10ce105e0fc60fa30f260ea60e020db90d700ce30ca70c360bb90b2f0ae60a5b09de0995093e08f508ac083b07e5077406e9065f05c8055704c0042903d2034802ca026601db018500fb008a0000) else (if page < 26 then (0x14105d82000fa07102080ec05a015be04b017608003e81c407803b01800b40377c04001f40f206b01e00ec05b2c03e81ac07803b01800b40491804c01600ae0370148080032011f907502f81780b705782b4127fc0e005f02bc14009f049ca015003801800a404c011002de010007d03c815c07003700cde02300f805b82000f205801c00dc04001900460026008203e01c00c004001d00c803c00f6004001fc0c2058024808003e011e806ed0a082dc10007f03200f807603701800bc0557c07e02000fe07d03a01b007803bbc02000fe07903a01a00700378f02780fe05701f00dc04001f00d7141fe0f906b02e016e0a304c71416e037e283d817c0b7051825a000ff07e83841b40bb05b828c0fc07ce28440120061016808002200e0060023c81be0d405c028013609904a024b601700a004c82581290007903c41dc0e406803341600a905101c25e0a804001c40dc04902280e006002901255409702b80dc03e01800bc05a0290070012000f9070837819a0c506082640c15502220ce04f02100e406e02f01500a004f02480f805e02000f80380090007f83e41e40ee06f03501760af04901fa000fd07903c41c80e1066830415a0a203e01c2000f207883b01c80d0066830415a0a204601c00596c09001b0042fd17442f80f1074034019e0af04001f40e806102e0134079c20c105b024006c0108003841bc0d80668314140060eac7032aa05f823c0fe072021010007f03201780ae04f01f008003e004fe07e030010007f03e81e80dc05e02e010407c030fc07903741a80cf06602f81440a004f824810801ef206e035019a0a2050027c13a09904b82481090006082f816009d04cc001fe0fd07c83c81dc0e406f035019a0bf0510264125d58e0617007202000e206e028012408202dbc03e010007903a01c40c204901c7b83c81e20e906b032416d3c09c02f017007c03c010007c03a01a0070032aa033810807903881b80b0057028013c0920410178013b81cc0be05b02bc1540a204f824810c0840174001fe0f107703ac1bc0d00608284083c508083e41c20de06e0334140060e283c81e20e106e03601a80d005002480c1d80eb05802bc15a0a9044021e000ff07d83e41e40eb06f035017c09203f7f83c81c20df06a024a000f907903841bc0d00668280124060ff07c83c81c80d406783041440a104901f808355005e01f00780123c09e02b813c07c02000f806401dd58e06170078039010007d03c81c40dc05001877039c17c0bb05802bc144092047021005dfc0c003f81c40dc06702f014008203e0180083f81e00c003f81c40dc06b02f014008203e0180083c81c20df06a033c1250007f83f41e40ee076839c1c20de06e824bc81dc0e405f02c015e0a9051024811c084,0x1f491ed81e4d1de91d851d141cb11c5b1bf71b931afb1a711a00195918e81884181317af178c174216c4164615d6158d1502147713ea137912911206116e10c9109a0fd90f900f2c0e440da00cfc0c650c1b0b690adc0a6b0a15097e08ca083307b5074406b9065605cb05820504046d042e03bd032302990202015e0115008a0000) else (0x703079008e3809c030816c07602000e8052bf024c03a011006801ad3827812601ee203f81c00c104f824c12201ef9070830417c0bc05c027c081c408003f41f20bc05c02c415209303e71013a093c105f02f01700af04e8244081fa0f9075030417c0bc05b82b4127f20e106082f81760b804e810358824f880ae03f81c409a030017808003e01a0088033880e106082c00811c01d807c03a01900644012005001880b404001100700223009802c00e00620290128080033d00e075008003e81e40ce03701800a40495807d03c819407803801800b405402901375638185f02f008003e81e40ec07101d80e2fc0fe04001fc0fa07603580f807602f8003e81d00b603e01e00ec05401db0038010007d030815c04001d00bf1025812801800bc05a029008803e580ac03e819407803001680abab1c0c2fc0fe04001fc0ec06402f00f807602fbf826010007903b018406e01f00cf1015c07601800bc05202000f80640232c08e00f006002d015008003a01a008cb815c07103380f806e03001780aa20090038818406002000880380115008003c81d80e806801c00c0052026012710126041bf03f810007f03d019c07c037017e002a010007903b01a008203e01e00e00600290136002a010006802080f807803801800a404c024bc04a016e08003c819407003701800a6fc0fe04001fc0ec06d03580f80777809402000f207603400e00600290044b815c03e01d80c005e026008802ef012805402000f207603400e00600290135d00498240021c409701ac07c03001780a403e011e204b80e206b01f00c005e0299601c40d603c01d80c005a024f107702f81760af056829805dfc0b704001fc0d604101f00ec06e030017df81fc08003f81d80dc06b01f00efc41dc0ec074032415e0910385f810007f03e819c07c03b01b80bef008003e81e40ce03801b80a6e8027012601cba009e049807b0017609c04001f40aa04101d808003a01a9600f0076030016809002200be820f004981c3d80fc07803b81bc0d406402b008af808003e81d00d603c01d80b63c09e01f008003e016006802e7412c03d00f807803b01800b404800bbf03f810007f03e81d80dc03e01dff83e41ec0ee070833c17c07ecd05d828013a093,0x1987196218fe18b21880181c17b9173b171816b5164515e215ca153214f514ab143a13c913b1134112b7122a11ac113c10cb105a0ff60f5c0eeb0e6d0def0d7e0d0d0c830c600bef0b4b0ab40a3609c5094708d6084b081907a8074406e0067d05f30582051f04ae044a041803e6035c02f802c6025601f2018e0110009f003c0000)))) else (if page < 30 then (if page < 28 then (0x6502a813408e046022fe81dc0ec0758328155d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b88003e41ec0e806c02e2f808003e81e80d805cfa06f03701b60ca04d7003641ac0d406402625006801800a404c008de05f027c1340960477702f81600af055029bf81be0da06b033813d2c03600c005a02a0064001c20dc06c0340141b00b8050026412c088d0050024411c08c0446802c01400910470232c01400910470230111a00b005002441180888003e41e80e806c02e3201300900448218109b00b805002641280888003fc1ec0ee06f02fb7817c0a004f825811dbc0be050027c13408ec805402601200890426402a012008904302131814c096047022010f700b00548298148088e805c02c01520a60527803a41cc0e406402a3b01780b005682a8119d80bc05802b414808cec05e02b41540a40467e03c01da0ea07202b2000ff079833c17de40ef0748390157d80c105682a41195009003400c0052026010004401c00c00475638185f81fc08003f81f40d206402f013c07d7e07f02000fe07d035817809e03e8c026004a02000c803c00fd00c906082e01520a404880a3e016e0ae05602000f2071036019407c03c01d80dc06002f016803bc015008003e81c40dc06801c00c005a02900479035019e0c105f027c12c092048c600ea058010006401110048014005a02000880380118d8aaa0cc05b028812404c01b7c01e40e206102f014009202000c80225007902480e006002901200223c09e02f00ec04001f00b003b8013009003081780b0050026811404001900b004401c008e283541820bc05181e260120058028008003e0190088038018007f804001e40c205e028012407002901000678a0ff074039c17c0b805b82c01535008003c81c409203801800a4040019f003c81c40d8061028010407c03c0148082aa007c02200f00247c13808003e816c07602000ed8417609c04001f40c203b0100074019c407c830412607f03e00c0038008,0x16af1666161d15d4158a154014f614ac1463141a13d01387133e12f512ab1261121811cf1186113d10f410aa106110180fce0f850f3c0ef30eaa0e610e180dcf0d860d3d0cf40cab0c620c250be90bad0b230a890a1809c1095e088607ef077f073506d1066b05ee058a05260468041e0394030a0299021c0192015300ef00710000) else (if page < 29 then (0x1d80dc05d82c015a09d04600ec05801c8003fc1f40ee06a033c17c0b704901fba01b00b805b82a414009904400dc051d00d805c02dc1600a904c822006e028ba04f00f0076032017808003e016005cbc1f808003e81e80d803c01800b40557408003d010407803b01b80c00540209782a00b003801800a404c02000c8023601a00c906302e41520a004882380914004001c408203c01b80b404001f8003f81d80e206102c013c07c0208003e81d00e206102f01340780208003fc1e20e106e028013e0930307e83e41e20d006783141600930386803341600a905102801240910474001e40e106a033c19a0c104c824a3c07f02780f804001f00d00478a0f2073033415e0ab049021a30069024811407002000c80525804101680a804801d008c60092038010006402c014be02000fa07a02a8114079c20c805c024c052011004cb80dc03e01800bc04c00b8e017007802000e80500170007683841b00cd0628282d807c03681a80c804c0165400c00510270130090010a401a00b005002481180117c04001f40f407403600f2b806002e81680a804c00e4b80dc03e01800bc04c00e9401a007003001480980492c03600f006002d01500925006801c00c00520240044a007003001480980480089601b007803001680900197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a002230038010006402c01400447007802000e806802800c8801400600200088030011500a00498220082039e105f027c1340960476e028013a09a04a02333815c090047822810dfc0bf05d02d815c09efe07803bc1cc0ce0577803bc1d40e606702ba000e106f03701b00d08c016004001900b0023a01700b00548298111d00b805802a4148088,0x175916dc165e15e1156414e7146913ec136e12f11280121011a0112f10bf104f0fde0f7a0f160eb20e5b0e040dad0d570d000ca90c520bfb0ba40b4d0af60a9f0a4809f1099a094308ec0895083e07e70790073906e2068b063405dd0586052f04d80481042a03d3037c032502dc0293024a020101b8016f012600dc009200490000) else (0x10107e03c418209303e6f030416e09f04c823b0416e0af05502a411d820a103000780380189501a807402e015802aec07e03c01dc0cc056f205d02d8166092dc05d827412608cba049813009003ae106682b413a093f90708280132093ec05e02b414608cba00e00480180021be09e04e026c115c20cd04e824c123e40ba05b02cc065fc0f7073035816dd40ba05702ac115cc0b6057029c10dfc0fc07d83a81757409e04e026c115fc0fc07d83a81b5a809c04c0254109900c7053825f8812407003001480900400110067e02ec15c08003e81e80c205e02800f8076030017809804001d00750417409e03f81c80bc05401e00ec06e022010007c0340120027f033c18008003f81e80a004f02080f807003001000440196c0a804c01e409e03e01b80c005202000f8068032008bf03f80fe07d03c81c80dc06603201780a803e011004afa0cf06602000fe07603701b00b8050027813407c00ca083c019808003881b00b8050027813406002000880330016e0ae04f017808203c01b80bc05402000f80470013008003c81a00b004101f00f007002000c80225c11e05b82b80dc03701800bc04001f00d003b00150068024810407c03c01800a404c01f00cdb027813007602f013c07c037014807c032011bc046016e09804001e40d005801c00dc040019fe07001fc0fa06e03081780b805001d80dc0416c09802f016007c037013008003e0190074001fc0b804101c00dc06002000e8068029f808003e81e80e807103701b00d005001e4f017007c03c01b808003e01d00d006401d800a802080f80780300148098048019008c800e0060029013009004001100700300112808c02dc15006801b80c005202000c8022a00f207603a01a00b003801800a404c0248003f41f20f107703941c20bb05c01f00f1f808003e81e80e806102e01600a003c0107f03800fe07a03b01c40c205e02e013c0410007d03a01b00b804101b80c005e019008f002000f207403401840bc05802800e00410007f03d01b80bc04101f00f007003001056020008203b01c00c005e02d0120080019e007d03881b80d006102f014009a020fc04001f40e8071037018409a03c01868032018a0c1050026012e0910470233cc1bc0be05d829c14009f04c82581230007f03e81d00e206c02780f007601f8003f41f40f407302f81760af052824f0013004101f00c004001d00c80580110004101f00f007002d00e8068028011b083f010007d03d017007802000e806a020ec06e03041760ad04e823007602c,0x1cb91c6f1c261bdd1b941b4a1b001ac41a881a4c1a1019d419981959191d18e118a51869182d17f117b51779173d170116d21663158b14bf14011350129e11ec113a10960ff20f5a0ec30e2c0d940cfd0c730be90b5f0ad50a4b09c1093608ac08210797070d068305f9056f04e5046803eb036e02f1027401f6017900fc007e0000))) else (if page < 31 then (0x2f007f03e81e409203801bc40092030010004401c00c9382c807403601980880253f05900e806c033011004a360b201d00d806602200954416403a01b00cc0440128b82c807403601980880257b05900e806c033011004aba0b201d00d806602200951416403a01b00cc044012b682900c802c01400940096903200b005002501100126206401600a004a0220024840c802c01400940440048d82900c802c01400940095f03200b005002501100121a0a403200b00500250025dc14806401600a004a0048b819005802801280880097b03200b00500250110012ba06401600a004a02200256416403a01b00cc044012b483d00f807803a81900a92b07a01f00f007503201524e0f403e01e00ea06402a43c1e807c03c01d40c8054af83d00f807803a81900a98107a01f00f00750320152f60f403e01e00ea06402a5741e807c03c01d40c8054a283d00f807803a81900a90904a015003801800a8012de09402a007003001500251c12805400e006002a004a582500a801c00c00540090d04a015003801800a80130209402a00700300150025ec12805400e006002a004a282500a801c00c0054009c20cd05802741220870085f80fe07d038813c07601f8e01f40b603b01000740297e03f81f40ec05e02080eee007f03e81c40a002f016fc83941780b8054824fe81c20db0678334135d00c105c02b41520a6f907083781b80d00504600b001f00c804400f7e8b4e0b605600d8059d00b805802a4148087bf45a705b02a006c028fd07d03c41c20cd03e4b00d803c01800b4047fa0f3078838419a07cbc02000f207303400e2f807f03e81c40ca03bd006082a41320910467e835417809d04d0246000fd072833417809dff07e839419a0c103e5d0070027012406000e7603341820ad0548276300580208074032008,0x14b6145f140813b1135a130312ac125511fe11a7115010f910a2104b0ff40f9d0f460eef0e980e410dea0d930d3c0ce50c8e0c370be00b890b320adb0a840a2d09d6097f092808d1087a082307cc0775071f06c80671061a05c3057a053104e8049f0455040903c00374032b02e10298024e020401bb0172012800df0093004a0000) else (if page < 32 then (0x1f00f107683ac1c80bc05c02a0127abc1c009303071416c09303280da5c07f03580f806002f015003bf813c093020807afc839c1820be04980da3009802f815c0700370100064029760b705782b412603ab4c0f906482e012604101cc001fa0f4078838413a0938003f81f20f4070835816c099e283f41c80e106f033c182099049fc83d01780ad054824e4c12004f00f803c00969c1900930245a7078024c0e110048013c092041014808002200ecc06401c80d406603201300900228f00f806e01f00d006402200ebc05d828013e09d04602163804d01e00ec04001d00c802f8a0cd042f1028013c07c02f015008002200e0047b83c81c00d405f028013e096049023b241700a004c8258127c507002d810a06001b7141c00cf05f027c13209703000e806dc5070035416c06001b71023c041010007c0340190077101820419401e40ca03801800a404d1804c016008201d00c805be41920b80548298132096ff07e830417c0b70580102f00f803f81e40d006102bca015006801b80bc05a029a001f40e204101f00a40410007f83c41d80e8070833ef808003e81e80ca03c016df01f808003e81e80aa01d8c02600b003700f8074033fc0fc07c0300146086040f1015c02f016807c03a0118e01f40aa03c0100074035920c5060827413209600c4a006e03001780b4052008fd07983701980bc05d82b23005801b808003e0190047c83241520a605202200511c02e00f003e01d00a00325807d03880ec05e02d014f583341780bb05802b4119fe0ee075833c19a0bb056e682f015a0aa0548244059fa0cd06082b41540910166082f81780ad04c82440810007f83e41ca0b705481e25803c01800b405401d002db82a414009d04c821c031e60c105f02dc13e099020ca009203801800a404c024fd07c83cc1c00cd06082ee3809c02e010403a01a00cc7809e04101b807c034019,0x157d150d14db149e143a13fe13b2134112f8129f124811e41173112a10e110af107d100c0f9c0f380ee20e7e0e5b0ddf0d620d190ccf0c510c070ba30b800b290ad20a7c0a2609cf0978092108ca0873081c07c5076f071806c1066b061405be0567051104ba0463040d03b70361030b02b5025e020701b1015b010400ae00570000) else (0x36103500a9b6c1c0060cb80ba01d63405b00db1a02b805da18190048d620d606a01580a9c581c80e003201836c83801b406002d7883041700a90518260121c407e02000fe07d03c81b00b0038f806082f81780b805682a4146040b00110051814006002f01680800240110047c03c01820b805682a4147c40bf80f806002f01680a4023f20d705f02e016e0a304ffc83c41820be05e02e015e0408003f41e80ec06b02f01760a304aff03ec1780ad051828013a09a048ff03c017c0b0057828f1a071015c0ac04001fc0fa0710187e03c01820bc056828c1237c04001fc0fa06102a80eef808003f81f40c205501e00efe41700b0054828c130090a081e40aa03c01c00c8048019bc02000fe07d03c8160070037aa808a0430213a01700a9051824788100070830413a040fc07c03801800a30408103f01f00e00518204083c0c147c40bc02a0100079038816008203e014fe83841b20bc04e8268133fa0f105e02c015a0a3e203e010007903a019c07c02900b70235781680ac054dd81c40a081840b403e010007c03a01abc02000fe07903a01600700378f01fc0c203e01d808003e01d00b5e00fa07903b0160082038b0011c05180b404001d00d004801a006e806ed051dc010007903881b00c2030014804776004f811abc1a807f02f815003fd80c105e02b41520a3fe03f81f40ec06101d807c03bfc0b704f01fc0fa06101d80dc04001f00ef1415c0a30170016c00248114086042006c02400f00480138a0ae051815405d0007c83d01d00da05b828c12bc506a82b814602ee820f207802b80e002eba00ae04800b8044010d600ce057013805dc20cd06082741276c09804981040737004001fc0e206c034010405ff40c105d82a812603a9d04b017407a02080f807803b01780b40193c07f03e813c07602f016808003e01d,0x14e214bd14981473144e1429140413c51386134712f1128012101183112d10c9107310100f9f0f2f0ee60e730e1d0dc60d620d0c0ca80c440c120bd60b8c0b360aed0ad50a570a0109b8094709080888082407b3075c06dc06b70646062e05d5058c0529049f046203e203a50341030402b8026c022d01f101b501510108007d0000))))) else (if page < 38 then (if page < 35 then (if page < 34 then (0x23805c01e00ec04001f00e8033880c10580264122040f006002b01500a302000c7880c10580274122040b805802a4146099048f802b01500a302080c7880ff07e8304122040e201f40f207101c00bc05a029e203fc1e20c10488103fc1e20c105f02f016e0b00207e02000fa07a03a01840b004d01e0080023fe0f105f02ec15e0ad0536e03600ec06e03001780b4053c00c00518270120021008f0235783800c205f02a007fe81c40d003c01c00c005a0290060023e01c008003c81d00c205c02b80dc04001f8003e81d00e205c01e00b404001d00d0047811abc23006102d00dc04001d00c805ba083e01460788e02700c205b01d808003a0198c01840aa037010007c033fa0f105e02b41520a3e203041700b00500102000c205b02800f004001f00e8068019e00c004001d00d005002200e00600222208003c81d80aa03c01c00740340140067101fa0e10608264081ab81c20d10270133880f90708304132040e005181fc0e206f0320183e41aa0bc05c028c1335c0ac054028c0820310147101e20e1060827c081c407883841820af0204b02380ac02080f006002d01500740340119401c40ca03801800a4011c405401fc0e206701800a4048016e201b807c030017808003e019007002e3803c01d808003a019008802efc07f03b01c40b603e01d807e3803c01d808003a014008802f8817808c03e01000790308080032008ae056028c082031014c7813c07f030810406e01f00c803b5705c019c0c805702000e206801875631b95501fc09f04e826c10808003f81b80c805e02d814009e04901f00f0009ac4aa811e06a02780bc05401f008003e01d00700137601680ac054bf00ec05e02b411804101880b0023d58d620d403f81ec0f20770320153ab1ac42c20fe06a033810007f03701900a804f024811407c00ed620fc07003500fa079030815009e04d01e00b4041d001c006a03301900c1bb01b40d606a63605b02b806c02eb0209800c5fb05b00dafd82b805d97c190048d120ce0275f805600b2fc02a0051ab819c04e,0x175e16fa16b0165a161015c7157e153414d0148614231399134312e1128b123211b6112c10a210220ff00f8c0f350eec0ea20e250daa0d1f0cd50c960c4c0bf60bad0b570b0d0ac30a3809e1097008f2088e082a07c6074806ff068e061b05190472044003cd035a028c01e5019901670128010300de00b90094006f004a00250000) else (0x1e40ee06a034019e0cd06482bc13e09202744006002f016808002200b00455507f032014409203f01222005002780c005a020008802e20050018008002200e002c400a004f01800a4040011003f6a381d5507f032014409203f0120045c0c2fc0fe07202000fe07d03301900bc04f01f7983800fe06002f815009fc405802bc14c0a204f824810c084f4072035419a0c505e02e01640ac0544d82500b603b00f807003701800a404c0088f017809e03e010007c02c011bf02000fe07302780faf80fc04001fc0fa06502280f0077d58e061c40a082000fa06601e00c005b0007f03841b40d806a834019c0cdee06f034019e0ca0570288124090046821009ddc0de068033c1940870274a00d003801b80c005e029012600260120058028012408203e01800800320110074b80fe04f01f00dc06002f01480465c06e02780f806e03001780a40230007c83a81d00e707202f81700b705480daaa05040d003c01d80e006e03001680a40235e0a204f824811e084f207883b81c80be05782a4144092047021357835012605a02b0153e41ae0be05d82dc13e036f206f036c1a80cd051027c13a099049023810801ef207703501a00cf066832413e092047013b8817e09703f810007f03380f806002fe046af08c01840b40370148080032011be04b010007d03580f0076030016dd0051027812401efe07e03e4146090f1066830415a0a3fc07803041600ad051fc83341780a3050027c13a09900e70231a85f817408003f81f40dc06102a0107f81f80c105f02ec1472808003e41b00b803a80e006002900458010007f03e81840a004f0268083e41e20ee07083401920b08f016c09e03e01d808003e00eff07883841bc0cd04f8277e41e20e106f034019a0a30505f01f808003f81f40e804d01dd80051806c02400d00371426c07602080f807603700b4700fa04d01e008003a014008ff03e81c409e03e01d808003e01a008d182400e205102780428208003881b80a004902280c00400110077f82e016e0a304f826406d7c0b805b828c13e09901b5f810007f03e81b80bc04101dff83e417c0b7051c4009e0300100044018008f405e02e014609c04c710147c40800304122040b802040fa07103701a00a0030,0x197118e71883182a17c6176f170b16f3168d15f3159d152c14af142413c01376130512851214117d112710c3101f0fae0f3d0eb20e250ddc0d520d060cb00c0c0b820b040a840a1309d40998095c091308a3081607cd074f06de0688062405ce056b050704bb045703f30377032e02a3024d01f701930157010000b700a100640000)) else (if page < 36 then (0x155009e0110078012aa83f81500a203f00a2aa83f815c0a203f00baaa83f81980a204901f809955022005002781140600200088032aa83f015c0a203e00baaa833015c0a202600bb500e805c02b009002800c004ed46af03501980c92e03f819c07c03701800bc055c40a080f806002f01680a40239409a04901e00e006002d0148047c41920b805682a4133c08d5e16004001840bc05402801340400198003c81e20e806a033c18a0b005102100e1e20ee06282f81760b705782b414409f01d00bad3833015c0a202600bbc81c20d805d82e016e0a204f8264125e40e106c02f81700b7051027c132092e203c81e20af0568288119c40a082000fa04d01e008003a0118e01f409a03c0100074032011ba00fc05102600f8018aa812e01f00dc06002f01500a4022004ba00a204e02480397401980a204c01300317401980a204e01300392802480e006e03001780a404928034012406e03001780a40231802c012407002000c8050023c407883b815e0ad05300bba01bb40fe06f032013eaa830014409804901000315541800a204e024808001cf206f035019e0be051028013e099049023810801eeac7032aa04b80dc06401f00c005e02d00700135785f81fc0e407002000fe07d03701900c005402780faaa830014409e049010003dc4079033415e0a2050027c13a092aa81c405700f806002f01680a402355005e0110078013880fe04001fc0f406701800bc05bf20ee074039c19e0c905b82a6000fe07d03081540a004901d80835783800c005a02b0152aa04a015003801800a404c024008802bf010007d03a01840bc05b02800ec041abc1c00d403001680ac0548003f81f40c205e02a8140076020d6216004001fc0fa06102a0124040011f907903681b20990495a706002b8144040017554088014009e04901800b4040011aa8110028013c06002d014808002310027812406002000c804401d55023005801c00dc0400190050022780bc058027812407c03700f8064023c507c83c81d60d405d82dc15a09f0494001f20f207403841be0d806803341700a004955507f038014409203f01825803c01800bc05a024008802ed415541fc09c04901f80395541fc0a204c02480fc01888013c08a0300168080022005,0x199d195e191218c6186d17fa17ae1762170016c1165d15f9158a154114b414291392134612c9124c11f51184112010d4105410150fc90f7d0f190eb50e510dfa0dae0d550cfc0c580bbe0b0a0ab10a4009cd098e091d08ba084a07fe077e070106a8063805b8056f052304b0043d03d9036602e9026b01d3017a011600bd00640000) else (if page < 37 then (0xba00a204c0248031dc0b705802bc15a0a9051026412408e0427d028013407803001000740280110075d0078028813007000c79033c17c0bb05802bc15a0a5051023b880f4066032018a0bc05c0264089abc1e00d404981c3e41c209d04c825be41c20cd05d828813a0990497400e283200e405a02b015002400a0035f01e00e004001f40e607001e0077e41c20cd05e02e014409d04c824aaa83c81e00a204e02480e001caaa0f207803801440920380182aa83c81e00a204f02480e001eaaa0f207802881300920380062e915541e00a204e02480e001cba4555078028813009203800631b15541e00ae05102480e002eed406a03301900b4013cf06482bc152096047022010f6004001840aa05002680800335541f80ac05102480f802cf206602a00d40660320130051e40ce06601a80cc0640270133c81e00cc03801680ac0540265f82aa03e41920b70568210032011004801aaa04780fe05e02780f804001f00c804401a004e046af0b002000fe07d03081780a002000cc44100071037014009204501c00c004001900a4600b003801000640279701f20be04b00e806c02e0147c82f81760b705782a412c036bf02000fe073037017afc08003f81f40dc05b02780fbe41ce0be05d82dc12c036bf45a707802a014407001458010006102a814004001d00cf6a2d382880b405602a73f07e03c81e007c0387101e40e106b835013e09d0495a707e032014407c02474107903c015007001455408f02780bc04101b808003e0190088012aa071023c03e010007c032011004f3e376c6007002000c804c011e00e406002d01640ac054024004be41e60f10708327880f306e02e014009d04c8073e41e40f1070835019e0c9050024aa00d003c01b80c005e02d01500a4019d80bc05682a814009d04d0232f812c04001f40d806102680c005a011bf02000fe07d037017807602ffc04001fc0fa07403701b00bc03b01bfe02000fa06c03081780b605001d8083ab1c0caa812e037019007c03001780a401c004be02f015a0aa04601f40f405c01e0096aa83301800a20260103e41c20b804e8264111fc09e04901f009804001f00b0038010007e2030012604000e5540248044014009,0x192018e1185717db178f171216a11662162615c3154314d2146213fc1396133012ca126411fe1198114c10e91085102c0fc90f660f030e760ddc0d4f0cb70c6d0c070ba40b5a0af60aa00a4709e30997094b08e7089b084f07c2074f073706ed067e064205de056e04f1048e041003ac032f02b20218019a014e0105007c003f0000) else (0xcd05e02c015a0aa0527101f20c905682a41320288003e41e40e706c02dc1520a2d806482e016e0a004c821fe41e80e706c03241700b7b802000fe071036013c0600118003e41e80f007203601900b80546682ec1600af05682a6aa83001500a20490100051d80eb06682c015a0a4045fc839c1900b0054829013009004255506002b814409202000bbc81cc0e406682ec1600ad052028afc03e41ce0b805b82c015a0a90147a83c81cc0e406682ec1600ad05155507003001440920300150081f20de06b833c1920b704fc700fa04d0100074032011aaa0fc060028812407c02055506403001440920240102e008003e81c40ca05002480c3b51abc2e008003e81c40a004f02480c3ab1c0c2e008003e81c40dc06402480c0023d58e0655406281fc0fa071027812408a0300100064023d58e0617003f81f40e20640280124061c4079038419a0a204f827412540078030010007c03a01400880380171802b8124040019004001fab1c0c0fe0710378193ab1c0c2e008003e81c40dc064028012406155022004f02480c004001d008c600ae04901b8080032008fa07a02d80f807803b015008003a019aa801900880280135500a004f01d80c004001d00c804401355023803c01d808003a01a00c804400df20e705f02dc164096043d54088013c0920300100074022008e283c013c070026012003dda8d5e17004001fc0e204d01800a40237004001c40ca04d01800a402328038812406e03001780a402355022005002480c004001f0088032c0080030815409202000e8047811abc1277c04001fc0fa07403881ac0797103b01c40dc067027812404df40de06e036c1940bb04feb032e8714098048d5c1c50260122e80288130018e282e809804801d008ef808003e81cc0d803cfe07903800fc06a03301900c1c08d5e17e0be05802000fc07c838017008003f81f407c03c01d80dc041a1c1e40cc04e01a80cc06402600735883c80d406603201680a974814409e04e0078039da8d5e071037819009f7e41e40ae04c01a80cc0640170062fc0fe04001fc0fa06e03001680a804e01f00ec06e01e0097c83c81c80de06a034019e0cd05b82bc14409f049013aaa82b814409804900b80315541900a204c0248090018,0x1988193f18e81884182e17d81774170316ba1661160b159b154214d2145f13ef1389133312dc1283122a11c6114610b910050f850f210ea50e4e0e020d750d0f0cb80c3c0bfd0b7d0afd0aa70a3409dd095d08f90895082207be0799073506d1067b063c060a05d8058e054404e103f90386032d02e102950222016300b200590000)))) else (if page < 41 then (if page < 39 then (0x2e803041440a10490078039d041e40f006001c00817401820a20508248038018ba00c1051028412401e00c7003041500a103000a003c018e203c81c20d404e82641252c03600f006002d0120074023e40e004e02480d40660320180039c406e03601820a004e8264125c20db05d828013a099ee07603781b80db068033c19a0a2049024009d2c036013407803001680a4023e40f006701c00d4066032013bc81e00c803801a80cc0640245d2051027013001c00c70033819007103001440239e0c105f02dc15e0aa054fc83941700b0054829b880f2067830415a0a204f8277c815c0a204c01a80cc0640170062aa83801580a20490180058022ba40a204f026003c018aaa0a805102601240280110062aa82a014409e04900a004401eb50555070027012406000e55507002a014409203000a3f010007d03d015407802000e80500195541c00ae05102480c002e0116d82f81780bb05902c415e0a004f825b4303e41700b00548298032011004f101f20c905c02c015e0a9051027c125d00dda1c407f03f010007f03e80c005e02d8003e81e80ca03c01800b4055780bb05802b414809d045fc83541700a004c825bf010007d03d0154078038019009003b5541c00a204f02480c001eaaa0e005102600c0018afe0fc05102700f801c8003e81e80c203c016809404001d008eb10700182aa828813c09800f00638803e010007c03a0190088038011e00ec07002d010007c03a01900b00440112801b80c005e02d014806402355415c0ac051024805c02caaa0c8051027812404800f5a7054028813c02800f5a7064028813c04800f6ae2aa071422005002780c0040019008df810007f033815c09e03ec681c407e03c01700710188046e008003881b80ce0490180046000fa07103081780a004d0100074019fc0fa071036019408803b014ff028013c076030010007c03a01100675638184441fc07f03e81c40bc05002780f80611104001fc0dc05e02b80f804001f0076af07001fc0be054027ff03e81c409e03b010007c03a011e801c508f03200fe07202f015006e02000f807402400eaa8110028012406002d010007c023c409203701800b40520200088032000fe07a03081780ae05002480f806e020,0x196a191118c5186c181317b0175916f51685162115d8154114dd147a141713cb1375131f12d612721202119c115010ea1084102b0fd20f550eef0e720dff0d810cf40c910c3b0bf20b750b1c0ad00a840a0709e209960925089d083907e00787073b06ef066f061805b2054e04d1046f03f3035902db028f0220016c00f9008a0000) else (if page < 40 then (0x10006102b814006e02000f80640294006e030017808003e01900a004401140070030010006402c01400880380118409e03e018008003e0160088038011fc0e004e02600fc06000af0235784600c205a01b808003e01900a71015209d04c824812208400c4a007003701800a4048019003f101fc0f205782b4124091f207083581760a004e8248119e40e606682f015a0a90510247e41ce0b705802a4149a00ad0548288140092048823b881b00b804d01e00b405202000e806af816e0af05502a412208ed803c01800b404802000e806803200cf806002f015009804001f00d005801d0007903841a00cd05d82741240918003e41e40e106682ec13a092048c001f20f207083341700990490246000f907903841a00cd05c02801320928003e41e40e1066827c1240910305d00510270039c4079027c13a092048f003681a80c804c01700b005600abf02000fe07d038816c09e03ebc05682a815209104674107903c01200700085f810007f03e818409e03e01d80bf880f9079033418209d04c8243880f10608274122040e203c418209f0488102c008003f81f40c204f0268083c81ac0cd05d828013a092048f903581a80cd05d828013a0920467903b01cc0dc068033c19a0c90510233ab1c0c2f808003f81f40e807103300ef8817f04001fc0f4071037019c0ae029e2030415a0990488103c41dc0cf05d82bc14c091f107603341760ad0520247811a1c19c07f02f8153880f206a027c13a092048fc83c81b40d405b82801320940495d2051027812001e0085602a014409e048009403c010ba40a204c0240030010ba40a204e0240038010c6c5d105702a006e027e0617e0be03c810007f03e81c40bc03e01df10180098049810004155004e00d0050027c81b80d605d828013a09204679037c1b80d605e028013a0920467903841ba0d6066824ae8028812409000863409d02b815807f03e80f807601f00ee5e060028812004000857e04800438811e04f01fc0ae02000f8076f811c04001f40b603b0100077e41e60f10700304170098e203cc1c20de067827c133920b805b827c13a099,0x181117a1172516a9162d15d7155714f3148f143813d51372132912c6124a11f4117810fd108c101b0faa0f2c0ebb0e890e3f0dd00d6c0d230cd70c660c020bb80b6e0b0a0aa70a3709ba093a08bc0872081c07c6077a072306b30667060405b8056c052004930449040a03a7033702ee02af022f01e301be015a00f600a000490000) else (0x23803b016808003a019005f5635887102fc08003f81c40cc06402f6b12aa07102fe09e03f818404001f00cf983c01580a802080c4059e60f0054010406202d8003cc1e20ae05401f00820310167101e60f105782b4124091aaa0fc070028812407c03055507e028813c09203e007a7407f03580f807803b016806b5883c00e19e0c905b82bc12c08e044021f8814102a810404802000f8077819740aaa0f205102480d40660324001fc0c205502080dc06002000e806b9f83f81f80f203f01f38812c08e00f006002d010007400b7004001fc0e206502080bc04be40f0051027812407003501980c801ed6208003f81840be04101b80c004001d00d7983c015c0a802080c7880f305f02bc13e09d048f101e60be056827c13a091e046af0e204781c006102d015004001f00758010007d03881840ae04d0105f010007d03d01c40c204daa8141037013c09203e01c00dc06002f014f3f07f03c81e007e0386b103501980c9fc0f004c02040fa04100c7102f811c04e02000fa061012808003b55025003801800a404c019005001bc81580a204e02480d406603200b0039e40ac05102600d406603200b00312e03881b807c03701780a401d0007f03d01c40ce03e01b80bc052024fe076033813c09203801b80a4048008fe07d03d01c40d804d01e00b405201de202c015e0a004f823810fac40fe05f02a007f5783800fe06002f815003fd00dda1c403e81c406002f01680a7ab1c0c3880fe05702000fe07d01780b405355010007103601940a003c01c00b4053d58e065540e202a010007d038817005a029aa802900c8028013c407f83c815e0ad0490247ab9ac70815c07c037010007c03401900a4b00fa07101d80bc05a024d621c4094818404001f00d0067ab1c0c0fa071036819ac008003081700ae02000f8066e807101e409d04900780217004001c40ce05001800bc053c406082bc1320910207f03c015c0a804801f8062028fe07802b812007e01880a62208003e81b00c204d01800b4023c40d804d01e00c005a0290100044011f40a004d01e00c004001d00c80440115541fc0a204f02480fc01eaa807d038813407803000e8064023c404f01840ae02000f806402800e,0x191e18c7184717c71771172816b71660160715ae154a152514c2145e13eb136e132212b1124d11d0114310fa10a3104c0fbf0f5b0f040e770e2b0df90da30d250cb20c350bc50b610ae40a6809ec0995095608fd088a07fd077d06f006b1065a064205d3057c051604ca0466040d03a9035f02fc02a6023501b9013d00e400710000))) else (if page < 42 then (0x8003fc1f40f907903901c20cf06683201820a20300138083c507c83cc083e60be05e02ec15e0ad01d6002000fa06102f014009a04101f00e0041f20f105c02c01520a40446002000fa06102f014009a04101c00c0041e60e006482a00820390108070031b80cc05e02b0140094048023411608488014009e04901800a404001f008f982f81700b705782a406db80bc050027413208c9b02d808203e01d80dc04c016cd05d828013e09d04ce002000c205e027812408203c0178080033b80a003e01800bc04c020008803801155038a13a09b01fc0f406701f00f007603801b80122004f02480c005e02000c80478419a0c105e02b413a0948003841820bc05c02c015e09f8003fc1c20c105e02e016009fa804c02000d005802080f80780300148080032008aaa0fe051027012407e00e554088024010805002480c005e02d01000465007102480e006002901200475815541fc0ce05102480fc04eaa811004802100a004901800bc04001d0088012aa0440120084028012406002f0168080022004aaa0f0066028812407002678033819007003081440231007803381580a204f02480e005002480c004001e008f9035019e0be057828013e09a049007a200e006703201580a204f02480c0050018008003c011fd07a039419a0c9054fa02f01700b2054826410bfa0ee075833c1760ad055022fc81c80cf05f02bc1540a60510248109d5cd0e17e079033810007f01f756381955025812803881a80cc03c01c00c005a029bf03c019c08003f81cc0e003eaa81c409704b00ca04101800bc05a011fe06702b80fc07103781a80c9f20e505c02a414c088aaa0fe056028812407e016555051027813809200f0073880f9048f1018009303f01f0081c08d5e5540e203800c203001780a403e019fe07a035813c09a03c01d80b404800cba01c407f0380182093048808803d7e03880c1049024408002800f702357955038812904e018405e01f00ef101fc0e0060024c12204000f702357955038812f04e018405e01f00ef02357955038817f04e018407c02f00f8076000fe071033817807c03701800bc0553807f030816c07c03c01d80a804001d00cf4037681fc0de064017f101fc08003f81c40d602f0168093f419a0bc0500274134091eac7030e202000fe071030815405201f00eeb10e205f81fc08003f815003e01bd621c40bf81840a802000e80678817e04001fc0e206102d80c403e01dd625540e205fc13c07f03080b403e01d,0x1c2c1b6d1b3d1ae71a5d1a07197d190d1890181f17c91780171c16d3164915cd152614c2146c140813a4130012a7121a11b6115010b6101c0fc30f6d0ebb0e3e0d8c0d430ced0c8a0c0d0ba70b000a9c0a1c09b90970091708be089b085107c4074806d5066f05ef058b050b047e04010377032b02ba026401d7016400fe00800000) else (if page < 43 then (0x7f03f015c09003e010407e010fe057027812004101f80780215c0a2049024010804f00f804001e004fe057028813c09204201f809e01e0078013f81f80ae04f01f008203f00f7f03f013c081038810403dfc0fc078026010207102080625007102480e006002d0148066f814e08c033810007d03701b00c005e02a014009e04c024811408203c01c008003200efe07e02401020710208042000f907903901b00c105f02dc15e0a9051024811c084d5e14e08f03c819c06e02f01500a004f02480f806c02000f806001c004a703f819c098049024010808003881b809e04902280f806002000f80600200048003f81f20f2078038419a0c806082f815e0ac0490244109fc0ae049810407e01fbe057826012604101cff03f012608103881078a10007f83f01f20f0066830415806002080c0041c507f83e417c0bb05c02dc12dd00aa814e07003380dc06403001780a8050027812401c004aa814e08803380dc050027812408a0300100044009e007d038814009204101800b4052011aa80ce04202000e206e03601780a004f02280c005a0200088013a0155025c0e005701b80c8060028010407c03001780b40400110070013a005c029c0e006701c40c806002f014009e04902280c005a00ee800e003881bc0c8060027f003781820a804f82380c0036014006258128078038015c0a805102480fa071030014009204101800b805be007d038814009204101800b4052019eac7032aa02000dc06402080e006002f016808003e00480030417c0b805b02b8152099048f002e01600a905182440c001880030417c0b8058027412300070830417c0b80580277c00fa071028012408203001680a40114009e03801b80c004001f00c8050022008ff07e03e41820a303e00dbfc1f20f207203781a80c105f02bc144092c680ff07c83c017c0b804981c006d3c09204101b808003e01a00c80538a0c8057024c0e206f027f141e40f0051027813809204801c00b004f026010406002000f0064023f80c8057028813c09c03e016009e038018008003c019008f6a0e2846014409c02d01600ac0490208064023c507903c014409e04e024812007002c013c098041018008003c0190044001f20f207803841bc0d6067033418a0a0049024010808003801800b004e024810406002f01680800330007c83c81c20de0668304124091030670320130090038814409c018ff06f03701b60ca05d827e200f0064027813009204801c00a003001680800311807802a013809804801c00b003700f8066300fc054027013009003e016006e01f00cf802d813007002080e6200f0064028813809804902400e004f0180080031c508803c81e00a204f0270124090038013c098030010007bf019c0c805b02b813c09804801f00a004e01800800297004001f40e206802780c005b8d01ec0be05c02c812c0368003fc1f20f2072038419e0cd06403141820bf05402100c004e020dd02000f404101e00ec06e03001780b40419701f20be04b010407e036014007f8a10007f83f01f20e106783341820a90300107ec1e40ee07303901bc0d6068033c1900a2043013a000ff07c83c81c80e106a033c19a0c105102480c0041,0x242723c4236122e4225a21f721a1213e20da1fc01f6a1eb81dd01cd01c111bc81b7f1b361a911a2d196c18c51848177a169215c4156b14ee1415139812e41273121011b9116210e5105c10060f7c0f090e9a0e430d5d0c9f0c050b1f09d1095308f0089a07f5076a06df069605f105320481041d03c402eb026101ee015600b20000) else (0xba41c507c83c81e00be057828813c09c04902400e004f026012408a03a01c00d806002d0100078032011e284001f20f2078038419c0cd06082f81440a004902400fe070030013c09203a01c00d806002e016808003c0190077142000fc07c83c01c20cd06082f8158060027812408203e01800b4040019bf04001fc0fc07c83c81e00e106a033819a0c5060824812008003f81c00c806002a013c07c01e0084001fc0fc07c83c81e00e106703341900c1056024812208404001fc0e0064030015009e04101c00c004001e0024001fc0fc07c83c81e00e106a033418a0c10560248108081038018009e04902080c004001e00c8012000fe07c83c81e00e106a033418a0c1056024810807e0380180092041018008003c0190027142000fc07c83c01c20cd06082b00c004902080c004001f00cc781e00ba05b02700e005e02080f804001f00c803bc015c0a204902400e001f00780122004f02480c004001f00c8047f81f80f207802b810007f03801900a804f02080f006002000f8067a01bb42fc12e05702000fe07d03501900a804f01f00c003ffc0fc07803841a80cd06082e015809304201c00c8054024810406002000c80131a03f817c0b805902580fe07d03901b80c805e02a010407c0380180088040012e284001f80f9078038419a0c105601c40c004101800834385f82e011807f03c819c08003e81c40c8054027812408a03e01800800330007f03f01f20f2070835019a0c506082480fc07c03000780310007c83c81c20cd06082c014009e04e8248122060ba00fc04e02480f801c8003e41e40e106783341400920305f02e011804001f40e2064030015009e04c0248114078030016808804001c00cf5638185c01c808003881b80d804902280c005b1c01e008003e01d00a0044017d58e0617007802000fe07d038814008a04101800b7c81c80de068033c19a0be05802bc144092042013a5806c02280f006002d002ff03f01820be049813009003abe02000fa06c02a80f003bd58e0614103f81f40e2064024811408203000e8066e008003f81f40e2049022810405e02d8003881b009204501c00c005a02000e80640234107802000fa071024811408202d0100074033f80f2070837c1a809203e013803df20f207083501900c105f0288124090042012007403601700780217008003e41e40e106a03341900c1049024010007f03881b00c004f02400c003d55010007f028013c08a04101f00f006002000f8064022004e7e0fe07e03c8102071020f5638183f810007f03e81c40d806402f013c08203e01e00e0060020bf2170079033815c08003f81f40e206e032015009e04902280f8060020008d55056028813c092016007aaa053c12008404001c40dc04f0248114060020008c001fc0e106f036c19c0c105f02e013e09002080fc05e010,0x201c1ecc1d571c641b2319bb187a1753168715e21572150e143613751276117410c20fcd0f010e5c0e100d9f0c9f0c050ba10afa0a5609ff099c0945089e0820078906f1068105a904a903e8038f02b401bf016600bf0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2795 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8484 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000205000000000000400080045005000000010000000092200541200142020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8485 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8485 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8485 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8485 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8485 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8485 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8485 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8485 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8485 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8485 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8485 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8485 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8485 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8485 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8485 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8485 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8485 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8485 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8485 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8485 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8485 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8485 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8485 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8485 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8485 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8485 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8485 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8485 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8485 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8485 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8485 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8485 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8485 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8485 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8485 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8485 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8485 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8485 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8485 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<8485 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val)<8485 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val)<8485 ∧ rawSeed (2624+i.val)=rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val)<8485 ∧ rawSeed (2688+i.val)=rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 43, refAt (2752+i.val)<8485 ∧ rawSeed (2752+i.val)=rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2795) : refAt i<8485 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_22 : i<1408
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases he6_7 : i<448
            · have h := seedPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases he8_9 : i<576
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
    · by_cases he11_16 : i<1024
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
          · by_cases he14_15 : i<960
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases he16_19 : i<1216
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · by_cases he20_21 : i<1344
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := seedPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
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
          · by_cases he25_26 : i<1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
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
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases he33_38 : i<2432
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases he38_41 : i<2624
        · by_cases he38_39 : i<2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_42 : i<2688
          · have h := seedPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8485, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2795) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8485, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2795
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x931010bc21b4042f0fd5010bc2424042f08f7010bc4e8c042f0cbd010bc1034042f02f5010bc1a14042f0217036cc4bec0db30269036cc09140db30351036cc39740db302b9036cc0ec40db30de9036cc21d40db301cb036cc0e240db30ac1021340ffe06b203ff822e80ffe10da03ff807580ffe01e203ff834580ffe05ea03ff81d880ffe06a203ff866980ffe1bc203ff842b80ffe10be03ff848b80ffe25e603ff81268375a0763146b01d8c25040763093d01d8c24e40763093501d8c24c40763116501d8c38c4076303b101ffc0ffc0db309e1036cc25fc0db3092d04b541a2e079a068b809a854720d0b086d0342c0bd40d0b0cd30342c215c0d0b085f0342c245c0d0b02690979413b608ba04ed8436813b6246204ed8342813b609da068b82b881a2e088e068b891281a2e05ea068b812081a2e026a068b800d81a2e1506068b849f81a2e1276068b849b81a2e1266068b849781a2e12fa068b849581a2e12d2068b84f281a2e008a068b871881a2e1c5e068b81a881a2e19a6068b893881a2e069e068b89e981a2e2596068b801d81a2e174e068b80188427a0d1303590344c11740d13146b0344c25040d13093d0344c24e40d1309350344c24c40d13086d0344c090c0d1313d90344c14740d1312790344c14d40d13056f0344c15c40d13092f0344c1fbc0d1309550344c51140d1309650344c1a240d1702ab0345c56c40d1713630345c1a2c0db31517036cc2f440db3028d036cc26240db3100102a941a2e0a3a068b893c81a2e125e068b849981a2e126e068b849d81a2e127e068b854181a2e2382068b80af81a2e019e068b874b81a2e0bda068b80d981a2e051e05528344c11740d13086d0344c4f640d13051d0344c49e40d13092f0344c24cc0d1309370344c24ec0d13093f0344c2a0c0d13056f0344c25540d1309650344c51140d1305350344c1fbc0d130be90344c090c0d1303590344c51ac0d1309410344c24f40d1309390344c24d40d1309310344c55940d1309890344c17b40d1307db0344c48dc0d1302730344c54f40d1302b90344c4d8c0d1308750344c40040aa505ed88e0817b602be05ed8067817b601d205ed874b817b601ee05ed80e8817b6035e15bc8277c117409df107f0277c21b409df068b0277c512409df06890277c13bc0bdb079702f6c15cc0bdb06d902f6c48940bdb07f302f6c0bd40bdb024102f6c332c0bdb13d902f6c4f5c0bdb0a8302f6c29ac0bdb044902f6c0dbc0bdb093f02f6c24ec0bdb093702f6c24cc0bdb092f02f6c25f40bdb092b02f6c25a40bdb119702f6c01040bdb004502f6c02040bdb05ed039ac0da40e6b00c7039ac032c0e6b00c1039ac1cd41cb3070d072cc1d441cb30875072cc49bc1cb3084b072cc245c1cb305d1072cc09a41cb31083072cc4bcc1cb307bd072cc217c1cb30e590a3fc335428ff03610145417b6003605ed817a817b622ca05ed8717817b606a205ed8669817b624e205ed81a7817b60ba205ed8ad3817b6007605ed85d3817b60062109e822ec243408b9004381cd8010e073a0043807f8010e01fa004380808010e2b6e00438aae8010e10da0043815f8010e1faa00438a7e8010e2b7600438ae38010e2b9200438ae58010e2b9a0043889b8010e2b9e004380ee8010e008605ed8366817b60bda147f8119856b2008714fd0021c5734008707dd0021c0e6c0087039d0021c04040087146b0021c25040087093d0021c24e4008709350021c24c4008702bf0021c3f54008709090021c1fbc008700430a3fc0b9428ff0c850a3fc56b428ff02330a3fc08f428ff0c510a3fc0ab428ff03f30a3fc498c28ff11390a3fc4a3428ff15a30a3fc24bc28ff00110a3fc262428ff00cd0a3fc46bc28ff00e90a3fc03ac1ef900438ae68010e28d6004383128010e12ea0043826c8010e0cee0043821c8010e187a004381198010e1276004380038010e19760043849b8010e06ea004381798010e1226004384998010e2a4a004384978010e0df6004384be8010e0536004388a58010e1256004386e78010e1b9a004384b48010e06a2004381128010e043a004381138010e1c0a004384ad8010e0b82004383a28010e0086147e8ae7c1e042b9f06330ae7c08cc2b5915cd81218573627aa15cd8ad6818922b97039d0ae5c53f42b970fd50ae5c0e6c2b9702bf0ae5c55742b9715b70ae5c04042b97086d0ae5c03f42b9700ff0ae5c56ec2b9715c70ae5c57242b9707dd0ae5c51ac2b9709410ae5c24f42b9709390ae5c24d42b9708f70ae5c0e7c2b9715cb0ae6c57342b9f11370ae7c573c2ba310850ae8c1b5c2ba306470ae8c12542ba309870ae8c17b42ba304130ae8c24cc2ba309550ae8c25f42ba30c3d0ae8c08cc2ba300070ae8c04d42ba309370ae8c25942ba3092b0ae8c32ec2ba3093b0ae8c35742ba309690ae8c0bcc2ba3093f0ae8c4eb42ba309430ae8c2d742ba30c3b0ae8c2a0c2ba309790ae8c04a42ba311c10ae8c042c024515cf8aae8573e29fa15cf847b8573e1faa15cf8adb8573e073615cf81ce8573e020215cf807e8573e01fe15cf83ee8573e057e15cf84368573e2b7615cf8ae38573e2b9215cf81cf8573e2b9615cf8ae68573e226e15cf8a358573e128215cf849e8573e127215cf83f78573e2ba215cf81b48573e01d215cf80758573e03a215cf8ae78574e026a15d388c98574e29be15d388ff8574e298a15d3814d8496a2ba3155d0ae8c53f42ba308f70ae8c3f542ba315b70ae8c0e6c2ba3039d0ae8c04042ba300fd0ae8c03fc2ba307dd0ae8c0afc2ba3086d0ae8c56ec2ba315c70ae8c57242ba3039f0ae8c572c2ba315cd0ae8c44dc2ba3036d0ae8c57442ba700cd0ae9c03242ba700c30ae9c57542ba715d30aecc0d242bb315d70aecc0fcc2bb3126308ff4575e187a15d7865d8575e1b9e15d786e68575e122615d781128575e044e15d784688575e043207148aeac51ac2bab09410aeac24f42bab09390aeac24d42bab09310aeac0e6c2bab02330aeac08f42bab03f30aeac57540bf1) (ReplayFast.packedGroup 3 0x15bc810bc1fbc042f01dd010bc033c042f08f7010bc2424042f0fd5010bc0e6c042f039d010bc0404042f015f010bc0ffc042f00e9010bc1f6c042f07d3010bc1174042f146b010bc2504042f093d010bc24e4042f0935010bc24c4042f086d010bc0afc042f14fd010bc085c0d0b01350342c006c0d0b06d90342c332c0d0b13d70342c1a140e6b02d7039ac0d440e6b089b039ac45940e6b0893039ac01140e6b089f039ac27940e6b0f7d039ac2aa40e6b0011092f41b660fb606d983e981b6606b206d98a8e81b662a2e06d9829681b66008a06d9813481b66048a06d981d881b66057206d981a881b66109a0280810bc057c042f045d010bc51ac042f0941010bc24f4042f0939010bc24d4042f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d822e804b628d6012d84a0804b6127a012d849c804b6126a012d8498804b610da012d89e4804b62746012d89c8804b60836012d865e804b6081a012d817a804b627ae012d8497804b6032e012d897d804b606de012d8499804b61166012d849b804b6070a012d849d804b6127e012d8541804b617f2012d8086804b60246012d80e9804b6025a) (ReplayFast.packedGroup 0 0x4b602be))))
def a0 : List (Nat × Nat) := [(33,0x7142000fc07c83c01c20cd06082b00c004902080c0040019), (150,0x10007c83c81e00e4070833819a0c1057028814009004001fc0fa070032015009e04901f00d806002800f806002000e), (267,0xe284001f20f007083341820be057828814009003f81f40e00600278124082030016808003e018), (472,0x23c0f00510248120084038017809e03e010007c02c004), (511,0xa084001f20f007203841900c105f028814009004201c00bc04f02480f806002d010007c030004), (558,0x3e41e00e1060824c0e0018), (630,0x3f01f20f207803841820a204802100f807002f015009e04901f00f006002d010007c030004), (631,0x2000fe07e03e41e40f007203841a80cd06403141820ac03f01c00c00540278124082030010007c030004), (758,0x1d00dda0ae04001fc0fa06402a013c08203c01c00c004001f), (836,0x10007f03f01f20f2078038419c0cd064030415809104201fc0e0064030015009e041018008003e018), (837,0x2200f0064027813009204801c009e04901800b4040018), (2791,0x2000fc07c83c81e00e1066830412407c038018009c01e), (2795,0x4001f20f207803841a80cd06282f81440a004f824811c0840380180074036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43801b8010e007a004382de8010e27b6073c8018c56dc0063146b0018c25040063093d0018c24e4006309350018c24c40063155d0018c21b40063039d0018c0e6c006302bf0018c53f4006300430018c1174006300310085c047c021711370085c06e40217010b0086c043402430e610090c56b40243023309aa4043608ba010d8312804360ac6010d861e8332a021714fd0085c21b40217045d0085c047c0217039b0085c0e74021700ff0085c03f4021701010085c0afc02170fd50085c0e7c0217010b0086c0904021b0ccb0086c4f5c021b037b0086c30f4021b036f0086c18c4021b12630086c0fcc021b11390086c5314021b09550086c2d74021b092f0086c04a4021b09650086c24cc021b09370086c24ec021b093f0086c2a0c021b11c10086c0494021b01230086c04340243010f0090c516c0243012105d34042e10da010b822e8042e023e010b8a358042e1282010b849e8042e1272010b849a8042e1262010b893c8042e0a6a010b82b78042e079a010b89aa8042e24ba010b84978042e12aa010b809a8042e187a010b81198042e16ba010b84998042e12ca010b84f28042e1976010b849b8042e1aba010b80948042e1226010b849d8042e06ee010b849f8042e275a010b881a8042e1506010b80858074e2382012280dcc11740373057300dcc18d403730c3d06654047e27aa011f89ec81422006315b70018c010c0063045d0018c0e6c0063039d0018c03fc006300fd0018c04040063146b0018c25040063093d0018c24e4006309350018c24c40063155d0018c0afc00630fd50018c2424006314fd0018c047c006301d30018c44dc006302170018c033c0063003100dcc0b9403730e6100dcc3214037315ad00dcc49e40373053500dcc15bc0373057100dcc0f340373125d00dcc51140373023d00dcc3144037302ad00dcc24bc037307ef00dcc255403730d8700dcc4d8c037315a300dcc24cc0373096500dcc00440373053f00dcc24dc03730d5d00dcc3df40373093b00dcc0104037300eb00dcc07240373008100dcc24fc037300e900dcc2a0c0373102300dcc1f1c037307c900dcc523c0373137300dcc3e74037301b90719400c6019e003180e9800c608ba00318a35800c610da00318366800c612ea00318840800c60efe003183c0800c609b20031833b800c60ac60031821c800c60fde0031849d800c612aa003180ee800c605ea00318120800c61996003189eb800c6126e003184b2800c606f6003181b7800c61266003186ae800c6125e003184be800c61256003184b4800c61b0e003184f2800c601d600318022800c601d200318718800c61c5e003183ed800c606a200318358800c624e2003186f0800c603fa003182e0800c612520031801d800c600621034810bc15cc042f0e6103c14074e08ba01d384368074e048601d389ec8074e2b5a0562808fc56dc023f0043008fc1174023f039b008fc0e74023f00ff008fc03f4023f0101008fc51ac023f0941008fc24f4023f0939008fc24d4023f155d008fc0afc023f0fd5008fc2424023f08f7008fc53f4023f039f008fc13bc023f00cf008fc057c023f0689008fc44dc023f011f00e9c421403a706d700e9c191c03a7049500e9c14d403a7098700e9c104c03a7093300e9c255403a7097d00e9c04d403a7001b00e9c24dc03a7096500e9c24ac03a7093b00e9c25a403a7093f00e9c2a0c03a711c100e9c04ac03a703b100e9c0d4403a7127100e9c167403a712c300e9c4c1c03a701290ab4404b60036012d809a804b606b2012d866485332025701350095c01140257012b0aab4047e226e011f80af8047e019e011f81ce8047e0736011f81cf8047e08ba011f807e8047e0202011f8a358047e1282011f849e8047e1272011f849a8047e1262011f87ea8047e11ee011f8a7e8047e0fde011f82768047e03ba011f808f804b6047a012d8120804b6055a012d89b1804b62a2a012d81e6804b60022012d8075804b6008a012d809a804b62622012d8074804b60762012d80e9804b60aa6012d83e9804b60fb6012d8a8b804b606a2012d891f814b2023f01dd008fc1fbc023f015f008fc033c023f039d008fc0e6c023f039f008fc1174023f02bf008fc03f4023f107f008fc03fc023f0101008fc21b4023f0fd5008fc2424023f08f7008fc53f4023f0217008fc0aa4023f15c3008fc0934023f00e9008fc1f4c023f07db008fc04b4023f0135008fc074c023f0685008fc0bd4023f0ccb008fc0114023f01c9008fc021c023f011f01ffc0ec407ff14b301ffc36b407ff035101ffc255407ff0cd301ffc378407ff096501ffc217c07ff034301ffc56f407ff0df701ffc375c07ff079b01ffc226407ff038301ffc25dc07ff010b01ffc20141c8d024d822e809362b86024d80af8093606b2024d84368093601d6024d80e880936049a03ff834580ffe051a03ff89eb80ffe06de03ff834280ffe083603ff821380ffe032e12128154c0aa407ff07ef01ffc057c07ff00cf01ffc117407ff086d01ffc2f4407ff028f01ffc093407ff00e901ffc1f4c07ff151701ffc32f407ff071501ffc49a407ff013501ffc16c407ff001109884093606b2024d822e8093610da024d80758093601e2024d8345809360762024d817a809361996024d81a88093619a6024d842f809361bee024d844c83faa042f01dd010bc1fbc042f015f010bc033c042f039d010bc0e6c042f039f010bc1174042f00ff010bc03f4042f0101010bc21b4042f0fd5010bc2424042f08f7010bc53f4042f03ff010bc03a4042f07d3010bc1f6c042f02170126c570c049b012d0126c04d4049b01d30126c0bd4049b06850126c0114049b03b10126c0d44049b0cd30126c3784049b08570126c217c049b09170126c4bcc049b024d06eb41a1613ca068587be81a161c460685800881a160686068589038499a03a715c300e9c057c03a7035900e9c51ac03a7094100e9c24f403a7093900e9c24d403a7093100e9c15bc03a7125d00e9c547403a7053f00e9c065c1991) (ReplayFast.packedGroup 3 0x3d800d800f62302003d88b2800f62452003d8924800f606a2003d8014800f60e3a003d8710800f6174e003d8494800f6000a003d801e8041e0d4e0107839e8041e048e010781468041e109602808021c23dc008704cb0021c13340087066f0021c19c40087036d0021c51ac0087129f0021c24dc008709330021c24bc0087097d0021c24ac008709690021c1dac008709550021c25940087129d0021c2a0c008710750021c3f54008703910021c0e740087039b0021c090c008715230021c56b40087037b0021c25d4008700430083c1e84020f079d0083c0424020f01070085c387402170e1b0085c4704021708050085c48ec2441004382668010e13c2004387178010e1c62004380148010e174e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd5001ec2424007b14fd001ec033c007b00e9001ec03ac007b00ed001ec03c4007b01d1001ec010c007b0431001ec00f4020f075b0083c0b94020f0c850083c56b4020f023d0083c3144020f02ad0083c16f4020f15a30083c1ed4020f00110083c3a14020f00370083c1bcc020f12bd0083c00641c41003d8067800f606b2003d80af800f61cbe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x671001ec0db4007b146b001ec4a7c007b0937001ec24cc007b092f001ec25f4007b092b001ec25a4007b01dd001ec1fcc007b086d001ec0e74007b039b001ec0afc007b) (ReplayFast.packedGroup 0 0x1ec1f74007b08f7001ec132c007b04cd001ec19bc007b))))))
def a1 : List (Nat × Nat) := [(24,0x38a10007e03e41e00e106683041580600248104060020), (30,0x38a10007c83c01c20cd06081fc0fa0700300120082030016808003e019), (149,0x155023e0ce037013c0920450180080022004), (150,0xaa80ce04802100e406e02f015009e04901f00c005e02000f8074022004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef0154c1f74055303530154c23dc0553039d0154c0e6c055302e70154c08c40553010b0154c420c055301670154c551c0553000b0154c4384055301130154c0d1c055314d70154c3a3c0553036906e740936129a024d88b98093612f6024d854180936127e024d849d80936126e024d849980936125e024d8341809362312024d80bb809360f1e024d84ab809360fde024d83ee8093606a6024d81cd80936073a024d807f80936057e024d87ea809360266024d8aa6809362a8e024d8714809360d76024d80d480936033a024d80cd8093601d2024d898e8093606d2024d89c8809361862024d81188093604e6024d815c809362a7e024d84268093610ea024d89fb809360e9e024d872b80936017a024d81a8809361fa2150c810bc0e6c042f14fd010bc2424042f039d010bc0afc042f155d010bc00c4042f00ff010bc00f4042f1071010bc251c042f158b010bc1f74042f00fd010bc3f54042f036d010bc020c042f00cf010bc047c042f0121010bc06e4042f07ef010bc0494042f00e9010bc44dc042f00eb010bc03b4042f00f3010bc03d4042f01a9010bc070c042f1571010bc074c042f0177010bc5654042f1599010bc3c54042f01fd010bc04f4042f0113010bc045c042f0419010bc102c042f0fa1010bc23c4042f08f3010bc09a4042f0c81010bc0a54198101fd83f7807f602ee01fd894b807f6139201fd8714807f6023201fd80b1807f6023a01fd80bf807f61b4201fd84da807f615b201fd8722807f603620e4280e9c51c403a7044100e9c04f4260901b98067806e60fba01b98368806e60da601b98842806e612aa01b983f9806e6126601b98074806e6126e01b98076806e6035201b9849d806e6127e01b98541806e6285e01b984bd806e6258e01b98967806e61d2e01b98089806e6022e01b980d8806e61c0a01b980168469a024b00cf0092c1f74024b039b0092c0e74024b00ff0092c0404024b0fd50092c1fbc024b00e90092c03bc024b00ed0092c03cc024b01a90092c55c4024b012500dcc05dc0373159500dcc56640373012900dcc430c03730e2900dcc04541c5901298173804a61faa01298484804a613ae01298094806e6047601b98628806e6055a01b982ca806e60b4e01b98479832020253010b0094c1a54025305950094c09ac0253020706ee4049605ce0125833f8049628e20125835c8049613ae01258085804960476012582e4804960f6a0125872b804960052012585d380496006e0125800783862024310810090c1dec024307790090c1b2c02430a830090c1fcc024301770090c25540243097b0090c03a4024312c70090c06a42b51011f80678047e0736011f81ce8047e01fe011f80808047e073e011f80998047e0312011f80af8047e021a011f83698047e0c86011f83228047e0fe6011f89ab8047e01d2011f84f08047e16c6011f80978048a021b07ef0086c03a4021b0e970086c06a4021b081b0086c38a4021b0e2b0086c05dc021b016d0086c058c021b094b0086c255c2129008384848020e0736008381ce8020e01fe008388388020e128e00838ac58020e057e0083807e8020e20fe008380808020e1faa0083836a8020e129a008382748020e28c2008383418020e0f1e008383f78020e22e6008384ab8020e02ee008388c48020e12f6008385418020e127e0083849d8020e126e008384998020e125e008380838020e0efa0083804180436021a011f87738047e027a011f89828047e0102011f80cd8047e0376011f87148047e11b6011f85808047e02c612948086c2534021b11730086c25ec021b0a830086c24fc021b093b0086c24dc021b07ef0086c1a0c021b07dd0086c275c021b02e70086c042c021b023b0086c0ab4021b05cb0086c5654021b00e90086c39b4021b00cb0086c41e4021b07070086c23cc1841008380bb8020e0fde008383ee8020e06a6008388418020e02ce008383de8020e2a8e008380058020e2ae2008380898020e21c2008386d28020e00ea0083804180436037a010d8a6b804361602010d8702804361c7a010d8065804360182010d8014804360f5611f08085c09cc1cc5010781cd8041e073a0107807f8041e01fa010780808041e073e010780998041e13c201078aa68041e14d6010787148041e03561558801ec41c4007b0947001ec562c007b07dd001ec20ec007b088f001ec2244007b04e5001ec13ac007b04e7001ec3ff4007b0493001ec424c007b0955001ec1fcc007b0177001ec24fc007b097b001ec24ec007b12c7001ec56a4007b01a9001ec068c007b00e9001ec55c4007b0369001ec0334007b00c9001ec030c248100318aae800c610da003181ce800c607360031815f800c61faa0031847b800c606da00318a7e800c62b6e00318a35800c60062003d8266800f60ce2003d83b7800f60eda003d883a800f60d92003d8265800f60cde003d894f800f603ba003d849b800f61266003d8497800f612fa003d8495800f612d2003d801e8041e0ab20107817a8041e0482010786658041e1cc2010789ec8041e27ae010781bd8041e187a010784ba8041e0862010781b78041e0c3a0107800d8041e019e010780838042e008a010b80e48042e22ca010b87178042e06a2010b81aa8042e19a6010b89388042e10ae010b84288042e10be010b82de8042e1bee010b859d8042e071e010b844c8042e0e7a010b846e8042e1fd6010b81468042e072602868083c10c4020f11f70083c30ec020f00110083c0d0c020f120702de400f611ee003d8265800f6099a003d8337800f60ce2003d81b6800f628d6003d894f800f6126e003d8499800f6125e003d84be800f61256003d84b4800f603ba003d83f9800f620ea003d81ce800f60736003d815f800f61faa003d8a7e800f60fba003d801e8041e25660107861e8041e0466010789ea8041e2b5a0107864a8041e0862010784ba8041e06de010780218041e01d6010780748041e06d2010780668041e0192010780618041e0de6010788a58575a00870c3b0021c45e42579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3ff80c480ffe026603ff84a580ffe0c5a03ff88b980ffe046203ff84bd80ffe02b203ff808680ffe06d203ff806680ffe018603ff838280ffe0e9a03ff813580ffe10ea02b880acc055402b30159084f409361212024d81cd80936073a024d807f8093620e2024d84a3809362b16024d83ee809360202024d815f809361faa024d836a80936129a024d8a30809360d06024d8317809360fde024d88b98093602ee024d88c48093612f6024d854180936127e024d849d80936126e024d849980936125e024d812680ffe0efa03ff847080ffe055203ff822180ffe027a03ff8acb80ffe0b9603ff89bf80ffe18f603ff81b480ffe053603ff807480ffe0e0e03ff80758532a05530fd50154c30940553) (ReplayFast.packedGroup 2 0x26cc08c409b3023b026cc184409b305f7026cc181409b30581026cc179409b3123f026cc1ed409b30351072b41256082604958aa4812560dd2049581398125610ea02b88209c09ac082708f50209c0ae4082708550209c21d40827069f0209c1c4c08270c810209c4f8c082702450209c36d41b85))))
def a2 : List (Nat × Nat) := [(24,0x1c508003f01f20f007083341820ac0300104060020), (30,0x1fc0fc07c83c81c80e006a02b0126071032018009204502080c0040019), (33,0x2aa0440120084028013c08a0300168080032011), (65,0x7141fc0fc07903c01c00cd06082b012407e0388180092041018008003e019), (131,0x7403761b0caa81c5070030410808003881b00c004f024810406001f), (133,0xd006683041520a2050024812208e), (134,0x1f80f207002000fe07103701900c005e028012408203e01c00c005a020), (143,0x7141f80f2070030415809204202000fe071030013c09204101c00c004001f), (144,0x3f01e40e4070033815808003f81c40c8060027012408a04101f00e0060020), (146,0x38a0fc07903c01c00cf066830412409104001fc0e20600270124082030016808003e019), (148,0x7141e40e006783341820a204902440c004e02080b805001c), (172,0x6ec03f817c0a804f), (220,0x1f80f207002b010007f03881900c00540248114082030016008003e019), (233,0x2200fc070028812409003e01c40c004901800b404001f), (254,0x2f817008c03c010007f03e81c40c806002a0140098049022810406002d0110080038019), (267,0xe284001f80f907803341820ac0388180092041018008003e019), (294,0x1c508003f81f80f2078038019a0c105c02b012407e0388180092041018008003c019), (340,0x2fc07141e00de06783341820a204f824812208003e81c409204101800b4040019), (511,0x2000fc07903801820b804882000fe07c03881900c0054027812408203801800b404001e), (521,0x10007903901c00c105f02e015e0a2050024812208403000e806c028), (586,0x4b025010007903c01c80e006082f81700a2050024812208403e81c40c0050024810407403601800b805a028), (620,0x11807c83801820be05082440c004901d00e006c02e014008003c019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7985d3801e6003e0079803c808ae1ff2109480a5c1ed402970e5700a5c00a40297002d00a5c2e9c0297109f00a5c052c1c9d021781ac8085e1aba021784bd8085e02be021784f08085e1b5a021786478085e212a0217884f8085e0322123a80e3c1f74038f090900e3c00c4038f039b00e3c0e74038f00ff00e3c41c4038f094700e3c03f4038f010100e3c41f4038f155d00e3c21b4038f02bf00e3c3f54038f14fd00e3c562c038f003d00e3c085c038f024d00e3c08ac038f01c70209c1b44082706cb0209c1b4c082710850209c190c082706450209c17ac082709550209c1fcc082709330209c4d5c082709370209c24ec0827093f0209c2a0c0827097b0209c4b1c0827041302c0c10440b03013d02c0c001c0b0312d302c0c06a40b03019d02c0c066c0b0300e902c0c388c0b030e1702c0c0da40b0300c902c0c030c0b0307a702c0c1b0c0b0306c502c0c2e9c0b03114502c0c4b2412f1041383228104e0bd6041386128104e05ce041381188104e0216041383468104e0596041381b48104e0192041380618104e1b46041386228104e0d86041383628104e043208ec8165c002c059701670165c1f74059703530165c03a4059714d70165c06a40597011304ea4071e045601c78a7e8071e10da01c78aae8071e006201c781cd8071e121201c781ce8071e057e01c7807f8071e007a01c7810b8071e049a01c788388071e128e01c78ac58071e0fba01c781a98071e01fa01c789978071e128201c7849e8071e127201c787ea8071e11ee01c781b68071e038e02cb889b80b2e0596041380bb8104e0656041381b48104e019a041380648104e0186041380de8104e08260581829a8160613120581820c816060bee05818497816062b2e058186128160618c213d2829ac4cbc0a6b0941029ac24f40a6b0939029ac24d40a6b08f1029ac23cc0a6b04e9029ac102c0a6b05e5029ac26140a6b1597029ac318427a504e9813483202082706230209c1be4082707230209c1d0c082706af0209c452c082711450209c37bc2ad5032b80bb80cae0fde032b83ee80cae265e032b84a080cae127a032b849c80cae126a032b849880cae01d2032b809080cae01da032b807a80cae0352032b80e180cae2b2a032b878a80cae2b32032b80fe80cae027a032b89d380cae0832032b89d080cae184a032b814d83182059707ef0165c1f74059709090165c0e6c0597039d0165c03fc059710710165c0404059702bf0165c3f54059714fd0165c252c0597078d0165c1dec0597062d0165c1104059709570165c238405970c250165c104c059700e90165c0da4059700cd0165c0324059700c30165c3184059707050165c1cbc0597074d0165c1724059712850165c4514059715970165c0b2c065702d30195c224c0657016d0195c4a840657032b04b04104e08820413809e8104e184a04138a388104e01d6041380798104e299604138ab88104e0e0a0413835c8104e0536041384798104e04d20c8080e3c0934038f090900e3c0e6c038f039d00e3c03fc038f107100e3c251c038f158b00e3c0afc038f0fd500e3c0ffc038f04d900e3c0da4038f00cd00e3c0324038f00c300e3c06f4038f041300e3c44b40cc501bd80bb806f60fde01bd83ee806f606be01bd80b3806f62a8e01bd8005806f62ae201bd86d2806f6022601bd803a806f6037a01c780e3813a61b420e448209c104c09d302310274c17dc09d306050274c179409d306230274c23cc184104138209813a60df204e9834a813a605ce04e984eb8042a09b30177026cc1fbc09b307dd026cc0e6c09b3039d026cc03fc09b300fd026cc242409b3036d026cc03a409b30121026cc03b409b300f3026cc03d409b301a9026cc070c09b31595026cc55c409b30f15026cc566409b301fd026cc04a409b30115026cc430c1c5903ff83f780ffe0fba03ff833f80ffe0ef603ff831680ffe13ae03ff817380ffe046203ff808580ffe0d7203ff8ab880ffe01e603ff807480ffe06d203ff806480ffe018603ff86d180ffe188a03ff839780ffe0e9a03ff810c823b2045714fd0115c21b40457155d0115c00c40457039b0115c24240457039d0115c0afc045700ff0115c00f4045702170115c0934045710710115c251c0457158b0115c1f74045700fd0115c040404570fd50115c23dc0457039f0115c04cc045701890115c08ac07ff06d101ffc1b4c07ff108501ffc190c07ff064501ffc17ac07ff095501ffc1fcc07ff093301ffc4d5c07ff093701ffc24ec07ff093f01ffc2a0c07ff130b01ffc25ec07ff12cf01ffc4b4407ff01a901ffc075407ff041101ffc03a407ff110d01ffc08c407ff036901ffc033407ff06c501ffc1b0407ff087501ffc09ac0571022b80c4808ae0266022b8838808ae128e022b8ac5808ae0fba022b81a9808ae265e022b84a0808ae127a022b849c808ae126a022b8498808ae10da022b83f7808ae07fe022b889b808ae021a022b81b4808ae019a022b8064808ae0186022b826c808ae02ee022b8aa3808ae1c52022b80cd808ae034a022b878a808ae12fe022b8274808ae09da022b8277808ae04d2022b815c808ae0456053588cb814d6274e05358660814d6084a053588a5814d62ad6053588a2837ba0457092d0115c4cdc0457022b029ac4d3c0a6b1597029ac0ebc12d504ef89a4813be232e04188276c102c09db134d0021413a610ea04e9843f813a6084a04e98acb816d209b30189026cc04cc09b3094b026cc1e3409b31471026cc110409b31173026cc255c09b30043026cc47fc09b31583026cc25ec09b3019b026cc05642a9d010d83f7804360312010d80998043601d2010d808681366035204d980e88136602b204d988b18136612f604d984aa832b207ff07ef01ffc062407ff013301ffc41c407ff094701ffc562c07ff07dd01ffc21b407ff03ff026cc05dc09b31547026cc38a409b301a9026cc067409b301a3026cc069409b300e9026cc0da409b300cd026cc032409b300c3026cc136409d304950274c44b40cc5) (ReplayFast.packedGroup 3 0xed00b7c1ad402df07bd00b7c002c02df0e3b00b7c31f402df011900b7c425402df0da100b7c06bc02df016f0722401e61aba007984bd801e602b2007986d6801e6212a007980c8801e626360079891d8427a001b0d5d0006c25ec001b078b0006c0774001b07f30006c1f74001b00cf0006c03a4001b00ef0006c03ac001b00ed0006c03c4001b00f30006c03dc001b01d10006c085c001b07770006c052c001b05c50006c01e4001b043f0006c4c14001b0d870006c044c001b0f7d0006c3c7c001b000d05d3401e609c60079833e801e606a600798173801e613ae0079811d801e6040e007984f3801e61bbe0079859b801e60d6a00798615801e604d6007983de801e6068200798380801e618fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7dd00b7c03a402df00eb00b7c03b402df01d100b7c05bc04770079011dc1ddc04770c25011dc3184047701af011dc171404770217021f408ae03ba022b83f9808ae0536022b8148808ae052e022b8380808ae0e96022b8395808ae03661508810bc001c042f0011010bc3c04042f0113070b406be046201af81738042a02df01c300b7c03cc02df) (ReplayFast.packedGroup 1 0xb7c1e2c02df022b00b7c1e1c02df095500b7c259402df01dd00b7c1fcc02df04e300b7c19f402df))))
def a3 : List (Nat × Nat) := [(6,0x1d00aa80fe078038019a0c806082100fa07003201800a8049022810406002d010007c032004), (60,0x3a005f81fc0e004001fc0fa064030015009e03e), (134,0x1f80f2072038010007f03881900c0054027812408203e01c00c005a020), (165,0xdd855408e04600fa05402480f007002000f8074032004), (183,0x1fc0f207803801a80cd060827c10807d03801900c0054024811408203e01800b4040019), (215,0xcf06683041520a204f824812208e), (222,0x1e008003f81f40e2049022810407e03001680a4040019), (227,0x7142000fc07c83c019a0c105601c40c004902080c0040019), (267,0x460220049022810406002d0100074032011), (277,0xf0070030417e09f03f81f40e006002080c005a020), (357,0x1e00a804001c40dc049022810407c03c01800a4040019), (405,0x1f80f207803901c00d406082b0144092048021010007f03e81c40c806002a0138098049022810407c030016808003c019), (511,0x1f80f2070035019a0c1049024410808003f81f00e20600270124082030016808003c019), (620,0x7141f80f2078038019a0c1056024812208003f81f40e2060027012408203e01800b4040019), (628,0x3c81dc0e406082f815e0a9051024811c084), (630,0x8803801500a20490240108060028013c08a03001680a0040019), (631,0x4401c00ae0510248120060028013c09203001700b4044020), (666,0xf207203801a80cf06082f815e0a2049024010808003881b00c004902280e006002d014008003c019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163008ec04740b2b017f02cac40940b2b0e2302cac005c0b2b001304db40ebe075e096a82c0c4d240b03041902c0c04f42609056b899a815ae0796056b809e84c1209cb034b0272c0b9c09cb09d70272c13940ad7052b02b5c1a540ad7023f02b5c09ac14a504e584eb8139605ce04e5820981396021604e58139813960a7a04e581568139611e60c808250c05dc094307f30250c4204094301210250c1de409430a830250c50bc094307c70250c1f4c094309550250c25ec094307230250c4b1c094315a90250c0754094301a50250c247409430e330250c38f4094307430250c0e4c094303610250c21d40943028d0250c212c0511011f80bb8047e0fe6011f84848047e0736011f81ce8047e01fe011f88388047e128e011f8ac58047e01fa011f87ea8047e0266011f80c48047e02be011f808f812861c5204a183e3812860f9604a183e98128603aa04a180d2812861d1604a188db812861c6604a1871e81286127e04a181c98128606c204a1849d81286126e04a1883d8128620f204a1843a81286051a04a1842580a220683039b01a0c0e74068300ff01a0c0afc06830fd501a0c15b4068306d501a0c25340683068301a0c1e3c0683017701a0c45cc0683095701a0c46240683097b01a0c2a0c0683093f01a0c24ec0683093701a0c24cc0683092f01a0c0d04094313790250c44e4094304a10272c1f4c09cb07db0272c1cc409cb06bb0272c0a5c09cb024d0272c110c09cb04bb0272c1df409cb08e10272c3094237504bb809e812ee2a9a04bb88cb812ee03360e288250c1a0c0943094d0250c45cc0943097b0250c2a0c0943093f0250c24ec094309370250c24cc0943092f0250c0d04094311390250c4624094307f30250c0e6c0943039d0250c040409430fd50250c2424094300e90250c03ac094300f30250c06a4094301d30250c1aec0943024d0250c110c0943013d0250c465c094309e50250c532c0943077d0250c0d24094307070250c0a6c08b5034184a680d0622e6034184bd80d060d06034188c480d060f1e034184ab80d0602ee034183f980d06073a034181cd80d06057e0341807e80d0620fe0341807f80d061faa0341808380d060efa034181a0812860f8e04a183e5812860fb604a1835d81286082604a1822181286027a04a1898281286010204a180cd81286037604a1871e8128611b604a1872281286102e04a180b184a520683068301a0c4624068307f301a0c03a4068300eb01a0c03cc068301a901a0c074c068306bb01a0c104c0683044301a0c04f4260901d380b38074e0f7a01d384e48074e022e0e3a803bc0e6c00ef0909003bc0e7400ef02bf003bc03fc00ef023b003bc41c400ef0947003bc562c00ef0fd5003bc19fc00ef094b003bc1b4c00ef0791003bc15ac00ef1173003bc25ec00ef0a83003bc24fc00ef093b003bc24dc00ef0933003bc24bc00ef007700e9c0da403a700cf00e9c033403a700c900e9c030c03a7137900e9c44e403a7070500e9c1cbc03a7074d00e9c452c03a7021500e9c212c03a70fd10a86401de1296007788b9801de12f600778541801de127e0077849d801de126e00778499801de125e007783f7801de0f1a007784ab801de0ad60077833f801de0736007781ce801de01fe0077815f801de1faa007780e9801de26f20077889c801de068200778840801de11c200778612801de23760077877e801de053600778148801de0e5e0077883b801de20f6007783e9801de2a120077803b81286036e04a1807481286212a04a1807b847b20683067f01a0c252c0683117301a0c25ec06830a8301a0c24fc0683093b01a0c24dc0683093301a0c24bc068301d301a0c44e40683078d01a0c255c0683147101a0c0e6c0683039d01a0c03fc068300fd01a0c040406830fd501a0c24240683039f01a0c04cc0683018901a0c04340683015901a0c1f6c068306b901a0c093406830ee701a0c47fc068315830aac409361862024d8139809360402024d80858093605ae0dda80e9c252c03a7117300e9c25ec03a70a8300e9c24fc03a7093b00e9c24dc03a7093300e9c24bc03a7078d00e9c255c03a7067f00e9c51c403a7039d00e9c0e6c03a702bf00e9c03f403a7107f00e9c03fc03a7010100e9c3f5403a7090900e9c093403a707d300e9c1f6c03a7072f00e9c1ae403a7034100e9c420403a7041300e9c3b9c03a701d30250c04f409430d870250c021c094304a1025dc23c409770295022d4128620ee04a180c58554208b708f302744104e047e041381738104e13ae010a81a0c0e6c0683039d01a0c03fc0683010101a0c0e7c0683013301a0c06240683015f01a0c27840683010701a0c2d8c0683012301a0c05b4068301ab01a0c4254068301630715409361296024d88b98093612f6024d854180936127e024d849d80936126e024d83f7809360cfe024d8a388093601d2024d80868093601d6024d807b809362102024d80e9809360696024d81738093613ae024d811f8093614a6024d80858093604d6024d835c8093620ee024d80c58093619220ccc811dc41c404770947011dc562c0477088f011dc2244047704e5011dc13ac047704e7011dc124c0477045b011dc424c04770955011dc1fcc04770177011dc25ec047712c7011dc56a4047701a9011dc0694047701c5011dc08ec049b00e90126c0da4049b00cf0126c0334049b04830126c1284049b022f0679408ee09ce023b83e3808ee0f96023b871e808ee19ca023b8722808ee06c2023b825d808ee0726100480e3c0e6c038f039d00e3c03fc038f00fd00e3c0404038f003100e3c5574038f02bf00e3c3f54038f08f700e3c53f4038f01c7011dc1e240477067d011dc1e1c047704e3011dc1b3c0477078b011dc499404770955011dc25940477000d011dc18ac0477022b011dc05bc047700cd011dc0324047700c3011dc1c040477072b011dc1d2c0477114b011dc21d404771145011dc212c04770893011dc089c04770287011dc0a2c0477089d011dc096404770deb011dc08642091) (ReplayFast.packedGroup 3 0x93f02cec25ec1505055184788116a0a93017702a4c1fcc0a9304e502a4c56640a9301a502a4c07140a930e3d02a4c50740a930e4502a4c0d840a93039302a4c15240aa3069902a8c1a7c0aa3087502a8c0a340aa3084b01444152613ae0549817381526082605498085815260a92055182a881676055a059d85e4816761096028882cac05dc0b2b07f302cac03a40b2b00eb02cac03cc0b2b00f502cac06a40b2b01c302cac07440b2b0f1502cac56640b2b01d302cac4a5c0b2b095502cac13940b2b058102cac23c40b2b011d02cac058c0b2b045b02054058e052a016381478058e1982016382128058e03660163889d8058e15aa0ae0808ec04f4023b12cf008ec236c023b0e29008ec25ec023b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11d8396804761982011d883c804761306011d84aa8047619ca011d80dd804720b3b107702cec1c0c0b3b041902cec24dc0b3b095502cec04f40b3b093b02cec4b3c0b3b) (ReplayFast.packedGroup 0 0x11d8997804761282011d849e804760b3a011d82a880476052a011d8147804760cba))))
def a4 : List (Nat × Nat) := [(59,0x1c507f03f01e40e006683041700ac03e01c40c004902080c0040018), (142,0x17007e03c81c80e006783041520a2049024010808003f81f40e807103601900c004902280f006c030017008003e004), (143,0x1c507f03f01e40e0066830415809203f81f40e2060027812408203e01800b404001f), (177,0x5f82f812c070030417e0af04802000fe07d03881900c003e01e00c005a010), (227,0x38a10007e03e41e00cd06082b00c004902080c0040019), (233,0x17009403c010007d038812408a04101c00c005a029), (285,0x1fc0fc07903901c00d406082b0126071032018009204502080c0040018), (294,0x33418a0c1054828814009f04c8248122084), (416,0xe283f81e40f007003341820ac04902000fc07d038818009204101f00c0040018), (471,0x1600aaa0e004902400c0010), (521,0xcf06683041520a204c8248122084), (557,0x3c81c80cf06082f815e0a9051024811c084), (592,0x3f01e40e407003381820ac04001fc0fa07103201800a804e024811408203e01800b404001f), (605,0xe8055407002000e206c032018009e04901800b4040011), (626,0x3c81c80e006783341820a2049024410806002080b8050018), (676,0x1e40e4070033c19a0c1051024812208404001fc0fa074038818009c049022810406c03001680a0048018), (680,0x1e40e4067830417c0af0548288124084), (693,0x11007002881300900388180092030016808003e018), (704,0x4401c00ae0510248120071030012406002e016808804001f), (714,0x3c81e00e4070033c19a0c1051024810808003f81f40e2064030012408a04101f00e006002d010007c030004), (718,0x170079038015c09003f81f40e2064030012406002e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c982a8817260e0e05c98065817260c5e05c989bc8172611c205c98612846ea020f078f0083c2534020f09570083c1a0c020f00e50083c0da4020f039d0083c0e6c020f02bf0083c3f54020f034b0083c08fc020f010702e4c1df40b9302e702e4c275c0b930a5302e4c09ac0b93070702e4c032c0b9300c502e4c02fc0b93062f02e4c3f2c1b450107811f8041e129a010788b98041e12f6010785418041e127e0107849d8041e126e010784998041e0d06010788c48041e02ee010783f98041e073a010781cd8041e057e0107807e8041e20fe0107807f8041e1faa010780998041e2a9a01078083817261c5205c9831781726034605c980d281726049a05c988418172602ce05c983de817262a7605c98631817261c7e05c9871b817260f56139880b0c53f402c3086d00b0c557402c3003100b0c071c02c3007700b0c1fcc02c3039b00b0c242402c3039d00b0c0afc02c300ff00b0c08ec02c3107100b0c251c02c3158b00b0c03f402c3010100b0c4cbc02c3094100b0c24f402c3093900b0c24d402c30fd500b0c0d0402c3016102e4c1b440b93108502e4c190c0b93064502e4c261c0b93053302e4c25540b93093302e4c4d5c0b93093702e4c24ec0b93093f02e4c2a0c0b93097b02e4c4b1c0b93019902e4c1b2c0b93011702e4c10440b93013d02e4c4b4c0b9301a902e4c06840b93019b02e4c03a40b9307d302e4c1b0c0b9305b502e4c44e40b93137902e4c23840b930c2502e4c0a5c237505b586c3816d6285e05b58955816d61c4605b58717816d60f521200808bc4214022f0933008bc24dc022f093b008bc24fc022f0199008bc1b2c022f0645008bc045c0b6b041302dac3edc0d19019985418066612f601998963806660266019988db8066603aa12ce808bc08fc022f034b008bc4214022f0933008bc24dc022f093b008bc24fc022f0a83008bc25ec022f12c7008bc1914022f00f3008bc06a4022f01d1008bc1654022f12cf008bc46dc022f0199008bc5064022f036f008bc045c0b6b06cb02dac275c0b6b041302dac294c0b6b068d02dac09ac0b6b0ded02dac01ac0d8101618a7e805862aba0161801880586038e01618484805860736016181ce8058601fe0161883880586128e01618ac580586057e0161811d8058610da0161803b805860682016180bb8058602c205b58861816d6226e05b582ca816d6035205b587db816d60c7605b58139855020b2b0e2902cac04541c5901618a7e80586121201618aae805860062016181cd80586073a0161807e8058601fe0161843680586038e0161803b8058620e2016184a3805862b160161815f805860476016181a080586023e016180bb805860fe6016189978058612820161849e8058612720161849a805861262016187ea80586023a01618250805860242016180b0816560f8e059583e5816560fa6059583ed816560a92059582b5816562b32059580cd81656034a059580e2816561c7a05958a0e8165615b2059587228165606c2059581bc816560726059582c081656274e0595866081656052e01ba82c0c38dc0b03034702c0c4cbc0b03094102c0c24f40b03093902c0c24d40b03093102c0c3c540b03097f02c0c04f40b03058102cac534c0b2b0237099a415ae265e056b84a0815ae127a056b849c815ae0bee056b829e815ae2122056b8470815ae184a0efc82a4c23c40a93016302a4c15440a9305e502a4c23842a950163814d8058e052a060480b0c05dc02c307f300b0c03a402c300f300b0c03d402c3016100b1c06a402c701c300b1c074402c7159900b1c074c02c7059d00b1c4a5c02c708f100b1c255402c7016302a4c15440a93052b02a4c17940a93137702a4c23842375016384368058e05360163814a8058e051e016380b181526227205498302815260c220549809e81526125e054989678152612660549894981526126e0549849f824ea024301770090c1fcc024310810090c188c0243012102a4c1de40a93043702a4c2a0c0a93096d02a4c1f1c0a9307cb02a4c1f4c0a93095502a4c04f40a93097b02a4c1c8c0a9312c702a4c4b3c0a93029702a4c24940a9301a502a4c06c40a9301b302a4c38f40a93106f02a4c1d0c0a93036102a4c089c0a93087502a4c212c051504a187ea81286121204a181cd812860942054982b5815260f8e054983e5815260fa6054983ed815220ad707f302b5c03a40ad700f302b5c06a40ad7159902b5c074c09c904a181cd81286073a04a1807f812861faa04a18484812860c4604a18090812860ac204a1811781286049a04a183ed81aba023f0177008fc1fcc023f1071008fc251c023f158b008fc04cc023f0189008fc0434023f0e29008fc1f1c023f07cb008fc1f4c023f01d5008fc0694023f01c5008fc46dc023f0e3d008fc3394023f0e45008fc24fc023f0361008fc0e4c023f093b008fc24dc023f107b008fc41e4023f0875008fc0a34023f084b0144404761212011d81cd80476073a011d807f8047620e2011d84a3804762b16011d815f804760476011d81a0804760fe6011d807e804760202011d87ea80476023e011d8250804760b2a011d83e3804760f96011d83e9804760fb6011d82a4804760ad6011d808e816d60d6e05b58841816d6269a05b58205816d612aa05b58499816d6027a05b5849b816d6260a05b5849d816d6033605b5849f816d6259e05b584bd82a0a0ad7017702b5c1fcc0ad7132f02b5c25040ad7093d02b5c24e40ad7093502b5c24c40ad7159902b5c066c0ad701a502b5c07140ad7056b02dac3c540b6b0e3702dac38f40b6b141d02dac2b640b6b0e4502dac25fc0b6b034702dac0d840b6b037902dac0e4c0b6b023702dac16040b6b0cc102dac10940b6b028d00dd41606027a05818a698160626e6134e811bc21fc046f02370a75406ee198201bb8212806ee10ea01bb842580a22023b0177008ec04740377019b00ddc0694037701c500ddc3c5403770e3d00ddc33940377058100ddc0d84037708f100ddc154403770efb00ddc0a3c0e25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x133501e5c465c0795049582b681256092a05c982e4818be05ce062f84eb818be0ad6062f8479818be04d609e282e4c1be40b93074302e4c09ac0b930875015c4125602ee049583f9812560266049580c4812560b2a049580d181256034a0495824a8172606be05c983de817262a7605c98aa481726172a05c981a18172611ea05c9813581726068e0dda82b6c08c40adb023f02834041e02ee010781b48041e0736010781ce8041e01fe0107815f8041e1faa010784848041e0ada010784a68041e0d06010783c78041e22e6010784ab8041e2312010784bd8041e15060107849f8041e12760107849b8041e1266010784978041e020e05c9822181726027a05c98aaa81726097605c9835d817260efa) (ReplayFast.packedGroup 2 0x45f086d0117c09a4045f0cb10117c15b4045f11970117c5304045f134f0117c08bc0b93114b02e4c00440b9302b902e4c37940b93087502e4c0d840b930efb0389415b6265e056d84a0815b6127a056d849c815b6126a056d8498815b6274e056d8660815b6084a056d810a848fa0797))))
def a5 : List (Nat × Nat) := [(131,0x1c507f03c81e00e0066830415809204001f80fa071030012408203f01800b4040018), (139,0x75607f03901c00cd06082b0132092048821010007f03e81c40c806002a012408a04101f00c0058020), (142,0x1c507f03f01e40f007003341820ac05101f40e2060024810407c030016808003e018), (143,0x3f81f80f2072038018207f03e81c40c806002a013c09204101f00c005a020), (144,0xfc07903901c00d4067030415809004001fc0fa07103201800a804e024811408203e01800b404001e), (176,0x7142000fc07c83c019a0c105601c40c004902080f8060020), (177,0x3801820bf057818006c01e), (204,0x3ab1abc1fc0e407002000fe07d03881900c0054027812407c030), (221,0x1f40e006082f815409003000e806c010), (279,0x5a809604402000f907003381900c105f02bc1580a9051026412409004201b00c0050027812407403601800b404001e), (283,0xdc060827413208c), (485,0x1100700288130090030014009e04901800b4040018), (586,0x2000f207803901c00d4066830417c0b8056028812409104202000fe07d038818009204502080e806c03001700b403c018), (592,0x1c507e03c81e00e006683041580a2049024410007f03e81c40c004e024810407c030016808003c018), (676,0x3c81c80e006a033c1820af051024810806001b00a003c018), (693,0x1e40e006a033c1820ae051024810806001b00b803c018), (694,0xf907002f815e0a9051026412006001d00d803c010), (704,0x12c08803801b80c1051024812008403881b00c004901e00c005e02d0120080030011), (714,0xb802000e206e036012408a030), (730,0x357955023c11007001fc0c0054028012407c030010007c022004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb8ad08072e2a8a01cb83788072e038e01cb814a8072e051e01cb838d8072e0e7601cb80158072e245201cb80d98072e16da142e80e3c19b4038f04c900e3c1544038f06a500e3c1ef4038f000500e3c38f4038f0e3900e3c0d84038f035d0a5c405860ec6016180bb8058603de016183f9805860cda0161883a805860ed20161826480586265e016181b6805860696016180a1805860f96016183e9805860fb6016183ee805860e3601618352805860aae016182098058604e60161811f8058612ea01618745805860e760161843a80586051a02b880a1c05dc028701ef00a1c1fcc028700e900a1c03d4028701a900a1c070c028715a100a1c5694028700fb00a1c39240287014300b0c1fec02c3082100b0c200415b100fb80f7803ee0fe600fb80af8562201770031005dc55740177086d005dc0e740177039b005dc0afc01770fd5005dc53f4017701c7005dc058401770789005dc19f401770787005dc138c0177078b005dc15a401770955005dc259401770d5d005dc25ec01770a83005dc24fc0177093b005dc24dc01770933005dc24bc0177007d005dc0da4017700cf005dc0334017700c9005dc030c0177062b005dc4de401770701005dc1cac0177074b005dc452c01770215005dc212c01770fd10a86401f629fa007d83c3801f612aa007d84b2801f61aba007d84bd801f61506007d849f801f61276007d849b801f61266007d8497801f609c6007d833e801f624ca007d83c5801f603ba007d82b4801f60d9e007d81cd801f6073a007d807f801f601fa007d815f801f61faa007d803e802ee0c5600bb89bc802ee045600bb805d803ee087e00fb80e7803ee0eee00fb8470803ee184a11ba805dc18ac01770787005dc255401770965005dc1e2c017701dd005dc1fcc017704e3005dc19f401770c31005dc0934017706b5005dc1f6c017700e9005dc074401770079005dc1ddc017708e108dd401f629fa007d83c3801f612aa007d84b2801f609c6007d833e801f624ca007d83c5801f603ba007d83f9801f60ad2007d8367801f60cf6007d8270801f60736007d81ce801f601fe007d807e801f60202007d815f801f61faa007d80e5801f6087e007d86c3801f6039e007d83bb801f603f2007d835a801f600fa00bb8380802ee032600bb805d803ee0e5600fb83e9803ee174200fb807b803a20177043f005dc1fcc017706cf005dc03ec01770203005dc00440177028d005dc3df40177074b005dc02ec1399019380c78064e032610948101c10fc040701dd0101c1fcc040706cf0101c03ec040700110101c3df4040700410101c03ac040700bb0101c03a4040709cd0101c1f1c040707c90101c1d2c04070a090101c3864040708750101c212c040703610101c0d54051500fb83c3803ee12aa00fb84b2803ee1aba00fb84bd803ee150600fb849f803ee127600fb849b803ee126600fb8497803ee0ad200fb8271803ee0cfa00fb82e2803ee26f600fb8420803ee1f1600fb89d4803ee11a200fb8110803ee05ee00fb81018384200fb0787003ec255400fb0965003ec138c00fb067d003ec499400fb01dd003ec1fcc00fb0fd5003ec242400fb0551003ec0a5400fb028f003ec1cac00fb074b003ec1f4c00fb01b3003ec03a400fb0e73003ec03e400fb00fb003ec01f4045f14e1084a407e60fb601f983de807e6001201f98074807e601d601f98079807e6260a01f9808a838ea039f013500e7c01e4039f01c908cb4072e0f1601cb80ee8072e0fe601cb82718072e0cfa01cb80fc8072e0e0201cb86488072e039601cf83bb8073e082601cf835a8073e0fb601cf83de8073e01d201cf80798073e01ee01cf87c38073e199a01cf80358073e031e109480e5c324403970d5d00e5c25ec0397007900e5c05640397019700e5c072c039f01cf0117c38c4045f0e2f0117c3894045f0e410117c1eb4045f07a505d3407e6047e01f981a5807e606b201f986ae807e612f601f983c5807e609c601f9833e807e611ea01f98135807e614a601f98173807e605a601f98166807e605ae01f983bb807e6165a01f986ed807e613c201f9803c807e602b201f982e2807e603f2022f80e5808be1c5e022f859d808be11a2022f81aa808be0e96022f812c837fa02c301c700b0c0e6c02c3039d00b0c03fc02c3003100b0c4cbc02c3094100b0c24f402c3093900b0c24d402c3155d00b0c21b402c302bf00b0c3f5402c3090900b0c53f402c3023b00b0c0584045f03690117c08bc092b1085024ac1914092b06d5024ac261c092b0533024ac24cc092b00cf024ac0334092b00c9024ac030c092b1139024ac4de4092b0983024ac1b04092b06c3024ac452c092b084b024ac0854092b0fd1013e408be02c2022f8072808be06d2022f8a7e808be10da022f8aae808be0062022f80e3808be00ee022f81cd808be1212022f81ce808be057e022f807f808be0476022f8838808be128e022f8ac5808be020e022f8067808be019a022f8064808be0186022f811781256225a06628117c05dc045f07f30117c0e6c045f039d0117c03fc045f086d0117c0afc045f0fd50117c2424045f14fd0117c1254045f022f02a4c102c0a93056b02a4c23c40a9308f302a4c15240b93016702e4c1ef40b93043702e4c068c0b9301a502e4c38fc0b930e3d02e4c0d740b93036105e2410de0b2a0437846d810de0306043780bf810de027a0ae08205c4cbc081704370205c25d4081706230205c1584081707230205c04f4081715550205c24ec081702150920408be0736022f8a7e808be1212022f87ea808be073a022f815f808be10da022f824a808be02ee022f83f9808be265e022f84a0808be127a022f849c808be126a022f8498808be11ee022f81cf808be0266022f80c4808be0b2a022f80cd808be0346022f80d2808be1e2a022f84bf808be09de022f8496808be0796022f81178102e04d2040b80b38102e0f7a040b8aaa8102e2a76040b86318102e1c7e040b85ca8102e075e040b83d584e6204d3134d0134c465c0815) (ReplayFast.packedGroup 3 0x66d00fcc132403f3055100fcc0a5403f3028f00fcc1c6c03f3073b00fcc1f4c03f30e6d00fcc06cc03f301c300fcc395403f3142f074b4009e085e002783b18009e02ee002783b28009e12aa002780f78009e0fe6002782648009e0d4a002783de8009e1f6e0027807a8009e0352002789b98009e1c6e00278ad28009e0b76002781a38009e004e01f985b0807e6046e01f9817b8466a039f017700e7c4cbc039f097500e7c4d84039f015f00e7c006c039f130f00e7c45dc2aa501cb83b28072e12aa01cb83b48072e150601cb84bd8072e258e01cb81ac8072e02ee01cb80f78072e0fe601cb81a98072e0fba01cb80748072e01f601cb80768072e01e201cb80798072e01ea01cb80e18072e0eb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20300e0c1f1c038307cb00e0c1f4c0383071b00e0c08ac0383073b00e0c21d40383084b00e0c0204038311b900e0c0234038301c10117c38f4045f0e450117c0d84045f03930117c0a340511008183cf802060f3a00818ad08020601020e208115c05dc0457141d0115c06fc19c9020380748080e2a8a0203807a8568203f301ef00fcc1fcc03f3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x95500b0c07bc02c307f300b0c41d402c3076900b0c21b402c312c700b0c05840383042f00e0c072c0383055700e0c073c0383002700e0c07e4038306f100e0c00640383) (ReplayFast.packedGroup 0 0x2c30a8300b0c25ec02c3076700b0c1d8c02c3017700b0c1d9402c3))))))
def a6 : List (Nat × Nat) := [(19,0xe060f907903c01c00cd064030415009904802100fe07d030012008a04101f00c005a020), (62,0x1c507f03e41e00e0066830415807d038018009204101f00c0040018), (64,0x6c02280f006002d010004401c005), (93,0x1c508003f01f20f006683041580600248104060020), (125,0x1d58e060fe03f81f40e206c032013c08203e01c00c004001f), (161,0x3ab1c0c1fc0f003f81f40e2064030013009004502080f8070030016808003e010), (176,0x35795502000fe07e03e41e40f0072038019a0c806082100c8060024011408203e01800b404001f), (201,0x1d001c007f03781900c002f), (227,0x9604a01e40e4070033c1900c105f02bc10806c030012007803801800b4032011), (229,0x1abcaa80fe07903901c00c806082100fa071032018009004502080f806002d010007c032011), (231,0xeac70334395501fc0e0067032010808003f81f40e206e030011407c030016808003e011), (257,0x756381955010006e036019008a04101f00f007003001780b404001f), (277,0x3f010007f03e81d00e203c01d80bc05a024), (308,0x2200e00540288124090030014009e04901800b4050020), (517,0x3e41e00e006702f812007d038818009c04902080e806c03001700b403c018), (539,0x170070024010007f03881b00d0064030012408a030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94d0111c45cc0447097b0111c2a0c0447093f0111c24ec044709370111c24cc044704eb0111c1a0c044711890111c53f40447078f0111c255c0447078b0111c05dc044707ef0111c0e6c0447039d0111c03fc044700fd0111c0404044702b50111c0abc044702b70111c0e640447086d0111c0afc04470fd50111c24240447036d0111c30c4044702610111c1df4044701330111c5534044702230135c38a404d707070135c067404d701ab0135c071404d700c50135c02fc04d70a7f0135c1cc404d7074f0135c55bc04d711450135c0dec04d708930135c089c1b99026181ce8098607360261815f8098611c202a88111c13ac044706830111c30c40447078f0111c2534044709570111c1e2c044701770111c1fbc044701330111c553404470e290111c551c044701a50111c1aec04470e630111c13a4044702cd0111c0b5c04470ddb0111c2fd4044702230130c0d8404c30db50130c098404d70e3d0135c0d6c1b850223877d8088e1bfe022383988088e0446026b805e81d3a01770031005dc0cc40177033d005dc1b54017707ef005dc13ac01770683005dc53f401770909005dc0e6c0177039d005dc03fc01771071005dc251c01771461005dc1a040177078b005dc03f4017702af005dc0adc01770399005dc0afc01770fd5005dc0db401770391005dc0d04017707dd005dc020c017700e9005dc23a4017700ed005dc06a4017701c3005dc5654017705cb005dc56ac01770c7b03be400c6073a003181cd800c6057e003187ea800c611ee003181b6800c629fa00318aae800c6006200bb8997802ee0176026b8264809ae0ed2026b8263809ae0d8e026b8335809ae0cda026b894f809ae126e026b8499809ae125e026b84be809ae1256026b84b4809ae02c2026b81b4809ae019e026b8066809ae0192026b8061809ae0c36026b8378809ae0e36026b839d809ae2296026b8425809ae228a026b843a809ae1126026b8113809ae050e026b8145809ae113a026b812c809ae1bd6026b810c8412202c308f700b0c131c02c304c900b0c19ac02c3066d00b0c0db402c3132f00b0c4a7c02c3093700b0c24cc02c3092f00b0c25f402c3092b00b0c25a402c3076700b0c1d8c02c3017700b0c07bc02c307f300b0c4a7402c3107500b0c1da402c3039d00b0c0e6c02c302bf00b0c3f5402c3090900b0c53f402c301610135c186c04d702310135c202c04d7080d0135c207c04d707c10135c203c04d701050135c042404d7022f0135c10bc04d7023f0135c309404d7026b0146c1bc4051b022b0146c401c051b073b0146c0694051b02910146c4dcc051b0c6102dd408fe265e023f84ba808fe26c2023f80c4808fe261615528117c23dc045f07670117c1d8c045f01770117c07bc045f0fd50117c0e74045f022f011fc06a4047f150f011fc401c001d0231847b808c6098e02318264808c60cd602318336808c606da02318997808c6253e0231849b808c6126602318497808c612fa02318495808c612d20231894e808c61506023184bd808c60ec6023180bb808c60eca023184aa808c603de023183f9808c60ed2023181ce808c607360231815f808c61faa02318484808c6258e02318118808fe085e023f811f80a360eb2028d847080a36184a028d813580a360de2028d813980a3601d2028d83e980a360fba028d838d80a361dfa05568139c03d404e700f70139c568404e711af08dc409ae0992026b8336809ae184a026b80bb809ae0fe6026b8479809ae0536026b8274809ae18c2026b8352809ae0b76026b83de809ae1f6e026b807a84dca047f01ef011fc1fcc047f12f5011fc06a4047f01d5011fc0714047f00e9011fc46dc047f07cb011fc200415b10231847b808c60ec6023181b6808c6253a02318541808c612f602318963808c602ee023180f7808c60fe602318336808c60992023187ea808c6073a023181cd808c6186202318118808fe045e023f807a808fe0352023f8ad2808fe1c5a023f81b7808fe0216023f8352808fe0f7a023f80b2808fe1c7a023f871b808fe15a6023f81a3808fe00f6023f86ee808fe04d606f08117c08c4045f01ef0117c1fcc045f066d0117c1324045f00e90117c3edc045f07dd0117c1a94045f024d02ab407e601ea01f9807b807e62b4201f9853f846e2038f01ef00e3c1fcc038f00e900e3c5624038f01c300e3c567426150161847b80586098e01618264805860cd6016183368058606da0161899780586253e0161849b805861266016184978058612fa016184958058612d20161894e805861506016184bd805860ece016183b18058602ee016180f7805860fe6016183b4805861faa016184848058629fa016181ce805860736016180b08071e101601c784068071e103e01c783e08071e101e01c780828071e021201c78a178071e038201c783ac8071e025201c783788071e001e01c782178071e028201c782ab8071e004e01c782a88071e052a01c781478071e0e3601c7839d8071e1cda01c780e183c3a0283035900a0c1f74028300e900a0c03c4028300f300a0c03d40283122900a0c071c02830295038d404a6285e012980f7804a60fe6012980c5804a6200e01298648804a614b2012980d0804a603aa01298718804a603620129871a804a6100e11a68007c23dc001f07590007c19b4001f04c90007c3f54001f09090007c003c025307db0094c1f7409c9000f81a58003e11ee000f83ac8003e098e000f82648003e0cd6000f83368003e06da000f89978003e253e000f849b8003e1266000f84978003e12fa000f84958003e12d2000f894e8003e1506000f84bd8003e0ece000f83b18003e02ee000f83b28003e12aa000f80f78003e0fe6000f81cd8003e01d2000f80798003e01ea000f80d48003e0386000f8a5a8003e1c7a000f871b8003e2b4a000f86728003e0252000f8007805061c92014180a083bda0383142f00e0c05dc0383018900e0c543c038309e100e0c2964038301a100e0c0754038301b100e0c38c403830e3500e0c201c234d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x957005dc1f740177097b005dc03a40177010d005dc2a0c017700f3005dc06a40177077b005dc24fc01771571005dc24ec017708e5005dc24dc01770551005dc41dc0177018b005dc16540177016d005dc425401771317005dc11040177012501ff4020e1212008380188020e067a008381cd8020e073a0083807f8020e20e2008384a38020e055e008381988020e07320083815f8020e1faa00838a7e8020e0722008383c58020e0daa008384a68020e28c2008383418020e09d6008383c78020e02ee008384ab8020e23120083805d8020e01ca008380838020e0106022384748088e0446026b8221809ae0976026b8acb809ae0efa026b82e5809ae184a0c608111c03940447033d0111c0cc40447) (ReplayFast.packedGroup 2 0xf6007a023a803bc1fbc00ef0083003bc0e6c00ef039d003bc03fc00ef00fd003bc00c400ef02af003bc0cf400ef0331003bc0e6400ef086d003bc0afc00ef0fd5003bc242400ef14fd003bc0e4400ef067f003bc252c00ef078d003bc139c00ef0077005dc45cc0177))))
def a7 : List (Nat × Nat) := [(7,0x38a0fc07903c01c00cd06082440fe07403501980c004e024010407c03001700b4048020), (24,0xe284001f80f907803341820ac0300104060020), (30,0x1fc0fc07c83c81c80e006a030415809303881900c00490228104060020), (59,0xe283f01f20f0066830415807c038818009204101f00c005a020), (65,0x1c507e03e41e00cd06082b00fc0600248104060020), (148,0xd5e55407001fc0fa07403881b00d006002a010407c030017808003e004), (160,0x2aa03c81c80e006783201820af04202000d806002f012008203e01e00c005a02000f8064022004), (176,0xe284001fc0fc07c83c01c00cd060818009004101f00c005a020), (224,0x35795501c008404001fc0fa07403881a00c005402780f8078030016808003e004), (227,0x7563819abc1fc0e003f81f40e206c032013c08203e01c00c004001d), (252,0x1d58e065540a082100dc06c032013c08a03e01e00c005e02d), (279,0x38a0fc07903c01c00cd060827c12207f03a01a80d0066030012008203e01800b4048020), (280,0x1c507f03c81e00e0066830413e07d032018009004101f00c005a020), (287,0x1abcd0e554070033819008404001fc0e206c030015008a0300168080022004), (304,0x2fc07141e40f006783341820a204f824812208003e81c409204101800b4040019), (313,0xeac7032aa05040dc06c032011407c03c01800bc05a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f88a58047e048a011f891f8047e179a011f810c82342023b132f008ec2504023b093d008ec1094023b0983008ec12e4023b0043008ec24cc023b0969008ec24bc023b097d04954045e0c46011781f88045e02660117897a8045e033614c08087c41640ca500bb8061802ee019200bb8066802ee019e00bb8071802ee01ca00bb819e802ee265e00bb84a0802ee127a00bb849c802ee056a00bb8157802ee056e00bb81cc802ee10da00bb81ce802ee073600bb815f802ee1faa00bb8484802ee29fa00bb8087802ee0176011782fb8045e0a7a011788488045e0dd2011786188045e10960117810a8045e1fa2027c805dc23d4017700bb008bc045c023b011d008fc2384023f02e70ad140476265e011d84ba804760ac2011d8391804760e86011d849d804761096011d810a80476126e011d87e885432022f034b008bc141c022f0623008bc0b9c14a500bb847a802ee02ee00bb8997802ee128200bb849e802ee026600bb80c4802ee1c5200bb808b802ee0176011d808e8047e02ce011f8a9d8047e1622011f81a18047e05ae0dda808ec14ac023b069f008ec1a64023b084b008ec0854023b0fd1013e402ee11ea00bb8126802ee021600bb894d802ee05ae00bb8497802ee1bb600bb805d82fd2022f08f5008bc0d2c022f0507008bc01f4022f0a53008bc54ec022f02d7008bc0d0c1bb5010f80618043e0192010f80668043e019e010f80718043e01ca010f819e8043e265e010f84a08043e127a010f849c8043e056a010f81578043e0732010f81ce8043e0736010f815f8043e1faa010f84848043e29fa010f80de8043e021e0117808b804760bee011d837c8047613120260808bc21b4022f007d008bc045c023b08e1008ec0b9c2b450117847a8045e265e011784ba8045e0e46011783a18045e0d5e0117849d8045e247e0117807a8045e043208d08087c05dc021f039b0087c0e74021f00fd0087c0404021f033d0087c4cbc021f09410087c24f4021f09390087c41f4021f02b50087c0abc021f02b10087c0adc021f03990087c0afc021f0fd50087c2424021f14fd0087c0e7c021f01330087c0624021f0e290087c0674021f01a30087c0694021f01ab0087c0714021f0f150087c043c022f05f7008bc41dc022f1549008bc4244022f06e9008bc30c4022f0937008bc042c022f1145008bc24ec022f02d7008bc4ef4022f093f008bc376c022f05a7008bc25e4022f0343008bc051c1e01010f84368043e11ea010f803e8043e021e0117834f8045e0d32011784258045e228a011784498045e044e011781438045e113a0dcc8087c23d4021f132f0087c2504021f093d0087c042c021f02d70087c376c021f03430087c07ec021f0bf50087c488c021f00bb0087c24bc021f097d0087c24ac021f09690087c24a4021f010f008bc4b24022f00f5008bc24ec022f093f008bc4c2c022f11a1008bc049c022f01b1008bc20241be500f5849b803d620f600f5883c803d604b213e2805dc24e401770933005dc262c01770983005dc096427c5007d847a801f60c0a007d8308801f60bca007d8274801f627c6007d8122801f61b6a007d812c801f617ea0e02803bc0cf400ef0391003bc19fc00ef062d003bc238c00ef072f003bc1d3400ef114b003bc212c00ef1145003bc224c00ef0227003bc0a1c00ef089d06e6400360106000d81cd80036073a000d807f8003601fa000d8080800360062000d815780036067a000d815b800360662000d81cc80036057e000d87ea800361212000d8a7e80036001a00778249801de0da200778367801de0da600778842801de0c8a007784aa801de0fe600778499801de126e0077849d801de127e00778541801de0332007784bd801de0d960077803b801f60bd6007d8470801f6184a007d8630801f62376007d82cd801f60a66007d8acd801f60fba00e8803bc1b4400ef0955003bc421400ef0933003bc24dc00ef093b003bc24fc00ef0a83003bc25ec00ef12c7003bc191400ef0493003bc190c00ef1357003bc1b4c00ef01b9003bc14cc00ef0117003bc104400ef013d003bc4b4c00ef01a1003bc066c0b69000d81cd80036073a000d807f8003601fa000d8080800360062000d819e800360662000d815f800361faa000d847b8003629fa000d81c88003600ee000d83c4800360cfa000d83c38003609c6000d803e8003624ca000d84aa8003602de000d84b280036001a08ea803bc1fbc00ef0083003bc0e6c00ef039d003bc03fc00ef00fd003bc00c400ef02b5003bc0abc00ef033d003bc0adc00ef0331003bc0e6400ef086d003bc0afc00ef0fd5003bc242400ef08f7003bc0db400ef14fd003bc01dc0177011f005dc05dc0177003d005dc02ec01eb00f5008ec44dc023b032b008ec0484023b0107008ec0434023b1599008ec06a4023b019b008ec0694023b01c5008ec03a4023b07c7008ec1f2c023b07d3008ec38f4023b141d008ec3914023b0ad9008ec0d84023b0393008ec0de4023b058100dd404360bee010d829e8043611c2010d8612846ea020f08f10083c23cc020f05510083c243c020f01070086c2384021b0dcf0086c3b441735010781f88041e0bca0107809e8555201eb0177007ac242401eb039b007ac0e7401eb00ff007ac03f401eb011f007ac136401eb04a1007ac430c01eb112d007ac416401eb1541007ac165401eb0663007ac194c01eb063b007ac06941f3500bb81cd802ee29fa00bb8484802ee073a00bb815f802ee006200bb8198802ee067a00bb807f802ee007a00bb803b802ee02ee00bb83f7802ee010600bb807e802ee056a00bb8157802ee073200bb8436802ee06da00bb805d803d6226e00f5808e803d60fba00f58074803d601da00f5807a8041e0352010780e18041e2b2a0107878a8041e086e0107808a807f201770177005dc24240177039b005dc0e74017700ff005dc03f40177011f005dc13640177011d005dc430c0177112d005dc416401771541005dc165401770663005dc194c0177063b005dc06941f35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf150090c25fc0243092d0090c0484024b02690092c059c024b07bd0092c5554024b153b0092c38fc024b0c630092c2e54024b03af0092c1eac2731012189978048612820121849e804861272012182b680486232e012180908049613160125825580496125e012584b48049612fa092a8090c0854024302450090c3f4404f1011d80bb804760186011d806480476019e011d80718047601ca011d80de804760a6a011d808b80476023a01218357804860e460121808f81d0a023b132f008ec2504023b093d008ec24e4023b0133008ec0624023b0e29008ec066c023b01a5008ec13b4023b0f15008ec04740243011f0090c33040243098b0090c12ac024300430090c24bc024309690090c25f41255) (ReplayFast.packedGroup 2 0x22f0177008bc4cbc022f0941008bc24f4022f0939008bc24d4022f0931008bc21b4022f039d008bc0e6c022f02bf008bc3f54022f08f7008bc53f4022f039f008bc04cc022f0189008bc045c02430e290090c452c0243019b0090c068c024301a50090c0f2c0243))))
def a8 : List (Nat × Nat) := [(6,0x1c507e03e41e00cd06082b00c004902080f8060020), (59,0x10107e03e41e40d406082f81780a004902100f806001d00d805c01e), (62,0x3c81c80e0062830417c0b805802bc14409e049024410806001d00d805001e), (93,0xe284041f20f006683041580a204902440fe07d038818009204101f80c005a020), (122,0x65c05f02bc152091047022c074036), (131,0x1e40f007203801a80cf06683201820be05802bc1440a0049024010807d038818009c04902080c005a01e), (134,0x1e40e006a033c17c0ae051028012408403000b803c018), (135,0x7f03c01c00be058028c0c002e), (139,0x38a0f9078038019a0c105f02bc1580a2050024812008003f81f40e2060027812408203c01d00e006c030016808003c018), (142,0xf907903c01c80e006a03201820be05802bc1580a2049024010808003f81f40e2060024811408203f01800b4040019), (143,0x7c82f81760b705802bc1520a204f8248108036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d005dc0cf40177000f005dc35a401770941005dc24f401770939005dc24d401770931005dc24340177082d005dc0e6c0177039d005dc03fc01770909005dc23dc017714fd005dc30fc01771561005dc03a4017700eb005dc03b4017700f1005dc03e4017701a9005dc02ec01c7129b0071c4e8c01c7045f0071c24bc01c709550071c24cc01c709370071c24ec01c7093f0071c023401c712a70071c276c25a500bb8486802ee2ac200bb8a7e802ee121200bb8416802ee187e00bb8436802ee067a00bb8007802ee072e00bb86b4802ee128200bb849e802ee127200bb849a802ee126200bb8805802ee073600bb81ce802ee01fa00bb8080802ee057e00bb847b802ee017600e3866e8038e005600e3872b8038e0f8a00e383da8038e015e00e389d08038e071e00e38ae08038e1a06046e805dc20b401770c3f005dc21b40177033d005dc003c01770905005dc004401770937005dc24ec0177093f005dc0234017715c1005dc00f401770cc1005dc3fc4074d008d81cb802361ad2008d844780236104e008d841680236067a008d84ba8023605ca008d817e8023629fe008d86818023606361502801ec3f94007b0c8f001ec4494228d002784168009e12960027823a8009e091e002782318009e076e002788b98009e0f6a002783ee8009e027a002780038009e254e0027849f8009e12760027849b8009e1266002784978009e12fa002784958009e0022002780158009e1cae002789fd8009e006a0027800b8009e1af60e168008c20fc0023083b0008c41e40023031d0a864003e10fa000f81388003e048602b88006c0e74001b039b0006c0afc001b0fd50006c23dc001b14fd0006c00c4001b03310006c0adc001b033d0006c0ac4001b02af0006c0034001f04c90007c1da4001f066d0007c003c002300cf0008c0334002300c90008c030c0023061b0008c1bc40023071b0008c1cec0023114b0008c212c002311450008c224c002302270008c0a1c0023089d06e64003e0062000f819e8003e11ee000f80068003e098e000f82648003e0cd6000f83368003e06da000f89978003e253e000f849b8003e1266000f84978003e12fa000f84958003e12d2000f83b18003e0ece000f83638003e02ee000f83f98003e253a000f883a8003e0662000f83b48003e055e000f815b8003e0732000f81ce8003e0736000f815f8003e1faa000f8a7e8003e001e0011830d8004604620011840580046101a0011840f800460f820011840780046020a0011808480046045e0011821780046047e0011847080046184a0011863080046188a001188dd800460b76001181aa800460aae0011800884f82001f00310007c0cf4001f08f70007c0034001f04c70007c1324001f066b0007c19b4001f036d0007c4cbc001f129f0007c24dc001f09330007c24bc001f097d0007c24ac001f09690007c4a74001f0a830007c25ec001f07630007c1d9c001f06c70007c05dc001f07f30007c0cc4001f07690007c0ad4001f02af0007c0ac4001f03990007c3f54001f09090007c53f4001f039d0007c0e6c001f003d0007c202c001f080d0007c207c001f07c10007c203c001f01050007c0424001f142f0007c04a4001f01c10007c1bc4001f000f0013c1d64004f042f0013c1544004f01410013c009c0aad003d8541800f612f6003d83b1800f60ece003d80bb800f60eca003d84aa800f60fe6003d83b4800f6258e003d801e802360de2008d8101802360f8e008d83e5802360fa6008d83ed802360fba008d8115802360e36008d8352802360aae008d839d802361096008d805d80236085e008d800c802360102008d88dc80236011a00e388c38038e1c7a00e389b98038e12b600e381b08038e0b7600e3810f80a2a017706f1005dc2a0c0177097b005dc05dc0177066d005dc1da4017704c9005dc104c01770759005dc057c01770023005dc020c0177036f005dc3c3401770347005dc081c01770e37005dc16ec017701cd005dc06fc0177159d08db4020e1e520083855b8020e03aa116e803bc042c00ef02d706ed400f60eca003d84aa800f60ed2003d83b1800f61506003d84bd800f6258e003d8336800f620ea003d8264800f610da003d81b6800f6007a00778217801de0396007780e7801de0aae007782a88009a007b0765001ec2554007b066d001ec1da4007b0763001ec1324007b034b001ec23d4007b0143001ec1f4c007b07db001ec1f74007b071b001ec1a94007b0557001ec4f8c007b0201001ec0914007b04e9001ec36d41c05000d801880036056a000d8157800360562000d819e80036056e000d819880036073a000d81cd80036057e000d87ea8003629fa000d81c8800360106000d8006800f6019e003d8066800f60192003d8061800f6021e003d801e801de09c600778315801de11ce00778395801de0e96007788a5801de1096007788a2801de112600778113801de050e0077844e83732007b0031001ec0cc4007b033d001ec0abc007b02b5001ec020c007b000d001ec0334007b010f001ec030c007b00c9001ec033c007b039b001ec0e74007b00ff001ec0ac4007b02b7001ec0afc007b0fd5001ec2424007b14fd001ec00f400ef0077005dc02ec01c705eb0071c1b0401c706c30071c1b1401c7114b0071c212c01c711450071c224c01c702270071c0a1c01c7089d06e6402ee066200bb819e802ee055e00bb815a802ee019a00bb8087802ee018600bb8064802ee019e00bb81cd802ee073a00bb807f802ee020200bb8997802ee128200bb849e802ee127200bb815b802ee073200bb815f802ee1faa00bb8a7e802ee017600e380718041e0ca2010782fb8041e26920107820c8041e0b3a010788488041e0dd20107809e8041e0336010788a28041e09de010784f28041e11260107837c8041e0692010781138311201c700c30071c032401c700cd0071c033c01c700e30083c0394020f039d0083c0e6c020f02bf0083c3f54020f09090083c23dc020f14fd0083c0474020f01170083c041c0815) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9370082c54cc020b002b0082c395c020b00350082c5704020b04db0082c431c020b02fd0082c53fc020b09150082c340c020b031b0a814009e10da0027819e8009e001e002784868009e201600278013804160fe6010580f780416017601048083c20fc020f083b0083c1f4c020f10090083c0c7404f90105880580416105a010584368041612120105847b8041629fa010583ee8041601d2010580758041601da010580d48041601c6010580468041612760105849b8041612660105800880416125e010580158041627a6010583da8395a011b0d690046c20b4011b008d0082c245412e900e381cd8038e026600e38ae08038e2a5e00e381d18038e1c5600e383da8396a017701ef005dc1fcc0177) (ReplayFast.packedGroup 2 0x13c21b4004f090d0013c041c004f000d0013c0cf4004f000f0013c0e5c004f100b0013c223c004f08270013c20b4004f039d0013c0e6c004f02bf0013c2424004f08f70013c0db4004f14fd0013c009c020b12730082c11cc020b03b30082c24fc020b07b50082c24ec020b))))
def a9 : List (Nat × Nat) := [(6,0x7141f80f907803341820ac0300104060020), (7,0x4001c20c105f02e015a091), (8,0x18d01fe0f905f02e0126036), (19,0x38a0ff07e03e41e00e1066830417c093030012408203e018008003e019), (30,0xd5e11e06a027812609002a013c07c03b010007c032004), (59,0x33418a0c105802a41440a0049024411c088), (65,0x70307f039015c08003f81f40e206402f014009e03e01800bc05a00e), (70,0xd0e0ff07c83c81c80e106683201820be049818009c041), (93,0x7141fe0f907083341820be05782b412607d038818009204101f00c004001f), (113,0x38a17008c04401900ae04e024c120080038813c092038018008003e019), (131,0x7f83e417c0b804c024c082039)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4730071c0ecc01c707f30071c077401c7092b0071c1ed401c700e90071c03bc01c700ed0071c569c01c70e570071c00a412b9001383ee8004e0242001381cd8004e29fa001381b68004e11ee001384848004e1faa001381ce8004e02020013807f8004e20160013815f8004e111e001384488004e2126001389128004e0212001381568004e0556001384158004e104e0013819e8004e10fa001381b18004e10da00138aaf8004e01c6001383f98004e01d2001380758004e01da001380828004e027a001380038004e1c460013870b8004e002e0013800980496068e012584ae80496023a012587808049606ea01258726804961b66012586de8049610ba12f28090c0e6c024314fd0090c0db4024308f70090c242402430fd50090c0e74024301010090c03fc0243100b0090c0afc0243088f0090c2244024310930090c4894024301090090c0ab4024302ab0090c24340243082d0090c0cf40243087d0090c21b4024302ed0090c082402430b370090c377402430db30090c4f2c024308490090c4fac0243030d0090c0d24024303870090c0b6402430e4d0090c0d84024302630090c4fa402430f230090c3c84024303750090c0d740243037b0090c0484024b0eb10092c1194024b0c070092c1174024b04510092c062c024b0e250092c069c0b290121825980486095e0121824c80486096a012180f78048603160121871280486034e05948084c24340213083b0084c20ac021308270084c20f40213033d0084c21f40213086d0084c003c02130dd50084c042402430ff70090c08cc02430e130090c0ae4024308d70090c099c024302ff07074042610da0109819e80426001e0109848680426105601098413804260212012189188048628920121822e804861fc201218239804860766012183f98048603ba012183ee804861256012183da8048601d2012180778048601da01218ad3804861cae012180148257202130d690084c25040213093d0084c24e4021309350084c24c40213083f0084c20ec0213082d0084c21f40213086d0084c557c021301090090c11940243129b0090c4e8c024304630090c117c0243092f0090c04f4024307f30090c2554024309330090c24dc0243093b0090c24fc024312a70090c4b3c024301a90090c03a402430fb70090c1f4c024310090090c241c0243027d0090c3f9c0243026d0090c2124024303230700404262abe0109841580426104e010981b18042610da010983ee8042601c6010983f98042601d2010980758042601da010980d480426020a0109809e80426000e01098ae0804261c2e0109871180426068e010983d38042606920109800b8042612ba0109849580426023a0109800c804260f6a0109872d804261cae0109846d804260056010981c3804260212012186d98048611fe0498808ec35a4023b0941008ec24f4023b0939008ec24d4023b0931008ec20b4023b0469008ec25fc12e50109813380426105a0109843e804260212011d808b8047611e6011d85e38047604a6011d84598047619ea011d87fa80476091a011d8497825f2022f1081008bc11bc022f04dd008bc4a9c022f09550acd40426105a0109826f80426096a010984798042619ea0109812982f1a020b0d2b0082c0ee4020b03a30082c0ed4020b092f0082c2554020b09330082c566c020b09370082c4a9c020b093f049d4038e0fba00e38aaf8038e069a00e3823a8038e09e200e382478038e076e00e383f88038e0f6a00e3809e8038e000e00e3848d8038e01de00e380758038e01da00e380d48038e2b4e00e387118038e1cb600e3800b8038e1c5600e3846d8038e134a00e380bf8392a004f090d0013c0e6c004f039d0013c03fc004f000d0013c2424004f08f70013c53f4004f09050013c009c01c704850071c345401c704890071c113401c704870071c24bc01c707f30071c07bc01c707dd0071c255401c709330071c03a401c709370071c06a401c7093b0071c24fc01c712a70071c023401c7029d0071c02ec01c7047d0071c0e9401c70ae9096940236120a008d868a80236125e008d849980236126e008d849d80236127e008d895380236090e008d84aa8023603de008d819e8023610da008d800780236011a00e381d28038e13b612d28013c35a4004f09410013c24f4004f09390013c24d4004f09310013c2434004f100b0013c20b4004f039b0013c0e74004f00ff0013c03f4004f000d0013c009c01c7029d0071c0a4c01c702990071c402401c700bb0071c038c020b13a30082c118c020b044f0082c117c020b045d0082c112c020b04510082c1154020b04530082c04f4020b07f30082c07bc020b00190082c00e4020b00e90082c03bc020b00f10082c03dc020b01c30082c444c020b13870082c389c020b0a2d0082c061c15f100e380068038e004e00e3805d8038e053200e381498038e201600e380718041608e60105825e80416095e010583da80416007201058a9880416021204da8071c243401c702990071c402401c702930071c0a7401c7100b0071c35a401c708f70071c041401c707f30071c07bc01c700e90071c03ac01c700ed0071c03c401c701a90071c038c022f0109008bc4034022f04a9008bc11bc022f03ad008bc12dc022f0019008bc00e41fb50109819e804261faa010984848042611ee01098a7e80426073a01098a828542a020b04750082c0edc020b04a50082c12cc020b07b50082c04f4020b000709fe402ee053a00bb8156802ee055600bb8482802ee121a00bb819e802ee1faa00bb847b802ee05da00bb8104802ee166e00bb86ee802ee2a0a0bfe8013c35a4004f09410013c24f4004f09390013c24d4004f09310013c2434004f082d0013c0cf4004f000d0013c21b4004f09090013c23dc004f14fd0013c0e6c004f000f0013c041c004f0027005dc4a6c017713a3005dc118c0177045d005dc24bc0177013d005dc1fcc017701ef005dc02ec020b09330082c2624020b00e90082c24dc020b00190082c444c020b093b0082c06340119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1384868004e1056001384138004e105a001380908004e002600718232801c62536007189d1801c6180e00718231801c6089e0071822f801c608ba00718225801c6125e0071809e801c60fe6007184bf801c612aa00718499801c612e20071849b801c612760071849f801c6254e00718963801c6259e007180cf801c60352007180d3801c6038a00718074801c60f92007183e5801c6201200718ad3801c6254a0071814a801c612ba00718537801c613120071800b801c600e20e408009c04840027039d0009c0e6c002702bf0009c223c002708910009c424c002712250009c402c0027082b0009c209c002701010009c3f54002714fd0009c1f74002700130071c48c401c714490071c3f8401c7) (ReplayFast.packedGroup 2 0x38c21f400e302ed0038c082400e30b370038c36cc00e313cb0038c0c441db9001381cd8004e29fa001381b68004e11ee001384848004e1faa001381ce8004e02020013807f8004e20160013815f8004e111e001384488004e2126001389128004e0212001386b48004e12820013849e8004e12720013849a8004e1262))))
def a10 : List (Nat × Nat) := [(9,0xe283f81f80f9078038419a0c1056824c09204101f00c004001f), (19,0x7141fe0fc07c83c01c20cd060824c0c004902080f8060020), (56,0xe106683201820ba05802b815a0a004c0244114084), (70,0xb803fc1f20f2072038419a0c806082f815a09303e81c40c8060024810406001e), (93,0x1c507f83f01f20e1066830417e0ad04982440c0041), (130,0x5041fc0f204e024c12007d038819009204502080c0032010), (132,0x39f83f81f80f907903c01c80e1064030417c0ad04e024c108064026012408a04101f00c0040004), (139,0x5041e40ce04e024c0fe07d038819009c0490228104060019), (142,0x2bf827012601c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9872b803e627f600f98044803e606de00f9809a803e6192a00f9837d803e6056600f985c4803e6155a00f981b0803e60d6200f9842484bfa0163146b0058c25040163093d0058c24e4016300070058c262c016304ad0058c1c94016306df0058c197c016305b10058c24bc016301350058c5704016307b50058c25f4016312cb0058c538c016300350058c395c0163092b0058c1e940163096905d34011e0fe6004783ee8011e027a004780f78011e1236004780758011e0352004788898011e2b82004782ca8011e262e0047800c8011e02d600478a2384032007f07f3001fc1f74007f033d001fc325c007f1523001fc32f4007f002b001fc00fc008f04010023c0f5c008f01ef0023c1ed4008f00e90023c03b41cad003f819e800fe192e003f8a91800fe197a003f8015800fe0fba003f81ac800fe072e003f8a80800fe14ce003f89c8800fe0712003f8497800fe1266003f849b800fe1276003f849f800fe007e004781f08011e0872004789e48011e2b86004783da8011e2a62004786ae8011e1cae0047801d8011e008e00b18647840d2007f002b001fc1fcc007f07dd001fc0d64007f01ef001fc03a4007f00ed001fc03c4007f00f9001fc06a4007f0e57001fc1654007f07af001fc1f14007f07b5001fc05ac007f00b1001fc0f8c007f03d5001fc0f6c007f03df001fc2c0c007f006f001fc55ec007f0c8f001fc3e04007f003f04dc40426073a01098a7e804261212010981cd80426057e010980068042600260109864b80426011a010980928042610da0109819e80426020a010986658042602020109847b80426022e01088092c325c024b03970092c0cf4024b087d0092c08f4024b14dd0092c0be4024b020b0092c3254024b0cbb0092c216c024b0b9d0092c0b54024b02f30092c244c024b0ee90092c36ec024b13ed0092c0884024b0a670092c23041db9011780038045e067a0117808b804960b9e01258385804960e6601258343804960f6a01258a808049627fa0125809a81e02022f0007008bc04f4022f01170092c1634024b15370092c195c024b07b509fe4045e027a011780038045e0fba0117819e8045e192e01178a918045e072e01178a808045e14ce011781c48045e00da011782d98045e0fe201168036c04f400db00070036c00ac00db01210036c1ebc00db07b50036c170c00db05ab0036c4ccc00db15c10036c006c00db0fd30036c25a400db00450036c538c00db0e270036c1eb400db006d05d34048606b201218a9c85442022f094b008bc45cc022f0bf7008bc2504022f093d008bc24e4022f098b008bc1984022f04b1008bc1b84022f05b3008bc24bc022f0019008bc1ed4022f12cb008bc25f4022f14e3008bc4fec022f092b008bc1e94022f096905d34042629fa0109843680426067a0109808280426073a010981cd80426057e0109864b804262a460109843e804261212010982018042602120117865e8045e2a020117811e8045e29ba0117817c8045e04160117821d8045e069e011785ce8045e06aa15308082c0e74020b039b0082c0afc020b0c970082c0c74020b110b0082c04141ba1010984a5804260fba010981ac8042629fa0109819e80426073a010981cd80426057e0109864b804262a46010981cb8042601fa010980808042610da010987ea804261212010989c58042607ca01098201804261256010983da804262a020109853380426087601098abd80426020a0109865e80426005601098a98804261cae0109801d80426008e01098647848ca020b039d0082c0e6c020b02bf0082c325c020b03970082c2424020b0cdd0082c0c74020b0bef0082c3264020b08b30082c22d4020b08bd0082c37e4020b0853013f402362a6a008d8133844ca0027033d0009c00340027087d0009c21b40027083d0009c209c0027082b0009c20ec002700130046c0da4011b000f0046c0234020b00e30082c3fdc020b02330082c384c020b02b90082c235c020b02670082c0bfc1c1d00e380678038e018e00e38ab18038e018200e3825a8038e1fe204be8046c21b4011b000d0046c0cf4011b00130046c0da4011b000f0046c0394011b090d0046c402c011b039b0046c0e74011b00ff0046c21f4011b09090046c23dc011b14fd0046c2414011b00270046c35e4011b04890046c1134011b04670046c0e94011b04850046c24ac011b008d0071c1ed401c7013d0071c001c01c7019d0071c066c01c70e570071c385c01c70e230071c1e8c1af5002781b48009e1ad2002784a08009e127a0027841f8009e10760027841e8009e018e002780658009e0182002780088009e130600278aad8009e0516002781278126200270d690009c25040027093d0009c24e4002709350009c24c40027039d0009c0e6c002702bf0009c223c002708910009c424c002712250009c24340027100b0009c20ac0027082d0009c03fc002700fd0009c04040027000d0009c3f54002709090009c23dc0027036d0009c53f4002700270009c0424002702ab0009c0ab4002700130071c3fdc01c7029b0071c0a4401c702970071c402401c700710071c038c020b04650082c4e8c020b0c070082c118c020b045d0082c1144020b04550082c04f4020b07f30082c062c020b01b30082c03a4020b0e970082c444c020b037b0082c0d24120100e387fb8038e244a00e381a68038e01c601058918804162892010586878041608e6010581d98041609460105825e80416095e010583f98041603ba01058a478041601d2010580778041601d6010580e18041603a2010589c38041629be12868071c557c01c700e30082c1fcc020b00e90082c03ac020b01d10082c0414022f013d008bc001c022f0e23008bc0d24022f0901008bc0dec022f02ff008bc0484022f01170092c0624024b14df0092c443409350121847e80486105a0121826f8048629be11fa8071c557c01c704750071c13c401c703b70071c129401c707f10071c1ed401c7013d0071c062c01c700e90071c03b401c701a90071c396c1c55) (ReplayFast.packedGroup 3 0x6f001fc21b4007f033d001fc0414007f00ff001fc03f4007f0101001fc3f54007f003f0084401be067a006f8665801be10fa006f8436801be115a006f8458801be2266006f8883801be0566006f8ad6801be1976006f8704801be064a0dd0801fc00fc00df00070037c1fcc00df07dd0037c0d6400df033d0037c325c00df15230037c0e5c00df03910037c540400df0a670037c0e2400df00470037c570c00df00b10037c00ac00df00f90037c1ebc00df07c50037c1ed400df05c10037c173400df05a90037c499c00df01350037c570400df012b0037c332400df14e30037c02cc00df0c8f0037c055c00df006f0057c02bc022f09ad077a403e6005600f98003803e60fba00f9819e803e610fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf84a5802be0aea00af8230802be0a3e00af81e8802be0a8200af827d802be0aca00af88b9802be17ee00af84a0802be127a00af849c802be126a00af8498802be12fe00af84b8802be12d200af8096802be02ae00af80ad848ca007f039d001fc53f4007f000d001fc004c007f039b001fc0afc007f0c97001fc2424007f008d001fc0494007f) (ReplayFast.packedGroup 0 0x2be17d2))))
def a11 : List (Nat × Nat) := [(9,0x1c507e03e41e00e106683041260600248104060020), (19,0x38a0ff07c82f01700ad049810407e01f), (31,0x1c507f83f01f20f007083341820be030012408203e018008003e019), (35,0x33815c07d03881b80c8049022810407c030010007c032011), (54,0x3f019c0c805b02b814409c04c024812007c03881b809203e01c00dc06002000f8064022004), (55,0x1fe0fc07c83c81e00e106f033418a0c105f02b815a0a304e02480c0041), (70,0xff07e03e41e40f007203781a80c105f02bc15a092), (87,0x3f019c0ae051027013009204802100f806e02a012407c030010007c030004), (113,0x1fc0ad049810407e01f), (130,0x7142000ff07c83c81c20cd05f02e016e092), (144,0x1f80ce06402d815c09804801f00a003801b80c004001f00c8050022008), (146,0x3fc1f20f207203841a80cd062830417c0ae0568274124060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x187829d8061e23fe0187888983eda02ef108f00bbc0f3402ef03c300bbc32f402ef03c900bbc0e8402ef03c100bbc25ac02ef07d300bbc512c1f6d014182b88050607a2014182a0805060a9a014182b2805060a5e0141809e80506003a014180048050600d214e2805ac53f4016b08f7005ac2424016b0fd5005ac0034016b033d005ac0e74016b0013005ac0e6c016b02bf005ac325c016b0ccb005ac548c016b008d005ac0494016b006f005ac0e5c016b0a67005ac03e4016b0389005ac5404016b086d005ac0414016b003f005ac03fc016b00fd005ac0404016b07dd005ac0504016b002f005ac001c016b0157005ac056c016b016d005ac05bc016b0625005ac1704016b077f005ac19dc016b06b1005ac08cc016b0069005ac3254016b0cbb005ac0dbc016b02dd005ac0b34016b0375005ac244c016b0a9b005ac3c04016b0377005ac547c016b0015005ac02d402ef074500bbc2ecc29d1016f8003805be026a016f800e805be29be016f854d805be006a016f82f3805be0b2e016f8780805be0466016f81ba832ea02db000700b6c181c02db072500b6c16c402db023300b6c537c02db07b500b6c32ec02db003500b6c0dd41c39015b8a358056e1282015b849e8056e1272015b80038056e1faa015b81ce8056e0736015b82fc8056e0df6015b892d8056e0b52015b81198056e026a015b861d8056e0f6a015b865d8056e006a015b81ba8387202af000700abc1fcc02af07dd00abc04f402af01ef00abc0b2c02af091b00abc420c02af00ed00abc06a402af111300abc24cc02af059500abc4c5c02af0e2b00abc24dc02af016b00abc511c02af011900abc24ec02af097500abc3c0402af001d02c7400be29fa002f8484800be073a002f81cd800be057e002f819e800be2a02002f864b800be2a46002f807e800be197a002f89c8800be125e002f8499800be126e002f849d800be127e002f80ab800be28d6002f81f0800be07e6002f89e4800be0836002f8206800be1282002f8119800be1aba002f8005800be00d2002f849e800be192a002f865d800be1286002f816e800be059a002f81ba800be05e6002f8489800be12f2002f8780800be2a3e002f80178056e016a015b8a748260a02af07f300abc1f7402af01ef00abc0b2c02af00e900abc102402af03d900abc101402af00ed00abc06a402af07b500abc396c11dd014183ee8050629fa0141819e80506002601418a9180506073a01418058805060212014180a08055e2b9e015783858055e0d7e0157809a8055e003a0a9a80a0c53f40283033d00a0c548c0283039b00a0c0e740283010100a0c04f40283012700a0c32ec0283023300a0c51bc028305fb00a0c17a4028311af054d4049e129601278a7e8049e06ea012784898049e06ee012780908049e006a0127803a8049e024e0141837e80506255a06b28093c537c022d012180038048625821528808bc001c022f11f5008bc16ac022f12c3008bc00d41e0101098370804260c1201098393804260b66010981198042629be010983da8042619760109801a8042606ea11c48058c252c016311730058c2fdc016309410058c24f4016309390058c111c016303f50058c32f4016303e50058c4e440163040f0058c08cc016307b50058c4e7c016301670058c002c01630cbb0058c37b4016303750058c01d41c39003f8a7e800fe067a003f8009800fe073a003f81cd800fe057e003f864b800fe2a46003f8665800fe01fe003f807e800fe0202003f8006800fe10fa003f8436800fe1faa003f847b800fe007e00b18155802c6055a00b1814e802c6052600b1814c802c6226600b18ad6802c6192a00b1865d802c606de00b1816a802c605ae00b181ba802c61b7e00b186d9802c61b7a00b181b0802c610b600b181ad802c629ba00b1808b802c6015e00b180588042602120121829f804860a9601218ae1804860a5a01218a8b8048618160121804584722021307f30084c07bc021301090090c0484024f07d30093c246c024f00f30093c5344024f05230093c06340a510121829b80486031a05468058c0f34016303c30058c0f240163018d0058402be24fe00af8497802be126600af849b802be127600af849f802be129600af82b8802be0aca00af8945802ba022f07dd008bc045c024301210093c001c024f012700a0c570c02830e2300a0c00d402830f0100a0c546c0b61012780038049e0fe6012783ee8049e03de0127848d8049e01d6012780768049e01e601278ae08049e1e0201278a688164a024307f30090c1f7402430cbd0090c0484024f00ed0093c01d4024f00e90093c07bc024f041b0093c4724081901218015804861f5e0121870280486001603d8808bc045c024300070090c0484024f0127039940486000e01218a8c8048602420141801a805060f6a01418ae08170a024f06e10093c1c9c024f001907e94045e1296011788b98045e17ee011784a08045e127a0117849c8045e083a0117865e8045e07ca011789c88045e0876011782148045e0056011789cf8045e2af60117801c84f7a007f14fd001fc0cf4007f0013001fc0e74007f039b001fc0afc007f0c97001fc548c007f0ccb001fc0e5c007f00ff001fc03f4007f0101001fc0034007f086d001fc3f54007f0909001fc23dc007f008d001fc0414007f0125001fc01bc007f1501001fc299c007f0389001fc00fc022f00af008bc02c4022f00f9008bc0424022f04f9008bc14fc022f054b008bc14b4022f1261008bc158c022f1151008bc021c2585010983f98042603de010980598042601d2010987db804260fa60524807cc21f401f3026d007cc212401f312eb007cc4bfc01f308c10459402ce027a00b380d4802ce222600b382ca802ce262e00b3800c802ce02d613588058c1fcc0163108f0058c0f34016303c30058c32f4016303c90058c0e840163096b0058c07bc016307d30058c04cc0163157b0058c03a4016300f70058c06a40163144b0058c390401630e2b0058c0f040163035d0058c0e0c1e45) (ReplayFast.packedGroup 3 0x2f00a0c0fcc028303e900a0c063407dd00b18058805062a560626805ac53f4016b033d005ac004c016b039d005ac0e6c016b02bf005ac325c016b1523005ac332c016b0397005ac0404016b000d005ac21b4016b0fd5005ac2424016b08f7005ac0234016b0105005ac0494016b006f005ac5404016b0a67005ac0e24016b00f9005ac02d40283014100bbc05dc0343018700d0c14fc0343054b00d0c14b40343126100d0c158c0343000900d0c01a4034311af00d0c04d429c50187809e8061e03de018780c380686033e01a1807b80686035201a1888980686158e01a184ea8068626a611ae80cfc07bc033f07f300cfc3edc033f00e900cfc1f4c0a49018780f78061e027a018789418061e0a46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15ad0017c44cc005f02990017c0a7c005f029d0017c00fc005f15230017c23dc005f036d0017c1f74005f00b10017c00bc0283000700a0c050402ef1527031240506000e014183f9805060fba014180f7805061236014180768050601e6014187808050629a2057a8017c53f4005f033d0017c0e74005f039b0017c0afc005f0c970017c548c005f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39b0017c0afc005f0c970017c02d4005f02ad0017c3254005f02d50017c0aac005f02d70017c36f4005f085b0017c5374005f035b0017c36cc005f0cbb0017c0dd4005f) (ReplayFast.packedGroup 0 0x5f000d0017c21f4005f039d0017c004c005f14fd0017c0cf4005f))))))
def a12 : List (Nat × Nat) := [(23,0x7141fe0fc07c83c01c20cd060818009204101f00c0040019), (31,0x7141fe0fc07c83c01c20cd060818009204101f00c004001f), (87,0x7e03c019c0ae051027013009204802100f806402a012407c030010007c030004), (89,0x14107902b814409804001f40e206e032012408a030010007c030011), (90,0x7141fe0fc07c83c01c20cd06082f80c004902080f8060020), (124,0xf907903bc1c80cd064030415a0a90510260120084), (132,0x10007e03841bc0ce06683141820b605702700f806002480e006c0300100078032011), (139,0x1f80ae05102700f805802781240820300170080032011), (144,0x76a0e2846014409c02d016009204101b8080032011), (147,0xe283f01f20e106c833815c0a8051027012407c03881240820370180080032011), (171,0xf006702b815009c03e81c40dc064024811408203e0180080032011), (173,0x7142000f0070837819c0cd06082b814409c04902400e006002480e006002e0100078032011), (182,0x10007803841bc0ce06683141820b604e01c00c004901c00d806002f0100078032011), (183,0x10007803841bc0cd062830415c0a804e02400e006e030013c09204101f00dc06002f0100078032011), (195,0x78033816c0ae054028813009203e81c40dc049022810407c0300100060022004), (207,0x50016c0a804c01f40e204101f00c0040018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad849d802b600ea00ad81ba802b6022600ad808c802b625e600ad842e802b625fe00ad8129802b6049e00ad8459802b6070200ad8056806e607c201b981f9806e6089201b9821c806e6084e01b980af82dd2015b093f0056c02d4015b07dd0056c55b4015b00ad00dcc03a4037300ed00dcc06a4037301d100dcc236c0373081100dcc47bc0373144700dcc252c037315b504ba406c610da01b1819e806c610fa01b18133806c629b601b18899806c6073601b181ce806c601fe01b1807e806c6020201b187ea806c6121201b1847b806c629fa01b1866e806c6052a01b18007806c62a7a01b1848b806c6057201b18037806c6010a01b18979806c606ea01b18183806c6122601b18185806c606ee01b180c3806c600ea01b180d3806c6035601b1827c806c60ae201b18296806c624c201b182b1806c60fe201b18a22806c60fb601b18961806c601d600e880d5c069c0357127f00d5c24bc0357093300d5c24dc0357093b00d5c55cc0357013d00d5c06ac036301b100dcc159c0373052900dcc25d403730fb700dcc2fdc0373142100dcc06a4259d01b1809e806c6036201b98004806e61f6e01b98075806e629de01b98996830ea0363013d00d8c49fc0363092f00d8c24cc0363093700d8c24ec0363093f00d8c14c40363050100d8c143c0363135300d8c06240363015f00d8c006c0363158300d8c04ac2ad101ab809e806ae17d201ab84a5806ae0aee01ab8285806ae0aca01ab8297806ae246601ab8a77806ae031201ab80af806ae0036130c80d3c0f44034f03cd00d3c0f4c034f03c900d3c0f04034f03bd00d3c5114034f0fb700d3c0624034f012f0ab3401d60fba007580d0801d6000e0075803a8069e034a01a780d3806ae0fe601ab80ee806ae01d201ab8075806ae01da01ab8780806ae0b8201ab8ae08160a034f000700d3c1744034f063500d3c1e0c034f0f0100d3c00d42b8101a58003806960c6601a582e7806960f0201a5878080696006a15c0803ac001c00eb07dd003ac069400eb01a7003ac059c00eb14d7003ac1f3400eb07cf003ac534400eb007508e24069e034a01a780038069e0fba01a788418069e126601a7849b8069e127601a780d3806ae0fe601ab8074806ae01da01ab80d4806ae03a201ab8780806ae2b6a059280d3c001c034f05e900d3c1acc034f059900d3c5704034f0035078040696000e01a580f28069603de01a58aba806960ba601a583c2806961e0201a5801a857020343139100d0c02d40343092f00d0c24cc0343093700d0c24ec0343093f00d0c050403430a8300d0c05dc2449018787ea8061e1212018781ce8061e0736018781cf8061e11e6018784788061e058e02de80bbc02d402ef07dd00bbc48c402ef144900bbc0f8402ef040d00bbc077402ef000b00bbc03a402ef00ed078040506127e0141854180506244a014183ee805062b16014180748050601da014180d48050603a2014180a0805de02ce017780058535a0283040f00a0c56d4081100ad805a802b6059600ac805ac1fcc016b07f101f2402b60fba00ad8207802b6081200ad81ec802b60fe600ad8099802b60f6a00ad8074802b601da00ad80d4802b61cb60e2a8042c2124010b12eb0042c4bfc010b02530459401be10ba006f8429801be25fe006f8129801be1166006f8124801be063e027e8017c004c005f033d0017c0034005f086d0017c0e74005f039b0017c0afc005f0fd50017c2424005f08f70017c53f4005f03970017c325c005f0ccb0017c548c005f002f0037c0da400df00e70037c023400df01050037c049400df006f0042c5404010b0a670042c0e24010b00f90042c0214015b00ad005ac02c4016b00c5005ac152c016b0547005ac1494016b013d005ac0074016b09d5005ac066c147d00b18941802c60a7e00b18291802c609ee00b1829d802c6027a00b184ea802c6033612c28056c0f0c015b00c5065e40216073a008581cd80216057e00858a7e80216192e008581cb802161212008581b48021614ce008581c480216067a00858a808021610da008580828021601ca00858073802162a460085805880216016a00858042802b602b600ad8062805b2010b039d0042c0cf4010b039b0042c0afc010b14fd0042c325c010b15230042c21b4010b03690042c0414010b09090042c5404010b03970042c299c010b03890042c02c4010b00070042c039c010b013d0042c02b4010b00c50042c02140283019b00a0c050402ef0119071540216027a00858003802161c4600858a6f80216010a0177854381a5a0283003500a0c066c02830f0100a0c27540b2100ad81ce802b6067a00ad81cd802b6057e00ad8a7e802b6192e00ad8a91802b610da00ad81b4802b6020a00ad8484802b62a0200ad81cb802b614ce00ad81c4802b6016200ad809e802b601ce00ad805a802b6000e00ad8072802b6211600ad8498802b6028200ad8056805de046601778946805de0bae0177823d805de0f6a017784c0805de248a01778495805de12d201778961817d2015b00bd0056c04f4015b00070056c3254015b0cbb0056c0b74015b02cd0056c0dd4015b09130056c05dc015b09d50056c2a1c015b019d0056c02b41c09017782ef805de2a3e069080a0c17bc028305a100a0c1a3c0283023300a0c275402830cbb00a0c0674028303750780402d6018e00b58065802d60dba00b5836f802d60d1e00b58099802d62b8200b580cd82752016300e70058c32f4016300c50058c031c016303e90058c106c016304170058c1014016303db0058c08cc016301330058c002c016309d50058c32ec0163019d0058c0dd41e01003f8063800fe019606e08017c53f4005f033d0017c004c005f039d0017c0e6c005f02bf0017c325c005f15230017c332c005f01010017c0034005f003f0017c02d4005f02ab0017c0ab4005f029d0017c0a7c005f02990017c44cc005f15ad0017c3254005f02d50017c0b5c005f0db30017c00bc0163050b0058c140c016303bd0058c1424016305050058c0634030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x72700e2c170c038b0b7503a340706037e01c183ee80706034601c183f980706123601c1807580706035201c1861d807062b8201c18715807060312140480d1c06fc034707dd00d1c0704034701c500d1c072c0347018900d1c0b2c034709d500d1c1f34034701a30a684072e0c6e01cb82e98072e16ea075280e2c1cdc038b071700e2c0624038b07e70165407060d3601c18350807060bd201c185ba81662037f01e500dfc07bc037f157500dfc174c037f073700dfc2dd40ea500ad8436802b6067a00ad843e802b604ce00ad8a6d802b6226600ad8056832f20373039d00dcc0e6c037302bf00dcc3f540373090900dcc0e7c037302e500dcc32142b4500ad89c8802b6125e00ad8499802b6126e) (ReplayFast.packedGroup 2 0x68e20fe01a384a58068e22e601a380d180736210201cd8393807360c4e01cd83c2807360b8601cd83a38073620460b7480d1c068c039b01cb00e6c51bc039b058500e6c1854039b0c3b00e6c256c039b07f100e6c0104216101cb80af8072e14d601cb8a3084892038b037b00e2c564c038b))))
def a13 : List (Nat × Nat) := [(23,0x1c507f83f01f20f007083341820600248104060020), (31,0x3f016c0ae03e010407e01f), (55,0x1f20f5079039019a0be05e02e016e0b005782b4144036), (58,0x1fc0fc07903c019c0a8051027813809804902400c805802a012408a04101f00c0040019), (66,0x1f20f207203341900bc05802bc15a0a90510260120084), (86,0xfe07e03e41e40f0072038419c0cd064030416c0af05682a013809804902400c8054024811408203e0180080032010), (88,0xf006702b81500a204e026012408003701240820300170080030011), (90,0x1f809c048010407a010), (160,0x68707f03f01e40ce054026012007103201600a8049022810407c03c0180080032010), (187,0x73f07f03f01e40f0054027012007002c012408203e0180080032010), (195,0xe283c81bc0db068033c19a0c10578288124041), (208,0x1fc0fc07903c019c0a8051027013009204801900b0054024811408203e0180080032010), (209,0x3f81f80f2078035019c0ba05b02a014409e04e026012409004502100f807102a014009204502080f806002000c8044010004), (210,0x1f80f0067027813807c03801600920410180080032011), (211,0x3f81f80f006702a013c0980490240108049022810407c0300100060020004), (213,0xfe07e03c81e00ce054028813c098049024010807103201680a8049022810407c0360180080030004), (216,0x1c507f03f01f20f007083341820b705782b412404902080f8060020), (220,0xe283c81c20cf066830417c0b00578288124041), (223,0x3f81f80ba05b027813809804081c40bc04902080f8040019), (224,0x3f81f80f005d02d81500a204f027013009204802100e206802f014009e049022810407c0300100064022008), (226,0x1f80f2070837c1a80ce05d02d813c09c04c02480f804e02480f8040019), (229,0x36183f81f80f203e017c09e01f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a587698069613ba01a5878d806961bc601a5864a80696070601a581ba8069605e601a581948069606f601a5861e80696138e01a58430806961c1a01a5813b8069604ea01a586e380696068601a5802080696047601a5802280696034a023f8312808fe0b82023f83a2808fe0fe6023f8ae1808fe0f6a023f801c84332047700b5011dc10ec0477043d011dc105c04770423011dc10e4047701ef011dc062c047701b3074b40106187a004183ee80106036200418022801020363139100d8c02d40363092f00d8c24cc0363093700d8c24ec036301b1011dc0fcc04770449011dc111c047701dd0adf406c60fba01b18ab6806c601d201b18076806c6035201b180e8806c2046302ed0118c0824046313e70118c37640463083705fa4088e04da0223843e8088e10920223897f8088e06c2022388998088e067a022384368088e073a022381cd8088e057e022387ea8088e12120223847b8088e29fa022380078088e01f2022389758088e14e6022384598088e13fe022389768088e1186022386d98088e11a2022381a38088e05b60223816b8088e13ba02238111808c6073e0231864280b7a0447086d0111c3c6c044703830111c0cf4044702b90111c08cc0447039d0111c0e6c044702bf0111c3f540447153d0111c3b4c044707dd0111c03fc044700fd0111c23dc044714fd0111c088c04630ef30118c2184046303290118c381c0463037b0118c08c404770007011dc011404770041011dc189404770725011dc170404770b7503a2408c6197a023189c8808c6125e02318499808c6126e0231849d808c60462023b811d808fe07c2023f81f9808fe167e0426811dc02d4047707dd011dc06fc047700e9011dc03b4047701a9011dc07440361023181f7808c607be023185ba8108a04470f1b0111c0e0c044707dd0111c0e6c0447039d0111c03fc044700fd0111c0404044702bf0111c23dc044714fd0111c3374044702470111c3714044703430111c20bc044702790111c0e3c044703270111c381c0447037b0111c087c044700450111c0104044706250111c1e04044705c10111c1d14044715c30111c1fcc044707b50111c00e42199004183ee801062212004180208088e01d6022380438088e0446023183f9808c601d2023180ee808c60ba20231831a808c61ac607508111c1e5c0447070b0111c18cc044700190111c065c1c49004581bd80116027a0045870b8011601d6004580228088e010e022380cd8088e045e02238111808c60dfa02318ac9808c60f0a023180c5808c600320e248117c1fcc045f01ef048d4088e129602238111808be214a022f8945838aa044701e50111c55d4044705d30111c1d4c0447001b059d4087e2722021f805a8087e125e021f84998087e126e021f849d8087e043e022381f98088e08920223821c8088e088e022380ee856fa043f07dd010fc55b4043f00e9010fc03b4043f01a9010fc0744043f01b1010fc10ec043f043d010fc3cac084501b18ada806c611de041c8056c00bc015b00130056c0e6c015b039d0056c03fc015b01010056c0cf4015b000d0056c21f4015b086d0056c3f54015b09090056c23dc015b14fd0056c099c015b11330056c536c015b01b10056c02b4043f02ad010fc0a3c043f15ad010fc087c044702010111c0854044702230117c0bd4045f13d70117c4bcc045f0e4d0117c0b5c045f085d06de4088e040e022380d38088e0346022382848088e09f2022382b98088e24c2022382b18088e0aa60223800d8088e02be022389618088e008a0b3a8100c099c0403033d0100c21f40403086d0100c0804044702f50111c4f5c04470e4d0111c0b5c1b65021f8a7e8087e067a021f80098087e001a021f80178087e015a021f81568087e2b5a021f84368087e10fa021f81338087e29b6021f88998087e0736021f81ce8087e01fe021f807e8087e1faa021f84848087e11ee021f81a98087e0402021f81038087e042a021f803a8087e06ea021f89798087e1c9a021f842e8087e1b7a021f816d8087e05ae0de2810ac0cf4042b087d010ac21b4042b14dd010ac0be4042b020b010ac30e4042b085b010ac36f4042b12f3010ac0b54042b02f3010ac4e541929020781768081e04120b368100c0214040302ed0100c23d427cd00ad80d8802b610da00ad819e802b610fa00ad8133802b629b600ad8899802b6073600ad81ce802b601fe00ad807e802b6020200ad815f802b61faa00ad8484802b611ee00ad8a7e802b6001e00ad8a9e802b6122e00ad8042802b6037200ad805680806034e020180d18080609f2020182b8808062a2e02018930808060ac6020183f880806288a020189618080601d600e880d1c49fc0347092f00d1c24cc0347093700d1c24ec0347157300d1c04f4034701a30100c067c040300eb0100c04bc040301a90100c0744040301cd0100c159c040305290100c25d4040314b70100c2754040312c705fb40736027a01cd893f80736125e01cd849980736126e01cd849d80736127e01cd896a80736129a01cd80c48073613aa01cd8aab807360a1e135280d1c04f40347157300d1c15dc0347050b00d1c15940347052f00d1c0624034714ef00d1c066c13a900ad843e802b604ce00ad8899802b610da00ad819e802b6001e00ad848b802b6010a00ad8a9e802b629b600ad883f802b60fba00ad803a802b606ea00ad8089802b6023600ad808c802b625e600ad842e802b625fe00ad81b0802b604a600ad8127802b604a200ad8459802b611a200ad8125802b6015a01a380d180736039a020183f98080603f6020181008081e0f06020783928081e0e8a020780ee8081e03660e728100c073c0403015f0100c29ac040314490912407ee0fe601fb8303807ee0c6a01fb8309807ee03ba01fb80d9839ca039f15c100e7c006c039f00450ae2407360c6601cd8399807360b9e01cd83c0807360f6a153880d1c1f74034701a300e6c1fcc039b01ef00e6c246c039b00eb00e6c06a4039b0e2300e6c38ac039b034900e6c0e24121d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x247827c8091e0ae6024789888154a048b01350122c3df4048b11f70122c00742505023f8477808fe1c56023f82a1808fe030612888057c02bc0a15023181e9808c60786023181dd808c6077a023181e2808c600720a288111c09b40447087d0111c2124044712ff0111c090c046101a580068069604da01a5843e80696109201a5897f8069606c201a5889980696015a01a5801780696002601a581cd80696073a01a5807f8069601fa01a5808080696067a01a5843680696057e01a587ea80696121201a5847b8069629fa01a583ee80696044601a58156806962b5a01a581188069625d601a5853980696116601a584ff8069625da01a586d9806961e0601a5846880696068e01a5816d8069605ae) (ReplayFast.packedGroup 2 0x15f127f0057c24bc015f09330057c24dc015f093b0057c02bc046314450118c08c4047f0563011fc159c047f0505011fc14ec047f03c9011fc5484047f0975011fc0064047f1431011fc2adc288d0231893f808c6125e02318118808fe026a023f8122808fe0336023f811f8091e0a12))))
def a14 : List (Nat × Nat) := [(32,0xfe07e03c81e00e106f835019c0c805d02b814409c04902400d006402a013c09204502080f806002a0100064018008), (34,0x1fc0fc07903841be0d406703201740ae04f0270124071034019009204101f00e006002a0100044018008), (86,0x38a0fc07c83c01c20cd06082bc0c004902080f8060020), (87,0xfe07e03c81e00ce06402e815c0a204f027013009204802100d4068032015009204502080f806002a0100060018004), (209,0x1fc0fc07903c019c0b6054028813c09804901c40c8049022810407c0300100060022004), (210,0xe283f01f20f007083341820a904c018009204101f00c0040019), (216,0x3f81f80f2078033815c0a204f027012409003401900a804f024811408203e0180080032010), (230,0x2e014e08803f81e00ce054028813009204001f40e204f02481140820300100060022004), (231,0x3c01740b604e01c00bc04f024810407c030010007c032011), (253,0x7f03c01740b604f01f40e004101800a804001e), (256,0x3e41e40e407083341900c506082bc15a0a90510280124084), (259,0x1c20cd06402c015a0a80500260122084), (266,0x7c83c81e00e407083341900c506082c015a0a80500274124060), (271,0xfe07e03c81e00ce05d02b814409e04e024812007603401900bc054024811408203e0180080032010), (273,0xe106683141820ad0548288124091), (279,0xa001f40e204101f00e0040011), (285,0x7f03f01e00ce05d02b813809002f013808203e01c00c0040010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x247810a8091e187a024781488091e04620247814b8091e05aa024781668091e05ae024786de8091e1b7e0247842e8091e048a024784548091e1db20247876e8091e10720df0810ac0e6c042b039d010ac03f4042b0101010ac069c042b01ab0096c158c025b05730096c1424025b015f0096406ae073601ab81ce806ae020201ab80d3806ae01fe01ab807e806ae034601ab866e806aa025b05090096c13e4025b05730096c14fc025b12610096c15bc025b0197009640226047a02148020c53f4008308f70020c3f540083000d0020c004c008301a50020c0824008300ad0020c00bc0083033d0020c21f40083086d0020c0e740083039b0020c0afc008309090020c091c008302330020c0ab4008300410044c0e7c011302e50044c3214011302050044c22a4011300890125c213c0497085d0125c4bcc049709130125c0c24049702c70125c0454049701770125c311c049702490125c09740497025f06fd4092605160249845080a2202ef0ed900bbc3c9402ef0835076b4045605c20115845d80b7a01170cdd0045c0c7c0117027d0045c09fc0117083305ef40226115200898a7e80226073a008981cd80226057e008984368022610fa0089819e8022611ee008987ea8022604120089802080226190a0089817280226073e008983ee8022612120089897f8022606c200898124802261b7a008981678022605b2008984678022606ea008984898022604960089812a8022611a2008981628022622b200898170802260712008986da802261172008981a4802261062008986fc8022602ee0089842980226000e0089895b8022604a200898a358022612820089849e8022612720089849a80226126200898129802261c460089808a80226011600898044809661e020259870280966251a02598015816c2011307f30044c03b401130089012cc03a404b30e25012cc07740e19008b83858022e0e66008b835f8022e1712008b80458471a04a700350129c021c04a70f010129c38940b5102518003809460fba025181a980946027a025187118094601d60251801a80946045e02518780809460b6602518a8c8161204970ed90125c3b740497083907924092606c202498a7e80926073a024981cd80926057e024986428092605ca024981cf8092611ee024987ea8092604120249819e8092610da0249848480926068e024984f68092605b6024981688092622b60249816280926119e024981c4809261b6a0249845c80926117a024981708092606ea024986fc809260692024984188092610a6024981418092602ee02498003809261efa0249801a80926010e02498780809261c0a02498712809260afa024980158168202ef07dd00bbc4e4402ef00b500bbc24bc02ef093300bbc24dc02ef093b00bbc24fc02ef0a8300bbc489402ef01770124c55b4049302cb0124c03a4049304050124c03dc1c49020581ce8081607360205815f80816190a02058172808161faa020584848081611ee020584598081613fe0205816480816008a020584278081610ba02058979808161226020581848081626d6020586fd8081611820205845f80816040a02498792809261dae0249862380a22008b02c90022c4bfc008b0dbd0022c230422b5004181a9801060736004181ce8010601fe0041807e80106057e004187ea8010612120041847b8010629fa0041803a8010606ea004189798010610ba004184298010625fe004181b08010600820045845480116008a024986de80926070e0249816a8092605b202498703809260392024981248092e188e024b812a8092e1dca024b81438092e113a0ed48124c0dec049303530124c01d4049301190124c044c049307dd0124c087c0493023b0124c0714049301bf0124c1c94049306250124c170404930b7503a2406fe0fba01bf81a9806fe037e0249811780926035208da810fc0d4c043f0075010fc0464043f011b010fc044c043f01b1010fc0704043f01cf010fc07ec0c6501c9866e80726063e01c9813f80726116e0df48022c0e74008b02050022c0b6c008b02d70022c3b74008b0e070022c311c008b0ee50022c0a1c008b089d076a4010612120041847b80106073600418a7e80106073a0041807e8010601fe004181a98010600ea004181ba8010625e60041842e8010625fe004181b08010602320041808d801060226004183ee80106057e004186e08010613fe00418973801061bea004186de80106071e004181a38010605b60041816b801061c0e004181bd8010600820045810f80116008a01c9870b807260f0601c983c0807260e8a01c980e48092603ba024980d982372048f03530123c53f4048f08f70123c3f54048f000d0123c004c048f01a50123c0824048f00ad0123c00bc048f039b0123c0e74048f00ff0123c03f4048f033d0123c21f4048f086d0123c0afc048f09090123c56b4048f02b90123c08fc048f03750123c0bcc048f09130123c01d4048f13930123c0bec048f02910123c08c4048f02970123c0b54048f02cd0123c0b5c048f0dbd0123c36fc048f085d0123c0914048f08a90123c3b64048f0edd0123c20e41be1024586e0809161dbe0df8811fc4bcc047f0e4d011fc2174047f0dbd011fc0b6c047f02d706f140826067a020984368082605da02098104808fe04e2023f8121808fe27b20b3680d2c004c034b033d00d2c0034034b086d00d2c53f4034b039d00d2c0694047f02f5011fc0904047f13d7011fc3934047f02d706d940696073a01a5800680696002601a5813680696226601a581118069610fa01a584248069625fe01a581b080696015a01a5801780696073601a5807f8069601fa01a580808069610da01a5815f806961faa01a584848069611ee01a58a7e80696034a023f807c808fe25d6023f8539808fe1166023f84ff808fe070a023f8976808fe1186023f86d9808fe1e06023f8468808fe068e023f816b808fe13ba023f878d808fe0706023f8118808fe015e023f81cf808fe190a02de8118c0cf404630c3d0118c08cc1929) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x24b849e8092e17ee09408123c0e74048f14fd0123c23dc048f09090123c0034048f00130123c0694048f00890123c0104048f0fd50123c0824048f00ad0123c00bc048f039b0123c03fc048f00fd0123c0404048f033d0123c21b4048f02bf0123c091c049702330125c0904049702ad0125c069c049702150125c04b4049703770125c068c049708930125c244c049703210125c4bcc04970df50125c214c049701c906e04091e073a02478a7e8091e11ee024784848091e001a024780098091e034a024780448091e0082024787ea8091e0412024780568091e005e0247819e8091e10fa024784368091e07360247815f8091e05720247811f8091e05e60247817a8091e1226024789c98091e06ee) (ReplayFast.packedGroup 2 0x4bb1573012ec04f404bb1113012ec067c04bb0541012ec14bc04bb054d012ec01a4150d0259897f80966109e02488128c212c0115024b88478092e07a2024b81e68092e07a6024b89d18092e0786024b81e78092e0742024b81e08092e12d6024b84988092e0316024b84aa8092e1f6e024b849a8092e01ee024b849c8092e241a))))
def a15 : List (Nat × Nat) := [(32,0x1c507e03e41e00e106683041600a204e018009204101f00c0040019), (34,0x7603ac1bc0d006783341780b005702b41480a2049024010804e), (68,0x3e41e40f0072038419a0c806283041600ad0540274124060), (69,0x38a0f9073835817c0b805b82c813c098), (138,0x39c1bc0d0067832811c04e), (150,0xfe07903c019c0ae0510278138098049024010807002a012407c0300100060022004), (187,0x3f81f80ea070836c19e0cd05d027813808f), (210,0x38a0fc07c83c01c20cd06082a40c004902080f8060020), (213,0x1c507f03f01e40f006702a014409e04c0248120084038816809204101f00c0040018), (223,0x3f81f80ba05b027813807d03881b00d005e028012408203e0180080032011), (228,0x1c508003e41ce0d805f02e016e0b2), (258,0x7142000f907903c01cc0e1067833417c0bc05c02c015c0ad054028814209e04e024812004e), (260,0x3e41e40e106683201820ad0540248122084), (266,0x38a0fe07e03c81e00ce05702a014409e04e0260124090042016809204101f00c0040018), (271,0x3f81f80f207803381740b605702a014409e04e024812008403201780a804f024811408203e01800a8040019), (280,0x1f20f207083501a00cd060827c124060), (287,0x4001f20f007203841b00cd06403141780b805802b41500a0), (290,0x8003f81f20f407803981c80d606402e016c0a8), (291,0xe283f01f20f0070833819a0c105802880c004902080f8060020), (292,0x36c17c0bc05d82c815403a), (293,0x3f81f80f207802b81500a204c024812006402080f806002000c004001c004), (296,0x38a0f9073835817c0bb05c02dc13c098), (297,0x2220f005702700e006e02c010407c030015006401c008), (300,0xdb06682f81780bb05802b415403a), (302,0x1fc0fc07802d815c0a804c01c40dc049022810407c030010006002200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x127893f8049e125e01278093804b61f6e012d8298804b60a1e012d827a804b60312012d89a9804b62b0e012d80cd84b0a024f00eb0093c04bc024f01a900e64046e211e011b81e48046e0496011b81e18046e0742011b84b5829fa00ff039b003fc0e7400ff00ff003fc03f400ff0101003fc0afc00ff0fd5003fc242400ff08f7003fc53f400ff007f008dc4bcc0237085f008dc214c02370109008dc069c02370215008dc04b402370377008dc068c02370893008dc072402370321008dc37041be9010986e98042619a6010984178372200ff14fd003fc0bd400ff0913003fc0ddc042900758a7e801d6067a00758009801d6008200758159801d62b5a00758155801d611ee007587ea801d6001a007580d2801d6041200758056801d6005e007581cd801d6073a0075807f801d601fa0075815f801d606a6007583ee801d600ea007f861e801fe1976007f81ba801fe0342007f8003801fe00fe010980848046e0f06011b83c08046e0b82011b80ee8046e0fe6011b87808046e01da00e88084c3f54021314fd0084c0cf40213039d0084c0e6c021302bf0084c30f402130cbb0084c244c021302310084c0dbc021303750084c001c021301130084c0894021308d10084c0d64021307dd0084c56b40213011b0084c388c021303490084c373c021303510084c086402130e050084c0424024f00ed01174046e0fba011b80758046e006a011b81178046e1e0205c28089c235c02270dcd0089c0d44022703490089c3814022700350711401fe29fa007f8009801fe067a007f81ce801fe0082007f8159801fe0736007f815f801fe00ea007f861e801fe1976007f8489801fe06ee007f807e801fe01fe007f8017801fe11ee007f87ea801fe001a007f80d2801fe0412007f81a9801fe2b5a007f81ba801fe0342007f8118801fe05ae007f8166801fe05aa007f81b7801fe06b2007f83ee801fe0556007f8056801fe10fa007f8484801fe00fe011384508044e044a011384688044e0226011b81b08046e1b76011b84278046e022e011b84598046e0236012780938051e02b601478a6f8051e02da0147801a8051e0242014780b78051e032e094c8093c0104024f02ab0093c01d4024f0fd50093c004c024f14fd0093c0cf4024f039d0093c0acc024f039b0093c0afc024f0c3d0093c32ec024f09130093c0dd4024f00fd0093c03fc024f002f0093c23dc024f000d0093c0694024f02090093c0d4c024f15ad0093c0684024f007f0093c0894024f08d10093c08c4024f02d70093c0b54024f087d0093c02b4024f03590093c0dbc024f01130093c0d84024f0dbb0093c213c024f09090093c0b34024f08a10093c045c024f08b30093c046c024f01090093c055c024f01890093c0604295d010983ee80426067a010981ce80426024e0108808dc0864256d011784548045e1c160dfc8089c001c022707dd0089c0e6c0227039d0089c03fc022701010089c044c022f015b008bc537c022f001d008bc00d4022f0253008bc3c04022f019702e84044e02260117800e8045e23fe0117808b8046e23f6011b80c48055a022700070089c1f74022711930089c3f4c022700eb0089c08bc022d007f8003801fe11ae007f86e6801fe06a2007f81a4801fe1c0a007f801a8464a00eb07dd003ac0d4c00eb14fd003ac0cf400eb0013003ac010400eb02b3003ac56b400eb02ab003ac23dc00eb0fd5003ac003400eb01a5003ac082400eb00ad003ac00bc00eb039b003ac0e7400eb00ff003ac03f400eb087d003ac21b400eb02bf003ac242400eb0075003fc0dd400ff0113003fc046c00ff0119003fc051c00ff0cbb003fc4bcc00ff037b003fc214c00ff007f00d8c06c4037f08a900dfc0e04037f01c900dfc091c037f025d00dfc08ec037f01c500dfc06fc0383062500e0c1704038306fb00e0c1c94038307b509fe406fe02ae01bf80df80706102201c18a2380706295e01c180c5840320363108100d8c4bcc0363085d00d8c0dec03630e4d00d8c22cc03630dc100d8c37d40363118b00d8c0e3c0363089900d8c0b5c0363107300d8c25e403630dbb00d8c25d40363094300d8c095c0363093b00d8c45cc0363107b00d8c252c0363094d00d8c1f9c03630f2b00d8c0774036301d10074401fe1212007f847b801fe0736007f8a7e801fe073a007f807e801fe01fe007f81a9801fe00ea007f81ba801fe25e6007f8429801fe06f6007f808c801fe0236007f8089801fe1faa007f80d8801fe03aa007f8454801fe0702007f80e4801fe048e007f812e801fe043e007f80e0801fe039e007f8309801fe28b6007f803f817e204bb0c47012ec0a2404bb0287012ec09541dc90247844e83b5203ab039b00eac53f403ab039d00eac03f403ab00ff00eac0d4c03ab007500eac046403ab01b100eac0dec03ab014700eac044c03ab037500eac1f7403ab02bf00eac41fc03ab090900eac23dc03ab036d00eac22cc03ab0dc100eac0e1403ab0df500eac0e3c03ab089900eac25dc03ab079b00eac489403ab01d50123c5124048f12310123c0774048f07f30123c03a4048f15bf0123c03ac2a2501d580ea8091e031214ae80eac562c03ab015700eac38ac03ab146100eac07541c6900418a7e8010611ee004187ea80106001a0041800980106034a0041810480106015a0041801780106067a0041843e8010610da004181ce8010607360041815f801061212004180448010600820247812380976073e025d8172809761cc2025d8642809762b5a025d811880976055a025d81028097604ba025f89798097e1c0e025f842e8097e05b2025f816d836f204bb08a9012ec53f404bb039d012ec0e6c04bb02bf012ec321404bb02e5012ec03fc04bb0101012ec3f5404bb02f3012ec244c04bb02c7012ec045404bb0349012ec05dc04bb0c47012ec092c04bb0251012ec096404bb0361012ec20dc04bb08d1012ec456404bb0389012ec097404bf04f9012fc15c404bf053f012fc545c04bf07f1012fc511404bf0b89012fc03dc01d1) (ReplayFast.packedGroup 3 0x13003ac010400eb02b3003ac56b400eb02ab003ac23dc00eb0fd5003ac003400eb01a5003ac082400eb00ad003ac00bc00eb039b003ac0e7400eb00ff003ac03f400eb0101003ac21b400eb02bf003ac01d400ff007f008dc30f402370231008dc332c0237036f008dc046c024f01270096c158c025b05670096c1594025b05290096c14ec025b15730096c059c025b0fb70096c062c025b01a907154049e024e012d827c804b60ae2012d8296804b62a2a012d83f8804b6288a012d83ed804b601d600e88093c49fc024f092f0093c24cc024f09370093c24ec024f093f0093c55cc024f01270096c252c025b05410096c13ec025b052f0096c4a2c025b001d0096c1fc4025b07db0096c444c01d1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b0093c001c024f11c50093c03b4024f00350093c388c024f0e170093c1e9c024f095b0093c049c025b15c30096c0064025b022f08fa4049e28de012781178498a02371391008dc24bc02370933008dc24dc0237093b008dc01fc02370141008dc0fcc02370449008dc106c02370a29021c401fe0fce007f83f9810a200eb14fd003ac0cf400eb) (ReplayFast.packedGroup 0 0x8dc1f740237))))
def a16 : List (Nat × Nat) := [(32,0x7141f80f9078038419a0c105802880c004902080f8060020), (58,0x7141f80f9078038419a0c105102700c004902080f8060020), (63,0x1f80ba048010407a010), (132,0xd806402e01500a004c8250120084), (137,0x6f02f814009f04d01600a00300100064022008), (139,0xfe07d03c01d80eb067032815c0aa), (141,0x1fc0fc07903c019c0ba05702a014409e04c024812008a04201900b0054028012408a04101f00c005402000d0064028004), (291,0xfe07e03ec1d40df), (302,0x38a0fa06f82f81780bb05902b413c09c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35905b9414ae07220b7a8294c1fb41771052581a982eda0a4707b505a74147e0fee0b008285c0d2c160d050783dd82c0a0a0b03950565413ee06be0aea827cc1fcc168504f781be82c6209eb07df0598413c6102a0a748277c023c155504ed80a482a2a09cf0359053e4139606960a52806fc037c144904e381a982b5a09c3035305344137e06be0a4c826ec0d7c146904db81af82c5a09b3035f052b4132606960a3c8263c0d7c154904bf8456827ba097b0363050c412ee06c60a06825cc0d8c140504b781ac84002096b07ed04e6412ce0fea0a1a8258c20f4142904af83f68288a006700330509412b6071a09c48255c1ecc137d04a981ad826f2094b07b304d54128e06b609a88250c0d3c134d049b81c68270a093307b304d941256069e09ae8249c0d4c123d048f809c83a4a091b01ed0748408b6045a0e8c8244c1fb41d150487842e83a22090b005d0743411f60fde0e84823dc0e541d05047581b183a0208e70357073f411be072e0e7c8234c21941cf504638432839e208c30359073b4117e072a0e74822ac1f9c1ce5045383f0839c2089f036b073741136168e0da28225c0e5c1b590449843183632088f00ab07674110e10fa0d6c8220c20f419a9043f81af8356a087b03970699410ee06fa0d50821cc0d4c19ed042f81a583502085300df06704109e06960d6081c7c0e3c1a190425802c833a208470363084e4107606fa0c9e820cc1fb419c9041183f68354a081f0397068f4034e01a60d1a8206c0e5c1a09040b83e38357a0813039106554100e072e0d3a8200c5084213503ff81b2834ba07eb0097069440fce10ae0c3681f8c1fe418f103ef81be8315a07d307e1063e40f9606be0c1e81f1c0d44189903e181ac8323a07bf035f062540f6606ae0c1681eac0d6418b503d181ac8308a079f07d705de40f3607220baa81e5c037c16dd03c980ed82dda078b07ed05c640f060fda0bac81ddc0d7c172503b9846a82e02076f039705c740ed60fb20bae81d9c1f5c1781026f813782f6a075f07d505e1405ee02f60bb481d6c0d2c173103a781ab82e42074b035905a540e8e01be0b6681d0c0df4177d039981b282e22070f036305f340dee06ae0b1e81bcc1ebc159d034181a983522015300a9058940cc606ca0ac48195c0d641675032781b182ca2064b0365057f40c8e06ca0ac28190c1fe41681031d81a982bc2061f030f057740c6e01560a868185c1fdc1575030981ab8296a060f0365051640bf60f720a46817dc1ee4147102f9804a82c3205ef0907056640b9e06ca0aac8170c07a4153102df80ec82aca05bb034b051f40b46114e0ab08167c219413f102c980f782722058b038b04ea40ad606c60a0e8158c0df4139502af81ac827ca0553039104e840a6e10de09208149c01841245029183f7839b2051b01e3073540a2e03da0e688143c0d2c1221028381be8399a04fb038b0732409e610d20da8813bc0d5c1af9026b843f835ba04d3035906cb4098606960d9e812fc0e54223d023b8436835aa044b035906bb408860fc60d98810fc21b41ae9021d81ac834220433037d065d408560faa0d188105c02641a4d01d581af833c2039f07e906884073604ca0c9a80e2c1fb419f101c183f483492037f03970681406c606ca0d2280d5c0e2c1a3901a783fb833ea034b07ed06854068e06c60d4c80d0c1f9419dd018183ec8338a02df008f0873405b606ae121c80abc0e5c203d012380918055e0e920157805f81bfa024700cd0091c030c0dcd00ff807f804462afa01118067804460196041e807fc046c01ff039b007fc0e7401ff00ff0088c040402230fd50088c23dc0223036d0088c04d4022301270088c0dd4022301190088c044402470cbb0091c0dec024701410091c44e40247092f0091c24cc024709370091c24ec0247093f0091c051c0247094d0091c18d4024715790091c50140247128b0091c560c02450147809a8051e000e014780668051e2116014782fc8051e0bae014782be8051e08f6014784988051e0312014783da8051e1302014789228051e1256014784b484ad20283013500a0c033c028300cb00a0c57040283094d00a0c1c3c0283070d00a0c066c028312d508524049e026a012780038049e024e0141889c805062aee01418a9380506125e0141849980506126e0141849d80506127e014180a08051e129a014782fe8051e25aa014780cd8537a0283013500a0c001c028300cd00a0c0624028305df00a0c15f4028309d500a0c06741e01012780038049e019e012780658049e2b82012782d68049e006a0f00808dc046c024f00cd0093c032c0c5100ad8436802b6067a00ad81b4802b6001e00ad8072802b610fa00ad811e802b629ba00ad817c802b624d200ad8105802b62a7a00ad861c802b6173a00ad8ad6802b6069e00ad8133802b625e600ad81ba802b605e600ad8489802b627da00ad89ca802b6043a00ad8110802b6192a00ad81b7802b6024e00ad805680506025e0141828680506019a05028097c033c025f00cb02a1404b60ace012d806781412024f157d0093c033c024f00c10215402b6000e00ad88e2802b6006a00ad8711802b61c2e00ad83d3802b612b600ad80568049e0236012780668049e01961404808dc17d4023700cf037f402b62b8200ad8a6f802b62af200ad8061817c200eb002f003ac004c00eb000d003ac3f5400eb08f7003ac53f400eb01a5003ac082400eb1137003ac53f400eb08f7003ac3f5400eb000d003ac004c00eb01a5003ac082400eb00ad003ac00bc00eb039b003ac0e7400eb00ff003ac03f400eb0101003ac0cf400eb087d003ac21b400eb0909003ac010400eb02b3003ac56b400eb0075008dc5374023702f9008dc49a40237020b008dc30e402370b9d008dc216c0237034f008dc4bcc02370355008dc0dd4023702f3008dc244c023713ed008dc4e5402370377008dc087402370221008dc32540237036f008dc0b5402370dbb008dc0d840237011b0093c06ac024f05090093c15cc024f053f0093c28a40ac5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xeae82d8c0e541d5905ab81ac83aaa0b53035f07544169e06960ea682d0c0d7c1d49059b83f183a8a0677033b075041666072a0e9e82cbc0e5c1d390593804d83a6a0b23037d074c4024601220e9482c7c21c41ae5058581c88366a0b0707e106c5416060fd20d0682bec0df41929057b83f1834c20aeb07d5069a415c60fea0d4482b7c0d941a8d0315818a832820adb036d05f6415a606ae0c2c82b2c0d6418d9056384458317a035b01ad063741586012e0c0c82abc0d2c1885055381ac831120a9b0363061a4152e00b20bf082a4c0e5417f9054780eb82daa0a8707ed05d44150603de0bba829ec0d5c16a10235811a82dc20a6f034b05c5414d60fda0be08299c0e5c1795052f81be82da20a5b) (ReplayFast.packedGroup 2 0x17a606b20a2882f3c0d64148905e581a5827aa0bbf0363050f4175e06c60a1682e9c1fd413f505d183e8828120b9f035904f84173606c60a0082e5c0d2c13f905c981b28249a0b8b07f704924170e06fe099a82e0c0dc4132105bb819f826320b6b03530758416ce0fa6))))
def a17 : List (Nat × Nat) := [(25,0x17e05b81fc0f406e01b807c036017), (58,0x1c507e03e41e00e106683040c004902080f8060020), (72,0x15808002080ec07002f016809004000c), (84,0xb803c00f2071036013c082029), (86,0x1fc0f907903c01c80e106683201820ad054028813a092042018009204101f80c0040004), (105,0xbf02000fe07d03380ec06e02f), (111,0x17e05b82000fe07a01b807c02e00f), (127,0x38a10007f03f01e40f0070833819a0ae054028814009e04e0248120080030012408203f01c00c0040019), (136,0x3f815c09e048010407e010), (141,0x3f819c0ae04f013808203f), (145,0x3f819c0ba057013808203f), (147,0x7141fc0fc07903c015c0a8051027813809204802000b004f026012408203f0180080032011), (150,0x7f033813c098027010407e018), (151,0x3f815c09802080fc03e018), (160,0xfe07e03c019c0c805702000d004f024810407e030010007c032011), (163,0x3c015c0a204f027012408003f813c09204502080fc0700300100078032011), (171,0x1fc0fa07603080ec03e01d), (182,0x7101e60dc05c028013a099), (183,0x1b80d803b01b80bc05a029), (189,0xe2050410007d03280f006002d), (192,0x5e010007f03c81d00d0037), (208,0x5e010007d03c815c06e019), (209,0x4b00fa06501e00c005a02a), (210,0x5f010007d03a01ac07602d), (211,0x5f010007d03c81ac07602d), (213,0x3c41dc0ec074032415e091), (214,0x8003c81b80ce05702780bc052019), (216,0x3c41dc0be05d82bc15a0a6), (223,0x3fc1f20f6077038419e0be), (224,0x4b00e206b01d80c005a024), (226,0x4b00fa06b01d80c005a024), (230,0x3b01d60af05682a4110087), (231,0x4b0076030016809002200b), (234,0x4a00700300148098022005), (261,0x71025c07103580f805e029), (266,0x5e010007d03c819c06e029), (268,0x4001c20de06c033418a0a0), (270,0x47807c02000f805801a00b), (271,0x3e41c20c105f02f013e040), (272,0x4a00f204901800a4048008), (274,0x7101fc0e0060827c126091), (278,0xf306f02f81760a704f826412c091), (282,0x5540e203cc17c09d04c8244014006), (285,0x3e41c20c105f02ec13a040), (303,0x5f010007f03e81d009a03b), (304,0x4400a002d010004401c008), (308,0x4780bc03b010007c02c00e), (309,0x30417c0b80578274122040), (311,0x7903c41da0b805682a414c0a2), (315,0x4700c205b01d808003a014), (316,0x3a01920c10548290122028), (318,0x7e83e41e20d00678314160093), (321,0x8003fc1e20e106e028013e093), (323,0x88014004001d0088038016008), (325,0x3e81d00e206102f0134078020), (326,0x3f81d80e206102c013c07c020), (328,0xa002000e204101b80b404001f), (329,0x4001840b004d01e0074028011), (333,0x7983a41b00bc0548280132094), (340,0xbc02000fa0790388160092038), (343,0x8f01fc09e03e017808003e01a), (344,0xb002000fe06102c013c092020), (346,0x1e00c005a02a0100074034005), (354,0xb802000e206e0280124082029), (356,0xb803c00fa071034014008202d), (359,0x7402dc1600a90500264110037), (360,0x7283341920b8054827412408a), (366,0x88013c092030014808002200e), (367,0xe201fc0fa07101f00c005e02d), (368,0x3e81e40e206e0280124060019), (371,0x9701b806e03001780a403e00e), (379,0x72038015006a03301900c0028), (380,0x4001e40e206e03280ec05e02d), (381,0x3901a80cc0290128048014006), (382,0x3901a80cc02d0128048014006), (387,0x9701c40d603e01d80c005e00e), (388,0x4001f40e805b01d808003a014), (389,0xbf82000fa07a03600c005a02a), (391,0x7b03b81ce0cf06482dc152066), (394,0x10007f83c41d60de0680304142041), (397,0x5402000e206e02480a404c011), (398,0x7403601700a9053026412c088), (400,0x4001f40c205e028007403200c), (401,0xe2027006002f016807c03a011), (402,0xe2038010007103000c005e01f), (403,0xa081f40c204d02080c005a00c), (405,0x8f017807c03b010007c03a00e), (408,0xe205040f6030017808003e00e), (413,0x1fa0f907883b81ca0e105d82e00f8078), (416,0xbf82000f207603080dc03e019), (444,0x3901680ac02200c8054014006), (445,0x8e01840aa03b010007c03a014), (451,0x9601b008203c01780b404800c), (455,0x3f01e00ee06f03501900ac022), (460,0x9701b808203e01780a802200e), (464,0xb002000fa06102f016004001d), (465,0x4001fc0f405701b808003e01a), (466,0x8f0178082037010007c03200e), (467,0x8e016c09a02000e8068028011), (470,0x8801c40c203000f804401c00c), (471,0x3e81c40d003b01b80bc05a029), (473,0x8c02600b005701b8080032014), (474,0xbc03e010007d03c81840ae037), (475,0xbf01fc0f2071037017807c037), (476,0xa002ec10004101f00ec070011), (477,0x7982f81700b705802a4148087), (480,0xbe03f010007d03a01840b603b), (482,0xbe03f010007d03601840b603b), (484,0x3f81f40e206102f0134076020), (485,0xbf03f810007f03d015c06e01f), (486,0xbc02000fa07902c015c070037), (487,0x8c02600b0037010007c032014), (488,0x8f018409e03e010007c02c011), (490,0x8f01780b604101d807c02c00e), (492,0x8e017008203b010007c03a019), (495,0x7c83d41520a60500264110018), (496,0x8f015c09e03e010007c03200e), (497,0x1b008803601800b803c00c004), (498,0xa481a00b00300148080032008), (500,0x9402a00ce04901800a4048019), (503,0xb001f40e206102c014004001d), (504,0x8e02700fa04d016808003a014), (505,0x8003f41b80cc064031412a07c), (506,0xe204b80d603e01780a403e011), (511,0x9700f8076030017809802200b), (512,0x35883500fe07b03c81dc0c8054), (513,0xbf02000fe07a03380f806e02f), (516,0xbc02000f20740388184092038), (517,0x8c02600b00310148094040019), (518,0xbf02000fe07d03b01b807c03b), (519,0xbf02000fe07603701ac07c03b), (520,0x4001f40e805b01f00ec05401d), (524,0xbe03f010007f03e81d00d803b), (526,0xe284041f20e106f037019a0a0), (529,0x2fc03b01780ad0460104062011), (530,0xb002000fe06102c012403e011), (531,0x88014006202d010004401c008), (532,0x8f02780fe05701b808003e01a), (535,0x8801c40c2030010004401c008), (540,0x8c01600ae0370148080032011), (541,0xb002000fa06102b808003a017), (542,0xbf02000fe07603681ac07c03b), (543,0x4001f40f206701b80c0052024), (544,0x79037c1a80b8050026c132094), (545,0x7e83e41d40c105f02dc15a093), (547,0x388124070029012008002200c), (548,0xe283fc1d00e705f02dc1600a9), (549,0xbf02000fe07d035817809e03e), (550,0x6a033c1820be04f8258124091), (551,0xd8068032418c0b9054828012208e), (553,0x12f05401600600290130080032008), (554,0xba04001e808203b01b80c0054020), (559,0x12f04001f40f406c01e00c005a02a), (560,0xba01e00ec06402f010007c02c00b), (561,0xe806c02dc1600a904c822006e028), (564,0xe806c02dc1520a004c822006e028), (567,0x10007f83e81dc0d406782f816e092), (569,0xec06e02ec1600ad04e823007602c), (570,0x10107603701820bb056827411803b), (573,0x16104001f40f405c01e008003a01a), (574,0x8002080f807002d00e8068028011), (578,0xc004c010407c03000e806402c008), (579,0x10007e83e81cc0be05d82bc14a093), (580,0x8003f81f40e8071036013c07601f), (582,0xfc03e81d00e206e0308134078030), (583,0xf003e81c40dc068030817809a020), (585,0x1180308124070037010007c032014), (586,0x7202d01580a801c00c0054024004), (588,0xb203901680ac05401d00d8066022), (589,0x7c03c01d40e406402d01580a8012), (592,0x540110070030015009002800c004), (593,0x6401600a004a022009002800c004), (594,0xb203900e806c033011002800c004), (596,0x7203501980c802c0140094044004), (597,0xb203901a80cc06401d00d8066022), (598,0x7c03c01d40e406a03301900a8022), (599,0x17c09602000fa07a03880ec05e02d), (600,0x1c407f83c81be0d405f02e014c09b), (601,0x13b05600c005a02a010007403400c), (602,0x13a03f81f407c03b01780b403e01d), (603,0x7f03e813c07602f016808003e01d), (604,0x12f01e00c005a02a010007403400c), (605,0x17901e00c005a02a010007403400c), (606,0x17f01e00c005a02a010007403400c), (607,0xf2077839c1c80b805802ac1520a4), (611,0x1c40be81a00700300148080032008), (612,0x5001e00c004001d00d004401c005), (620,0x6801e00e006002d01500a404c00c), (621,0xbb04001fc0f207101d80dc05e029), (622,0xf804001e40ec06501c00c0052026), (623,0x7d03881a007603801780b4052026), (624,0x8003c81d00a20490228080032014), (625,0xa801c00c0052026010006402c005), (626,0xd006682c01440a004c824812208e), (627,0xe006682f81700ae04e018008001f), (630,0x7e03c81c80be05a02c8138032012), (631,0x7d03881b807c03b01780b4052026), (632,0x8003f81c40d605e02800f806002b), (634,0x79038813c09204101f00f005e020), (635,0xf907983c01700a804c0184092019), (636,0x8003e81840bc050020807402800c), (637,0x8003881940a004d01c00c0052026), (642,0x1c407e83b01b80bc056826c11802c), (643,0x72035019006e02f0138048014004), (645,0xf306803241600ad050024411c084), (655,0x17c09602000fa07103781ac06002d), (657,0x55407082e015209904b007402a006), (658,0xe006c030017a09e04e026412c020), (660,0xfc04001f40d805501d808003e01d), (661,0xfe03f81f40f205e0248104076037), (662,0x5e02c013c07c01f00c8058022008), (663,0x8003e81e80c205502800f0040019), (665,0x1c40bf04d810007f03d019c082016), (666,0x8003f81f40ec06c02e013c07c03b), (667,0xf306802f81780bb058028012208b), (670,0x1c408083cc1c20b80500274132094), (672,0x17c09601f40f407102080f005a02a), (673,0x17c08e027010007d02d80ec04001d), (675,0x7f03e81e80f205c02780f8078037), (676,0x1c408003f41f20f707a0390178093), (677,0x9e03081700b004f01f007c034011), (678,0xfd06683041780ad04e81f008201c), (681,0xf206a033c17c0a004f826812408e), (683,0x554088014009e045018008002200f), (688,0x1c405701d805e029010007c02c011), (689,0xf206d833c1820be04f827412408e), (690,0xde06b82f81760a2050027c11c084), (692,0x5b02680e003a01a00c8058022007), (694,0x7102e014009a04a016808003a01a), (695,0x1c403b00c005e029010007c032011), (696,0x12c08e00c005a02a0100074034011), (698,0x17809402dc10007903280dc060029), (701,0x17809402000f207603400c0052008), (702,0x10007c83c81c20de0680334140092), (704,0x13a09601e807c03b01800b404800b), (705,0xa804001e40e204901800a4040019), (706,0x7903881840bc0500248080032008), (711,0x1c408003f41f20bc05882a412607c), (712,0x10007903a01a00c205e02c0140070020), (713,0x10007d03a01b00b804101b80bc032011), (715,0x1c007f03d01d80e206102f017009e020), (716,0x10007d03d01d00c205c02c0140078020), (717,0x15007903b01d00d005801800a404c024), (720,0x25011805b81a006e0300148080032008), (723,0x7003001480980480200088038018008), (724,0x18004101f00f00600290130090032011), (725,0xb803e01e00dc04001f00e806803200e), (728,0x10007d03d01d00e206e03601a00a003c), (729,0x10007f02e010406e0300100074034014), (730,0x16c05e02c00f806e026010007c03200e), (733,0xe804401e00e006402400a0030010005), (736,0xe805c02c015408803c01c00c8048014), (737,0xe806c034019408803c01c00c8048014), (738,0x1f808003e81e80e8071037014005a011), (740,0x16e09e02f010406e030017808003e00e), (741,0xa003c018008003a01a00a004401c00c), (742,0x25811c01e00c005a02a010007403400c), (743,0x1fc08003f81d809e03e017808003e01a), (744,0x15809c03a80c005a02a010007403400c), (745,0x23e0ac04e00c005a02a010007403400c), (747,0x13803c01c80c005a02a010007403400c), (751,0xf403e01d80c005a02a010007403400c), (754,0x15805001d80c005a0240088038016008), (755,0x3880ae04001fc09e03b017808003e01a), (756,0x15c07f02780f806002f015008003e01a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x137c8222c1114279109a987e284eca07af03d709d04269e10ca138084d2c3f14278509a386b884f4207f703fb09c64268607ce13a684cfc34f4273503bf81df84e8a133b05d9098f4254e25320952827fc13fc2659099b827f84d520a37051b099a4266610e2135c82c6c16342665057982bc84a3209e704f309b1417560baa132083fec1ff424b10997813284bc2132b0873099d408e60472136c84c9c21bc23cd06738339848b20c9f064f08ef426460c961198832bc195c23e90659832c847ea0ccb06650904414660a3211cc83c9c1e4c2461098f8327847ca0b13058908e542236111a1146835ec1af42455063f831f847f20a43052108e94263610e6120684c3c04dc2229098387e28434213030fc50879425ee1f8a10ee84bcc3f1421f9097787e2842ea12e70fc50864425c61f8a10f884b6c3f142179096183d88447212bb087308604256e10de10f68441c220c21a5095787e2843120e130709080840fe607f2100e841dc20ec1f9d094f87e68253a12970fc508224251e1f92094e84a1c364c220909298441840e2124f087d08104249610e20f268491c336c22090921843483c8a123f108d078e42476211a0f18848bc0e541e2d091181ca83c4a121f0bdd088242436110a0f0a8484c22141e11090181ca83c1a11ff0d17078240ce606720efe847ec34ac272108fb8446849ca11ef0d3d0901423d61a2a11388479c345c239d08d987e28440a107f083f07794235e203611048469c405c220908c9880984412114f0ffb04a7422561f8a0d648443c23241dc10847846c84412108b08d30882420f6174a0d7e8412c2354104b0c47088140bc611f602f1866e835920427083b0109c20f4042708d70109c084c1bd5027b8882809ee19ba027b8422809ee108e027b844a809ee112e027a8174c441405d3039d0174c229c05d308250174c0b9405d302e9044340bb6220a02ed81ce80bb6114e02ed841280bb605da02f181788221a020710d90081c40a402070a830081c44140207039b0081c0e74020701030479c03f42539015580aa8428a11e303570568423be07160a788476c0374139d08eb80ae832e211d3039705ac4239e07220da68472c0d941d9908e381cb8426211c3036304f44237606b20eca846dc0d4c1b29014d80a6832fa1187086f05ab4230606ca0b3c845fc0d8c142108bd81af8276211770397076440516028a0ca48197c0cbc195d08b981b2831aa116f0ac705d0422d606b20b968458c0d7c162108a183f182c2a113f123d05914227606ca0a9e844cc0d4c13ed0893802a8274a111f07f90510421fe06ee09a0843ac0d4c1d8d086b81b88265210b7039707624216606da0ec28098c04c41d81085781ac8428210ab0359065a42146120211ba8426c034419cd083981cb832da106f07df069c420d606a611548419c222c2285083181c58330a105f07e9062e420b606ae0c408415c055418e9017f80bf8321a104308ab05e74207e072a1096840dc2f541b71081781cb82dfa102b039705bc4204603ca0b448407c21ac15b9080d81c882a9a10170f11054042026156a0a708403c0d9415350801804982a120ff7035305464035601aa0a9083e0c1f04141507d381c0826720fa3037704cb40d16068a098e802bc015c1d7d07c981a983af20f8f036506b341f16072e0dae8050c02841b4907bf81ab8329a0f7b083b065941eee226a0cc483d6c0d94194507a781cb8324a0f4b00d706a541e860fca0cec83cfc0d7c1a6d079b81c5832320f2f02a508f041e460fc20c1883c7c0e4418b1078d81ac8313a0f170397063f41e260fe20c1283c3c0d9418ed0015800a8314a0f0b00d105fd41e0e03060c8883c0c1f841829077f83df831220efb117705a641dee07220b7c83bcc0d6417b1077781a982db20edb039705aa41da607160b5e83b3c0e2c1705076581c582e520293014905954063e031e0ac883b1c0e4415b5075981af82cd20ea70353058e41d4606ca0aec83a7c013c1635074d81b182bd20e970353055e41d1e06be0a5e83a2c0d7c157d074381c88290a0e770391055141cde01320a4e81b5c0dac14a1073583f0829720e670353054441cc606a60a268397c1f2c1525072d81af829820e5707d9052041c9e06be0a548392c0e5c1539072385a48299a0e370095054a41c5e06be0ab8838ac0e2c1419071381b18277a0e1f117704f241c2e11ea09e28383c0d6413e9070581b1828720e07034b050441c060702099e837fc0ddc134506fd81a2826620df7034f04dd41be6071a09c08378c0d6c1361033f819f8264a0dd30365075d41b9e06be0eb88370c0d4c1d6d06df83ec83ad20dbb0397075941b6606960db0800bc005c1b2106d781c5836220dab039106c741b4e06be0cce8368c0e2c23c506cf805e834820d9b008f066641b2e115e0c988364c0e5c198d06c781be832720d8b07ed067e41b0e03d20d568360c1f7419d506bf81af834b20d7707e3069f41ae606c60c62835bc0144181d06b581b1830220d6707dd060041ac610b20c328357c0d94191506a584228319a0d4307d9061741a7e07220c64812dc096c18e1032d81968320a0d370c25063041a6606960c3a834bc0d9418d1069581b2831520d1f0363060241a3606ae0c1c8345c0d2c18350689843c82d6a0d0f026705b241a160f6a0b848341c0e5417a5068181a982dd20cf707df05c34017600ba0b52833bc0df417c5067181ab82f5a0cdf039105f2401ee00f60b0e8336c0d9415cd066b804782bf20cc708c505714198601c20b04832fc0d9415bd065d81b282b920323019105934078603c20b248329c0df41641016980b482cba0c8f008f05844191606be0b32831dc076415f506338027840720c6301d9058a418be208e0af68316c0d7c1461062b81c88298a0c4f03910550418961b6e0a2a8311c0d7c1475061b80478292a0c2b07f705364184e06b20a7a8308c0d94151d060981af829920c0f035f05174181606ca0aae82fdc1fa4152d05f981ca829220bef0359053b417d606ca0a3282f5c0d94156d) (ReplayFast.packedGroup 3 0x9ef83d983dc213db07b307b7427ae0f660f6c81adc0d6c1ed509e983dc83da213cf07b907b3427960f720f6484f1c0d6c1ec509e183dc83d8213bf035b07af4277606b60f5c84edc1ee41eb509d983dc83d6213af07b907ab427560f660f5481c6c0e341ea509d381c683d4213a3038d07a74273e071a0f4c84e6c0e341e9509cb81c683d221393038d07a34271e071a0f4484e2c0e341e85034f81a783d021387034f079f42706069e0f3c84dfc0d3c1e7509bd81a783ce21377034f079b426e6069e0f3484dbc0d3c1e6509b581a583cc213670d170ad7426c610e214ac84d7c34f42949022981148539a0f3307990a3042336119a14be84d6c3f14278109ab87e2850420f2b07950a2441d560eaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f507c64280606a60f8a814bc0a5c1f1109fd859c83e1213f7035707c1427e60fb20f7e83d9c1ecc1ef509f783d983de213eb07b307bb427ce0f660f7484f8c1ecc1ee5) (ReplayFast.packedGroup 0 0x319818c83e5a1417036307ca4282606c60f928503c21f41f210a0581c883e3a1407))))
def a18 : List (Nat × Nat) := [(10,0x2b812006e02800f806002f016808002200b), (11,0x13009002c014004001f00c8044018007), (43,0x6002dc15c09e02f010407803701780a803e011), (46,0x13804f026810407803700f8074034019), (61,0x2520ac03580f807803001780b404c024), (80,0x3c015008003e81c40dc06801c00b4052008), (106,0x8c82ec15c09e03700ec06002f010007c02c00e), (129,0x7c028c0f0055), (152,0x1410780330100071036017009e04d018008002200c), (162,0x55406702100f2071037015c0a004f024810405e004), (164,0x3e010007903401840bc05001c0080032008), (166,0xbf45d10be03c41d00d006782bc10007d03a018409a03c), (170,0x1d58c6e55407f027c13a09b04202000fe06e032016c0a004f02480f8078004), (180,0x15008003c81240700300148090040019), (191,0x7f03c018007f03881ac0bc05002080f8060020), (199,0x2dc10007f03580f807803b01b80c005e01a), (200,0x2c20ce04001fc0ce05e028013c07c00e), (240,0xfe07d03d01e40c205e02e00f0040019), (265,0xde05f027c126091), (276,0xcd05d827c13a099), (284,0xe106d82ec13a099), (301,0x1f40ee07603ac17c0bc05d822c0d403a), (317,0xd906b82e016e0a3), (331,0x1e60c105b827c132041), (372,0xe106a034419e0a3), (374,0xe106a0344146091), (376,0xe106082dc160037), (396,0x1fe0eb06783341760ad), (406,0x1fe0fd07903b81da0e707083781ba092), (407,0xff07e83e41e40ee07203781a80cd05f8288132092), (412,0x101078830412607c), (415,0x3500e805c02c015408802400a0030010005), (418,0x3a012807803801900a804801a00a003801800b), (423,0x21205400e006002a004), (429,0x2da06401600a004a004), (437,0x3c81d80e806803341920c404c8248118088), (454,0x2d207c03c01d40c8054), (479,0x5d204c0240030010), (491,0x5d204e0240038010), (508,0x5d0057024005c010), (509,0x65e0600240080010), (546,0x74107802400e0010), (633,0x5d204e0260038018), (639,0x55504f026003c018), (652,0x5d00660260098018), (653,0x55507002600c0018), (656,0x5d007e02600f8018), (700,0x5d204f027003c01c), (708,0x5d0066027009801c), (710,0x57f07e02700f801c), (746,0x5a7054027805001e), (757,0x10007f038819c0bc05001f00c005e00e), (762,0xf403e01e00ec06002f015009803400e), (763,0x13005e02c00f804001f00c805801c008), (764,0x10007d03d01d00d803e01e00ec05401a), (765,0x15c06e01f00ec06002f016809001c00c), (770,0xf206e03380f806e03201800bc054016), (771,0x10007d03d01c40ca03c01c00c0052026), (772,0xec06801f00dc0640300148098048016), (776,0x10007d03a01c40d603e01d80c005e00e), (777,0x1c00cd05f02e015c09c030010005e01f), (778,0xeac72d0be03fc1f60bb04001f40e802d), (781,0x25e07401d80e006402f01680a404201d), (785,0xe806801e00e00640300148098048014), (786,0x2000ff072035019e0be05b828812407e), (787,0x10007d03c81c40d804901c00c0032011), (789,0x2fe0a804001e40ec07101c00c0052026), (790,0x12003801800a404c02000e804401c005), (791,0x1d00bb05c02b41520a4049024410c02c), (792,0x1e00cf03f81f40e204f01d80c005e02d), (793,0x1fc0b704f01fc0fa06101d80dc03e01d), (797,0xfe07d03b01c40dc05002680f8076030), (799,0x55507f02a00fc028), (802,0x28209803401600700300148080032008), (803,0x1740ae03e81b807603701780b4052014), (807,0x5a706602b809802e), (809,0x1f008003c81d00c205e02e015c06e020), (811,0x55507e02b80f802e), (812,0x55507f02b80fc02e), (814,0x10007103701b00a003e01800bc04c00e), (815,0x38807601c00c005e026010007c02c00e), (816,0x1fc07f03e81d80dc04f01800bc04c01f), (817,0x2000ff07e83d419e0be05b828812407e), (818,0x5550660300098040), (821,0x15c06e03600f807803701780b4054029), (822,0x10007103701a009a03e01800bc04c00e), (823,0x18008003c81d00d006102080f8078019), (824,0x15807f03c81b00b8041016807c03a011), (825,0x5a707e03200f8048), (827,0x18008003081780b805002080f8078019), (829,0x18008003c81c40dc05002080f8078029), (832,0x13c05e02480f8076037010007c03a019), (833,0x2f80f8070027012608003e81e80d803c), (834,0x2820bb04001f40d804d02080ec03a019), (835,0x1e60f106683141820af05682a4058028), (836,0x1e60bb056829414009d04d025007401c), (837,0x1500680308124070030014806402200e), (838,0x3880ff07e83c814009f04e824811c01e), (839,0xf403e01d80c005a02a010007c03a011), (842,0x180080037010407c030017809804000e), (843,0xaa812e037019c07c03b01800bc01c004), (844,0xaa8110042014009e0450180080022008), (845,0x1e40d4067830417c0a204f8274124084), (847,0x1cc08003c81d80dc068033816008c026), (848,0x2e20f805b02000f207602c00f806e016), (850,0x1e40ee07202f815e0a9053824811c084), (855,0x1dc0e705f02ec1600af051024811c084), (856,0x1ea0ec06e030415a09d046010405801c), (857,0x18007402080f8078032018009003a019), (858,0x388100078834015004101780b4052020), (859,0x13c05e02c00f806e02900f806402200e), (860,0xe206e03601a00a003c01800b4054024), (861,0x15008003c81d80e806801800a404c024), (862,0x74107802a00e0028), (863,0x2f012804001e40ec06801c00c0052026), (864,0x18009802080f806002000e806401e007), (865,0xeac7030be05e00fa07903b01c4076038), (866,0x2f812c05d82000fa07101d80c005a01b), (867,0x38a0f207883841b80d806a0340140092), (868,0x2000ff07c83c81dc0de06a02ec15e092), (869,0x2000ff07d83e41d60de06a02f812407e), (870,0xaa812e05701b807c02f01680a401c004), (871,0x1fc0b704001fc0d604101d80dc06002f), (872,0x2000f207883a01a80cf06282c0144084), (873,0x25e08003881b809204501c00c0052024), (874,0x10007903081780a004901c00a4040019), (875,0xf207103601840a004101f00f0052020), (876,0x15006801800a404c0200088038018008), (878,0x3800fe07d03701840bc05c02800ec06e020), (879,0x5e02300b704c02000f206802c00dc040019), (880,0x2d813c07602f013c07c037014807c032011), (883,0x3000d004902080f8078030014809803e019), (884,0x4b823c0b703700dc06002f010007c03400e), (888,0x1c80c805a02b01500580280128088024004), (892,0x1f00f007503901900a8022009002800c004), (893,0x1c80d4066032015004401c00c0054024004), (894,0x3680f405e02e016c09402a00d003801800b), (895,0x3a80f406e03601ac0bc05c02d812805401a), (896,0x3580ec06e034019c0bc05802b811804c016), (897,0x2b009203c01800b4054024010004401c00c), (898,0x1b00bc03e01d80c005a02000f807402c00c), (899,0x4740ec03e01b80c806202f010007c034019), (900,0x74107802b80e002e), (901,0x3b81a00cd05f02c015e0a20500248122084), (903,0x15502200900420140092030016808002200e), (905,0x2e807c03b01800b4054024010007403400c), (906,0x2b010007903881b00ca05001e00c005a02a), (907,0x4a023009801c00c0052026010006402c011), (909,0x2b810007d03881b80a003e01d80bc05a00e), (913,0x3fc1f20ee07203781a80c105f028812407e), (914,0x3fc1f20f207703901a80cf06082f8144092), (915,0x2b80d003e01d80e006002f01680a404c00e), (917,0x3e010007903b01d00d003e01b80c804c016), (918,0x3e010007903b01d00d00380148098048008), (919,0x4601f20f607402e013007803a8080032016), (920,0x460210038014008003a01900b004000c004), (921,0x2400f205002480dc06002000f806402200e), (922,0x47c13007401e00c8062029010006402c014), (923,0x2b815008003f81e40e203e01b80bc05200e), (925,0x26010007d03c81c4092038010006402c008), (929,0x5e02500a804001e40ec07101c00c0052026), (930,0x46410007d03d01b007803801800a404c008), (931,0x24007003001680a404c02000e804401c008), (933,0x5fc10007d03d01b0078038010006402c008), (934,0x3a01780b805682a81520a40510248122086), (935,0x278130079030817807c03700f8074034019), (936,0x1b009a03e01e00ec06002f016809802200e), (937,0x3e010007903b01d00b0038010006402c014), (938,0x74107803000e0040), (940,0x2b80d003e01d80e006e03001780b405200e), (945,0x5e02b008003c81d80e806002b0150070018), (946,0x2b010007103701b00a003c01800b404800c), (947,0x30010007103701b00a004101f00f0070030), (948,0x50410007103701840bc0500268114060020), (950,0x2d810007f03b01b80bc03e01c00dc064016), (955,0x5f023008003e81e80aa03c01c0080032016), (956,0x2000fe07d03b013c07c03b010007c03a00e), (957,0x3f80fe07d03c81d80bc05802080f8076038), (958,0x15502200900420140092030010007402200e), (959,0x5c025008003881b00ca03801800a402200d), (960,0x30012005002080f8078029010006402200c), (961,0x3f818007f038819c0bc05002080f8060020), (962,0x2a00fe06802780ec07003701800bc05a029), (963,0x30010006e02080f807803801800bc05400e), (964,0x30017404101f00ec07003201800a803e01d), (965,0x30010007f03b01b80bc04101f00f0070030), (966,0x2b80dc05e01f00c005e026010007c02c00e), (967,0x1d58e0617807202000fe07903881a80c8058), (968,0x2a012006802800c0052024010006402200e), (969,0x73f07e03c00f8070), (970,0x73f07f03c00fc070), (971,0x3c41dc0c505d82dc15e0ad051027c07402e), (972,0x73f07f03f00fc07c), (973,0x1d58e0617007202000fa07903881b80a0030), (975,0x30010006802080f807803801800a404c024), (976,0x5e02300f805b82000f205801b8080032008), (978,0x1d58e0617e07f02000fe076032017807602f), (979,0x3fc1f20f2072035019e0c10510284124041), (982,0x3b81cc0be05b02bc1540a204f824810c084), (985,0x24e0b201d00d8066022), (989,0x4001fa0f207883901c20cd06082b40f8070), (990,0x3c81b80d4066828814009f04e826412e084), (991,0x2780bc05c01f00f004001f00e806801c00c), (992,0x7c02b010007903b01c40ca03c01c00c005a02a), (994,0x1d58e0617e04001fc0fa069032017809e03e), (995,0x7100fe07102680c005e02000f806802200c), (996,0x6002000f206802c010407c03c01c0080032008), (1000,0x3d01d00bc05c02d81280780380190090034014), (1001,0x3b01d00dc06803381180780380190098048014), (1021,0x7201d00d806803280f0070032010006402c005), (1022,0x76a03501980c8013), (1024,0x5702400dc05001f00ec05e02d010007402200e), (1027,0x4801b80a003e01b80c005e029010006402200e), (1028,0x7f03f01d80ea05f02f01760b005682a807402c), (1029,0xbc02000f207403401800b405402400e0030012), (1030,0xbe82a010007903a01a007803201800a4048019), (1031,0x88030413a09a04c8258120030010006002200e), (1032,0x7001fc0e206102c013c08203c01c00c005e020), (1034,0xbf04781760b704001fc0e204f01d80dc04001f), (1035,0x6d02000fe07602f01700b604f02680f807601a), (1037,0x7f03f01f00ee07683a81d00e407003001600ac), (1039,0x35883801a807d03c81840a804f02680f005a020), (1040,0x7d03b81ce0de06e03501a00cf065026812408e), (1042,0x10006082ec12203b), (1045,0xa7033810007f03e81b80b604f026811407c00e), (1046,0x7903901ac0d406403141780a004f8274128092), (1047,0x5d02b80f406e01f00ec06002f01680a801c00c), (1048,0x8003c81e20ec072034019a0c1056828811802c), (1049,0x7903781b60cd051027c13a099049023810801e), (1050,0x6002400b0050024810407c030010006402200e), (1051,0x6002a010007903b01a008203e01e00c0052026), (1052,0x7e030010007f03e81e80dc05e02e010407c030), (1053,0xc905c0280132093), (1054,0xe06023), (1055,0x7902e816c0b3), (1058,0x7c0354146078), (1059,0x7c028c0f0065), (1062,0x3a01bb42820b704001fc0c803b01b80c005e02a), (1064,0x7903781a80cf05f028814009f04c823810801e), (1066,0x7e03c81ba0d4067833017c0a2050027c124084), (1067,0x358955023c0d402f015007c02000f807401c004), (1068,0x17d06782000fe07603701b00b8050027813407c00c), (1069,0x17e03f81f40f207203701980c805e02a00f8044012), (1077,0x8a03a01700b0055025011005401a00a003801800b), (1082,0xb605401e409e03e01b80c005202000f8068032008), (1087,0xe603d01d80dc06803381780b805b025011804c01a), (1089,0xfd07882b41520a3), (1091,0x5d02d8166032), (1094,0x6af04981680ac054), (1095,0x11c03e81c806e022010007c03a01a00b804801800a), (1097,0x9e04c02000c205e02c012408a03e01b807c034019), (1098,0xe203841820b0), (1100,0x13b06802c013809104700f007002000e8068032016), (1102,0xbb04001f40e807103701b00d003e01d80c005e00e), (1103,0x17e07f02000fe07d03701900bc05401f00dc044012), (1104,0xf004001f40f2071036013c07803201800a4048014), (1107,0x5b024c0ca036), (1112,0x17106802b014009104701b00d003c01c00c005a029), (1114,0x17e08f03f817607f03881b80c203e01d807c032016), (1115,0x12e05701c80dc06401f00dc06002f016804801c004), (1116,0x756381955025c071037019007c03b01800bc01c004), (1117,0x19e0c004001fc0f4050027810407c038018008002200c), (1118,0x2e20d0056028012208e03400f007003001680a8052010), (1119,0x25807203881a80cc03c01800b4054022009002800c004), (1120,0x25c072032013c07c03701800bc0540220090038014004), (1121,0x2f0136078832416c0b0054826410007903b00f8070037), (1124,0x6a82b814602e), (1126,0xfd07283341920a9), (1129,0x57028c0aa02e), (1131,0x57028c05c005), (1132,0xe20400182091), (1133,0x1c009003081780b0050026811404001900b004401c008), (1134,0x50417407f03901780a803c01d80dc04402000f8068024004), (1136,0x155019a09d048023410805001d80c005a0240088038010004), (1137,0x1d58d6216106a033810007f03701900a804f024811407c00e), (1138,0x7e02ec10007d03d01840bc05001f00ec06002f013008003a00e), (1139,0x5b82b815808003c81c40d806501f00f007603701800bc05a00e), (1140,0x8f833810007f03901b80c805e02a014009e04d01f008802400e), (1141,0x75638195502fc11e07f039010808003f81900ae04f01f008003e004), (1142,0x2fc12e07f033c15c08003f81c80c804f01b80c005e02d0130088024004), (1143,0x3f81f00f207883b81c80d006682c014408003f81e40e806e033817807c038), (1144,0x5e02380f804001e40ec07202d0158078038011008003a01a009002800c004), (1145,0x2e8028813801c), (1146,0x2e8028813c01e), (1147,0xe2030012601c), (1149,0x35783c0126070), (1150,0x2e80288120010), (1151,0x5d007002700c001c), (1152,0xff07e839419a0c1), (1156,0x10007e839419a09d), (1158,0xfd06a8274134091), (1159,0xcc0640300146040), (1160,0xfd07983c41c20cd), (1163,0xfd07d03c41c20cd), (1166,0x5a705b02a006c028), (1167,0x5a705b02b006c02c), (1168,0xe806082b41520a6), (1169,0xf605f02dc146096), (1170,0xf907282f0152093), (1171,0xec06082b41520a3), (1172,0xfd07882c015a0a3), (1185,0xd506082f0146078), (1187,0xe006a82d80c0036), (1189,0x1c4080038418209d), (1191,0xe005b02140c0036), (1193,0xba0260120074023), (1195,0x1c407c8384182099), (1197,0xb0054828c132091), (1198,0xf906a82f0146099), (1200,0x580051806c01a006), (1206,0x1c4078838418209f), (1208,0x1c406082c013a091), (1209,0x1c407e8384182099), (1211,0x1c407883841820af), (1212,0x1c406082c0132091), (1213,0x1c407f83c4182091), (1216,0x1c407f83f4182091), (1217,0x1c406082e01600a0), (1219,0xa304801c40a204f), (1222,0xf90708274132088), (1223,0x55506602b809802e), (1224,0x5a706002b808002e), (1225,0xf106482b4152099), (1226,0xf906a8280132096), (1227,0xcd05d82bc15a0a9), (1228,0xf907282c01520a6), (1229,0x5d204f026003c018), (1230,0x5a7064027809001e), (1231,0x1c40600260126020), (1232,0x5d204f024003c010), (1233,0x1c4079027c13a091), (1234,0x1c4078830413a091), (1235,0xc905b827c13a099), (1236,0x1c406082b4132091), (1237,0x1c406082bc132091), (1238,0x1c4078830413e091), (1239,0x1c4060024c0fc07c), (1240,0xf907282a414c088), (1241,0x5d007e02700f801c), (1242,0x1c20cd0580274122087), (1243,0x28a05400e006002a004), (1244,0x2f605400e006002a004), (1245,0x30205400e006002a004), (1246,0x21a05400e006002a004), (1247,0x29605400e006002a004), (1248,0x28e05400e006002a004), (1249,0x2de05400e006002a004), (1250,0x28a07c03c01d40c8054), (1251,0x2ba07c03c01d40c8054), (1252,0x2f607c03c01d40c8054), (1253,0x30207c03c01d40c8054), (1254,0x2be07c03c01d40c8054), (1255,0x21e07c03c01d40c8054), (1256,0x24e07c03c01d40c8054), (1257,0x25607c03c01d40c8054), (1258,0x2b20b201d00d8066022), (1259,0x2ba06401600a004a004), (1260,0x2f606401600a004a004), (1261,0x22e06401600a004a004), (1262,0x2ee06401600a004a004), (1263,0x21a06401600a004a004), (1264,0x2be06401600a004a004), (1265,0x23606401600a004a004), (1266,0x24206401600a004a004), (1267,0x26206401600a004a004), (1268,0x2d206401600a004a004), (1269,0x28a0b201d00d8066022), (1270,0x2ba0b201d00d8066022), (1271,0x2f60b201d00d8066022), (1272,0x22e0b201d00d8066022), (1273,0x2a20b201d00d8066022), (1274,0x2360b201d00d8066022), (1275,0x27e0b201d00d8066022), (1276,0x2f007f03e81e4092037), (1277,0x23805c0208074034019), (1278,0x1fa0f907983341820bb), (1280,0x16e0a90500274132087), (1281,0x25803001680a803a005), (1282,0x2000ff07c839416e0a9), (1283,0x1820be0568264122040), (1284,0x1fa0cd06082b4154091), (1285,0x19a0bc05682a8152091)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x122685a2c1fdc22750b4381cb846b21683039508b042cfe013e11e8859ec04d4232d0b3b804f846521673009708a942cde243e121a859ac025c22a10b3380ed846a21117088b08ae42cc60ff211d68597c441423650b2d80ed8467a1657110508b541f5e0fae11908594c0d7c21690b2780ed844a2164b0357089842c8e06b210a68590c0d2c1fbd0b1f806c840ba163b07d707f9423e60722103682c7c0e540b1d075783ab83f7203af01d708354232e03b210568452c3fa412e5088184408416a10d308690834416161b0208f6809dc04ec0b0908a380558409a10f7087b082e4160e06be05828448c22941ffd0841804b8353a103b036506a1415be03de0cfe818ac025c0add02b7815b80c520ac7033d0665406b61122056280cac06540359056181b2815820aaf035f060140096004a055682a9c23e40aa5054d81ab815320a97035902a5415261196054882a1c0d5c0a85054183f9815020a7b0841029e414ae072e052a8294c0e540a51052384378148a0a0b03630282413e603e204f8827bc0d4c09ed04e383f08138a09bb07e3026e4136e03be04da8263c1f84098d04bf8451812fa097b07f5025e412ee0fea04ba825cc1fd4097104b5806b812d2096703630259412b6103204ac8255c2074095504a983dc812a2094b081d02524128e0f7204a28250c1ebc0941049b840c8126a0933081d024c412560f5e04948249c01540925048f81c58123a091b039502464122603b204888242c0d4c0909047b83fc811ea08e703630239411a606be04688231c0d7c08c5045f83fb8117a08a7035f022942c6e00a215c0858cc012c2b4d004d80268519a162f07e90a3642c56015614d08108c084428d10b13802f85212162301e50a2e42c3e1a7a14988586c07b4289d0257812b852ea066b03350a6c42c2e1f8a149c8584c02f429d10099804c8504a160f01d909e642c1603b613be8581c340427790b01877884e5a15ff00550a0d42bf61ae213f2857dc529c27890af981ac84e2207cf03e709d242bde00aa1416857ac1f5427e10af38a068503a0bb705db0931414760a3a125c82c5c162c24bd067d833e8499215e3110509664130e098612e08577c1fd426e50aed845684bea0a1f050f09a942bae120e13508574c027c264d0ae7804b84ab215cb0171098942b8e013e13688570c02ac255d06ad8356849420eeb0775092640616030a12a28030c0184255101ff80ff8495a15bf0ba309b2419560caa125a8328c194426910add888284d6a15b707f7099f4190e0c86135683b9c1dcc249d0ad985d184d9a15af01d9095242b5615e612948150c0a84247d0903848184dba15a7038b098c42b46012611868567c024c22f90acd8049847aa159700dd08f642b26012e11c68562c017c24690679833c8533a0ceb067508b842b0e110212168560c1fe423a90abf83ea8455a157b07d508e442aee061a11aa8444c2224245d0ab983f5843fa156f01dd088642ad60fd610ac8559c1fac216102eb817584482156307e3087842abe0ff211188556c44041c550aab802f8435a15530299087642a9e017a111a8552c0364215d0aa3802983f1a1543035706c242a7e0fd60fd6854ec025c20c5065b832d83672153701db082842a6610da105e8431c1f94209907ef80f28401a0fb301d7082541e8e0fb210308214c217c20290427866f844120833035902144102e084e0e228204c0e540831040381a98102a03e701f3020440fce01ba040281f8c0e5407e503e981ab80fc207c7035f01f440f7e0f4603e281ecc0d4c07bd03d1802680f62079f005901e840f3606a603ce81e5c1f64079903c581cb80f2a0783039501e240eee072a03c081dac218c077503b383fb82ec203d701eb01da40e9606a603b280bdc1fdc02f50387802980e9206f707ef01c340cce0f6e037a8054c0e2c0151032381ab80c8a063b086f018e40c3e0702030e818dc0d7c063502df804a80b7a0593038b016440ad60fea02b48157c0384055d02a980f480aa205070333014142a5e0ff2159c833fc19fc28e10477823b85352152b145304d142216110a148a8549c515413450a918a39829ea151f01ed0a26404fe027e14c68546c21c429ed030381818547a151714770a3c411e608f2158482eec177428dd0a89843e85372150f086f0a5e42a1610ee14fa8540c218c29d906498324852aa09ab04d50a64429fe10da1384853ec35c4282902ff817f84e0a0627031309d740c5e062e13b0853dc508c27dd0a7986b884eaa02a701530a174083e041e14328245c122c28090667833384b6a092f0497092941306098212d8828bc145c250105d982ec84c8a14ef013f09b0429d606be12fc8241c120c266d0a71843284be2062303110976429be120e134c8536c241c25dd04678233852a210f30879099e429ae1ae213748001c000c25910471823884d3a08a304510941419060c8213248325c192c25d10a69802d84b72060b0305096f4299e052a135e8532c2e7c251d0867843384bda08cb046508c14298e0cea117a8275c13ac231104d7826b847e214c3047708c24297e06ca11c2852ec441423b1046b8235846f208ff047f08da40a8e05461144852dc054422d9063d831e848da0a27051308df40bbe05de1126852cc43d421f502a78153843a20603030108914295e06fa10e2852ac42a4217d0a53802a8435214a3086508874293e10ca11108526c0d2c21c9027981af809e2066f033707f64292e06a60daa81b3c0d9c1fdd0a498442840ea148f01db08294291610d210648521c21f420a90a418434841b2147f08710827428f610ce1060851dc21e41fb10a3983ef840b2146b10410821428ce118e0ca880d1c1fdc03450a3183f183f0a145f035307e0428b610e60fbe8515c0a641f790a2981c883eea144f035f07dc428961f8a0c108511c30a412a10a21819983ed2143f07f707d942876072a0fb0850dc0d4c1f5d0829841483eb21433036507d54285e0ff20fa8850ac0d4c1f4d0a13804783e921423087b07d14283e06be0f9e8506c21dc1f31) (ReplayFast.packedGroup 3 0x25981c880cea02a3015102cb4024606c600908106c21dc04b101af8106806ba16fb03970a4342dee28ea145685bcc031c2a0d0b77809a853ba16eb07dd0a79421be10de15428029c014c2a610b7383fa8517a161f149f058742dc6207e146485b7c0e5c29190b6d80be8502a1027081309e742dae06fa13d485b4c3b8c27b90b67868084eea16cb07f90a014242e1216139485b1c025428590b61802a84ffa16bf00550a0f42d7600aa140085adc1f84288105118288850f216b300d709e342d5e0ff2126a8462c231425c50b55805284c0a16a70bf3093a416fe0b7e129085a8c4b9421050b4f843884d12169b004b098442d2e00a2132a82e3c171c26e108738439849a21693036508d842d1e00a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36302f24173e06ae05d682e6c0d5c0ba505c981b1817420b8b039702e7416ae0fea05cc82d4c0d640b91059b81ca817120b2f004902d54029e014e05a8819dc0d7c0b35) (ReplayFast.packedGroup 0 0x5e781b2817ea0bcb07ed02fc4175e06a605f68070c03840bd105d381b28179a0ba3))))
def a19 : List (Nat × Nat) := [(1,0x2300570248080032007), (18,0x2aa044009e045018008002200f), (38,0x710282055020809003e01d), (41,0x27812408203700f8068032014), (48,0x58010006102a812403a011), (72,0x8002080ec07002f016809004000c), (76,0x5c0100071033814005e029), (83,0xc002080f80780290130090032011), (84,0x5c00f2071036013c082029), (112,0xae03f813c06002f015008003e01a), (157,0x3c81c40c205e0248080032008), (159,0x1e00ce06401840a2011), (168,0xe003f81e80ec071030817009e020), (169,0xd5e0e003f817c0a801f), (189,0x71028208003e819406002d), (194,0x5c40ec071033813c092026), (202,0x4001e40ce05702780bc052019), (209,0x25807d03280c005a02a), (214,0x79036c19e0c105f027c13a08e), (215,0x6783341820a9051027c124091), (235,0xe203f00fe07d03c81b00b0038), (245,0x5e01f007d03c81840ae037), (249,0x5e00f20740388184092038), (255,0x33c1920af054825811c087), (262,0x6d833417c0bb05802b415403a), (263,0x3880b0057828013e087), (264,0x33c1920b70578258110087), (299,0x3f41dc0eb06782ec15a08b), (300,0xfd07c83c41dc0e507082ec17007c), (316,0x1d00c906082a4148091), (321,0x3fc1e20e106e028013e093), (336,0x3e41760b705782a412c036), (337,0x1f20d705d82dc13e036), (339,0x1fe0f105d82bc15a0a6), (340,0x5e00fa0790388160092038), (343,0x4780fe04f017808003e01a), (346,0xc005a02a0100074034005), (347,0x7f83c41d60de0680304142041), (356,0x5c00fa071034014008202d), (367,0x7100fe07d03880f805e02d), (373,0x3e41e20e106f03341460a0), (375,0x1f20f107703841920b0), (383,0x3880f3070833c13e099), (384,0x1fe0f1070833413e09d), (385,0x1fe0dc06d832817609f), (386,0x1f20d7067832416e09f), (391,0x3d81dc0e7067832416e0a9), (392,0x1d60cd05802b414808b), (393,0x1e20cd05d82b4148091), (394,0xe201d805e029010007c032011), (395,0x1e20cf05d82bc14c091), (397,0x2000e206e02480a404c011), (398,0x3a01b00a9053026412c088), (401,0x71006002f016807c03a011), (409,0x4700c205501d808003e01d), (410,0x3fc1c20c105e02e016009f), (411,0x1fa0f4078838413a093), (413,0x7903b01d00d005801800a404c024), (435,0xb4c0f9064824c082039), (445,0x4b00d804101780b404800c), (451,0x4780bc04101b807c03200e), (466,0x4600b005701b8080032014), (473,0x5040fa06501c00c805a014), (474,0x3cc17c0b705802a4148087), (477,0x5f010007d03a01840b603b), (480,0x5f010007d03601840b603b), (482,0x5f810007f03d015c06e01f), (485,0x5e010007d03c81600ae037), (486,0x4600b0037010007c032014), (487,0x4780c204f01f007c02c011), (488,0x4700b804101d807c03a019), (492,0x3e41ea0a90530280132088), (495,0xd804401b00c005c01e004), (497,0x4a00ce04901800a4048019), (499,0x2b015009e048009403c010), (500,0x4700fa04d016808003a014), (504,0x4001fa0dc066032018a095), (505,0x5f810007f03d019c06e02f), (513,0x4600b00310148094040019), (516,0x5f010007f03e81d00d803b), (517,0x4400a002d010004401c008), (524,0x4780fe05701b808003e01a), (531,0x3fc1f20d605c02dc146098), (532,0x4001f20e806d02dc146095), (552,0xaaa0ae051026005c018), (553,0x9781600600290130080032008), (559,0x9782000fa07a03600c005a02a), (561,0x74036016e0b00548264110037), (562,0xaaa0fe05102600fc018), (563,0xaaa0a204f027003c01c), (564,0x74036016e0a90500264110037), (565,0xaaa0c0051027008001c), (568,0xb5055507002700c001c), (569,0x7603701760b0056827411803b), (571,0xaaa0fe05102700fc01c), (572,0xaaa0ac051027805801e), (573,0xb082000fa07a02e008003a01a), (575,0xaaa0c0051027808001e), (577,0xaaa0e005102780c001e), (578,0x60010407c03000e806402c008), (580,0x3f81f40e8071036013c07601f), (581,0xaaa0fe05102780fc01e), (582,0x3e81d00e206e0308134078030), (583,0x3e81c40dc068030817809a020), (585,0x8c018409203801b807c032014), (586,0x3901680ac05400e006002a004), (587,0xaaa0fc05602880f802c), (588,0x5901680ac05401d00d8066022), (589,0x3e01e00ea06402d01580a8012), (592,0x2a008803801800a802800c004), (593,0x3200b0050025009002800c004), (594,0x5900e806c033011002800c004), (596,0x3901a80cc06401600a004a004), (597,0x5901a80cc06401d00d8066022), (598,0x3e01e00ea06a03301900a8022), (601,0x9d80c005a02a010007403400c), (602,0x9d01fc0fa03b01780b403e01d), (604,0x9780c005a02a010007403400c), (605,0xbc80c005a02a010007403400c), (606,0xbf80c005a02a010007403400c), (607,0x7903bc1ce0b805802ac1520a4), (608,0xaaa0c80600288090040), (609,0x15541c00c005101800a8040), (611,0xe205f40d00300148080032008), (618,0xaaa0f006602880e004c), (619,0xaaa0fe06602880fc04c), (621,0x5d81fc0f207101d80dc05e029), (622,0x7c02000f207603280c0052026), (625,0x5400c0052026010006402c005), (629,0xaaa0fe07002880fc060), (635,0x7c83cc1e00b80540184092019), (636,0x3e81840bc050020807402800c), (642,0xe203f41d80dc05e02b413608c), (647,0x15541500a204c0248050018), (648,0x7902b013006a0330190058018), (649,0xaaa0c004c0248080018), (651,0xaaa0c804c0248090018), (654,0x1748aaa0f004c02480e0018), (657,0x2aa038415209904b007402a006), (660,0x4001f40d805501d808003e01d), (661,0x3f81f40f205e0248104076037), (670,0xe204041e60e105c028013a099), (672,0xbe04b00fa07a038810405a02a), (673,0xbe047010007d02d80ec04001d), (676,0xe204001fa0f907b8390178093), (677,0x3081700b004f01f007c034011), (678,0x7e83341820bc05682740f8041), (681,0x79035019e0be050027c13408e), (683,0xe2058415c03001780b4052011), (688,0xe201d805e029010007c02c011), (689,0x7c83841bc0cd0628304132060), (695,0xa082ec0fa07102080ec05a015), (705,0x4001e40e204901800a4040019), (706,0xe203e412607f03e00c0038008), (709,0x1748aaa0f004e02480e001c), (711,0xe204001fa0f905e02c4152093), (715,0x5c01f00f006e01f00e806803200e), (717,0x8003e81e80e8071037014005a011), (724,0xb702f010406e030017808003e00e), (725,0x12c08e00c005a02a010007403400c), (735,0x343833013806a033019009801c), (738,0x8003f81d809e03e017808003e01a), (739,0x70027012406a03301900c001c), (740,0x9c03a80c005a02a010007403400c), (742,0x11f05600c005a02a010007403400c), (743,0x3c01c80c005a02a010007403400c), (744,0x5001d80c005a0240088038016008), (745,0x1c404001fc09e03b017808003e01a), (747,0x5e02c00f804001f00c805801c008), (748,0xaaa0c804f024809001e), (749,0x15541e40f004f02480e001e), (750,0xaaa0fc04f02480f801e), (754,0x8003e81e80e806c01f00ec05401a), (755,0x6e01f00ec06002f016809001c00c), (798,0xbf45a707802a00e0028), (800,0xaaa0ae056024805c02c), (801,0x15541c00ac05102480c002c), (804,0xaaa0fe05602480fc02c), (805,0xaaa0c0057024808002e), (808,0x15541c00ae05102480c002e), (810,0x18d8aaa0f005702480e002e), (813,0x18d8aaa0cc05b0248098036), (819,0xaaa0fc06002480f8040), (826,0x15541fc0c804901f8090022), (828,0x1ac0aaa0fe06702480fc04e), (830,0x15541e40f007002480e0060), (831,0xaaa0fc07002480f8060), (854,0x33015006a0330190098028), (939,0x6603200d40660320130090022), (953,0x33819806a033019009c04c), (954,0x3c019807002d01580a804c), (977,0x5e010007f03c81d00b0037), (1003,0x2aa04600b00370100064014008), (1004,0x5e00fe07d03c8160070037), (1015,0x5c00fe07103601a008202f), (1033,0x3801b40c804c01700b005600a), (1038,0x9701c40ce03e01b80c005e02a), (1044,0x1fc0fc07c0300146081), (1056,0xe204b025002f01680a402200f), (1073,0x5040f205501e00c8048019), (1075,0x1f20f407383601920b7), (1076,0x7c030417c0bc05682a4146040), (1079,0x80030417c0b605702a4132091), (1081,0x7c838419a0bc0510274132092), (1084,0x1760b0056829013a08b), (1085,0x8003f41e80ec06b02ec146095), (1088,0x7f03ec15a0a30500274134091), (1090,0x1fa0cd0500274134091), (1092,0x7101e40e106b827c13a092), (1093,0x8003f81c20d806a834019c0cd), (1096,0x7c03c41da0eb05e02e0150093), (1105,0xb802000f20710360184052011), (1106,0x7e83901c20de0678304132093), (1122,0x7a83981c80cd05d82c015a0a2), (1125,0x31a071015c0ac03f81f40e2030), (1148,0xe202000f207403380f8052016), (1153,0x7101b80d8060828013a099), (1157,0x79037c1b80d605e028013a08c), (1286,0x1d60cd05d82c015a08c), (1287,0x1f20c90548298148088), (1288,0x1fa0f306e03301760ac), (1289,0x25003701780b4052008), (1290,0x1920c50608274132096), (1291,0x23807d02a808003a01a), (1292,0x38802f016807c03a011), (1293,0x23005801b807c03a019), (1294,0x2f808003e81e80aa01d), (1295,0x2f808003e81e80ca02d), (1296,0x1fe0f107603a01c20cf), (1297,0x1ca0ba051022810c03a), (1298,0x38810007883041700ad), (1299,0x25006801b80bc05a029), (1300,0x2f007f03c81a00c2057), (1301,0x1fe0fd06082dc160040), (1302,0x1f20c90548298132096), (1303,0x2300580208074032016), (1304,0x25007903280c0052026), (1305,0x1ee0f107483581920b6), (1306,0x1f80f80700300146081), (1308,0x2f007d03c81d80b0041), (1309,0x1760a004f8274118085), (1310,0x1f20d705f02dc14609f), (1311,0x1f20b0054828c130090), (1312,0x1e20c1054828c130090), (1313,0x1f80f006082b4146091), (1314,0x1f00f006082b41520a3), (1315,0x2f807f03e81840aa03b), (1316,0x1fa0e106c8274134099), (1317,0x230025010006401e007), (1318,0x1c00c00518270042011), (1319,0x1fe0b7051827c132036), (1320,0x17c0b7051827c132036), (1321,0x23006102a80dc03e019), (1322,0x15c0ac054028c082031), (1323,0xe046af030817c0a801f), (1324,0x1e00c005602a0146031), (1325,0x1e60e003f817c0a804f), (1326,0x3880f207882bc15a08c), (1327,0x3880f107702bc15a0a6), (1328,0xb5055507f02700fc01c), (1329,0xaaa0fe06402480fc048), (1330,0xd6206a03301900b4054), (1331,0x19e0c105b82bc1540a9), (1332,0x23807d0268074032011), (1333,0x3880f2070835013a099), (1334,0xaaa0c00540288080028), (1335,0xaaa0e005402880c0028), (1336,0x1b00c905b8280132087), (1338,0x3880f906482b4152099), (1339,0x1c00ce06401c40a2011), (1340,0x3880f206a027c13a091), (1341,0x3880f205782b4124091), (1342,0xba01c4079027403c010), (1343,0x1f20f30788380182098), (1344,0x1e60be05b82bc152036), (1346,0x1e60be05d82bc15a03a), (1347,0x1e80bc05902a4132085), (1348,0x1c20cd06082b413a094), (1349,0x1e60f005602a0082031), (1350,0x1f20f105802a4148088), (1351,0x2f807d03d01c40c204d), (1352,0x3880f105782b4124091), (1353,0x3880be057827c13a091), (1354,0x3880be056827c13a091), (1355,0x2f808003e81b00aa01d), (1356,0x3e41e20c105f02f015e040), (1357,0x5f00fe07d030815407803b), (1358,0x7102fe03e01780b4052011), (1359,0x47009a03b010007403200b), (1360,0x47c10007d02d80ec04001d), (1361,0x71023c04100f806803200e), (1362,0x5f80fe076038816c07601f), (1363,0x71426c07602080ec06e016), (1364,0x3fc1e20c105e02dc160040), (1365,0x47013806102d80ec03a019), (1366,0x5c00fa07103701a00a0030), (1367,0x4700fa04d0100074028011), (1368,0x7100fa07903880bc05a029), (1369,0x47007602000e806402200b), (1370,0x47007602000e805002200b), (1371,0x5f80fe07d037017808203b), (1372,0x4700b803b010007c03a00c), (1373,0x3e41dc0e7067832416e0a9), (1374,0x4a009203701800bc052024), (1375,0x4a00d003701800bc052024), (1376,0x4700fa04d0100074032011), (1377,0x3b015a0aa050027413408c), (1378,0x58010006102a814003a019), (1380,0x4a00d004901b80bc052011), (1381,0x4b80fe06701b80c005e02a), (1382,0x71028203e01780b4052011), (1383,0x44005e02d0100044016008), (1384,0x4b007802f016809002200b), (1385,0x18d03880fc05c01c4062011), (1386,0x3f81c007e03501980c8060), (1387,0x5f00fe07d03a01c40d603c), (1388,0x3c019c07003501980c804e), (1389,0x2000fa07a03280c005a02a), (1390,0x7101e40cf06082b413e09d), (1391,0x3c019007003501980c8048), (1392,0x5c01000710328134052011), (1393,0x4b00d804d01e00b4052011), (1394,0x1fc0fa0710328110076029), (1395,0x4a00e204901b80bc052011), (1396,0x4a006e02f01680a4032011), (1397,0x15541500a204f00a004401e), (1398,0x4001f20f2073836016e0a9), (1399,0x4b00d8030016809003a011), (1400,0x7101e40e1066827c13a092), (1401,0x3f81e00ae05402400fc031), (1402,0x4a006e0300148090032007), (1403,0x58010006102e015c03e019), (1404,0x71023c07f02b808003e01d), (1405,0x7101f20f2066830413a099), (1406,0x71015209d04c8244108018), (1407,0x1ac4388129030807c034019), (1408,0x3c81b80d605d828013a08c), (1409,0x3c81ac0cd05d828013a091), (1410,0x5800fe07d030813c09a020), (1411,0x5f80fe07d038816c09e03e), (1412,0x4d816c04101d80dc04c016), (1413,0x17e03880c1049024405001e), (1414,0x5800fa071030815c09a020), (1415,0x2e807101fc0e0049824404401e), (1416,0x5c00fe071032810405e025), (1417,0x1ac438817f030815003a019), (1418,0x4a00e204901c00a4048011), (1419,0x4e80fe06b01f00ec05a01a), (1420,0x47007801f00e805002200b), (1421,0x44009e049018007c032011), (1422,0x8c02600be05701b8080032014), (1423,0x8f01fc0c203b010007c03a016), (1424,0x88013c092041014808002200e), (1425,0x8f01fc0c204101b807c03200e), (1426,0x7c83341780a3050027c13a099), (1427,0xb001fc0fa061028013c09a020), (1428,0xe201fc0e206701800a4048016), (1429,0xe202c015e0a604f824810c084), (1430,0x3f81f40c205e02a8140076020), (1431,0xe203c819a0af050027c13a092), (1432,0xe2050410007d026808003a011), (1433,0x3f81f40c20550280124076020), (1434,0x9701b809e03e01b80bc052011), (1435,0x7c83c41c20d40678324140092), (1436,0x9701fc09e03e01b80bc052011), (1437,0x2aa04400a004f01680a4040011), (1438,0x2aa044009e04901800b4040011), (1439,0x32813409203c01c00b4052011), (1440,0xbe02000fe07d032811407803b), (1441,0xe202000fe07a03380c005e02d), (1442,0xbe04b010007d03580ec06002d), (1443,0x2aa071023c03e00f8064022009), (1444,0x2aa071007c03001780b4052011), (1445,0xe200f803e01d00c804401c008), (1446,0x3f81f40e204f01d807c03a011), (1447,0x34303e41600a90530064022009), (1448,0x2fc03e41ce0b805b82c015a028), (1449,0xe203d01980c806282f0170099), (1450,0x38812406e02d014808002200c), (1451,0xbe03c01c008003e81cc0e001d), (1452,0xbf02000fe07d030813c07602f), (1453,0x2aa04a00600290130064014006), (1454,0xe202780c205700f806402800e), (1455,0x30815c07c03700f8068032014), (1456,0x4001840ae05001b807c032014), (1457,0x3a01bb438807d03880bc05a029), (1458,0x2aa01f40e204d0180074032011), (1459,0x7903581a80cd05d828013a08c), (1460,0x8003c81c20d006682ec13a091), (1461,0x8003e41e40e1066827c124091), (1462,0x8882000fa06102680c005a011), (1463,0xe202000fe07103580bc05a024), (1464,0x3819740aaa0f204901a80cc064), (1465,0xe204b0238030016808003a005), (1466,0x7983801920a802080e404201c), (1467,0x88013c092030014808003e011), (1468,0x32e03e417c09602080fc05001f), (1469,0x8003cc15c0a803e010406202c), (1470,0x35887102fc08003f815003e01b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98073800260026000981cd80026073a000980808002610fa000981618002605820009815d80026057e00098a7e80026057200098ad68002604ce0009813680026015a000984048002601fe0009861e8002604620009810c8002606de0009848980026001600098004802c62b0203c28004c3f140013037d0004c00bc0013000d0004c0cf40013086d0004c01d4001303690004c003c001311370004c0e740013039b0004c0aec001302c10004c0b0c0013087d0004c0ae40013026d0004c2024001300130004c53f4001315ad0004c099c001301010004c02b4001300e70004c0394001300ff0004c0afc00130c3d0004c08c40013036f0004c0864001309130004c002c0013129b0004c24bc001309330004c24dc0013093b0004c24fc001303590004c02c4001305310004c159c001305730004c2534001304650004c56cc001304fd0004c002402b7013300adc066c256900b18066802c60a7600b1829f802c6031200b08005c3f140017039d0005c0864001703750005c0394001703690005c056c0017157f0005c56040017041b0005c0f6c001704050005c107c001704170005c059c001701890005c1ed40017000b02d1c2ab40b47019d070e4056e1f8a015b81ce8056e0432015b81ba8056e06b2015b81b48056e000e015b80898056e044e015b80918056e02b605a382d1816de017e05b78a6f816de0b6e0691801a83c020b47000702d1c16b40b47065902d1c3c040b470035095a4056e000e015b80728056e06fa015b87e28056e0186015b80668056e0d22015b82d18056e02b606eb8375820361e02080d80b3820360312080d80ce82ab201ff037d007fc03fc101b012f0406c140c101b00cd02864202605ea080980848202610be12f28403c259c1289080184af825ba0ff7096304b741fde1292096e83efc0df41021034b81a58203a06bf035f040640d8e06c60808804bc025c100d036581b28200206ff037f03fd4035606ca00d483e0c0d8c0f81005781b28015a0f9307df03e4408ae0fee022a80f1c078c2911035781ab8524200cf00670a72407c603e214f885dac0d4c2a3507e983f485422012700930a694079e03ce1458848ac0d5c2929087181be8528a00a300510a9c4206603e214f483eac1f54289507e381be851420fc3035f0a1341f1e03b2139c81cbc0e5c2855039581ca84d020003000109254076e03b6124680a7c053c260107bf896b84b120093004909944099604ca127c804fc027c229902e38171845020f7b02e308bf41eee24aa11e483dcc31cc229100218010848120f6f087108a741ebe0faa116683d2c1fdc21b900a38051842e20f43013d088941e7e072a10ea83cdc0df421bd079780f3844ba0f2307b7086540276013a07c683c7c024c20cd00a181af802820f1b00bf080141e2606b207be810dc086c0f79038b81c581eea0f0b038b066841e0e0fee0d5883c0c0e5c0f49077f81c881e820efb0357068941dee0fb6079e80f4c07a40f35077981b281e5a0ed3034b03c84077e03be078e83b2c0d940f190759806081e22002b034b000a41d4e06be078483a8c0e5c0f050063803181e02015700ab03bf41d3e0696077c83a6c0e5c0ef500d9806c81de20273013903b44063e06c6076480a4c0e44029100d180688063a0e8f00d103ac41d0e07220752839dc1fa40ea1073781ac81d3a0e6b104703a641cce013e07468397c0d7c0e85072d80f481cea0e5701df039b41c9e06a607348392c0d2c0e65072381a981cba0e3707e3039641c5e0722072a8047c023c0e4d0715848a81c920e1f0397039141c1e06ca071a8381c1f840e2d070181b181c520dff034b03874036e01b60706837ec0d8c0e05037381b981c02070b0385037f41bee06ee06fc837cc1ebc0df506f1840c81be206e307b9037840cfe06e2033e8370c0d640dc106df81a981b7a0dbb037d036e42ece06ae149a85d8c0d6429010055802a851ea01bb00dd0a494026e013614b085d7c0d5c292d0bad80f38518a175703590a6142ea603c614828411c208c29e10ba78a10851f2174b00d909c742e8e06ae144280dbc06dc2941017980bc84f9202eb01750a1a4060e030613b485d0c037428710059802c84fe2173f005109fe40296014a140883fcc1fe4280d0b9d817184ee20b3f059f0a1f42e6e03b213b680b9c05cc28510b99802a84fd2172f07d50a1b40a96054a134680aec05742619005b802d84aea0097004b096542e560ff2127a80f6c07b426290133809984b521727110509a14210e1086127680dac06d4257d0b9181ca84d2a171f0395099c42e36015612b083f5c1fac25710b8b83fc84cc202fb017d090a42e260fee115e85c3c0e5c227d0b8581ca8483a17070395090842e0606be121885bfc0d64231d095180ed84672118f009708e840af6057a11688457c22bc23190865843284772115b039508d14019600ca113c83e6c1f34241508ab81af8469210ef086508ed41fd60fee10e083e5c1f2c2255004f80278433a0fe300d9088b4007e003e10b2802fc017c21b507ed81c8842aa0db3035f036c41f96026e0fd283d8c0d5c1b0506d584b0840aa0d9f004f08194005e069600168366c1ec4203106cb846383f420d830fcb04a8407d603ea103c835fc1f840da906bb81cb81b3a0d6f0365036641ad6072e06ca806bc035c1aa906b381a981b020d6307e3035f41abe06be06ba8350c0e5419b1069f81a58335a0d1f0359035b41a3606be06b48345c1fc40d65068981ab81ac20d0f08ad035741a06072206a081c0c0e040d3d025b81c28096a065b08ab0196419ee0096068e8338c35c40d19066f83f081a2a0cd7035703444198e06c606868330c0d640d01065380fa819ea00bb07f1002e4191e06c6067080fbc07dc0cdd007b81b1801ea0c8b03650335418ce072e06628318c0e5c0cc1062f81c88194a02d307e100b4418b606ca06468315c1f840c89062781ac818ca012b009503184189606c6062e8309c0d2c0c5905fb81af818aa0bf307e50313417de072e062482f4c0d940c25) (ReplayFast.packedGroup 3 0x119891c80466112e01c8807fc001c01ff0369007fc17f401ff05ad007fc1c3401ff0659007fc031c01ff00c1007fc1ed401ff013d007fc361c01ff06e3007fc1bb401ff13fb007fc0d44247100b181b4802c6019e00b18061802c6019200b18066802c60bde00b182f8802c6109600b18128802c6247200b1844b80722015b012f0056c1434015b00cd02814002e0236000b80888002e0736000b8005802b6070600ad808c802b6024e00ad8424802b61e3600ad86ea838020017011b0005c04d4001701410005c051c001705fd0005c18d4001714df0005c06340017019b0715400261f8a000981be80026005e0009800680026067a000984368002600ea000981b480026001e0009889b8002601ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39b0005c0b0c001702c10005c0aec001702bf0005c0db4001714fd0005c0444001700ad0005c002c008b039f0022c0b94008b0c850022c03fc008b08b30022c27fc008b02050022c2124008900ff8056803fe06d200ff81cd803fe073a00ff8080803fe016200ff807f80466017e011980628046601960119830b804660c16011984258046604a2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2330005c3f140017037d0005c00bc0017000d0005c0cf40017086d0005c01d4001703690005c003c001711370005c0394001700e70005c004c0017087d0005c0e740017) (ReplayFast.packedGroup 0 0x1700090005c0904001702b30005c08f40017))))))
def a20 : List (Nat × Nat) := [(0,0xbf055407c832416e0ad0420064022009), (4,0x3f01f20f007083341820a00248104060020), (5,0x3f01f20f007083341820ae0248104060020), (10,0x15c06e02800f806002f016808002200b), (11,0x9802c014004001f00c8044018007), (15,0x1c403700f806002f010007c03200b), (16,0xfe04f02480f804c02000f8058010007), (36,0x7803b01c00b403e01d00c8058022008), (37,0x5001e00c003e01d00a004401c00b), (39,0x80030816c0a003c00f807403400c), (40,0xa004f01c00dc06001f00c8050022008), (42,0x6b12aa07102fe09e03f818403e019), (43,0x30016e09e02f010407803701780a803e011), (44,0x6102780f806001f00b004401c008), (45,0x554028013c07603000e8064022009), (46,0x9c027813408203700f8074034019), (47,0x70235784600c205a01b8074032016), (49,0x180090028010407c03c014806402200c), (50,0x70235784600c205a01b80a4032011), (51,0x180080030817809e04902080f005e019), (61,0x12903580f807803001780b404c024), (71,0x15c06801f00ec07002f01680a404c00e), (73,0xaa811004802100a004901780b4040011), (74,0xf006781fc0fa07102780ec05e02d), (75,0x2400dc05001f00dc05e029010006402200e), (77,0x5540e204b825806502080bc05a011), (78,0x38807f038813405e02000f806802200c), (79,0xaa814103400f007603801b80b4052011), (80,0x1e008003e81c40dc06801c00b4052008), (81,0x25811c056010407802d0150074034011), (82,0x71036013407802d0148080022008), (85,0x2e012804001c40d806501c00a402200d), (86,0x3f815c09e04c010407e018), (88,0x7142000f907382e015c09e04c01fc08203f), (104,0x16e08003f81ac07803b01b80c005e01a), (106,0x46417609e03700ec06002f010007c02c00e), (107,0x17e07f02000fe07d03b01ac07602f), (108,0x10007f03e81d809e03b010007c03a00e), (109,0x23a07601b80c806202f010007c034019), (110,0x8003f81c40ce05e01b80c005e02a), (153,0x76a35785c010007d038813c092030), (156,0x28208003881b80c205e0268114060020), (164,0x10007903401840bc05001c0080032008), (167,0x10007f03d01840ae05002480f806e020), (174,0x11104001fc0dc05701f008003e00e), (180,0xa804001e40920300148090040019), (185,0x55404001c40ca05001e00e005a029), (186,0x7f03e81e80e204d01e00b405201d), (188,0x7102e013407802d014808003a01a), (190,0x17c09602000fa06102680c005a011), (193,0x1c40bf82000fe07a038819c0ae029), (199,0x10007103701b00a003c01800b404800c), (218,0x7d02d80f807803b015008003a019), (219,0x7f035813c09a03c01d80b404800c), (237,0xe046af0b001fc0fa06102f0140040019), (239,0xeac7030bc03900fe07903881a80c8058), (241,0xeac7030e201fc0e206102a80a403e01d), (243,0xd6207f030817c082037018008003a01a), (244,0xeac7030b803900fa07903881b80a0030), (246,0x7d03881840bc050026808003a00c), (248,0x18007d03081780a004d02080f8070020), (250,0x1c40bc02a00f207102c010407c029), (251,0xc003c81d00d006102080f8078019), (269,0x1e40dc06a033414409f04e826412e084), (277,0x1f808003f81f40e807101d80bc05a024), (301,0xfa07703b01d60be05e02ec11603a), (306,0x1dc0b705782b41520a204c824811c084), (338,0xdb05e02ec1640b1057828013e096), (350,0xf406a833418a0bc05c02c81580a8), (369,0x1e40ee06a033c19a0c904f824811c04e), (406,0xff07e83b81da0e707083781ba092), (415,0xe805c02c015408802400a0030010005), (421,0x44018209d04d026412c030010006002200e), (427,0xfe06102d80f807803b015008003a019), (431,0x5f410007903a01a007803201800a4048019), (433,0x3f81f80ec07502f81780bb05802b415403a), (434,0x2400dc05001f00ec05e02d010007402200e), (440,0xe406402d01580a802c0140094024004), (441,0xec06e034019c0bc05802b811804c016), (447,0x1d00d806803280f0070032010006402c005), (448,0x8003c81d80dc068033816008c026), (450,0xf406e03601ac0bc05c02d812805401a), (453,0x2000fd07903c41c80e1066830415a07c), (458,0xe806ed0e203f810007f03e80c005e02d), (459,0xeac7030e202b810007f03e80bc05a029), (719,0xac051027012406a033019005801c), (756,0xe006682f817009c030010005e01f), (763,0x10007f83901a80cf05f02dc144092), (764,0x8003e81e40e206c02480c0032011), (765,0x17f04001e40ec07101c00c0052026), (777,0x3801800a404c02000e804401c005), (786,0xe805d82e015a0a90520248122086), (787,0xfe05b81fc0fa06101d80dc03e01d), (789,0x14104c01a00b00300148080032008), (790,0xba03e81b807603701780b4052014), (791,0x8003c81d00c205e02e015c06e020), (792,0x7f03e81d80dc04f01800bc04c01f), (793,0x10007f83f41ea0cf05f02dc144092), (802,0x6e03600f807803701780b4054029), (803,0x7f03c81b00b8041016807c03a011), (809,0xc003c81c40dc05002080f8078029), (816,0x5e02480f8076037010007c03a019), (817,0xf3078833418a0c105782b4152028), (821,0xf305d82b414a0a004e826812803a), (823,0xa80340184092030014806402200e), (824,0x1c407f83f41e40a004f827411c01e), (829,0x7a01f00ec06002d015007c03a011), (832,0x17105b02000f207602c00f806e016), (835,0xee07382f81760b0057824811c084), (836,0xf507603701820ad04e823008202c), (837,0xc003a010407c032018009003a019), (838,0x1c408003c41a004101780b4052020), (839,0x5e02c00f806e02900f806402200e), (847,0x1c5088018405a0200088038018008), (848,0x10007f83f41c20da05d82dc14607e), (855,0x8003c81d80e806801800a404c024), (856,0x17809402000f207603400c0052026), (857,0xc002080f806002000e806401e007), (858,0x10007f83ec1f20eb06f035017c092), (859,0x55409701b807c02f01680a401c004), (861,0xb704001fc0d604101d80dc06002f), (863,0x8003c81840bc05002480a4040019), (864,0xe006782f813e09904b8180074036), (869,0xf7070035017c0a004f825812408e), (870,0x580049022810c08400d803c012004), (871,0x6ec0e205040c205a01f007c03a01a), (874,0x58008e028c05a02000e804801a006), (876,0x6801800a404c0200088038018008), (878,0xfe07d03701840bc05c02800ec06e020), (879,0x2f011805b82000f206802c00dc040019), (880,0x16c07602f013c07c037014807c032011), (888,0xf807803a81900a8022009002800c004), (892,0xe406a03301900a802200e006002a004), (893,0xf405e02e016c09402a00d003801800b), (894,0x9203c01800b4054024010004401c00c), (895,0xaa81100420140092030016808002200e), (896,0x10007903881b00ca05001e00c005a02a), (897,0x25011804c00c0052026010006402c011), (899,0x10007d03881b80a003e01d80bc05a00e), (903,0x1fe0f907703901bc0d406082f8144092), (906,0x1fe0f907903901a80cf06082f8144092), (907,0x10007903b01d00d003e01b80c804c016), (909,0x1f008003c81d80e80680148098048008), (913,0x2300f907b03a017007803a8080032016), (914,0xf205002480dc06002000f806402200e), (915,0x23e07401e00c8062029010006402c014), (917,0x15c0a803f81e40e203e01b80bc05200e), (918,0x13007d03c81c4092038010006402c008), (919,0x2f012804001e40ec07101c00c0052026), (921,0x12003801680a404c02000e804401c008), (922,0x1d00bc05c02b41540a90520248122086), (923,0x130079030817807c03700f8074034019), (925,0xd804d01f00ec06002f016809802200e), (929,0x10007903b01d00b0038010006402c014), (931,0x15c06801d80e006e03001780b405200e), (934,0xfe07d03c81d80bc05802080f8076038), (935,0xaa81100420140092030010007402200e), (936,0x18007f038819c0bc05002080f8060020), (937,0xfe06802780ec07003701800bc05a029), (940,0x1800ba02080ec07003201800a803e01d), (946,0xdc05e01f00c005e026010007c02c00e), (948,0x15006802800c0052024010006402200e), (956,0x1e20ee06282ec16e0af056828813e03a), (957,0x180080034010407c03c01800a404c024), (958,0x1800bb04001f40aa04101d808003a01a), (959,0x2f011805b82000f205801b8080032008), (960,0xeac7030bf02000fe076032017807602f), (961,0x15807d03c819407003001680a8052026), (962,0x2000f207883b81c80d006682c01520a2), (964,0xbc05c01f00f004001f00e806801c00c), (966,0x27412c05d01e808203c01d80bc05a00c), (967,0xb00110051814005e02d0100048022008), (968,0x22208003c81d80aa03c01c007403400c), (971,0xe046350bf02e80fe07d03701840a8041), (973,0x1f008003c81d00c205c02b80dc04001f), (975,0x10007d03d01d00c205802680f0040011), (976,0x28208003881b8092045018008002200e), (978,0x10007d03a01c40b802d0100074034011), (983,0x26c12805b01d807c03701800a404c008), (984,0x16105d82000fa06101d808003a00c), (987,0x2000f907503a01ce0e405f02dc152036), (988,0x1e40f107202f815e0a9051024811c084), (989,0xe046af0b002000c205e0280134040019), (990,0x1e40ee06a033c19a0c9057827c12404e), (991,0xeac7030b802000fa0710370140092030), (992,0x3e010007903b01c40ca03c01c00c005a02a), (995,0xe0617e0be03c80fe07d038817807c03b), (996,0x300100079034016008203e01e0080032008), (997,0x12808003e41b00b803a80c0052008), (998,0x17c05e02b415408c03e81e80b8025), (1002,0xaa8141037013c09203e01b80c005e029), (1007,0x1fc0e206102c013c08203c01c00c005e020), (1008,0xeac7032aa071010007d038817005a029), (1009,0xe046af0e204780c205a02a008003e00e), (1010,0x7102780f805e02a010004401c008), (1012,0x17408003d010407603701800bc05a020), (1013,0x55408e00ec04001d00d0064022006), (1014,0x1c40bc04601000790308080032008), (1016,0x7f03e81c409e03b010007c034011), (1018,0x7d03881a007003001680a4018008), (1019,0xeac70307303900cc064), (1020,0x7d028013406002000e8064022008), (1021,0x1c0c1e00e607201c00cc064), (1024,0x1c0c1d40e607201a80cc064), (1027,0xed071507903c00e4070), (1028,0x8003e41e00e407083201700a80500264120084), (1036,0x18007d03081780a004d02080e0060020), (1041,0xdc06602f01580a004a024011a08b), (1057,0xf206782f81760b005782b414a08e), (1074,0xf207083601760b7051027c132092), (1080,0xe046af2aa07100c203001780a403e019), (1083,0xf2070836017c0b7051027c132092), (1109,0x55409400e0060029013009002200a), (1110,0x8003e81d00c205e02d8140076020), (1111,0x1c507c83ac1a80bb05b82b413e092), (1123,0x55409700f806e02f01500a4022004), (1162,0xe046af2aa07102fe06101f00bc03e01d), (1192,0x6b10b001fc0fa06102a0124040011), (1471,0x5e02c013c09203e01b807c032011), (1472,0x6801e00dc06002f01680a805200c), (1473,0x8003f81f40e806e0360178076037), (1474,0x8003e81b00c205e02d8140076020), (1475,0x1c40bf04b810007f03380f806002f), (1476,0x756381871028208003e819806002d), (1477,0x8003e81e80c202d012808003a011), (1478,0x76a35785c010007f0388134052011), (1479,0x8003e81e80aa03c01c00c804801d), (1480,0x8003e81e80aa03c010007402800c), (1481,0x1c407c83241700b005782a413e092), (1482,0x7d028013406002000e805002200e), (1483,0x7f03b019c09e04901b80a4048008), (1484,0x70235784600c205a01b807c032014), (1485,0x75638185f00fe07d03a01c40cc03b), (1486,0xf207603981b80cf066832414408c), (1487,0x5001b80c005e01f00c8050022008), (1488,0x8003f81e80e206701b80bc052024), (1489,0x1c40be047010007d030809404001d), (1490,0x63409d02b815807f03e80ec03e01d), (1491,0x6b10e205f810007f03881980c805e), (1492,0x1c40bf01fc0e206102d80c403e01d), (1493,0xf206a033c17c0af050027c134092), (1494,0x7f0308154082037018008003a01a), (1495,0x702357955038812f03080bc03e01d), (1496,0x6b12aa07102fe07f03080b403e01d), (1497,0x702357955038812903080bc03e01d), (1498,0x2300f0054027012007002c00dc03e019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5390064c1554019305590064c007401930fb70064c065c019301370064c03ac019300f70064c06a401930e230064c2ab40193007307204031e018200c7803a8031e0fba00c7805e8031e018600c780af8031e032e00c780118031e018e00c9821980326080e00c98218803260fe600c987db803261d2e00c980788032601ee00c981c980326055e00c987128032606aa00c981b080a12018f00230063c065c018f015f0063c1f74018f00c10063c0314018f07930063c1a9c018f07f30063c0014018f068f0063c03a4018f05d70063c1c74018f00f70063c0d44018f084b0063c0a04018f035d072040316211200c5849c80316126a00c5809b80316006a00c58002803160f3a00c5835480316092200c584c2803160c7200c583f98031612fa00c58ac68031612560968801ac1f74006b0e23001ac03ac006b00350062c246c018b07cf070e4030e0fba00c3883a8030e085a00c383518030e0ebe00c383ad8030e12ea00c387db8030e000a00c383f98030e01da00c380798030e038600c38a6b8030e1c3a00c386d08030e216e00c380b28030e100600c3856b82992017b07dd005ec1bd4017b0415005ec1bcc017b0693005ec1bbc017b001b005ec08bc017b0137005ec0014017b00eb0711401d6017a00758293801d60a9e007583ed801d2017b07dd005ec01d4017b0421005ec1b94017b073d005ec1a74017b073f005ec1ce4017b001d005ec08bc017b0137005ec0014017b00eb0711401d600ea00bd805e8030e02be00c380cb8030e004600b68060c0794018301dd03c9402de0fce00b78074802de1d2e00b78078802de01ee00b78717802de016e0e24805ec1f9c017b1075005ec1a8c017b075f005ec1d6c017b0975005ec3edc017b01d9005ec06cc017b01c3005ec0744017b0919005ec39542861007583f3801d60dea00758379801d60dde007580ec801d60366007580c4801d602be0e968009c001c0027037d0009c3f140027000d0009c21f40027039d0009c0e6c002702c30009c0b04002702bb0009c0afc0027033d0009c53f40027086d0009c0da40027000f0009c004c00eb0233003ac0acc00eb0241003ac44cc00eb0075005ec0214017b00bd0060c02fc018300270240402fe192e1534805ec02f4017f00e307fb402f606d200bd805e802fe0c4200bf8061802fe019200bf8306802fe01fe00bf8127802fe25e600bf81068244a017b0369005ec031c017b00cf005ec0304017b0721005ec1d04017b006f005ec093c017b12f3005ec08341225007581b4801d6073a007581cd801d6057600758a7e801d6001600758017801d6020a00758013812020027037d0009c3f140027000d0009c0cf40027086d0009c0da40027000f0009c001c0027087d0009c0e740027039b0009c0b0c002702c10009c0aec0027036d0009c0ae4002702670009c09b4002708090009c004c00eb0d69003ac127c00eb129f003ac02fc00eb00c5003ac24dc00eb00110acf4004e06d2001387e28004e073a001381cd8004e05760013815f8004e067a00138a7e8004e10da00138009801d6192e00758082801d60afa0075810c801d605a600758166801d6122600758017801d6060600458022801d6017e0075806281c42008b06e50022c02f40db5002f8017801160be60045806281802005f00cb0017c031c0db5001381b48004e1f8a001381ce8004e0736001381618004e05760013815f8004e067a001381be8004e29fa0013889b8004e00160013861e8004e04620013810c8004e06de001381ba8004e122600138009800be0dee002f821a800be0abe002f8355800be017e002f8002800be0e82002f81138044a00270fc50009c53f400270c3d0009c0d64002703690009c030c002700c90009c0334002715910009c14e4002706930009c1b94002700050009c089c0225000b80048002e0dee000b806581882001300cf0004c03340be5000781be8001e1f8a000780068001e10fa000781ce8001e0736000781618001e05820007815d8001e067a00078a7e8001e10da000780098001e005e0007803a8001e06d2000780738001e001e0007889b8001e0012000781198001e047a000781598001e0482000780058001e0372000780428001e008a0007800380396253600e5849780396126600e5849b80396127600e5849f8039601ca00fd81e9803f60a6200fd82b9803f6129a00fd82bb803f60a1a00fd85bb803f6033601328072c039c01cb00cf0072c3be401cb04ff0072c0ef401cb05090072c140401cb12c30072c04d401cb01890072c066c05890007889b8001e06d2000781cd8001e073a0007807e8001e05820007815d8001e29fa000780728001e129a000788b98001e17ee000784a08001e127a0007849c8001e000e010181fb8040611fa0101806380406018201018497804061316010182158040600de0101842580406049e0101897980406049209128003c2534000f00070080c0404023308f5008cc18dc02330635008cc122c02330587008cc24bc023312b5008cc24cc0233019b008cc24dc02330133008cc24fc12750101800380406129a010181b480406018e010180608040616360101801a80406005a010189798040610ba010180378040625fe0101812781c62005b03750016c244c005b0e050016c3c04005b03770016c00b40203123305f54039606d200e581ce80396073600e5816080396057600e58a7e80396019e00e5806180396019200e5807f8039625e600e584898039601ca010181f580406049e020c807fc217401ff006f007fc4bfc01ff024f02ff40396026a00e580038039606da00e58a7e8039606ea00e58489803962a5a00e580c48039601ca00ff81278083201cb057f0072c178401cb0f010072c06740589004581b480116008a00e5831480396018e00e58060803960e5200e583a48039600de00e5812780396109600e5897980396049209128022c0da4008b00cf0022c030c008b00c90022c183c008b06030022c093c008b084b0022c01bc008b02490022c244c25e5) (ReplayFast.packedGroup 3 0xcd80668033e06ea00cf84898033e06ee00c68066c0db4019b0fc50066c001c019b129d0066c2a0c019b12250066c0304019b037d0066c0034019b033d0066c21b4019b087d0066c0ae4019b026d0066c004c019b039d0066c0e6c019b02c10066c0aec019b12f30066c0864019b085f0066c214c019b0a890066c309c019b025d0066c0e4c1d2d00cb81be8032e2b5a00cb82168032e0d4600cb83af8032e0eb600cb88438032e003200cb80028032e1f6e00cb80c58032e12b200cb80758032e01ee00cb849b8032e1c4600cb87128032e1c8200cb81738032e20f200cb81b78032e06c200cb81ae8032e109600cb82be8032e050200cb81248032e11360de68064c0f1c0193055d0064c149c0193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x758a7e801d6067a007581be801d62b5a00758436801d6073a007581cd801d6057600758160801d6058600758006801d6001e0075843e801d6057200758136801d610120075889b801d60026007581b6801d6000e0075894e801d6150600758912801d601820075803a802f611aa00bd8064802f60fba00bd805e8032e019600cd80af80336032e) (ReplayFast.packedGroup 0 0x1d61f8a))))
def a21 : List (Nat × Nat) := [(3,0x1f80f9078038419a0c10248104060020), (4,0x32015c09e03f812008203f), (5,0x3f81900ae04f012008203f), (9,0x1f80f9078038419a0c102080fc060020), (22,0x1da82300f907903841b20a204e02480a8041010007c032008), (23,0x32016c0ae04f012008203f), (26,0x4001c40b005002080f806002000c804401c008), (34,0x3201740b6057012008203f), (58,0xfe07e03e41e00e1066830417c0ae050027812407f02080c004001f), (91,0x8003f81b80bc04101f00ec070030017808003e00e), (95,0x3fc1f20f207203841a80c105f02bc144092), (96,0xe7e0fc07802040fe041), (97,0x3f01e00ce06402a013009004001fc0b4058027012008a04101f00c0040019), (98,0x7e03201500a204902000fe07102c013c09004502080f806002000f806402200e), (99,0xe7e0fc07803381900be05e02e015c0a8051026012409003f81680b0048022810407c03a018008003e019), (100,0x3f01e00ce06402b815009804801fc09004101f00c0040018), (127,0x7c83d41e40e406682f81780b805802bc15a0a204f00e806c01e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb88448032e127200cb849a8032e126200cb80618032e019600cd81fe80336075200cd821980336080e00cd81ee80336198200cd84bf803361f6e00cd803480336125a00cd80768033601ee00cd87288033612d600cd8a1283c020197001d0065c0334019701ef0065c1aa401970097038f4030e0fba00c382168030e0d4600c383af8030e0b7200c381178030e000a00c3807683c0200eb00cb0377401ae0026006b81b6801ae1f8a006b8003801ae253a006b8541801ae244a006b81be801ae001a006b843e801ae073a006b81cd801ae0586006b815d801ae29fa006b8436801ae00ea006b8155801ae2266006b80358030e109200c3897f8030e06c200c380728030e018600e784138039e099a00e7824f8039e1dda00e787758039e09a600e780c58039e184e00e7822c8039e0fba00e780748039e01ee00e7846f8039e06ba00e784908039e1b8a00e781868039e27d60dd48061c01ac0187037d0061c3f140187000d0061c01d4018702ab0061c44cc018700130061c001c0187039d0061c0e6c018702bb0061c0cf4018714fd0061c56b4018702230061c030c01cf00e70077c021c0abd00e7819e8039e1f8a00e78a7e8039e073a00e784368039e05ea00e789eb8039e1c9a00e7816b836ca010f087d0043c2124010f12ff0043c0d84010f0fc50043c0e74010f039b0043c0b0c010f02bb0043c53f4010f12eb0043c145c010f03c70043c14e4010f05550043c1564010f09ff0043c065c010f01370043c0074010f0db30043c3894010f03470043c021c23ed00c381be8030e1f8a00c380068030e00ea00c381558030e226600c381ce8030e00d600c381118030e29fa00c3819e8030e2b5a00c381b68030e000e00c3894e8030e150600c389128030e01ca00c3843e8030e109200c3897f8030e06c200c380098030e073600c381618030e058200c3815d8030e057e00c384368030e06a600c383ee8030e25d600c384598030e13fe00c385398030e062200c386d98030e1e0600c384688030e05ae00c3816d8030e184e00c387698030e1e3600c381188030e1bc600c380748030e065200c387068030e06ea00c380768030e10c200c3813a8030e1b8a00c381a18030e1e0200c28072c562c01cb00c103ca4030e0b7200c382de8030e0b4a00c381ee8030e003a07e48035c01d400d702ab0035c004c00d700070035c0df400d70fc50035c003400d7087d0035c0e7400d7039b0035c0b0c00d702c10035c0aec00d7033d0035c21b400d7023f0035c0dd400d702f50035c081c00d7006b0061c1334018703ab0061c1164018709070061c3bb4018704d10061c11b401870e530061c3edc018700ed0780401ae1f8a006b81ce801ae0736006b8161801ae06fa006b8006801ae00ea006b8155801ae0576006b8160801ae10da006b843e801ae067a006b811f801ae05ea006b8103801ae06ea006b8899801ae0026006b8003801ae2112006b849c801ae126a006b8498801ae06da006b894e801ae1506006b8912801ae20ea006b8a7e801ae2b5a006b8044801ae1226006b805e801ae184e006b81bb801ae0182006b8064801ae0186006b83ee801ae01d2006b8076801ae01ee006b80d4801ae03a2006b8921801ae296e006b8065801ae032e006b8563801ae12fe006b8496801ae019e006b8219801ae080e006b847e801ae0862006b81ee801ae12d6006b8497801ae1e02006b8499801ae284a006b849b801ae1ca2006b894f801ae00d600e580398039617ee00e58a0c81fba019f0c270067c1f74019f00e90067c03b4019f00cd0067c04dc019f06a70067c16f4019f000507804032e082a00cb83798032e026e00ca803ac004c00eb0007003ac0df400eb0fc5003ac003400eb087d003ac0e7400eb039b003ac0b0c00eb02c1003ac0aec00eb036d003ac0cf400eb086d003ac0e4400eb000f003ac0ae400eb026d003ac202400eb0dcb003ac01d4019f034d0067c1334019f04cf0067c0eac019f04590067c241c019f0eed0067c1344019f046d0067c567c019f04d30067c3854019f01ef0067c394c019f0c270067c3edc019f07b50067c06cc019f00ef0067c03b4019f01c30067c386c019f0e550067c3cb4019f0f010067c2014244100758436801d6067a007587e2801d6073a007581cd801d6057600758160801d60586007581be801d6001a00758007801d610fa0075815c801d604da00758404801d6226e00758009801d606da00758003801d6253a00758541801d6244a0075815f801d629fa00758ad6801d6017a00758060801d601920075803a8033e06b200cf861e8033e046200cf810c8033e06de00cf81ba8033e122600cf81bb8033e018600cf80658033e032e00cf80668033e086600cf82038033e11fa00cf82188033e1f6e00cf84978033e035200cf84998033e2b1e00cf804c8033e126e00cf80b88033e02d600cf8a2384a7a019b07dd0066c0074019b00cd0067c1e4c019f06a70067c1fcc019f00050067c03a4019f00eb0711403360fba00cd884480336127200cd849a80336006a00cd8002803360d5200cd824880336130a00cd831c80336045e00cd84be8033601d600cd807b80336125600cd870f803361c4a00cd87208033612d200cd83d584e62019710890065c24e40197049d0065c1bd4019704150065c1bcc0197064d0065c2624019706930065c3edc0197092f0065c0014019700eb0065c25f4019706990065c24ac12d1007587e2801d6073a007581cd801d6057600758003801d60026007581be801d6001a0075819e801d610da00758007801d610fa0075815c801d604da00758160801d6058600758404801d629fa00758ad6801d6017a00758064801d621120075849c801d6126a00758498801d600ea00cb830f8032e0c3200cb84d08032e0be600cb830e8032e0bc600cb87db8032e003a00cb809b8032e000a00cb80758388a017b06f7005ec10d4017b0771005ec1d84017b055f005ec1dbc017b06ab005ec0074017b0fb7005ec04dc017b0005005ec03ac1c45) (ReplayFast.packedGroup 3 0xfc50065c53f40197037d0065c00340197039d0065c0e6c019702c30065c0aec019702090065c004c0197036d0065c001c0197129d0065c2a0c019712250065c0b04019700750065c03340197029f0065c0aac019702990065c0224019700cb0073c039c01df04310077c1a9c01df05bd0077c1c7401df061d0077c001401df07b505cf4039e031a00c28066c3f14019b039b0066c0e74019b02bb0066c0b0c019b00070066c004c019b14fd0066c0df4019b000d0066c0824019b00750066c0afc019b0c970066c0db4019b129d0066c2a0c019b12250066c0b04019b033d0066c21b4019b01050066c0494019b070f0066c0e24019700cb0066c10c4019b06a70066c1d6c019b071d0066c0074012d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73815f801ce067a00738a7e801ce2b5a0073864b801ce0412007382b1801ce0afa0073810c801ce06de0073816a801ce05ae007381ba801ce1dd200738065801ce0a4e007381e3801ce0aaa007382ae801ce0a72007382ac801ce1f6e0073800e801ce03de007380c6801ce01d60073807b801ce035200738711801ce1c8200738039838aa0197) (ReplayFast.packedGroup 1 0x1ce00d600738009801ce000e007381be801ce1f8a00738006801ce10fa007381ce801ce073600738161801ce0576))))
def a22 : List (Nat × Nat) := [(53,0x7f03f01f20f007083341820ae0500104060020), (57,0xfc07c83c01c20cd06082b81500a00490104060020), (58,0x1f80f0067032015c0a80510248120084024011408203e01800b8040019), (67,0x7c83c019c0cd06082c015c0ad054828813009204801fc09004101f00c0040018), (94,0x3f81f80f0067032015c0a804c02400fc04802080f8060020), (97,0x1f80ce06402a0138090038816009c04802080f8040019), (101,0x1fe0fc07c83c01c20ce066830415c0a805102480b005002080c0040019), (103,0x39f83f01e00c8054028813809204001b80b004f024010407c0300178080032011), (114,0x1cfc1fc0fc07903c0102041)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3981cf800e61c4a00398720800e6287600398102800e606c2003981ae800e60a8a0039818f800e625fe00398427809fa0047037d0011c3f140047000d0011c00ac004702b30011c44cc004702ad0011c090c004702330011c004c004700070011c0e740047039b0011c0b0c004702c10011c0aec004702bf0011c0cf4004714fd0011c21b4004700390011c325c004707150011c04140047070f0011c01d4004703890011c01a4004704330011c101c004704310011c0fb40047042d0011c330400470fb70011c008c00d700f70173401a61f8a006981ce801a607360069815d801a60582006981be801a6001a00698015801a6056600698a7e801a6057e0069801c801a6192e00698044801a606ea00698899801a6055a00698387801a6071200698161801a6000e00698009801a604860069838a801a600ea0069819e801a610da00698082801a600d600698353801a60eb60069838e801a6000a00698034802e608a60b348044c21f40113033d0044c21b4011312f30044c02240173085d005cc0b54017302d706de401ae06fa006b87e2801ae001a006b8015801ae0566006b8899801ae055a006b8a7e801ae073a006b81cd801ae057e006b8160801ae0072006b838a801ae047a006b8121801ae0026006b8003801ae0576006b8061801ae026e00ca801cc1f740073037d001cc3f140073000d001cc00ac007302b3001cc44cc00730007001cc0e740073039b001cc0aec0073023d001cc309c00730241001cc0ab400730243001cc08cc00730013001cc0db40073129d001cc2a0c00731225001cc41d40073087d001cc0b0c007302c1001cc0cf4007314fd001cc21b4007300e5001cc03a4007300ed001cc03c4007301d1001cc01ac00730075001cc02f400730039005cc52dc01730431005cc1a9c0173075b005cc16f40173061d005cc25940173001d005cc397c01730005005cc0f8401730d5d005cc00ec01730f01005cc1ffc2069006b8003801ae1f8a006b81ce801ae0736006b815d801ae0056006b811e801ae184e006b83ee801ae0026006b8a7e801ae06da006b894e801ae1506006b8912801ae01ca006b8074801ae01ee006b8076801ae06fa006b8006801ae0566006b8899801ae0482006b8156801ae0486006b8119801ae10fa006b8160801ae057e006b819e801ae10da006b81cf801ae05ca006b8642801ae040a006b8454801ae0112006b81ba801ae05e6006b8489801ae00d600b98163802e607ba00b981f6802e6022a00b9850d802e602ee00b98128833020113087d0044c0cf40113086d0044c4bcc011308cf0044c2174011302db0044c0b641b79006b8454801ae1f8a006b8a7e801ae073a006b81cd801ae057e006b8642801ae05ca006b81cf801ae0586006b815d801ae10da006b8179801ae1226006b8163801ae022a006b81a4801ae02ee006b846a801ae041a006b812a801ae04a2006b81b0801ae11a2006b8039801ae22b2006b8002801ae0712006b871281a4a00730c27001cc1f74007300e9001cc03dc00730075001cc02f40073018b001cc00e400d703750035c4bcc00d7085d0035c4bfc00d703610035c389400d7001d0035c0fb400d70023021640076003a006b800c818620073018b001cc309c007307dd001cc03a4007301d1001cc030c007300cf001cc10cc007303ed001cc3cbc00730b070063400ae0026002b8003800ae06fa002b87e2800ae001a002b843e800ae073a002b81cd800ae0586002b8160800ae0576002b81b6800ae067a002b8a7e800ae10da002b8035800ae04ce002b8a6d800ae2266002b815c800ae053a002b8147800ae052a002b8044800ae0402002b8424800ae01ce002b8776800ae1dd6002b8268800ae08da002b8269800ae0902002b8253800ae2012002b8777800ae08b2002b897f800ae184e002b8042800ae0056003980d9800e6007200b983e1802e606c200b98131802e6113200b88044c01ac0113033d0044c21b40113037d0044c3f140113000d0044c21f4011302670044c0ae4011302950044c536c011300130044c001c0113039d0044c0e6c011302c30044c0b04011302bb0044c08fc011303750044c0bd4011302070044c022401fb04cd007ec241c01fb04d1007ec120401fb04a7007ec116401fb03ab007ec3edc01fb0e53007ec03b41f41008987e280226073a008981cd802260586008981be80226001a008980358022604ce0089815d802260582008984368022610fa0089819e80226047e0089817a80226040e008981ba8022629fa008981b680226000e0089894e802261506008989128022605720089814e8022601ca0089814a80226051e00898a6d802260026008988448022612720089849a80226126200898ad680226011200fd807e80406078e010182aa804060aba010182af804060ab2010184cd804060a9e010185a6813ca01fb0c27007ec1f7401fb00e9007ec03b401fb01d1007ec01cc01fb00fd0080c1c7402030bb5030e403f6018600fd805d803f6000a00fd8219803f6086a00fd81f6803f61e5e0420805dc1aa4017706ab005dc178c01770f2f034e401ce21120073849c801ce126a00738498801ce1e0200738702801ce0af200738015816ba00d7037d0035c3f1400d7000d0035c21f400d7039d0035c0e6c00d702c30035c0aec00d702bf0035c0cf400d714fd0035c21b400d7006b0039c01cc0177026d005dc2124017702b9005dc0a64017700e7005dc03bc01770827005dc3bac017700bb007ec375401fb12eb007ec3b6c1b8900ef864b815f201cf02d50073c0b5c1b6500738035801ce002600738003801ce06fa007387e2801ce001a007381ce801ce073600738161801ce057600738436801ce00e600e782668039e093e00e784838039e1dda00e787758039e09a200e787f18039e08da00e784828039e0fb600e787db8039e08b200e784958039e090200e780758039e01da00e780668039e271600e781388081a019b07b50066c394c019b00190066c386c019b0e210066c00a41af5) (ReplayFast.packedGroup 3 0x243000cc004c00330007000cc0e740033039b000cc0b04003302bb000cc0afc0033033d000cc53f40033086d000cc008c00330527000cc0f1c0033055d000cc14e400330559000cc3edc003300f7000cc00640073055f001cc325c00730715001cc04140073070f001cc155400730545001cc0e2416690019801580066048200198003800661f8a001981ce8006607360019815d800660046001982ae800660ab200198009800660a4e001987db8006601ee001981198006621120019849c80066126a001984988006613360019829c800660486001981e3800660032003981be800e6001a00398159800e6226600398156800e6047a0039843e800e6067a00398a7e800e610da00398064800e60316))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2383348008e0eba002382628008e210e002384ba8008e0b72002380618008e0c32002380028008e296e002384ac8008e17ee002383da8008e06ea002383ff8008e1c360023885b8008e126e002389798008e2862002381a88008e258e00238429856e20033037d000cc3f140033000d000cc00ac003302b3000cc44cc00330241000cc0ab40033) (ReplayFast.packedGroup 1 0x2386138008e0fba002380748008e03a2002380798008e01da0023883a8008e0d46002383af8008e0ec2))))
def a23 : List (Nat × Nat) := [(12,0x7e03e41e00e1066830415c0a80490104060020), (14,0x33819009e02400bc02200f), (17,0x2000fe07e03e41e40f007203381900be05c02a013c09c04802000e204e024011408203e0180080032011), (21,0x1f80f9078038419a0c10500104060020), (57,0x4601900b604f02700b00480208080032008), (93,0x5f81fc0fc06402e815009e038813c090028), (102,0x2bf04602200e106402e012603801800bc05202000f8074032011), (115,0x1a20cd062830415a0a9), (119,0x2000ff07c83c81c20d40680334140092)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p24 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5819e8001629fa00058436800160032000580dc80016017e0005807280016000a001b82938006e078e001b822b8006e0ab6001b82ae8006e0a2a001b82ac8006e1336001b82aa8006e0abe001b87db8006e00360023809b8008e0312002380af8008e01d6002380788008e0352002380e88008e1c3e002388bb8008e1c5e002388ba8008e1c56002382258008e0f520a368002c53f4000b036d0002c4a74000b0a830002c4894000b00e50002c0e74000b039b0002c0aec000b0c270002c0b0c000b02c10002c1f74000b00e90002c03b4000b00f10002c008c000b076b0002c10c4000b04cb0002c1e54000b06a70002c1d6c000b05bd0002c1874000b09550002c397c000b015f0002c00140053001b0014c4594005309650014c00ec005300370014c3c04005303e10014c00a4007307ff09364008e184e002383ee8008e01d2002380e88008e004600398219800e6086a003981f6800e6085a003980c4800e602be00398797800e61d2e00398210800e6072600398127800e605120039842784bfa00470c270011c1f74004700e90011c0744004700eb0011c008c00730137001cc00e400d303750034c4bcc00d3085d0034c4bfc00d3024f0034c02ec00d300050034c1a6400d30e230034c006c0bb100398613800e60fba00398074800e601da00398844800e612720039849a800e612620039801c801a6000a00698355801a60bc60069800d8031200730137001cc3c0400730035001cc006c0af1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5800980016073a000581cd800160576000580038001621120005849c80016126a000584988001606da0005894e800161506000589128001610fa0005816080016057e) (ReplayFast.packedGroup 0 0x5815680016047a00058121800160466))))
def a24 : List (Nat × Nat) := [(2,0x1c507e03e41e00e106683041600ad05402881420980490104060020)]
def s25 := carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits4 (runProg 6 (evenMask 34) (s24,get4 s24 0) p24).1 a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step24 {f : Nat → Bool} (h : Good4 f s24) : Good4 f s25 := splice4 h ok24

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s25 := by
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
  have h25 := step24 h24
  exact h25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2797 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2797 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2797 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2797 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2797 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2797 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2797 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2797 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2797 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2797 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2797 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2797 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2797 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2797 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2797 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2797 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2797 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2797 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2797 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2797 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2797 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2797 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2797 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2797 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2797 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2797 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2797 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2797 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2797 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2797 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2797 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2797 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2797 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2797 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2797 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2797 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2797 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2797 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2797 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2797 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2797 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2797 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2797 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2797 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2797 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2797 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2797 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2797 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2797 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2797 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2797 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2797 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2797 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2797 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2797 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2797 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2797 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2797 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2797 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2797 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2797 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2797 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2797 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2797 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2797 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2797 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2797 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2797 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2797 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2797 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2797 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2797 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2797 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2797 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2797 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2797 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2797 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2797 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2797 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2797 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2797 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2797 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2797 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2797 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2797 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2797 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2797 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2797 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2797 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2797 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2797 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2797 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2797 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2797 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2797 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2797 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2797 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2797 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2797 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2797 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2797 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2797 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2797 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2797 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2797 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2797 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2797 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2797 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2797 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2797 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2797 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2797 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2797 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2797 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2797 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2797 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2797 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2797 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2797 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2797 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2797 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2797 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2797 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2797 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2797 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2797 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2797 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2797 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2797 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2797 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2797 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2797 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2797 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 25, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2797 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8537) : outRef i%2≠0 → outRef i/2<2797 ∧ newAt (outRef i/2)=i := by
  by_cases he0_67 : i<4288
  · by_cases he0_33 : i<2112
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
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
    · by_cases he33_50 : i<3200
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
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
        · by_cases he41_45 : i<2880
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
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
      · by_cases he50_58 : i<3712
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
        · by_cases he58_62 : i<3968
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
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
  · by_cases he67_100 : i<6400
    · by_cases he67_83 : i<5312
      · by_cases he67_75 : i<4800
        · by_cases he67_71 : i<4544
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
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_79 : i<5056
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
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
      · by_cases he83_91 : i<5824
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
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
    · by_cases he100_117 : i<7488
      · by_cases he100_108 : i<6912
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
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
        · by_cases he108_112 : i<7168
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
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
      · by_cases he117_125 : i<8000
        · by_cases he117_121 : i<7744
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
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
        · by_cases he125_129 : i<8256
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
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
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8537 → wantedMask (newAt (0+i.val))=get4 s25 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8537 → wantedMask (newAt (64+i.val))=get4 s25 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8537 → wantedMask (newAt (128+i.val))=get4 s25 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8537 → wantedMask (newAt (192+i.val))=get4 s25 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8537 → wantedMask (newAt (256+i.val))=get4 s25 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8537 → wantedMask (newAt (320+i.val))=get4 s25 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8537 → wantedMask (newAt (384+i.val))=get4 s25 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8537 → wantedMask (newAt (448+i.val))=get4 s25 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8537 → wantedMask (newAt (512+i.val))=get4 s25 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8537 → wantedMask (newAt (576+i.val))=get4 s25 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8537 → wantedMask (newAt (640+i.val))=get4 s25 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8537 → wantedMask (newAt (704+i.val))=get4 s25 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8537 → wantedMask (newAt (768+i.val))=get4 s25 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8537 → wantedMask (newAt (832+i.val))=get4 s25 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8537 → wantedMask (newAt (896+i.val))=get4 s25 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8537 → wantedMask (newAt (960+i.val))=get4 s25 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8537 → wantedMask (newAt (1024+i.val))=get4 s25 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8537 → wantedMask (newAt (1088+i.val))=get4 s25 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8537 → wantedMask (newAt (1152+i.val))=get4 s25 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8537 → wantedMask (newAt (1216+i.val))=get4 s25 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8537 → wantedMask (newAt (1280+i.val))=get4 s25 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8537 → wantedMask (newAt (1344+i.val))=get4 s25 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8537 → wantedMask (newAt (1408+i.val))=get4 s25 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8537 → wantedMask (newAt (1472+i.val))=get4 s25 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8537 → wantedMask (newAt (1536+i.val))=get4 s25 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8537 → wantedMask (newAt (1600+i.val))=get4 s25 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8537 → wantedMask (newAt (1664+i.val))=get4 s25 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8537 → wantedMask (newAt (1728+i.val))=get4 s25 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8537 → wantedMask (newAt (1792+i.val))=get4 s25 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<8537 → wantedMask (newAt (1856+i.val))=get4 s25 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<8537 → wantedMask (newAt (1920+i.val))=get4 s25 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<8537 → wantedMask (newAt (1984+i.val))=get4 s25 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<8537 → wantedMask (newAt (2048+i.val))=get4 s25 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<8537 → wantedMask (newAt (2112+i.val))=get4 s25 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<8537 → wantedMask (newAt (2176+i.val))=get4 s25 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<8537 → wantedMask (newAt (2240+i.val))=get4 s25 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<8537 → wantedMask (newAt (2304+i.val))=get4 s25 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<8537 → wantedMask (newAt (2368+i.val))=get4 s25 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<8537 → wantedMask (newAt (2432+i.val))=get4 s25 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<8537 → wantedMask (newAt (2496+i.val))=get4 s25 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<8537 → wantedMask (newAt (2560+i.val))=get4 s25 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<8537 → wantedMask (newAt (2624+i.val))=get4 s25 (2624+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val)<8537 → wantedMask (newAt (2688+i.val))=get4 s25 (2688+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 45, newAt (2752+i.val)<8537 → wantedMask (newAt (2752+i.val))=get4 s25 (2752+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2797) : newAt i<8537 → wantedMask (newAt i)=get4 s25 i := by
  by_cases he0_22 : i<1408
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases he6_7 : i<448
            · have h := newPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases he8_9 : i<576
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
    · by_cases he11_16 : i<1024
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
          · by_cases he14_15 : i<960
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases he16_19 : i<1216
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · by_cases he20_21 : i<1344
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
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
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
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
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases he33_38 : i<2432
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases he38_41 : i<2624
        · by_cases he38_39 : i<2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_42 : i<2688
          · have h := newPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
