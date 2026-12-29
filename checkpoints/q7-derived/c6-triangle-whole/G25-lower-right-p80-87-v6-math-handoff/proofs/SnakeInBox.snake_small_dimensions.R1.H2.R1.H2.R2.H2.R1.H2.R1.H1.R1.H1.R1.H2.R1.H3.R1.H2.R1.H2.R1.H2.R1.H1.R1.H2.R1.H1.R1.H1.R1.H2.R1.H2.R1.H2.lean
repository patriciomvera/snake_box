import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x506c0f35051412503a1648572152851e138847611083ea0df2e751c44b0cb5740a4b474618b4c40652682d3d01f45d4e7923a490b3a78d431bbc6de0e70d62843027e3a40e8f3598161357415e357026e24008ff0564717055c1ea0ba8395051c142095c2540dfc3000bcc2ec090c1f2 else (if page < 2 then 0x844e0e356b15ad2d7cb732d855732dbd5fa2dc562128f8a4728f5505587950384108b422ed49716205821605493161458453fc586557d48f53f14fb85514320df037b0c3830d507030c5065418505d4160a194ad52b1494085c216504c215503d409510943c50e40f903e142003d941d else 0x86da17485aa14e849211658c163249f528858912874a316265b7617f464919857fa1b4867217285a2156853213c848a0fe83916ca850e10940d50464121034412958541155805b0504756096da3d9cf663dc4001543950d5b621b0869e130397ce64527e19b865a171855614b84ee121)) else (if page < 5 then (if page < 4 then 0x48fd14b45851524539acb6b65df36b75dfa7925dc9652d94a6525e2a6521e277899dcd621588477158827701a7d6a45c2b6a79c4272adc8d64f9c8864edc856f058706fb5bec61b5a176821a0466c59a5667991f64798ee4ebd3b687121c186de17585ae1638566125845d32659121c0 else 0x80e207d7a35e167f2dd1571c1c766bb5af05549542552154366fdf907e3d9be7e39f8c7f55fd07f3d8fd63f1f897e21f847e09f9d6225f9f7e7942950a1430509d42f50b942650b542c50add204fb93f64fa53fb4fb13f54fe5d0c7a0dcfe7b35e7c7c45d067a01ecb48f924c4911241) else (if page < 6 then 0x1190460114044f113044a10b84a7127441a11a445712c448a4e99f80501d77b5d757595cfd73a5bdd6ea5b796d25b156b35929635589d61656f550f528d44b4cb12d5435d0513dccea639a4d7334b0ce32dd4919230872b19583b30c4821d05b1f7a8179f588249f207c89f2c7b61edb else 0x5cb46495c1c64859c966c598565b546063653c54e9536063051fd47851cd46b18a946118a545718a122d48a921d48491f544f512a184461044210fd3fe4fe53ec46013e505ff3caccdf3374ccd32fccb817609e6275c9a820f87fe13044b012bc4a51284496124848e12344861210481))) else (if page < 10 then (if page < 8 then 0x2a24a7e29f4a7b29e8a7929d8a7529bca6b29a8a69298ca622bb0a58295cab82950a962a149e527509d327249c526f09ba26d49b226c49af26a89a1268098925b096925a0965252c946260097320e4827209881d205c80b201880220047f71fc87f11f487c11ebc7ae1eb482c5d7c651 else (if page < 9 then 0x44c9120325d112325910943f90e63f98fdb3f24fbb3220fb2321cf953e10f1f3c64f033be8eef31e4ed43b1ceb63804dfa37b4ddc3700db13684d892c50b032c08b002bdcaf02b9cae52b7cadb2b68ad92b3cace2b34ab42accab22ac4aa32a88aa12a7ca9d2a50a912a40a8f2a38a8c else 0x3aacea93a9ce0d381ce0037fcdf837ccdec37a4de8379cde43780dde3748dd13740dbf36f0dbb36dcdb036b4dab36a8da936a0d9f366cd9a3664d973658d933649760337170c3351708334d6ff59d5662597152b5494cc153d94ea5390cba51e546c32cd46232c945832c4ca248211ff)) else (if page < 12 then (if page < 11 then 0x43fd0f843d90f543d10df43790dd43710da3fd0feb3f8cfe23f60fd23f44fc73f10fc33efcfb93ed8fb53ed0fb33eb4fab3ea8fa93e3cf8e3e34f8c3e2cf8a3df8f7c3decf7a3de4f773c94f173c58f0c3c1cef83bd4ef13ba8ee83b9cee63b3cecc3b2cec23b00ebf3af8eb03abceac else 0x9c0158052012f03ac278882a2025ca97065bf166a5981659596165454c15235489517544d4f053a14e153814de535d4d4534d4c653094c0519d45b514944e5135229487121b486520e483520348091fd47e91f047bd1ee44e112944a1126446d118445d10d443110b44191024405100) else (if page < 13 then 0x61fd81757ad0d55ca57255c90ea53a916db5b5cd6f35c8d715b08d7051216bf5af4d2750914235088cd75b716c35b00918245d62252e472a1ca55fb1ca15f851146ba507d41e02952cc28dcf5c49608ad39491711af4d2b475c6b834950d634910d24340d1c31d0c6631946ab17145b5 else 0x82260878215dd681d9dab7e69f997571d857611d8381c206c7275fd98131fd88129c08701e03180bdbd07e61f966cbdba26e860326e82027808d7db7321e587c35efc6ed9dae76a9ebd76a1eb67685d7375add60757dbc06e41b486ce5b3864b99236221872619181a5fe17ec6d7d944)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x87ea1f887de1f687d61f487ce1f287c61f087bd76300e9c1b4984b8467cd8497b79edf756db166cb99f46e79147553923b6d3858b5dd18304f1ce1369946cb234d9d76ea11892e49b3f402d7b26eddd535edd0095e506cd2fddb1434f52f041fd0746f6d26e69b578f75ee07478ede3a else (if page < 16 then 0x4bccf3f41358cf6d361fe554c06c7531d51764d83601a57b3738dab7817cc60317cc5d315801000951683ffcf3138592502934c633188b2a5a095c857d555827dc8465ad56bb5af16a65a9561b58695de57754f800b45b35c596d65b556d401314865c897235de5770882e20387f21fb else 0x7b75eed56f00606ea83e20fee207104c843132d6943f789f24abd7125a49b576d3d46546a5790410045c70d40675e9d29b4021d550a0d7b6485170f54288e15a622006f3ce1f60d4b37293d8e267e404a00dd975551010865657fc2f8d51241044a053452ae5a64c3f55f059132452b6)) else (if page < 19 then (if page < 18 then 0x33f81c407042d50b992ec4bb43370d0d08542050820d6836606302940a986760ab817d67e981f62cde6e60bd8c162f9e227be1ef37bbdef158a1f4d70519dd62459f076d02dc632d8ad625d95a7bc1f477d21f4a67859e8612d8b7762dde47ec1a4b66299877659e4862c5e386625778 else 0x49b5ecf62b9e125a4414543518816469c7a320dc32658995e62f5cc061e9c626a259e5089111557cc22508a411977c11ec725d98212a5ec36111f097c1da0c2e708d56720bd3287488e197102e4a900e52fc8b5d09e99cd3da02b02b90dd43f04fc01fd12b94ac035f2fd8bf82fd0ce9) else (if page < 20 then 0x4bbc1d242196b4571964e8080b5e3e18f875a9d251521d55953e54fa3ccce1855695df5a0561c494916a40054885724d8c59454ca56d17916ad972f76248d05711d8869e4fcb3f7d1445dd48eb59f4aca57341655c411464ff0cf82e282744aa4d3406a02b70aa4e264a18d5319e4f63 else 0x286dba9363d45951688444ae0711417557b15cdc530c796b83aa04f2364402c339a205016c52549c82aa0a8d15b513c65d01cc5e4573957f016403300c00616c1c6585cc620854f57b55a38be457015c5690c3560a4dd6d59fd58d4f6830a0d39565561c20b2a95cad75e5c7c73cd27f))) else (if page < 24 then (if page < 22 then 0x555555614fd3fd55980704bd47db3968e2c4bd81b74111c115c5404b41ccafc38d56973e5ccfb41e49d00d899ca28041e68804f342fc1ac2340527e5ae4e375b952b36ab9d9227d0e203a8492c1cd074d1da94db3ae929c5a0056d143451a7651de167b95cf138007815b96a32b2de7f else (if page < 23 then 0x2f54f536718b8b6939bac313526528783290d1c2df0ae436e37c0b302f483360629274492d15d6c98bb33cd40cf2cb503a41a99735f3ce2f4b617aa67244ee40dc07103bd1ed217d6b70151be4022c07601d15781a0033c0245a965f05b2007391c53d4115354f954915013a954e9d7a else 0x33cccf2782926c13590801bc12564a2485749e527a0cf82d23d81507538c58c2be4eb4741567453d515c2d9dabc473d2776ae085662e9ac4782d7625c384b4104876f24c4ffc5c28fbd5704e043848fe87589daf13317112c989f57ad4ce701f005a1658b216be5b275f2405c0d7435e)) else (if page < 26 then (if page < 25 then 0x4c157da4c11dda152d2374c093074c0dddf77d93014c0169c2e39262225507207203342eec2d36c8db240da4e75065895a0c4c5642f41b1308859d16cac5083871b216a056931e78e1b495452839d0381679dd8c41888c92fb46df3900beb21f854f377d4ce3f654c1546d2b759304e1 else 0x2e943d72da1a954ed15d1247c0724b993b80ff112375c930f48c1cb14c713164550b864f9930e2e1d30d6a993f2148c2c74f54b562ee10667639df92e6dd8d6075d7e4179004401408d024103f747c0652e2157a561123c477157954792fd53753a8369505040f504915a1de04589306) else (if page < 27 then 0x2eb8a1a2f50bdf2ee91db2e553d62a6c34a4f8116640f130b30f100756d514077c445e116cbe51dfd0692e88f3a5f3889239217ac4c815672f800a238e531a5f2cbdc5a7503956397d15f40d3140750d84180e7a38ad2e935d121638780ed54e0b3167f5d994c41e4b2cd80954450b6e else 0x220d4f5cbbd6c44b852e00b814f7d2174168bb110ad236593c2db2ed0def7810b792a70e464f797d20c957c02ef82cf0b784272e913dd41ad7be5f2906c2f9d5405e945946bf52542e8d05f2f2cb7e41a0d8e2dfd0e32ed4b9806fcbec5fe8b7c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x87f21fc87f21fc87f21fc87f130087f21fc87f21fc2e2178887f0b8c0b656842f6140d5ed93bb6bf4f7d2b390ef2e2c03a87f102149221fc503a1fc33c552366e8d734ba92e94111b1a027db162ecdb175eb0b954bccb3d6c4926458d12e81d080002e91b1b2ea01bc2e98ba32a08bad else (if page < 2 then 0x3fd61fc35b61fc2df61fc87f0bb187f21fc87f122387f21fc77761fc87f1d5545721fc38aa1fc87f115244161fc2db0b8387f10b487f11134f4d13254d1ddb58d61fc4c152242e5168b2a3cb845b58bce2e88bdf501c36787f21fc87f153887f21fc6c511062ec86735a0a1fc75061fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc)) else (if page < 5 then (if page < 4 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc) else (if page < 6 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc))) else (if page < 10 then (if page < 8 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else (if page < 9 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc2e6a1fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc0d1e1fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f0b9b87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc)) else (if page < 12 then (if page < 11 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc) else (if page < 13 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else (if page < 16 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc)) else (if page < 19 then (if page < 18 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc) else (if page < 20 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc))) else (if page < 24 then (if page < 22 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else (if page < 23 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc)) else (if page < 26 then (if page < 25 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc) else (if page < 27 then 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc else 0x87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc87f21fc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3140aa04d022e2812408a005c5032812408b8a05502481171409a049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418204101f80e70408203f01eff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bce817407a01f00f00760320154e817407a01f00f007603200d7b01d80ac037ec07e03b015cd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b6f017809c01fbc05e02b013cb423bd80bc05600bd602f01680afb01780b40579c06e02f013ee02f013801f380bc052027bc052027003ee02f014809fb00f806c0176c03e01d00df601f00e806eb80dc02e007ae03700f805eb807c02e007a201100680268804401e00d9e02f00f803e780bc01e007bc03e00f003cf017803c0177807c01e00bbc03e011007cd016807401b3405a011006da01d0088036d008803401748064022009,0xbce0b9f0b700b410b120ae30acd0ab70aa10a8b0a750a5f0a490a330a1d09b9098a095b092d08ff08d108a308750847081907eb07bd078f072b06c70699066b060705a3053f051104e304cd04a004720445041703ea03bc038f03620335030702da02ac027e0250022201f401c60198016b013d011000e300b50087005a002d0000) else (if page < 2 then (0x58423b61088e102e81640a3840be059028df02b813c03ffc0c205f00fe102f813c03ffc0c205f027e102f815c03ffc0c205f02be102f816c03ffc0c205f02dfd02e813403bf40c205d00ee102e813403bf40c205d026fd03081740b7840ba05b026d64237840b204900ce102c815c033840b2057024f10308144023c40a2049008e10288124023c40c2051024f10288134023840a204d008f1030814409b840a204f008f1030814409fc40a204f024f1028813c09b840a204f026d3c25f4e06701b80bc050027812808d4e06701b80bc050027812801d4e06701b80bc050027811801db409a045006dd026811401bb40ba04d022d1026811401bb40a204d022dd028813408bb409a04b022dd026812c08b3c09a04b005eb02781340976c09e04d025f10348144093a4092045004d90248114013a40b2049022d10248114013640a2049022d9024811c08b9c0ae04f023e702b812408f9c09e049023e2819408a005c502a811400b8a06502a81171409a045002e2819409a045,0xbc70bb10b9b0b6d0b3f0b110ae30ab50a870a590a2b09fd09cf09a109730945091708e908bb08a508770849081b07ed07bf079107630735070706d906ab067d064f062105f305dd0579051504b104830455042703f903cb039d036f0341031302e502b70289025b022d01ff01d101a301750147011900eb00bc008d005e002f0000) else (0xbe8586fa141be84eefa12dbe847efa11dfa07b0368177e81ec0ea05dfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aeee145fe07702b80dff81dc0ce037fe077033815ee2161b8853ee2141b884eee212fb884b6e2129b8847ee2119b88447881bc0da069b784aede11bfe06f02780bff81bc0ce02ffe06f03580bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06bfa06d02680b7881b409a02dfa07103680b7e81c40da04dfa06d0358137881b40d604dfa07103681aed215fb48566d2127e206902480a7881a40ce029e20690338126c214fb08536c2141b084bec212db084a6c211f,0x8c808b2089c08860870085a0844081607e807ba078c075e0730070206d406a6069006620634060605f005da05c405ae05980582056c05560540052a04fc04e604d004a204740446041803ea03bc038e03600332030402d602a8027a024c021e01f001c2019401660150013a012400f600c8009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x7d02f01760b205502680757c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02f81700b7053025806d820b10548247041620ad048e082c415a0a9c105882bc123820b105782a7041620af056f782bc1560a7eb05782ac117760af055822fac15a0ab045f582ec15a0abbb05682ac117d60af05682aeec15e0ad055f382dc15e0a7b7057829c10fce0a9053821f9c16e0a9053d782a414e087b705782a414f820a104c82470414209d048e0828413a099c1050827c123820a104f82670414209f04eed82ec13e09bdb04f826c117b60bb04e826eec13a09b045dd827c13a09bd9050826412b6e09f04b821f5c13e09904bdb827c1320979f04c825c10f9e0af04f823f3c15e091047e7827c12208fcd056827411b9a0ad0488236b413a091046e6824411a08bad0488234117920a904c8226040fa061020c081f40e2041bf85f6fe171bf8586fe141bf84eefe137bf84befe11fbf8477f81ec0de03ffe07b037817efa171,0xb870b310adb0a850a2f09d909aa097b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b504860457042803f903ca039b036c033d030e02df02b002810252022301f401c50196016701380122010c00f600e000ca00b4009e00880072004400160000) else (0x7f83e41ee0d7ff07c83dc1cffe0ef06782bfe41d20c9054fc83a41ce0c9ff06f833c13ff20d90648267e41b20d704ce8833c192091d10678334123dc0de068033c1940c602777034019e0ca063023809ddc0de068033c19408e02777037819e0ca063023809da20cd0628237b41a20cd062ee834419a0c5cd065831411bda0cd06583174419a0cb062f5836c19e0cbeb0678334197b60cf066832f641920c5044e8832418a089e9068832418bb20d10648317a41920c7062e8832418e0c5d1067832418f9e0c9063821f9c19e0c9063eb833c1920c7e5062821408baa0c50428117941aa0c5022e6831410a045e5066831408baa0cd06281172418a085022f2832418a045d5064831408b9a0c90628116000c105f02f01700b00504041820a1020c041820b1020e082c414204180830417e041c105f8284083820bf05881070417e0bd020ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7be05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403a,0xd230cf40cc50c960c670c380c090bda0bab0b7c0b4d0af70aa10a4b09f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e052f050004d104a2044b041b03eb03bc038c035d032e02ff02d002a102720243021401e501b601870158010200ac00560000)) else (if page < 6 then (0x3c017409003800e8021900ba0480120074010f005702400e002e0087002b812006001700432015c09002400b8021740ae04800e805c010c8054024009002800870028c12006000867028c12004e0086402400900230085d028c12003a00857028c12002e00878024c12007000864024c12004800867831418204f02281078a0c4e28113fc0fff607bf903cfb81dfd40ebde06fed036f581afa40d3ce067e5032ef817f740bbb605bd902ce881473409b92049c7023df80fef407b66033af017d680b6ac05752029a7013d280968c0473e01f9b00dcc80665c02f260138f007c68036240130e0078083fc1f20c1ff07b83bc1bffe0fb07b82fffc1f60f7077fd83ac1b60bbff07d836c177fe0fb07582efe41ee0e705bff83e41ee0b7,0x8de0895084c080307ba0771072806df06a30667062b05ef05b30577053b04f204dc04c604b1049c04870472045d04480433041e040903f403df03ca03b503a0038b03760361034c03370322030d02f802e302ce02b902a4028f027a02650250023b0226021101fc01e701d201bd01a801780149011a00eb00bc008d005e002f0000) else (0x3f812607e039ff03c00fc070009fe03c012607c0387e03c00f8070009ff038012607e0307e038012607c03070024c0e6060f0070024c0e0060e0067024c0c004ee0067018009c013fc066024c0f804ccc04981cc099c00cc0498180099c00cc0300130027f80c804981f0091900930398123c0190093038012380190093030012380190060024004f3819009302701233819004e024004f3019009302601233019004c024004ff817409303f00ebf017409303e00ebc017409303800eb8017409303000eb2017409302400ebf816c09303f00dbc016c09303800db8016c06001b004f3816c04e01b004f3016c09302600db2016c09302400dbf815c09303f00bbc015c09303800bb2015c09302400bb2015c048017004ee815c09301d00bad815c036017004ff815809303f00b3f812607e011fe024c0f8023e0049818004798093026008f20126048011dd027807401e009fe027012607c00e78027012607000e64027012604800e7f026012607e00c64026012604800c7f03f012007e03e0043f81e009003f01c0021f80f004801f00e0010fe07002400fc06000878038012007003000438019c0900300138021fc0cc04801f8098010f006602400e004c0087003301200600260043201200730240043801900900300120021980c80480130090010,0xf1a0eeb0eaf0e730e370dfb0dbf0d900d540d180cdc0ca00c710c350bf90bbd0b8e0b520b160ada0a9e0a620a2609ea09ae0972093608fa08be08820846080a07ce07920756071a06de06a20666062a05ee05b205830554052504f604c7048b044f041303d7039b035f031602cd0284023b01f201a90160011700ce009200490000)))) else (if page < 10 then (if page < 8 then (0x2d815c09e01b00b803d5809e03980b003de00ac04f01c005801ece056027809c02c00f6602b013c04c016007b2015809e02400b003d6c0ac04f00d805801eae056027805c02c00f7f02a013c07e014007aa013c073014007bc015009e03800a003dc00a804f018005001eb6054027806c02800f5702a013c02e014007b3814609e027007b3813c04e011807b3013c04c011807ae814609e01d007ae813c03a011807ab814609e017007ab014609e016007bf81f809c03f01f0039fc0f004e01f80e001cfc07802700f807000e7f038013807e0300073c01c009c03801800399c09c0398138039c00ce04e018009c01cfe06602700fc04c00e6602700e604c00e78033013807002600738019809c03001300399c0cc04e013809801cce064027009c04800e66032013804c0240073c017409c03800e8039e00ae04e01c005c01ccc057027009802e00e6402b81380480170072d815c09c01b00b80395009c03980a0039900a804e012005001cb6051827006c01cae051827005c01cfe07e02600fc07c00c7f03c013007e0380063f01e009803e01c0031fc0e004c01f80c0018f007002600e006000c7003381300600270063f819809803f0130031e00cc04c01c0098018e006602600c004c00c7003201300600240063381900980270120031980c804c0130090018f005d02600e003a00c7002d813006001b0062b81300730170063c015c09803800b8031c00ae04c018005c018f005182600e0018fe07e024c0fc07cfe07e01f80f8013,0x1156110d10d11088103f0ff60fad0f640f1b0ed20e960e4d0e040dbb0d720d360cfa0cbe0c820c460c0a0bce0b850b3c0af30aaa0a610a2509dc09930957090e08c5087c083307ea07a10758070f06c6067d064105f805bc0580053704ee04a5045c041303ca0381033802ef02a6025d021401cb0182014600fd00b40078003c0000) else (if page < 9 then (0xb605181cc06dc00b6051818006dc00b603000d80479c0b6051813806d9c0b602700d8047980b6051813006d900b6051812006d740b605180e806de00ae05181c005dc00ae051818005d9c0ae051813805d980ae051813005d980ae02600b8047900ae051812005d900ae02400b8047740ae05180e805d6c0ae05180d805d580a303980b3c01580a303800b3381580a302700b3301580a302600b3201580a302400b320158048016008ee81580a301d00b2d81580a301b00b2b81580a301700b3c01500a303800a3801500a303000a3381500a302700a3201500a302400a2e81500a301d00a2d81500a301b00a2b81500a301700a2b01500a301600a3f81f809e03f01f003dfc0f004f01f80e001efc07802780f807000f7802780e607000f7f038013c07e030007bc01c009e038018003d9c09e039813803dc00ce04f018009c01efe06602780fc04c00f78033013c070026007b8019809e030013003d9c0cc04f013809801ee006402780c004800f67032013c04e024007b3019009e026012003d7409e03980e803de00ba04f01c007401ee005d02780c003a00f6702e813c04e01d007bc016c09e03800d803dc00b604f018006c01ece05b027809c03600f6402d813c04801b007ae816c09e01d00d803dfc0ae04f01f805c01eae04f01cc05c01ef005702780e002e00f7002b813c060017007b3815c09e02700b803d900ae04f012005c01e,0x103810090fcd0f910f550f190edd0ea10e650e290ded0db10d750d390cfd0cc10c850c490c1a0bde0ba20b660b2a0aee0ab20a760a3a09fe09c20986094a090e08d20896085a081107c8077f074306fa06b10675062c05e3059a0551050804bf0476042d03f103a8035f031602cd0284023b01f201a90160012400db009200490000) else (0x32015c0ac02400b8059740ae05600e805c02cb605702b006c02e0167f03f015007e03e00a3f815007e03980a3f81e00a803f01c0051f80f005401f00e0028fe07002a00fc0600147002a00e60600147f033815007e02700a33815007302700a3c019c0a80380138051c00ce054018009c028fe06602a00fc04c01478033015007002600a3801980a80300130051c00c80540180090028ce06402a009c04801466032015004c02400a3f81740a803f00e8051740a803980e8051e00ba05401c0074028c805d02a009003a0147f02d815007e01b00a2d815007301b00a38016c0a803000d80519c0b6054013806c028cc05b02a00980360146402d815004801b00a3f815c0a803f00b80515c0a803980b8051e00ae05401c005c028e005702a00c002e0146602b815004c01700a32015c0a802400b8051740ae05400e805c028b605702a006c02e0147f03f014607e03e7f03f00fc07c011ff03c014607e0387f03c00fc070011fe03c014607c0387e03c00f8070011f8028c0e6070fe070028c0fc060e005181cc0c1e00e005181c00c19c0a3039813bc019c0a3038013b8019c060027008ff81980a303f0133301460730267803301460700267003300c004c011e4028c0e6048e0064028c0c0048e00640180090023ce064028c09c048ce0640138090023cc064028c098048cc0640130090023f005d01c0074023ce05d028c09c03acc05d028c09803a,0x105210090fc00f770f2e0ef20ea90e600e170ddb0d920d560d0d0cc40c7b0c320be90ba00b570b0e0ac50a890a4009f709ae0972092908e00897084e080507c90780073706ee06a5065c061305d7059b055f052304e704ab047c0440041103d503a6036a032e02f202c30287024b021c01e001a40168012c00f000b40078003c0000))) else (if page < 12 then (if page < 11 then (0x19c0cc05b0138098036c805b01cc090036e006402d80c004801b67032016c04e02400db301900b6026012006d740b603980e806de00ba05b01c0074036e005d02d80c003a01b6702e816c04e01d00db201740b602400e806dfc0fc05701f80f802efe05701f80e602efe07802b80fc0700177e03c015c07c03800bbf81c00ae03f018005dc00ae039818005de00e005701c00c002efe06702b80fc04e0176702b80e604e01778033815c07002700bb8019c0ae030013805dfc0cc05701f809802ecc05701cc09802ef006602b80e004c01770033015c06002600bb381980ae027013005d900ae039812005dc00c8057018009002ece06402b809c04801766032015c04c02400bae815c07301d00bbc01740ae03800e805dc00ba057018007402ece05d02b809c03a0176602e815c04c01d00bb201740ae02400e805d6c0ae03980d805dc00b6057018006c02ece05b02b809c0360176602d815c04c01b00bb2016c0ae02400d805d740b605700e806c02efe07e02b00fc07c0167f03c015807e03800b3f01e00ac03e01c0059fc0e005601f80c002cf007002b00e00600167f033015807e02600b3c01980ac0380130059c00cc056018009802cc805601cc09002ce006402b00c004801667032015804e02400b3301900ac0260120059e00ba05601c007402ccc05d02b009803a0166402e815804801d00b3c016c0ac03800d80599c0b6056013806c02ccc05b02b00980360166402d815804801b00b2b815807301700b3c015c0ac03800b8059980ae056013005c02c,0x11b11168112c10e3109a105110150fcc0f830f3a0ef10ea80e6c0e230dda0d910d550d0c0cc30c870c3e0bf50bac0b700b270ade0a950a590a1009c7097e094208f908b00867081e07d507990750070706be0675062c05e3059a0551050804bf0476042d03e403a8035f031602cd0284023b01f201a90160011700ce009200490000) else (0x5601b005ce017003c7007801fc0120078a025002c600be8072ddd86d9fe07e01f80f8073fe07e03c00fc07c0387e03c00f80730387f03f01c007e03e0183f81c007e0398183f81e00e003f01c00c1f80f007001f00e0060f007001cc0e0060fe07e03380fc07c0277f03c019c07e038013bf01e00ce03e01c009dfc0e006701f80c004ef007003380e00600277f03f019807e03e0133f819807e0398133f81e00cc03f01c0099f80f006601f00e004cf006601cc0e004cfe07003300fc0600267003300e60600267803801980700300133f819c0cc03f0138099e00ce06601c009c04ce006703300c004e0267003200e60600247003381900600270123301900730260123801980c803001300919c0cc0640138098048fe07e02e80fc07c01d7f03c017407e03800ebf01e00ba03e01c0075e00ba03981c0075c00ba0398180075e00e005d01c00c003ace05d01cc09c03af006702e80e004e01d7f033017407e02600ebc01980ba0380130075c00c805d018009003ace06402e809c04801d66032017404c02400ebf81f80b603f01f006dfc0f005b01f80e0036fc07802d80f807001b7802d80e607001b7f038016c07e03000db8016c07303000dbc01c00b6038018006d9c0b6039813806de00ce05b01c009c036e006702d80c004e01b7f033016c07e02600db3016c07302600dbc01980b6038013006dc00cc05b0180098036,0x100b0feb0fcb0faa0f8c0f6b0f580f400f280eec0ea30e670e1e0de20d990d500d140ccb0c820c390bf00ba70b5e0b220ad90a900a540a0b09cf0986093d08f408ab086f082607ea07a10758070f06c6067d0641060505bc0580053704ee04a5045c041303ca0381033802ef02b3026a022e01e501a90160011700ce009200490000)) else (if page < 13 then (0x28c10f46085fa07502af3019fb039f7039f5039fb03580af781ac057ec0de06bde06d035e7023809fb819c04fbc0ce027ee06f033e9033809f4819c08fdc0d2067de069033e50228097a819408bb40ca045d2065022f3011f3035f3033eb033fb02d806ef816c037ec0be05bba05b025f702b805ef815c02fdc0be057b205700bf702c815ec815c08f5408a015ba055022d902a81168806402a01300900450027d02080f6080f403b0407a02d8203d01dc101c8066080e405304072037ea015ea025ea039e402bc8097a80cf3012f2033ec06e033b4052025ac0473808e5011f4032015d804ee013,0x73e0729071406f306df06cb06b706a3068206610640061f05fe05dd05bc059b057a05590538051704f604d504b40493047f046b045704430422040103e003bf039e037d035c033b031a02f902d802b70296023f021e01fd01dc01bb019a0179015801440130011c010900f600e200cf00bc009c007c006900560043002400120000) else (0x1f60ef075fd83b41d7de0ed075f7839c14fde0e9073f2831414bda0e5062f4839418be40ea0730390145d60a3e7051f2828fac1cbce0e5fb06d826fec1b60cbfb06f836f7c1b60cbfb06e836fdc1ae097df06b825fdc1b20d7df06c835f5418a095f506a8317641aa0c5f206d03581a8092db049eb824f6c1afaa093db06aeb8357901a80cc0640314109820bd04ee082f415b820bd05dfc8304173e80bc05c02c8148094f5052de8297d4167660a5bb05b82ceb41520a5b3051d5828e9c1474a0a39d04c8256cc1273609397049ca824eac11e08bab046822f1c14e087a704b821e9c11e087c505282171411a085c504482168c1274608b,0x7bd079b077907570735071306f106cf06ad0671065c06470632061d060805e605c405a20580055e053c051a04f804d604b4049204700434041f040a03f503e003cb03b6036d034b0329030702e5029c02870272025d02480226020401ef01da01c501b0018e01790164014f013a011800f600d400b20090006e004c002a00150000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x344197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315ffb483f81f807e03e554043021000c004dc0608274134099bf02000fe07d037017807c03ba001c40c204101f00f0052020ee05d82c015e0a60477303581900c70434001f20e506c03141710007c83d81ca0c505c7f83c81de0e4067828bfc1e40df06a027c125fe0f206f835019e092ee05f02c015e0a60477e03801ba0cc049f382f81700b704980dbf81dc0e0068033c1940c6049813bf81f80be05e02ec12603adc05e028013a093e0064024c0e2051008f141fc0cc064024c0fd9c09e048023c114086fe07e0380126081020d4024c051b80bc04e824c1231e02780f804001f00d005a3c05902b80f804001f00d6f028013e093047554049e082dc082037e206e03601840bc058028010405a020d805c0280132093b802000e206c030813c06002faf051024812208f0427a03041760b70520253c81de0e406782bc1459e0af051024811e084b802000e2068027812406002fbb051027c1360860424780bc03e010007c034016b002000c205e02e0140041e40df06a033c13e0929701b807c03001780a804d7e04001fc0f407602f00fae008003881b00d00500185c010007103701b009e04d0186f02f814009f04d025b0417604101dd4828013209604a02468812408a04302135418a0bc05c028fe41ea0e5fb07582afbc1d60ab,0xfee0fd60fbe0fa60f8e0f760f5e0f460f2e0f160efe0ee60ea70e680e2c0dc80d640d1b0cdf0c950c4b0c020bb90b700b270aeb0aa20a3209dc09a00957090d08c4087b0859081d07c6076f0733071b06ec0670063405d00587053e04f504ac044803ff03a80351030802b1025a0203019f0156012700de00a20066004400220000) else (if page < 16 then (0x5f810007f03981b807d7104001f40f407101d80bc05bd58e2e0ea07301c40de02fc9054828812408a044e682f014009d049eec357ff83b81b60d0067833418c04eaa808402780bc01e004f2073039019a0c105d82b41520a2f2076839819a0ad05173831c1700b005482933415a0a2049023410d55010804f00f803c0099e0a2049024411e084e006f83681ac0ce04f66830415a0a3048fe03ec1de0dfbb81c80d4066032008ade07203501980c8022b481c80d4066032008a8a07203501980c8022e405a02b015004401200500180096f01100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075748b4e0a204f008803d748b520a20115d02d38288045740b4e09e00f70237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031d00e2a0ea07301a80cdcf8e2a0e603372c38b83980cdcb0e060e403271637683900c9c08db20da02d6ec36183680b5b68d620d402a6d835783500a9ac0d0e0cc026580049022810c084009002800c004afc555049004bab1d041e0070eac72d07501aba01c5c1d406ae7c71507501aaaa022810800a00268832e8320091da8e820f203975707901cbb583f80fddac1f807ced0741e046dbd60689d5c687,0xed70e8d0e290dd00d870d4b0d330cd00c840c140bcb0b820b390aed0aa40a5b0a1f09f009a6095c091208c80859080f07dd07ab07790747071506c9069706650633060105b505830551051f04ed04a1046f043d040b03d903a703750343031102df026c023a020801d601a401720133010100cf00aa008500600048003000180000) else (0x8003e41d00d506282e2000ff07c83d01ce0d805c7141e00e006a82400a355003e011007801358824ee8030414209300c0042e8030414209300e0043a01c0ee8030414209300f0042e80260126018ba0093048004357824c0d406603257024c0d406603200bae8027012601cbe02000fa07302e00f3a083c0126070fe04981f80d40660327f038017c0af050027c127f80e005e028013a093fe064027812606102f81238a0b701bd7e049022810c084e806ed03881bc0c802fb604800d80210006082f816009d04cd54017807c01e004f2077039017c0b005782a414409204702138a0bb01df5638185c0100071036014008a030017ff83c81de0e4057828a58071026810405e02d005e7828813e0920478213801980c805d0180075c507803301900930387140ca04d9d02e807c03b01c80a8035d00dda06a0330193811ac7901980c806282565c06e01f00dc06002f01500a6b4144092048823410d6004001840b004f024808003f74014409e011007b901a80cc06282a4122089ee05f02c015e0aa0477202d015006e02200c805c014004aa800a0030013701780a004e8268119dc0de067833418c08e027554042802800d920b0050024411c08cd006282c0140091042d8010006102f01700920450107003380d4066032018009dd58e06071037819005fc009003501980c80600087003300d406603201800997c04001f40e806c02e00f3ab1c0c0d40660327e03901bc0d4066032013805c022eac70303881bc0c804fe406002e81680ac05402600700252e03700f806002f011df010007d03d01c40ca03c,0x123811ee1197114d110e10f610aa105e10460ffa0fc80f960f570f0e0edc0e920e600e170dc10d780d220cff0cc00c740c450bfb0bbc0b320b0f0a8f0a4609ef09a6095d091308f00899085a0842080607a2075906f506b60660061705a80576052d04d704a5045c041303af0359030d02b70261020a01cb015c011000a100570000))) else (if page < 19 then (if page < 18 then (0x4b00d803c01800b40540249401a007003001480900112801c00c005202601200225806c01e00c005a0240065300d805c028013409400cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220050018008002200e00647007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c0047703041760af056823b141780b005682a810bb00c105b827c132088f007783a81cc0ce05757027812008f045021ba01700b00548298111d00b805802a4148088fa07703b01d60ca0554001f20f607a03a01710007c83d81e80d805c7c83d81e80e806c02e2000f907b03a01b00b8be02000fa07a0360172000ff07d03d81dc0bee006c83581a80c804c6f02f813e09a04b023b4016009104702301117c0b005782a814c08eee05f02c015e0aa0534b00d803001680a8019d00d8068032418c088d805c02801320960446802c01400910470223401600a004882381190007c83d01d00d805c4001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ede05f028013e09a04763029812c08e044021ee01600a90530290111d00b805802a414c0a4f007483981c80c80547803801a20ce0660323c01c00d10660320121d80bc05802b415408cec05e02c015a0a40467602f01600ad0550293f01e00ed0750390159b00c104e8264111e40ef0748390157d80c105682a4119dac2000fa07b03b81bc07e,0x134b12f4129d124611ef1198114110ea1093103c0fe50f8e0f370ee00e890e320ddb0d840d2d0cd60c7f0c360bed0ba40b5b0b120ac90a800a3709ed09a3095a091008c6087c083307ea07a10758070f06c5067c063305ea05a10557050d04c30479043003e7039e0355030c02c3027a023101e8019f0156010d00d1009500590000) else (0xbf01fc0fa07602f0104077fe0fa07c83b81820b7d806082801320960444001f20f406c0324153f809303e01a80cc0649401a0060029007801ef808003e81e80b8033e805c02c01520a4043de02bc15a0a9046022f5418a0bc05002741352c03600f006002d011ec03241820a904e8267b01780ad0548244119a00c1054826412208ce705c02c01520a40447603341820ad0548276dc1600a9052026410f0007f83e41aa0b704cee033418209d04d0247781820b704f826411d1a02d007803801b0055d80f0077033015806d7603f01e00ee06602b4680b403a00e006c0152a03500b805802b0054980cc02e014009c00dd80bb05782b4153740930260120075f80fb07502e8137d80bc056828c1197401c00900300043f81ee0e606b02db9815c0a8053821bf81f80fb06d02ebf01f60ea06d02eb7c130097047c001fc0f406e02f010407c03c01c00c00411d05d02000f404101f00ec06002000d6803341600a905102801240910477d03d01c40c205e02680f00416004001c40c205e026808003b6004001840bc04f02480800331802480e004001900b0052e0071034018409e041017df010007d03d015408a03c8e01f40c2045010007400b6004001840b80570280082c007d030813c09a04100fcb80dc03e01800bc04c00bd006483041520a0048823af807d03d01d00e2061016c700fa061010007402800caf01f80be05a02b013803d6803c01a40cc06402400a2dc07e03781a80cc04e0175b80e006f035019809c02eac01e00b205602a01200317c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c024,0x13ec1395134c130312b91270122611dc1193114a110110b7106e10250fdc0f930f4a0f010eb70e6e0e250ddb0d910d470cfd0cb30c690c2d0bf10bb50b790b3a0afe0ac20a860a4a0a1b0991091308a3084107dd0779072206cb0674061d05c6056f051804c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 20 then (0xbf02000fe07302f00fa5007103280e00600290046ae0b803381900ae04001c40d0030d5c1c5032eec02d01580a9d001c006a03301900c1bb01b40d606a6af07003500be054027807efc82d815c03601763605b02b806c02ee280e403263705d00eb2f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276c206a01536d83800c1b6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a38b03901c0064030687067033009c04cc805182400e2061028d540450218109d00b8054828c123abc146073e060a38f01840ae03e01b808003e01ae046af02d01580a9d00dda0a3d8064830413a099048eb006702b809c02ee2832015c093035019805d8d01ec0b8053024c06dd041fc09303f71427407a01f00f007603700d6af070024c0c1fc09e049810403dabc12607f030817c0a93605b01d807c03801b80c800f69c1e00930385f02dc15e0a904980db880c1020ca00e206701b80c0052024a001f40e204101f00a40414101d80c005a02000e802ef808003e81b00c205501e4a00e206501c00c00520268c016006e02000f80640111c02e00f003e01d00c80323805c01e007c03a0140064b00fa07101d80bc05a029be02000fa07403881ac0777103b01b80d0067023009a3805c01d808003e01d00a5f010007d03a018409a02d,0xfb00f660f0f0e9c0e770e450df90dc70d6e0d2f0cf00ccb0ca60c810c5c0c370c120bed0bc80ba30b7e0b590b340b0f0aea0ac50aa00a610a2209e309a4095b092908ed08c808b0084c080d07e8079f0760070906bd068b062705f505b9056d050904d7048e046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x3811abc2c00e004001f40e2050027811404001de046af049dfa2e883b01760af01600a358197438a04c0246ae0e2813009174014409800c5f010007d03981b0079c08d5e16007002000fa05a02a008003a017be05c02000f907b02e010007d03881b80d603b01876a35781c40de064027dc010007d03881b809a030008fc83241600a90520266aa04400a004d018008003201100776a35781f40e206d03365c07602a407402e016554088013c09a0300100064023e00be04981c006c02e01474003901680ac054009002800c004e806ed011f3e376f56381955025c0ae037019007c03b01800bc01c004aa8110028013405e0290100046f807f03e81b00c204d01dc001840bc05002680f004001d00a0032aa04400a004f02280c00400110067b02ec1700b7053027c06d980c803501980c804c0244001840bc05802800e004001900b0052aa044009e04d02280c005202000880126c0b601f00e006e026009eaf06d03581a807f030817c0a9d00dda07f037819009fd58e0655409701b80c803e01800bc05a00e0026af07901c80d406603200880140060025a011007803801b005001800955005e0110078013e41e40da06c8264125c08d5e013e046af039f6a381f703781a00cf065021c09d5e0a204f824811e084e060e403901a80cc064e046af32e85801a80c804001f40c205e02a014008a020ed407203501980c805a02b01535881680ac054fe07e03e4146090dd81600a702000dc06102e01500a004f026811404000e8003081780b8050018008002200e0067e03c01820b0056828f801980c80518183a01c5414607f037813fb81820af05182380837c04001f40e804d02280f001b1e02d813c07c03b010007c01dc08d5e06102f815009f5c0a303881bc09f0007103701840a004f024811406002000f8027fc17c0a304f01e006c01eff05d828c13e09dff07c82f816e0a3ff05e02ec14609f04d7f833c15e0a304fdf010007d03881ac0b803b,0x166215c815a3154a150b14d914a7145d13d0132b12df127b123211bf1173112710c1106b0ff80fd30fbb0f140eae0e570dda0d670d110cbb0c3e0bbe0b670b010ab50a1b099b093908fa08b1088c0867084f07f907b0076406b0064a061805dc052804ab0462042603da0391032d02c9027d024101aa0154011800dc009300570000)))) else (if page < 24 then (if page < 22 then (0x8003fc1f40f907903b81c80de06a034019e0cd064013bfc1dc0e606f036c1ac0d0067833419004eeac7030be05c02580f003f01f40e4071032013809204502080c005a022008f141f20f3020eb1030817c0a804faa811004802100a004901800bc04001d0088012fc0f0070027810007f03981c007d7e07802b813008003f81cc07c018b803c01000710370184092041014f56381955025812803881a80cc03c01c00c005a029bf03c019c08003f81cc0e003e8c01840aa0380100064011d00dda07f037819005f0007c83d81e80e006f8350170098d620f003857e04900dc0320170050012e008003881b80ce06102480c3c81e00a204f02480e006a033019003d4105e02b815a09104001c40ce04101f00dc06002f014eb103501980c97c057027010007d039818407802e9401c40ce04101b80a40497004001c40d0067030813c061e40f0051027012407003501980c801c9701c40dc03e01b80bc05200ed006482c015a0a2050024812208e8f82000fa06c02e00ec04001f00ed540148064014009eae6b1eac7030be04b010007d038819807603001780b6c008003881840b805b0278083b01760ad05502a41232c03e81c407602f0168093ab1c0c2f808003e81c40cc05c01df5638181f40e206d0335c025c12805e02b815a08c04001c40ce03e01b80c005e029fe06602b00fc07d03881b6f807d03d01d00d806101e79039819a0bc05682a4144091f907382dc1600a90525d005102700392e03881b807c03701780a80538d015c0ac01d80aee803041440a104900780397481820a20508078038018ba00c1051028412401c00c5d0060828814209200f0063c81e00cc03e81c00da06a03301900998d01820b101700b2000fe07d03981b80b803e01e6b10700183ab1c0c2e007f03e81c409a0450180046aa01f40d806102800f006002d012008003a011aa8110028012406002d010007c0239a0bc05802b41540a48003e41e80f007203601900b80547c83c81c80cf06482dc1600af056828811dc08d5e07f030817c0a9c007d03881840920380100074032011aa814e08802100dc05e027813408a0300100044009d58e0617004001f40e206e0320124060011eac70303f81c40de064e283c013c070026012003df20e7067832416e0af,0x19e0192e18a417af177f174016a6163515c4155314ac144813f113a51334130f12b6125211d5112310f1108010290fc50f480ee40e740e030dc40dac0d120cae0c650c0e0b9b0b4f0a900a3a09e309800937090508a10862080907b0075706fe0681064205df05ba053a04a0042d03e4037302e9029d0220017900ec00a000490000) else (if page < 23 then (0x8003e81e80e806102e01600a003c0105f025808003e81c40de06b01800b74019a0b00510280132092048823ae810007a02080ec06e03001500835019e0c105f027c12c092048f9037c1a80b8050026c132094fc07803b81bc0d406402b008afc08003f81f40ec06e01f00eec007d03881840b005001000765c06e02080f805e02a008803a3c05e01f00ec04001f00e803a8207d03081340820300168032000fa06102f014003a0190064b80e206b01f00ec06002f00772038015006a03301900c0028a002000e204101b80b404001ffa07403881840bc04d01e00823c05e01d808003e0160074400a002d010004401c008be02000fe07d03a0134077b60be05e02ec1640aa01d7c83d41e40e406682f81780b805b82c015e0ad05100dbfc1f80f907903c01c80de06a030417c0af056824b8a0fc07c83c019a0c10560180082030010756381955028208403701b00c804f02280f807803001780b760114078030016808002200e002f56381955010006e036019008a04101f00f007003001780b404001fe800e003f81bc0c8060017dc010007103701b00920450186e030413a09904679039019e0c105f02bc1520a20490212e012807802000fa071024811408203801800b4053d002fc0fe07002000fe07d03201800a804f01f7903b81c80c105f02bc1520a20490238109a00cd06082a41440a0049024411d550220090042014009e04501800b4040019008f3e38a81bc09e02faa80f0056024010007103701b00bc05001f00f006002d012008003e0110024b00d804501e00c005a005fe07e030417c09302601200754107802000fa071024811408202d0100074033cf8e2a06a0336af0a704781e40ce03701780a8050027812407c036010007c03000e0027141fe0f905f02ec1700b704b6ec2aa015006e01f00d805c00955029c11006701b80a004f02481140600200088012aa033810808003881b80d805e028013c08a0300168080022004e800e003881bc0c8060027dd007f83e41c00c805f02e013c09804001b80c004f024011408203c01b80c005e02000a7f83e41c00c805f02e013c08003701800bc04802080f006002f010007c03200ea704b823c0ce03901b80bc054028013c092041017808003e00480030417c0b80580274123fe0f207202f81600af05482881240910427f83e41e40e406f03501820be0578288125e007d03881a00a004101800b4052008ce05b026009c04101cdc010007d03881a009e030016e3407b02f81700b204b00da000fb07c83d81e40ee06f03701a80cf06502f01740b8050027813a092046013a000ff07d03e41e40ee07603901b80d406783281900ba05702b013c092048013bab1c0c2820f003f01f40e4071032013809204502080c005a022008c001fe0fc07c83c81e00ee07203801bc0d4068033c19a0c806082f01580920420138083fe0fc07d83c81e00ee07203781ac0d4068033c19a0c8056024810804eff07c830416e0a3,0x218c210f209e202e1fbe1f5b1ef81e961e321dce1d6a1d061ca21c3f1bdb1b781b141ab21a5b1a0419ad195718a61802177716b61647156c151314af147313f6135112b7122d11bd112310e40fef0f980f350e9d0e6b0d830d1f0cb90c120b440aeb09cf08d0080407ad07230699061c05d3056f051604160316023b0121003c0000) else (0x4a00d003701800bc05202494012406e03001780a4049f20ee073833c1920b7054df80fe07d037017808203b8e01f409a02000e80500237003e81c40dc06802800c38a13603b010407603700b5f00fe07d030815407803bbe02000fe07d03a01b00771c02e010407601f00e8066f808003e81b00c205b01ddf010007d03a01840b603b8f017808203700f806401d2c036010405e02d0120032e007d03881a00a0041016df00fa07a038818409b5541e00cc05101c0099c00ce06401c40a2011aaa0e005102780c001eaaa0ae056024805c02cf906b833c1920b704fd5507f038014407e03055507f033014407e0267c835c1760b704f80db811abc0c205f02a007fa01920c105482901236981f20c904981040737c03f81f40c205501dfe03c01820ad05182463005801b807c03a019f906482a414c0a40446682f015a0aa0548246000ff07c839416e0a9e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204f024003c010ba409e04c007803174813c09c00f0072aa83f815c07e01773f07e03c00f8070aaa0cc057013005dabc12605a02b0153a083c015007001455507f02a00fc028e820f005701c005dd80c105682a4147d00c105682a414d7401440900086af078024c0e174014409e00f5d00510270039e40ba05b02cf81808e820ba03f81c80bc05401e00ec06e022010007c034012002756381955025c071037019007c03b01800bc01c004bf03f810007f03e81b80c805e02a00f806e0220097903781a80cf05f028814009f04c823810801ef207203581a80c806282f014009f04e82501250007f83e41e40ee06f03501760af04979035019e0c105f028813e09d0490212aa04b80dc06701f00ec06002f0070012000e206e034013407c030017809801d0007103701b00a003e01800bc04c00e,0x14bb1464140d13b71360130912b2125b120411ad115610ff10a810510ffa0fa30f590f0d0ec40e780e2c0de30d970d4b0d020cb60c6d0c210bd70b8e0b440afb0ab20a680a2909ea09ab096c092d08ee08af0870083107f207b30774073506f906bd068b0659062705f505c605ae04ef044803a3030c027501f7017a00fa007d0000))) else (if page < 26 then (if page < 25 then (0x3f81980ba04f013008203f8003e41e00e4066032018a0b80540213301740b604f013008203f8003f01f20f007203301900c505e02e01600af05682a3c00fa071024810406002d0148047e41ee0f2072035017c0bc05d82dc15e0a204900eb3016c0ae04f013008203ffe06602e815c04c02080fff81980ae04f013008203f8003e41e00e406a832018a0b805468833418a0c105682a7201740b6057012008203fc805b02b813c04802080ffab1c0c1cc0e40330192e810007a02080ec06e03001780b4041c0c2fc17c07901fc0fa07102f00f8077c08d5e16003f81f40c205e0280080033d58e0617004001f40e206e02801240613609402d80ec03e01b80c00520260046e02f00f806002f013008003e01600750410007103701840bc04d02280c00410007103701b00a003c01800b404800cff07c83c81c80d4067830417c0a20497f83e41dc0e406f03501820be051024a000fa071037014007c03b01780b401d0007f038819c0bc03701800bc055f40a004d018008003a0190088022b014409c04901a80cc0640160073e814009a03001000740280110075f025808003e818409a0300168046000fa06c03081780b605001d80838a0f907583501760b7056827c12555025003801800a404c024008802bdc1c00d405f028013e096049023a000ff07d83e41d60de06a02f8125e807c03b01800b405401f00e8047701b007c03c01b80bc05a02a014c001fe0e406a033c17c0b7051024a000c105f02d815c0a904c8247819740aaa0f204901a80cc064f205602600d406603200b00317e01f20e705c02dc1600ad0145f010007f03e819408a03c01dd54088013c09203001680800232e038819c07c03701800bc05555022004f02280c0040011007f9035019e0be050027c13408ef2077839c1700b005582a4149f40e8071037018409a03c01858410007d03d017004001d00d5800fa071030815c09a0209b02d808203b01b809802d7004001c40ce05001780a6c007f03e818409e04d01058010006102e015c03e0199601b009a03c01680a4023980a803501980c804c0147803300e005a02b01500995541c00ae05102480c002ece06601a80cc0640270133c019c07003501980c804ebe01fc0fa07403881ac079fc0e003f01a80cc0640304700fa04d0100074032011,0x1a3219dc195e1908185617e6174216ec1696164015cf1586153014da148e1411139113111291121311971119109c101f0fa20f250eb50e460dd60d670cf60c860c150ba20b320ac10a5209e30972090e08a8084507df077b071506b1064b05e80585052304bf0468041103ba0363030c02b5025f020901b0015a010400ad00570000) else (0x2800c805b02a010007d038812008203e0180083801a00cd06402c015a0a8050026010806000c00437601840be05400fc001820be05c02bc13a091fc078038010207f03801077601fc0c205f02a7903c01a80c105f028812408403f81c00de06402700bc03c01caa8110028012406002f0148080022004e8017e07002000fe07d03701900c005e02a00fbf81f80e004081c40837402000c105f02e015a0a200e0043f816c0ae03f01c40de06401b7f03f01f20f006082f815e0a3fe05d02d813c07e02080ffc81c00d906a032017c0bc05d82bc1440a004f824810803ae006c835019a0c806082f817609f04eff02d815c09e02080ff1b02d815c07f02080fe000f907b03a017c0b805b825806df40e206e028012408203e0148083e41c80db06082f81760b7051027c12c041fe07e02e815c07c02080ffc00fa071037018409204101f00a4041fc0fc05702780f804101fc001820be05c02b4140091db06082f81780bb05902a8083f40e204902080f806002901300800237408003d010407c03b018008003e01d0067703781a00cf065030415c0a2049024011a084020ff03f017407c02080fc03ff80f907803841820410180083e81d00e206e02e014009a0410187403981700b605802b81520a4f907283141700b605802b8153f40e2068028013408203e01e00e0060020e807303041700b605702b41520a4c505c02d81600ae0548217501980c8062828e8210007c836017008003e81c40dc04d02280f00612e07e03e41e00cc06403141820bc05902c015a0a904a01b807c030017cb81f80f907803501980c806283041780b005682a40dc03e01800bf811abcaa808003f81600ae05402080c005e02000f8064009d58e0655404001f40dc06c032013408a04101f00c005e02d010007c009abc1fc071037819005f0006082f81700ad0548282c0024812002f00f804801e004fa074038817009a04101f00a4041abc1fc071037819009fc541fc0fc03e01c40de04ffe07e030417c0bb04980eaf810007c83601920c105f02ec16e0af05102480fa06c02080fc075fc09303881bc0c804ffe0790338126071037819009dfc0fc066030417c093026012008203ffe06703300e206f0320132f808003e81d00e205c0268107f8150071037819005e028e7c71503f81bc05fbb41fc09303881bc0c802fe2a0fe07e01f00e206f017dc025c07d03881b80ce04f01f00c005e0118003e41e80f006c032018a0b80544001f20f607402f81700b705300db301740b6057013008203f,0x1caa1c121b6e1b2f1ad81a821a43197818f8185e181517a2173f16dc168615c8154b150214b6144513d6134c12f61279122311cc116910ed10630fbf0f690f060e970e340dd10d480cd80c820c460ba10abb09e20921083907ed0796073006c10675061c05c604ed04a4044103c4036e030a02b40275021c01c3013800c700560000)) else (if page < 27 then (0xc6814007c833c1820be057828812408003e81c408203e0180083811abc2f816008e02000fa06102f81500a003c0100077811abc2f816004001f40e806102f81700a805001e0083811abc2c008003e81840bc054028012408a020bf82000e206e030817809204501800838a17e06082f01760b805b828812408404001fc0dc05e01f00ebc81c00cc05402000fa0710370180098049022810407c0300178083e41c80c105b82bc1520a20490238108041f907903c01c80c105d02bc1520a204902100e003a01b007a5c11e05f02e016e0b2037017807c03601800bc04001f0077c83ac1a80c105d82dc15c0ac04f8248083f20e705f02dc1640a901b7803380fe070037819005fe00ba05701fc0e004101fdf02e012c04001f40f0072038814009004502080c005a0280116af0b803f8100071036014008a030017e703201200710308147e41e40e406082dc15e0a9051024811c08401b7e03e41e40f007203341820af05682a7341900c105b02a4144092027012008203900875638184b819a0c806082d815c0ad05481f40e206d02400f8060010b002000c205502801140417e02f80c1056028810007d03a01c40dc06102800f006002400c5c019a0c105c02b41520a204902000e206e028012408a030b082000fe07d036010407c03b0180082000fe07d038812408a04101d80bc05bf20f207203341780bb05c02c015a0a90510248109c08d5e16004001f40c20500278080033da8d5e17004001f40e206e02800c0053e40ee07202f81760b0057828812408e04263405b02b808203fdd806102f815009fbb02c008003e81840bc054028012408a020e7c7152aa04b810804f01f00c005e02900276a35785c010007d038814008a03001780a71a02b814409e02080ffc81a80cf05f02dc1440a004f8248109c08d5e16006a02000fa06102a014009e0490228083f819c0ae03f01c40de064e800e003881bc0c8060017f3e38a81fc0de04ff2072033c17c0bb05802bc14409204279039019e0c105f02c015e0ad0510248109280328114070030014809ba01bb42fc17c04001fc0fa05e02280f007602fbf02f81780bb05c02dc14409204202000fe06e02f00f8074036eac7030a082000fe07d03881bc0c205902280f00613a05d01fc0fa03e01e00ec06402aaa812c09401f40ca04501e00e006002d014f4035785f810007f03e81b80c806102a00fb1a02d815c0a8013f903c01740ae03f81c00de06a03200ea5807d03880f006002d01500a65004501c00c0052026002f7037819e0ca0630288124091042013b8119741a80c804001f40c20540280114082037018008003fee0e705f02c015e08eeb066830415e0ad0527f03f01820be057028c0fc04101ffa83341820bb05782b7811abc2c008003081600a0045010007ff81c00ba05702a013c07e03e81c40c806002080f80600200027903c016c07f03801840be05401b6ec03f817c0a801f,0x212020521f9e1eea1e501dd21d061c2e1ba41ae61a27199d194718f1189b17cf174f1706166f15f2155b14801429135b129c121e11a110fd107d0ffd0f730f340ef50e680ddb0d4e0d020c850bde0b880b2f0af00a7309e9099208f8082c07850714068705fa05bb053e04da04830406034502fc02b3024301fa017a00af003f0000) else (0xfe07c83241820a204902000fc07d03881bc0c205c028013408203f01800a4041e40e406a033c1820be05d82bc14409f0490210083da8d5e08003e81c40de06a03201840a804d0180083e41e40e406a033c1960c905b82bc14409f04963407c83241820b705882bc14409f03881b009a03c0148083f81f20e0064830414409204001f80fa071026010407e0300148083f81f20c906082b814409204001f80fa071030810407e0300148083e41b00cf06583241820be05d82dc14409f0490107f81740ae03f01c40de06401d7f03c81a80cf06082b814409204201f80fa071026810407e03b0187f03e41c00c9060824810007e03e81c40c004101f80c00412c07f03a01c00c906082c013e08e03f01b00c003c01800a0021c507c83c81c80d405f02f01760b805b82bc1520a204900ebf81e40e4070030417c0a904902100fc07103781900c12c03600f006002d0148033f81f80f9078030412407f0388104060020e040f2072030415e0a204902100fe06102f81500510007c83d81920c505c02c0153d00e0414007c83241820a204001fc0f6077032015008203e01d80c0050020cb80f907903901a80c105f02bc14409204200e806c01ee8017007002000e206e03201800a004d01800a7c819e0c906082bc15a0a20490244083e40e406782f81760b00578288124084e806082e015a0a9037014007c030017808002200ecf06482c015a0a20500248122084a082000fe07d038818409a0300104001f40e205c026810407c03001680800194104001f40e205c026810406002d0065f807403801920c103000b00500108003f81f40e2061028013407e03c0180083c81a00cf064830415e0a90510248122041b802000e20650280114061920c105802bc15a0a204e8248122084f906482ec1700b005682a414409d0490212e008003881b80ca04501858010006102f015408a020f207703901bc0d4068033c1920a2049023809de40de06a033c17c0bb051028013e0920470212fc16007f02000fe07d03701900c205e02280f806e022010004b7819e0c506082e016e0a204f82641257e0be04001f20c905c02000fe07d037017007c03c01de282000fe07803881b80ca06102f014009004502080f80780300104001f40f4071032814008a03c018702357850410007f03e81840bc05002080ec0410007f03e81c40dc06d03081780a004101f00c0052020eac72d38197e02e00f006082ec15208003f81f40e206e02801040617e8ba20ec06082a8058028eac70304001f40e206e028010407c0300148083e41e40e406d835017c0bc05d82e016e0af051024810803a01b7f03f01f20f006403041240410180083a01abc10007f03e81900c205402681140820300178082000d004101f00f00600290130080011c08d5e17104001f40e206102a0134041a00c5058024411c085eac70304001fc0fa071032013408a04101f00c0052020,0x20f41ff51f511eaa1e131d521c7a1ba21afe1a9b19c319051839177a16c9167215e8154114dd13e81334129a121d11a010fc108c101b0f910f130ea00e160d8c0d350cb80c2e0bd70b800ae90a52098609090857077f070f067505c404e9049003f6032b02ae01fa017d00fd00b40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1783 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8717 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x4200000000000202000000040004000160028002100120028001020100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8718 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8718 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8718 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8718 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8718 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8718 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8718 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8718 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8718 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8718 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8718 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8718 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8718 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8718 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8718 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8718 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8718 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8718 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8718 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8718 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8718 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8718 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8718 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8718 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8718 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8718 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8718 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 55, refAt (1728+i.val)<8718 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1783) : refAt i<8718 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8718, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1783) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8718, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1783
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89001dc2644007709fd001dc0b1c00770719001dc0aa40077003b013bc00a404ef0295013bc10ac04ef08f1013bc1d9c04ef029d013bc090c1135004386e78010e1986004386768010e1b160043815b8010e0086027786738342a00870dd90021c0adc0087062d0021c1e2c00870a310021c266c008702e10021c0b7c008702310021c08bc0087022d0021c2be4008706b50021c09dc0087094b0021c01fc008701210021c031c008700e10021c15740087004301f7c0fbc09a30c1f0268c23a409a302d50268c056409a301810268c361409a309030268c1e0409a302c10268c1df409a30c9b0268c1de409a30dc70268c1dd409a307310268c1dc409a309dd0268c2e6c09a302790268c07b409a309790268c28b409a308c30268c089c09a30d0f0268c30f409a306d904a040fbe008603ef82ae80fbe133603ef816f80fbe05c203ef804080fbe056e03ef83c580fbe046203ef811780fbe045a03ef857c80fbe05a603ef826880fbe07de04d9851681366167a04d9826c813b613ba04ed86f5813b60eea04ed8276813de0ef204f78650813de0f02077c81f7c266c07df02e101f7c0b7c07df007f01f7c020407df02b701f7c18b407df03ef027bc1df409ef0779027bc1dd409ef09d1027bc1dc409ef005505cd40fbe0f1603ef851880fbe106a03ef83c080fbe14da03ef86f480fbe0f7203ef833680fbe168603ef849880fbe179e03ee8268c266c09a302e10268c0b7c09a3007f0268c020409a3022f0268c08b409a30af90268c1ad409a304d1027bc1df409ef0779027bc274c09ef0775027bc1adc09ef0dd504ee41346146204d1841a813460f0204d183fa81346146604d18536813461bd204d183d5813460f1e04d183dc813460c9604d182f981346150207ae8021c1574008700c70021c04840087099b0021c0b84008702df0021c01fc0087062d0021c1e2c00870a310021c012c008704d10021c307c008708e90021c18740087014f0021c060400870d850021c2f84008707810021c010c09ef077d027bc23fc09ef0779027bc1dd409ef09d1027bc277409ef09df027bc073c09ef027905d041346009604d182ae81346133604d181708134605be04d1803f81346010204d1815b813460f1604d1811881346045e04d1857c8134605a604d1850081346145a04d1859e8134609ee04d184ee8134609a20a7f83c7829fe0eea0a7f82f9829fe0ef20a7f83be829fe0f020a7f83fa829fe14da0a7f86f4829fe0f560a7f8276829fe0c960a7f854081eba1403004f0500c266c140308490500c0adc140302e10500c0b7c140302310500c08bc140306b50500c3394140303ef0500c35c4140301cf0500c09e4140301ed0500c2334140308b30500c1a4c0ff1055d8063815760242055d84cd8157605c2055d816f8157600fe055d815b815760f16055d8518815760462055d81168157615f2055d82ae8280614020a7f8474829fe03020a7f86c2829fe17c20a7f83c0829fe05b60a7f83be829fe0ef20a7f84e9829fe1a860a7f869c829fe0d6e0a7f842b829fe0d520a7f85e8829fe04060a7f80e081b2a1403099b0500c2be4140302e10500c0b7c1403022d0500c08c41403055d0500c01fc140300810500c0adc1403022f0500c1ad4140302d30500c34cc14030ddd0500c0b8c14030a01053fc210414ff0719053fc368c14ff0da5053fc088c14ff0227053fc093414ff024f053fc092c14ff08a7053fc1ac414ff08cb053fc323c09890a0186998280605a60a0183c58280614620a01866f828061a720a0183bc828060efa0a0183c0828060fea0a0185198280619520a0186f4828060f560a0183c782806098a0a018325828060be60a0185fd81eba0abb012102aec266c0abb02e102aec0b7c0abb007f02aec02040abb078b02aec28c40abb004d02aec376c0abb09cf02aec157414030d330500c1de4140307110500c1df414030d8503c04252e04ee094b86ec8252e056e094b83c58252e1462094b841a8252e1336094b81708252e05be094b81188252e045e094b81158252e045a094b815d8252e15f2094b84f08252e14f2094b82728252e0ef2094b85008252e1686094b82e28252e0186094b856a8252e145a094b859e8252e1ae2094b81698252e0b0e094b80258252e0b4a094b84a5829fe11d20a7f80ac829fe14fe0c4186a483106078e0c4181cd8310604e6096884a5c0b441297094b055b42b56056e0ad584cd82b5615f20ad5835a82b5608560ad5863f82b5600aa0ad5802782b560d6e0ad586ea8161a140302b70500c266c14030af90500c155414030c710500c31bc14030d430500c014c140306a90500c35a4140306ef0500c31041ad5027786ec809de056e02778316809de0f1602778518809de133602778170809de05be02778118809de045e02778116809de15f20277835a809de1bc202778158809de1bc602778040809de00fe02778090809de018e02778070809de1bda0277860f809de11d20277830e809de0ce60277816a809de029a027780a7809de02b2027780c0809de1b0a027783c7809de18360277838d809de1206027785f0809de0f02027782f9809de058202778322809de0efa027784fb809de0ef2027783d5809de0eea027783b8809de14020277864d809de1736027786e3809de145a0277856a809de106e027783d7809de0ce20277813b8379611fe0de5846183796153e0d0e864dc1e041937077d064dc274c19370779064dc0adc1937099b064dc0b84193702df064dc08c41937022f064dc2be419370055064dc2484193709d1064dc276c19370c9b06f2c08941b810a0183ba828060ee20a0184cd8280605be0a0181708280601020a0181178280600fe0a0184fb828060f560a01857c828060f1e0a0180908280600c20a01815b828060c5a0a0181188280600960a0180278280614020de580218379613a20de585cd83796144e0de583cb8379611fe0de586f2837be145a0def8088837be13be0def8480837be03ba0def8154822d21bdb00e106f6c031c1bd9) (ReplayFast.packedGroup 3 0x3ef82d280fbe09a203ef826c80fbe041203ef85e780fba09b302e1026cc0b7c09b30087026cc264c09b3084d026cc299409b3002b048441346055604d182aa813460b0e04d1868d81346159e04d1868a8213207df02df01f7c215c07df06a901f7c35b407df084d01f7c345407df02a901f7c00ac07df01fb01f7c0a0c0f5d027784cd809de05c20277816f809de045602778185809de0576027783c5809de14620277841a809de14f2027783bc809de0eea027783b8809de131202778290809de03e602778566809de044e0277810f809de039a02778675809de07360277807282fb20077022b001dc171400770bd3001dc278400770231001dc08bc0077022d001dc0b4c00770ca9001dc36940077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b82aa800ee0c46003b8035800ee00da003b83c5800ee1a76003b815f800ee0186003b8118800ee0b8a003b8069800ee0616003b83f2800ee0076027786d4809de0f56027780be809de00e202778037809de00d2027782e9809de0f1e027782f9809de057602778518809de106a0277853c809de0ef2027785e9809de0c5a0277835a809de04ee) (ReplayFast.packedGroup 1 0x3b84cd800ee05c2003b816f800ee0456003b84f0800ee0fea003b8117800ee132e003b80aa800ee15f2))))
def a0 : List (Nat × Nat) := [(29,0x3f81f20c906082b814409204001f80fa071030813008203e01800a404001f), (33,0x7f03f01f20f006082480fa07102080fc060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d008cc245402330c1b008cc2f84023301190276c1914122d04d98312813660c4204d9853a8136611a60ce88262c1344098b0d330262c0b4c098b078b0262c09dc098b062d0262c273c098b05690262c131409b30779026cc1e3c09b3077d026cc17cc09b30781026cc1fd409b30de9026cc1eac09b3064b026cc19b409b307af026cc2f8409b30bfb026cc05f409b30ce9026cc188400c504d1806381346024204d1831681346183e04d18474813460c3604d180aa8018a07df043301f7c1e2c07df027701f7c038407df00c701f7c048407df062d01f7c0fbc09a30ca90268c04b409a301330268c1e0409a3077d0268c1de409a307750268c1dc409a30b9b0268c03bc09a300eb0268c289c09a306730268c19dc09a308630268c2dfc09a3017d0268c060409a300630268c1c4c09a306250268c245409a301170487410ce01c204338063810ce0c5a043385af810ce0e360433830d810ce021200628205c18240817060b0205c1944081708e70205c1e3c081701070205c214c08170cfb038d40fbe0f1603ef851880fbe139e03ef820580fbe0ef203ef83be80fbe0f0203ef86f480fbe179e03ef8336824c204ef00e1013bc031c04ef0121013bc18b404ef0623013bc265c04ef0ca3013bc32ec04ef0109013bc055404ef017d013bc19cc04ef0111013bc306c04ef071b013bc23a404ef0be1013bc191404ef066d0513400ee1336003b816f800ee05c2003b8040800ee0f16003b8518800ee15f2003b82f3800ee17aa003b83df800ee0ac6003b83c7800ee0fea003b8698800ee0f02003b83be800ee0ef2003b83ba800ee0076027781f7809de09e20277813c809de04ee04338056810ce015204338065810ce1b720db4813bc13c404ef0121013bc266c04ef02df013bc0b8404ef0083013bc18b404ef08e9013bc09dc0867014f0219c0a6408670a390219c375c086701f5018840fbe024203ef84cd80fbe05be03ef817080fbe010203ef811880fbe132e03ef80aa80fbe1b8a03ef853580fbe0e2203ef805680fbe015203ef818880fbe0bb203ef86db80fbe038e03ef829280fbe03e60dbc801dc1e2c00770a31001dc1efc007707f5001dc1e040077077d001dc1de400770775001dc266c007702df001dc0b8400770081001dc2be4007705e7001dc1e3c00770563001dc34c40077022f001dc271c00770083001dc10cc0077084d001dc00ec07df04f101f7c09e407df027701f7c02b407df00a901f7c032c07df0db906da409de024202778316809de13360277816f809de11d2027785c0809de02aa027780c0809de055202778031809de17420277830b809de0c3602778292809de142a0c54801dc1e2c0077099b001dc2be4007705e7001dc1e3c007705f3001dc158c00770d31001dc1ad4007702ab001dc265c00770d05001dc01c400770acf001dc242400770593001dc0aa40077002b001dc0824007706a9001dc07ec0077028303d7400de0c5a003783c5800de133600378170800de05be00378118800de045e00378115800de15f20037835a800de13c2003782e9800de0b96003782aa800de0fea003783c7800de007600378272800de04f20037801b809de085602778043809de03c602778031809de02aa027786b0809de0e560277815f809de01a6027782e2809de061602778420809de038e091c80f1c266c03c702e100f1c0b7c03c7022b00f1c189403c7062100f1c0e6c03c7058700f1c09cc03c7019d04694021e05a20087832a8021e02360087855b8021e0f560087835c8021e03e2008783538021e0f2e008784658021e1116008780f181fe2006f099b001bc0b84006f02df001bc08c4006f022b001bc021c006f02bf001bc030c006f00d3001bc1714006f030b001bc1f94006f0bcd001bc0a9c006f06a7001bc1484006f0ab7001b4021e04ee008784cd8021e05c20087816f8021e0456008785e98021e13c2008783168021e0f16008785188021e04620087804380fbe179e03ef81f78134609a204d983f281362010f02e10043c0b7c010f00870276c355409db084d0276c056409db01070276c358409db08eb0276c242409db06610532413660c5a04d984cd8136605c204d9816f81366045e04d9811581366045a04d981f78136609a204d980fa81366105204d9813781366123a04d9845b81366039a04d980e581366052e04d981cd8136616ce03c68268c18b409a3099b0268c0b7c09a3030b0268c002c09a30dbf0268c148409a30ab70268c23a409a30b4d0268c2cd409a301550268c185c00c503ef817080fbe05be03ef811880fbe045e03ef811580fbe045a03ef82e280fbe002a03ef81f781346061604d180fa81346105204d185e681346119a04d1835381346055204d1855b82e0207df05c501f7c36fc07df052101f7c2adc07df0b4d0591409de133602778170809de05be02778115809de17a6027784f0809de0c5a027783c5809de146202778118809de19520277809c809de0caa0277832c809de010a02778044809de0b8a02778426809de04ee03ef815f80fbe01a603ef818580fbe179a03ef835380fbe0a4203ef83f2800de133600378170800de05be00378116800de045600378117800de1052003780fa800de0c5a0037848e800de116e003780e6800de03960037814b800de0736003781e3800de17ca00378072800de006e098c813bc2f3c04ef0d99013bc36bc04ef014b013bc056404ef08ef013bc23c404ef0d07013bc192404ef063b04db400ee0576003b83c5800ee1462003b841a800ee1336003b853c800ee0ef2003b8170800ee05be003b8115800ee0aaa003b84f0800ee0462003b8116800ee15f2003b8155800ee132e003b8037800ee00e6003b80aa800ee1a76003b815f800ee0186003b8069800ee0b8a003b8185800ee0fca003b801d809de0856027780e3809de04ee03ef810e80fbe041a03ef856680fbe0b4a03ef84c48148204ef01c7013bc1c6404ef07e5013bc2ddc04ef0da3013bc34dc04ef029d013bc169404ef0587013bc346c1831) (ReplayFast.packedGroup 3 0x39b008cc161c0233019d008cc073c1199003b8084800ee00d6003b84f0800ee0f16003b8518800ee1aaa003b8683800ee179e003b838d800ee058a003b806f800ee01ca003b84db800ee078e003b839b800ee01ae003b8150800ee0eca039a801bc18b4006f078b001bc266c006f02e1001bc0b7c006f0231001bc08bc006f022d001bc0aec006f0af9001bc0b64006f0037001dc02040077007f001dc00ec023300c7008cc09dc02330433008cc0b1c023304d1008cc0b4c02330d33008cc0fbc023302e3008cc2104023302a3008cc36940233024f008cc092c023304c5008cc32a402330133008cc1e040233077d008cc1de402330775008cc1dc4023304d9008cc018c02330cbb008cc04240233))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x72501cdc1c8c073701ef01cdc370c0737052101cdc2adc07370dd101cdc345c0737029701cdc0ab40737081b01cdc087c104d01198316804661336011981708046605be011981158046615f20119835a8046604f2011980f6804660232039b803180e6e0076039b815f80e6e0186039b806980e6e0b8a039b86d880c2a02330625008cc18840233) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x99b001dc0b84007702df001dc08c40077022f001dc08ac00770af9001dc0464007704e5001dc265c0077006f001dc00ec061700c30185c034c061705c50185c0c2c0737) (ReplayFast.packedGroup 0 0x1dc18b40077))))))
def a1 : List (Nat × Nat) := [(27,0xfe07c83c01c00c906082b814409204001f80fa07102080f8060020), (29,0x1fc0f9064830415e0a204902000fc07d038818409804101f00c004001f), (67,0x74037683f81d00e406603241820b8054828812407e03e81c40da045), (241,0x1fc0f9064830415209f03f0130082039), (315,0x76a04001f40e2064030815009a04101f00c0052020), (517,0x76a07902000e206f03201840b805402800f806002f011808003e00e), (537,0x10007d03881840bc04d02080f8060020), (616,0x10007d03881b80c204d02080f8060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29867d800a6109a0029801d800a611d2002985c0800a60296002980a8800a60052004384778010e11ca004382ff8208a007700c7001dc02bc0077011d001dc1c6c00770b2d001dc0564182d000985de8002614b2000983fa800260f02000983be800261336000981708002605be00098117800260456000982ea800260102000984f580026018e0009803f80026096a0009811880026045a00098004800ee0562003b8021800ee00760087821d8021e145a00878043804560bbe0115802f804561a820115827c804561ae2011582cd8045600960115808a8045e11d2011780ab8045e02b2011784838045e0e36011780528045e01ba0117805c8045e0c6e09f6808ac0b44022b012505314021e096a008784cd8021e05c20087816f8021e0462008785168021e056e008785de8021e14b2008783fa8021e0f02008783be8021e045e008781168021e15f2008781718021e0e4a0087838c8021e1bd6008786d28021e13a6008781228021e0096008781328021e1bce059a802fc031c00bf0bbd002fc296400bf05df002fc350400bf005f0043c23a4010f01570043c0564010f09070043c1c6c010f00a50043c0374010f00b90043c18dc13ed005f80638017e015e005f808e8017e0e36005f85968017e02b2005f808882b4a007700c7001dc0024007702b7001dc0e04007704b5001dc12cc00770bbd001dc2964007707f5001dc1e040077077d001dc1de400770775001dc1dc4007707c3001dc1dac0077079d001dc266c007702e1001dc0b7c0077007f001dc276400770083001dc2be4007706b5001dc331400770055001dc013c00770cfb001dc00ec00bf06b7002fc166c00bf0d8d002fc177c00bf07a7002fc1f9c00bf00dd002fc027c00bf0ac3002fc0434016d004384cd8010e05c20043816f8010e045a004381178010e0462004381158010e0baa004380638010e00120043815b8010e177a0043852c8010e0fea004383c08010e0efa004380408010e13d60043825a8010e15f2004381698010e193e004382ef8010e0e460043801d8010e08760043838c8010e1bd6004386d28010e13a6004381228010e0096004381328010e1bce059a801dc0ac4007702b7001dc0e04007704b5001dc12cc00770bbd001dc2964007707f5001dc1e040077077d001dc1de400770775001dc1dc4007707c3001dc1dac0077079d001dc266c007702e1001dc0b7c0077007f001dc276400770083001dc2be4007706b5001dc331400770055001dc013c00770cfb001dc1adc00770dc1001dc166c00770d8d001dc07bc00770a9f001dc1e9c00770317001dc037400770879001dc001c143d0009802f80026056e000985de8002614b2000983fa800260f02000983be800260ef2000983ba800260ee2000984cd8002605be00098170800260102000984f580026096a0009857c8002619a20009866a800260ad6000986a180026054600098386800260d6e00098354800261912000980298002617a200098365800260382000985ab8002619ae0009810180026036a00098144800260dbe00098384800260dde000983ca800260d26000980ef800261ad20009808e80026113a000984ef8002609f200098554800260c1a0009800483152006f0dcf001bc1e2c006f0cc3001bc33b4006f099b001bc0b84006f02df001bc362c006f0231001bc08bc006f022b001bc08b4006f0043001bc00dc0077067f001dc1a040077069f001dc1a8400770a23001dc126c007704a7001dc270400770081001dc01fc00770277001dc2e9c0077082905e1400de0c5a003783c5800de0576003784cd800de05c20037816f800de05b20037801b800ee0076008780408021e00fe008780908021e010e01158063804560866011582688045604ee011580658045600c60115865d804560212011580be804560cb60115860d8045617c201158539804560cda011583228289a019700e10065c031c019701210065c186c019706250065c3244019701810065c05fc019707130065c306c019709030065c196c019709150065c045c121d0087801d8021e0242008783168021e13360087857c8021e0196008780438045609e20115808a8046611d2011980aa8046600c60119830d804660c4a01198660804660742011980738046604e6011984b480f3a022b04f1008ac07b4022b078b008ac28c4022b07bf008ac1fd4022b0781008ac1df4022b099b008ac0b7c022b02e1008ac0204022b02b1008ac18b4022b0231008ac08bc022b02bb008ac2be4022b06b5008ac0b64022b0dd3008ac0884022b020b008ac0844022b0dcb008ac274c022b0593008ac0b5c022b0621008ac183c022b0063008ac32ec022b0073008ac196c022b0915008ac0104022b09a1008ac0454129900cb84cd8032e05be00cb80568032e015200cb806580466017e011986dc804660622011982ec804661b8605248043c265c010f017d0043c0554010f006f0043c188c010f078b0043c28c4010f07bf0043c1fd4010f07810043c1df4010f099b0043c2be4010f05e70043c1e3c010f05f30043c0b84010f02df0043c08bc010f003b0043c0204010f09c70043c18b4010f02310043c32ec010f0dc50043c0444010f02d30043c2c84010f0c030043c1ebc010f05d90043c19b4010f066f0043c2df4010f0a810043c1c8c010f05250043c164c010f08d70043c2de413a5003b8316800ee0f16003b84cd800ee05c2003b816f800ee0462003b8117800ee0456003b8116800ee15f2003b835a800ee13c2003b82e9800ee0b96003b83fa800ee0f1e003b801d8021e08560087810a8021e145a008781858021e0232008782728021e04f2008780f18021e167a0087804380e6e00c6039b816980e6e02aa08e8808cc18b40233099b008cc0b7c02330997008cc01a402330109008cc05540233017d008c40c2e057e030b806180c2e0b8a030b839280c2e0e320da4808cc27840233078b008cc28c402330d55008cc351c02330daf008cc324c02330b87008cc0f1c023300e5008cc35f40e35) (ReplayFast.packedGroup 3 0x43806e82972007700c7001dc02cc00770125001dc02bc00770a1f001dc14ac00770317001dc1a9c1799002984cd800a605c20029816f800a6045e00298115800a60baa00298040800a613d600298644800a607020029825a800a60966002985de800a614b2002983fa800a60f02002983be800a60ef2002983ba800a60ee2002983e1800a60ed6002983ce800a6018e0029803f800a6010600298118800a600be00298014800ee0056003b8596800ee023a003b8474800ee02aa003b80a3800ee0ec2003b852a800ee0c56003b8314800ee062e003b8554800ee0a56003b80f9836f2005701110015c305c0057002b001dc053400770151001dc247c00770b83001dc25d4104500298063800a614b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1250021c14ac008706b90021c07c4008706a70021c220c008709710021c222c008706910384400ee018e003b83b4800ee0f0e003b85de800ee14b2003b82f7800ee0702003b867d800ee109a003b801d8010e11d2004385c08010e0296004380a88010e02b2004384778010e11e2004384728010e120e0043838d8010e0c76004382fe8010e0bfe) (ReplayFast.packedGroup 0 0x8704b50021c0b440087))))
def a2 : List (Nat × Nat) := [(4,0x3f81f80f9064830412408003f01f00e206102080fc060020), (20,0x7f03f01920c104902000fc07c038818408203e01800bc052020), (21,0x2aa02000e206e033814009a03e01800bc052004), (27,0x3f81f80f9078030412407d0388104060020), (29,0xaa80fe07e03a01920c105482000fc07c03881b80c2054026811407c030017808003e004), (33,0xfe07e03a01820b8054824810807e03e01c40da04d), (47,0x38a83f81f80ce04001f80f807103701840a804d02280c0052020), (101,0x2000fa07803881bc0c806102a013409004101c80c0050020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e1000dc18b400370231000dc08b4003702bb000dc189400370621000dc0e6400370583000dc09cc0037019d000dc25a4003708d3000dc22bc003703c3000dc2a0c0037023f000dc090c003700e5000dc2134003707bd000dc1d9c0037080d000dc006c006f017704784005e13360017816f8005e0cae0017832a8005e05c2001781158005e13c20017857c8005e0b9a001783c68005e0f36001784388005e151a001781168005e0f46001783168005e0086001780318005e0c4a001781cc8005e04e6001784b48005e0786001780728005e101a001780bf81c6a0007062d0001c266c000702df0001c188c000700630001c04240007017d0001c000c002f0da7000bc060c124d000384cd8000e05c20003816f8000e045a000381158000e0c5a0003815d8000e15c60003853c8000e0ef2000382e68000e0f1a000383cd8000e0c46000380318000e00da000380be8000e006e000381588000e0322000380378000e00d6000381698000e10e20003824b8000e17be000384f08000e0fea000381188000e045e000383d18000e151a0003801d8000e00860003815f8000e00be000382e18000e0e46000386d28000e0e32000385418000e010e000382d18000e0416000386e08000e03de0003854f8000e0612000383068000e1666000386e88000e00060017800b8045610460115861f804560bfa08f08043c0644010f017d0043c01d4010f062d0043c0b7c010f08490043c2fbc010f0c2b0043c25fc010f06150043c198c010f0d210043c19bc106d005f81588017e05a6005f824b8017e17be005f84f08017e0fea005f85208017e018a005f86158017e1a52005f868f8017e0612005f82d18017e0552005f854f8017e0e52075e8021c0424008709e10021c365c00870c5f0021c1c6c008705a30021c0e64008702c50021c037c008700e50021c1ea4008703c30021c06f40ec9003b8311800ee05a6003b82e6800ee0f1a003b83cd800ee13c2003b83fa800ee092e003b84cd800ee05be003b832a800ee0cd6003b8550800ee1482003b832d800ee0cc6003b8332800ee0b86003b84bf800ee1202003b8391800ee0b46003b8306800ee11ae051e801bc0aac006f0871001bc2784006f07f5001bc0b84006f02df001bc1544006f0ae7001bc1954006f0657001bc0214006f0c2b001bc34a4006f090d001bc2034006f07a3001bc168c006f0d1b001bc0b6c006f0165001bc0394006f06b7001bc1aa4006f0209001bc080c006f07a9001bc06f407850029824b800a613360029857c800a6056e0029802d800a600ba00298028800a600ae002986e3815420013099b0004c0b84001302df0004c362c001302310004c08bc0013022b0004c330c001306b50004c33b400130dcf0004c00dc001305d50004c2ef4001305e90004c02040013007f0004c2964001309eb0004c00ec001304f90004c09e4001300430004c0024005305df0014c327c00530d410014c1c4400530159008a4002600760009827c80026177a0009852c800260fea000983c0800260efa000983bc800260052000984e7800260012005f84cd8017e05c2005f816f8017e0456005f82ea8017e00fe005f825a8017e0462005f81178017e15f2005f83918017e1686005f808b8017e1ae2005f810a8017e0b36005f821d8017e0c42005f867d8017e00c6005f80848045200770029001dc00240077099b001dc0b84007702df001dc08bc0077022b001dc175400770081001dc27ac007700c7001dc01fc00770bbd001dc08c400770af9001dc00ec00bf005f0043c045c010f07610043c0554010f08e90043c23ac010f011d0043c04441659003b85de800ee14b2003b83fa800ee0f02003b83be800ee0ef2003b8014800ee139e003b8004800ee1336003b8170800ee05be003b8117800ee0456003b82ea800ee0102003b84f5800ee018e003b803f800ee0bde003b8259800ee096a003b8118800ee045a003b857c800ee05a6003b864f800ee0bbe003b8391800ee00760087808b8021e0ec2008780aa8021e0e26008780888021e0f62008784048021e1502008783368021e0cde008782cd8021e010e0119867d8046608760119810a804661bd6011985bc8274a022f0bbd008bc2964022f07f5008bc1e04022f077d008bc1de4022f09cf008bc12d4022f0627008bc18a4022f05b5008bc2a7c022f020b06e04021e177a0087852c8021e0fea008783c08021e0efa008780638021e1336008781708021e05be0087803f8021e0ec2008780378021e00e6008780848021e0e36008784838021e01620087806e8021e1ba2008784fb8021e0a560087831d8021e0c720087846b8021e17e609d2801dc266c007702e1001dc0b7c0077022f001dc08ac007705d5001dc0204007709eb001dc327c007705df001dc0b4c00770623001dc2ef400770a59001dc1fd400770781001dc1df400770779001dc273c007705ef001dc12cc007704b5001dc2be400770125001dc04740077052b001dc2a7c00770809001dc235c00770a8f001dc198c00770665001dc274c0077059b001dc189c0077060f001dc1d84007700730020400a60012002981c0800a6096a00298259800a6177a0029852c800a60fea002983c0800a60efa002983bc800a60eea002983b8800a60f86002983b5800a60f3a002984cd800a605c20029816f800a6045e00298115800a60baa00298040800a613d600298063800a600fe00298041800a6046200298116800a615f20029835a800a6191200298014800ee09f2003b813c800ee00760087821d8021e0086008784748021e02aa008780ab8021e02b2008780438045e022e01198031804660c4a0119831080466074e011982cd8046604e6011980ce8234a022f04b5008bc18ac022f0627008bc0f54022f05b5008bc0834170d0115806380456177a0115852c804560e360115848380456125e0115806e804560582011581ea8045613ee011584b48045601ae03a68043c2ef4010f0a590043c177c010f0d410043c1fc4010f00b70043c02940e35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b81158006e13c2001b857c8006e0b9a001b83c68006e0f36001b84388006e151a001b81168006e0f46001b81178006e0462001b815d8006e15c6001b853c8006e0052001b80018006e09c6001b824b8006e17be001b83fa8006e0c5a001b85738006e027e001b832a8006e0cae001b80448006e0b86001b800b8006e057e001b800d800de00c6003780be800de010e00378486800de101a003782d1800de02ca00378162800de01ca0037807d800de181a003783d4800de0786003780de800de0eca003781cc800de195a00378214800de041a0b86800dc09e40037099b000dc2be4003702e1000dc0b7c0037022b000dc17340037078d000dc1e6c00370871000dc1e1400370497000dc2f7c0037) (ReplayFast.packedGroup 2 0x1bc266c006f0af9001bc1734006f078d001bc1e6c006f09e1001bc1fd4006f0497001bc0b7c006f0655001bc19ac006f0a41001bc20dc006f05c3001bc198c006f0665001bc1c8c006f0b43001bc35c4006f020b001bc160c006f05a3001bc1884006f060f001bc25fc006f018d00204006e1336001b81708006e05be))))
def a3 : List (Nat × Nat) := [(1,0xf2078032418209204001fc0fa070037818409804101f00c0052020), (4,0x1fc0fc07c83c01820920388104060020), (11,0x1f20f0064830415208003f81f40e006503081500a004c02080f8060020), (13,0xf9078032418209204001fc0fa07003781840a804c02080c005e020), (20,0xcb80f907803901a80cc060824810807f038013008203f), (27,0x1f20f007203301820af054824810807f03e81c00de06d02f013008203e), (33,0x3811b642820f0066030410007f03e81c00c205e0280130082020), (67,0x740376871428208003f81f40de06c02f010407c03b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x289000cc1b7c003306e1000cc1c2400330a41000cc1bbc00330693000cc15640033024101324005e1336001781708005e05be001780018005e00fe001780408005e0c5a001781188005e045e001781168005e15f2001782f08005e0f1a001783cd8005e10e2001783df8005e0fea001783c08005e0efa001783bc8005e0eea0017800b800660032001b800d8008e00c60023830c8008e0c36002383128008e0c42002383118008e073e002382c78008e13ba002381398008e033a002384698008e12d2002382188008e079a002386808008e01ce002386778008e030e002380cb8008e142a08da800dc17840037078d000dc1e6c00370871000dc1efc003707f5000dc1e040037077d000dc1de400370775000dc1dc4003704a3000dc0b84003702df000dc01fc00370081000dc01a400370075000dc05f400370191000dc2cfc00370cef000dc175c003702c7000dc340400370b9b000dc21040037001b0011c16ac0047020d0011c368c004701c70011c2a8c00470aa90011c3004061d001b81708006e05be001b803f8006e1092001b80b38006e16e2001b85ac8006e0c7a001b830a8006e13ee001b83238011a0033099b000cc0b84003302df000cc08b40033022f000cc08c400330017000cc2be4003305e1000cc1e340033079b000cc21c4003307bf000cc1fd400330781000cc1df400330779000cc1dd400330003000cc02040033062d000cc1ad400330b49000cc157c00330019000dc018c00370625000dc188400370623000dc0e7c0037058f000dc27740037019d000dc073c00370279000dc07b41199001984cd8006605be001981708006601020019857c800660bc2001983c6800660f36001985a4800660abe0019816980066045a001981178006604620019800b8006610e2001983df800660fea001983c0800660efa001983bc800660eea001983b88006609460019803f800660c5a0019835a8006600de0019803a8006602fa001980c880066167e001982eb800660e460019800c8006e0b56001b800d8008e16b2002381638008e1a020023830a8008e05aa002386d28008e1736002386908008e049a002381258008e042a002381568008e114e002381128209a003305e1000cc1e340033079b000cc21c4003307bf000cc1fd400330781000cc1df400330779000cc1dd4003304a3000cc082c003300190011c2cf413b9001b80c88006e02fa001b803a8006e0c5a001b82d58006e12fe001b85ac8006e0cc6001b830a8006e13ea001b833783482003304a3000cc082c003308d7000cc351400330523000cc07bc00330127000cc3044061d001784cd8005e15f2001782f08005e0f1a001783cd8005e10e2001783df8005e0fea001783c08005e0efa001782518005e056e0017802d8005e00ba001780288005e00ae001786e38157a00070ae30001c266c000702e10001c0b7c000702310001c08bc0007022b0001c08b4000702bb0001c2be4000706b50001c171c00070a790001c1de4000707750001c1dc4000700290001c000c002f0017000cc006400370625000dc188400370623000dc0e6400370583000dc138c00370273000dc0674003708d3000dc2a0c003700f5000dc369c00370193000d4006613360019816f800660c6a0019824b800660c5a001980318006600d200198033800660212001980be800661b4e001986aa800661792001981638006601ea00198078800660b4600198214800660b860019842080066041a001986d180066038e00198551800661552001981848006615d20019800c82462002f099b000bc0b84002f02df000bc08ac002f05c7000bc000c002f022d000bc08bc002f0231000bc0aec002f0ae3000bc29e4002f0029000bc2be4002f05cd000bc1e34002f079b000bc21c4002f09e1000bc1ad4002f0a8d000bc008c002f0623000bc138c002f0279000bc005c006f0551001bc07b40075002383168008e00c60023849b8008e0322002380b28008e11ea0023800d8008e181a002380af8160a002f099b000bc0b84002f02df000bc08ac002f09e1000bc171c002f0af9000bc1734002f078d000bc1e6c002f0871000bc2a34002f022d000bc08bc002f0231000bc0aec002f0ae3000bc29e4002f0029000bc125c002f0bdf000bc18b4002f06b5000bc1864002f0625000bc1884002f0399000bc160c002f0273000bc0674002f0969000bc234c002f03c3000bc2a0c002f00e5000bc006c002f0187000bc005c0047092504264006e092e001b84cd8006e17f2001b82d18006e0d6e0d74800bc061c002f0189000bc064c002f08dd000bc23c4002f002305384000e1336000381708000e05be000381168000e0456000381178000e04620003815d8000e15c60003853c8000e00520003857c8000e0b9a000383c68000e0f36000384f08000e0fea0003824b8000e0c5a0003835a8000e0006001782718005e04f20017800b8006e010a001b85738006e1482001b82a88006e0b86001b80f68006e1686001b801d8006e0416001b80318006e0b46001b80be82fc2002f099b000bc0b84002f02df000bc08ac002f0af9000bc08b4002f022f000bc08c4002f02bb000bc2b8c002f0a79000bc00a4002f0003000bc138c002f0279000bc0b4c002f05cd000bc1e34002f079b000bc21c4002f09e1000bc1fd4002f0497000bc18b4002f06b5000bc2a34002f001b000bc1544002f01ed000bc00dc002f00170021c00ec008700630021c021c008705a30021c082c00870b3d0021c34b4008707290021c170c008700c50184400ee0c4a003b8310800ee0732003b82c1800ee033a003b80e782332002f099b000bc0b84002f02df000bc08ac002f001b000bc1544002f09e1000bc2be4002f05cd000bc1e34002f079b000bc21c4002f0a8d000bc08b4002f07a3000bc08bc002f0231000bc0aec002f0ae3000bc29e4002f0029000bc000c002f04e3000bc1fd4002f0497000bc18b4002f0043000bc005c00770063001dc290400770621001dc170c00770583001dc08441685) (ReplayFast.packedGroup 3 0x62d0011c2b8c004707830011c1dfc0047077b0011c1ddc004707730011c1ee4004707230011c2d0c0047001b0011c235c00470deb0011c34b4004703fb0011c07bc004701270011c2edc004708bf0011c05e400470c1101f54006e0ae6001b820d8006e1bce001b838c8006e04ca001b81238099a003302d3000cc015c00330051000cc01740033005b000cc0adc00330ae3000cc1e0c0033077f000cc1dec0033099b000cc0b84003302df000cc08c40033022f000cc08b400330af9000cc359400330cdd000cc273c00330ba5000cc11bc00330407000cc1adc003306a9000cc2f4400330779000cc1b2c0033077d000cc070400330cd7000cc2d5c00330781000cc080c003301b5000cc1fd40033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19816f8006605c200198040800660c5a0019811880066045e001981168006615f20019816980066030a0019800c800a619ce002986e3800a60efa002983c0800a60fea00298011800a6182a00298520800a602fe002983cd800a610c6078c8011c266c00470af90011c0b84004702df0011c08b40047022f0011c08c400470dc70011c1df40047) (ReplayFast.packedGroup 0 0x19802b8006600a20019802e80066056e00198070800661336))))
def a4 : List (Nat × Nat) := [(1,0x1f20f0070032418209204001fc0fa0700260104060020), (11,0x3f81f20f0070032418209204001fc0fa0700300104060020), (12,0xfe07e03e41e00c9060824810007f03e81c00de061026810407e020), (13,0x3e41e40f007703901a80cf06483141740af051024811c07002700e806c01e), (17,0x7c83c01dc0c906082f815e0a204902000fa07a038017009c04d02080e806c01e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9002fc02b400bf00ab002fc2da400bf080d002fc187c00bf0919002fc017c018b077d0062c1de4018b07750062c273c018b07710062c33cc018b020d05cd4029e0dd600a783768029e08de00a7809d8029e027a07b28043c266c010f02df0043c0b84010f00810043c01fc010f00290043c0384010f062d0043c08c4010f0af90043c021c014f00630053c1864014f061b0053c1894014f06230053c0224014f07810053c1df4014f07790053c1dd4014f09cf0053c1dc4014f09dd0053c04ec014f013d0053c359c014f0a750053c09cc014f019d0053c221c014f0ad10053c028c014f071b0053c2944014f017f050a4028e057e00a380648028e173e00a383f28028e039a091c8044c266c011302df0044c0b84011300810044c01fc011300290044c03840113062d0044c08c4011307f50044c362401130a410044c1564011303890044c1304011302730044c0674011308870044c0edc011300890051c1c6c01470a510051c05fc14290089815f8022601920089817d802260fca008980e682472010f099b0043c0b7c010f02e10043c0204010f007f0043c00a4010f00e10043c18b4010f00690043c0424010f017d0043c3054010f09050043c1c6c010f02c10043c0324010f00ad0043c02ac010f0b690043c22fc010f080d0043c0594010f061f0043c2464010f005f0043c1df4010f07790043c1dd4010f09cf0043c1dc4010f0ae70043c2abc010f0b9f0043c27dc010f09b30043c304c14e9005f84cd8017e05c2005f816f8017e00fe005f80408017e15c6005f81188017e0f02005f83dc8017e1b12005f817d8017e0a06005f81db8017e03e6005f80e5836f2008705410021c04ec1a31003b8169800ee01c2003b8170800ee05be003b803f800ee0102003b8316800ee0462003b8117800ee045a003b8424800ee02ce003b8011800ee058e003b8074800ee01da003b8078800ee0052003b807a800ee0f36003b85d2800ee0f1a003b86b3800ee0cf2003b821a800ee10c6003b80ba800ee02fa003b80bf800ee02f6003b8031800ee0092003b8023800ee0c32003b8312800ee006a003b801d8010e09520043842083692007700e1001dc0aec007702bf001dc09bc00770903001dc2ee40077090f001dc2fdc007700db04ab400a619ea00298438800a6151a00298573800a60f02002984e7800a60efa07788011c059c004700e10011c18b40047001b0011c018c004706110011c186c004706210011c242c004701970011c05fc0047017b0011c27fc004707150011c2414004700490011c198c004706390011c25540047060b0011c19bc0fb9001b80708006e0212001b80be8006e0e36001b80558294a00330cc3000cc362c00330009000cc33dc00330017000cc000c0033099b000cc0b84003302df000cc08c40033022f000cc08b400330af9000cc1ad4003302b7000cc01840033005d000cc014400330057000cc006400370029000dc339c0037001b0011c1e6c0047078d0011c16bc004705950011c10d4004706b7001d4006e1336001b857c8006e05c2001b816f8006e045a001b81178006e0462001b86e38006e0efa001b83c08006e0fea001b80708006e00fe001b80408006e0106001b83168006e15c6001b83c18006e0efe001b83bd8006e0456001b835a8006e10e2001b852d8006e146a001b85468006e00360023835b8008e0046004385168010e1bd6004383dc8010e017a0043860a8010e01fa004380818010e020a004380858010e021a0043801d8010e0fa2004383b88010e0f86004383b58010e0f3a004385448010e173e004380f78010e038e004386a28010e1036004380218017e13ba005f813c8017e1052005f85e68017e119a005f83558017e03a2005f80f48017e0e3e02068021c0a5c00870043002fc23dc00bf0dd1002fc028c00bf050d002fc067c0f25004381688010e014e004380938010e023e0043805c8010e0a1a0043841b8010e0cbe004383348010e03b6004384458010e054e0900801dc2f4400770d8d03654008e0d6e002384cd8008e05c20023816f8008e00fe002381168008e15f2002381178008e0462002386e38008e0efa002383c08008e0f46002380708008e15c6002383c18008e0efe002383bd8008e0eee002383b98008e0d6a0023820a8008e1b1a002383548008e18ea002383d48008e03f2002380fd8008e02ca002383468008e03b2002383848008e0dde002380f28008e040a002381038008e0dfe002381508008e037600238011800ee1766003b860e8305200370781000dc266c003702e1000dc0b7c0037007f000dc21c400370a8d000dc28d4003707f5000dc296c0037062d000dc2b8c00370783000dc1dfc00370231000dc08bc0037022d000dc2be400370573000dc1f240037041b000dc35bc00370775000dc28b4003709dd000dc1dc4003707c3000dc1dac0037079d000dc00ec003702e3000dc1c940035003b8170800ee05be003b8118800ee145a003b8070800ee0106003b8571800ee0f72003b805e800ee182a003b807e800ee020a003b8085800ee021a003b8523800ee05fe003b80f7800ee038e003b840d800ee052e003b801d8010e11ee004386e88010e0146004382898010e033e0792801dc0b84007702df001dc08c400770a2d001dc206c007700a7001dc049c007700b9001dc144c007702b9001dc2b340077082f001dc093c007701d7001dc06d4113500378413800de0ea200378348800de03ae07088014c015c005300510014c01740053005b0014c0adc005300e10014c266c005302e10014c0b7c0053007f0014c020400530ae30014c1e0c0053077f0014c1dec00530af90014c359400530cdd0014c273c00530ba50014c11bc005304070014c1adc00530bd10014c1aa4005307790014c21c4005306cb0014c1df4005302c30014c070400530cd70014c1e04005309b70014c080c005301b10014c1fd400530a8d0014c0b6c005302890014c0e24005307ab0014c1e5c005300d70014c047c005309050014c05fc117d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x63001dc27fc00770af3001dc189400770621001dc188c00770af1001dc340c00770ba9001dc09cc0077019d0469400a613360029857c800a605be00298170800a601020029816c800a6007600298021800a6045e002984f5800a60c5a00298118800a6045a00298053800a6010e002980148017e00c6005f830c8017e0c36005f83128017e0c42005f83118017e0112005f83c08017e0efa005f83bc8017e0eea005f84e78017e13a2005f83b88017e1ace005f81048017e1736005f8551834da0053099b0014c0b84005302df0014c08bc005300810014c27ac005300a70014c01fc00530029002fc038400bf062d002fc08c400bf022d002fc01a400bf0109002fc05f400bf0c15002fc1c6c00bf) (ReplayFast.packedGroup 2 0x8708370021c2444008709f70021c0504008707db0021c1cdc008705f504a8400ee0cb6003b833282402005300030014c03840053099b0014c0b84005302df0014c01fc0053062d0014c2be400530029001dc1e6c0077078d001dc218c0077017d001dc065c0077))))
def a5 : List (Nat × Nat) := [(12,0x7f03f01f20f006082480fe07d02080fc060020), (13,0x28208003f81f40c205e0268114076020), (17,0x5d02000fe07d03c01bc0c806102f013408a04101f00ec060020), (20,0xf907803801920c1057024810007f03e81c00de06102080f8060020), (27,0x1dc0be05b82c015e0a2049023811a084), (29,0x4a00de06701c00c0052024), (33,0xe8011e03901c00de06a03301900b405902a013807c03a017008003e01c), (81,0x2e8033c1920c1054828813209204201840a204d), (83,0x3a01c541e00ae05181fc0e006f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf70011c2be4004706b50011c2124004700230014c13cc005301ed0014c35c400530b3d0014c165c005302210014c085400530dcb0014c10dc005302d70014c2e4c00530b2705f94008e1336002381708008e05be002381188008e095a002382b28008e0e46002385d78008e14b2002383fa8008e0f02002383be8008e0ef2002381158008e0b9e0023803f8008e1986002382f18008e045e0023857c8008e00320023838d8008e120e002380578008e01620023806e8008e1ba2002384fb8008e0a4e0023854f8008e0c720023831d8008e151e002385f98165a003304ad000cc266c003302e1000cc0b7c0033022b000cc173c003300c9000cc02b4003300ab000cc0c4c00330dd1000cc370c0a4d001784cd8005e15f20017815b8005e00ba001780288005e00ae0dc68001c330c000700090001c33dc00070d8b0001c000c002f0017000cc0064004700230014c00a400bf0619002fc186c00bf0625002fc188400bf0623002fc017c010f069f0043c288c010f03850043c112c010f01f505344017e1336005f857c8017e0c5a005f80708017e153a005f83c68017e0f36005f84388017e05c2005f816f8017e00fe005f802f8021e01ea008785468021e1a06008783c08021e0efa008783bc8021e0eea008783b88021e13ba0087853a8021e1736008780ce8021e04e608d2802fc0b8400bf02df002fc01fc00bf0081002fc08c400bf06b5002fc010c00bf005f0043c065c010f0d1d0043c1e04010f077d0043c1de4010f09d30043c2744010f06b70043c08241a49005f80218017e01c2005f81708017e05be005f803f8017e0102005f81188017e0d6a005f84068017e142a005f80558017e0e36005f85288017e0326005f80438017e1a3a005f835b8017e0f02005f86ba8017e0efa005f83bc8274200870b590021c065c0ec500298004800a613360029857c800a619860029867b800a6003200298316800a61b1600298001800a6002e00298070800a600460029854e800a60f1a002983cd800a605c20029816f800a600fe00298031800a60212002980148010e1446004384da8010e178e0043867a8010e08b60043838d8010e015a0b688014c266c005302df0014c0b84005300810014c01fc0053062d0014c018c005301910014c3474005307810014c1df4005307790014c1dd4005307710014c042400530c150014c276c0053017d0014c01d4005300690014c0384005302310014c08b400530af90014c1ad4005300290021c0b1c008700f50021c2e6c008708410021c010c00bf09d3002fc083400bf0da3002fc071c00bf0aa3002fc2aa400bf0c0105cf4010e0c5a004384cd8010e05c20043816f8010e045a0043857c8010e0d6a004384248010e02ce004386ce8010e12e6004381138010e0442004380238010e05420c228014c18b4005300630014c064400530d1d0014c1e040053077d0014c1de4005301090014c266c005309370014c2fe4005308f50014c2414005301630014c0594005309d30014c18e4005306b70014c27dc00530d750014c20dc0053015d04e84008e0032002386618008e1b16002380048008e19ee002380018008e002e002380708008e0c5a002384cd8008e05c20023816f8008e0462002381178008e15f2002380148008e0046004383cd8010e0f1a004382548010e10c6004380be8010e032e004380318010e15e6004385758010e0c460043810a8010e16860ba88011c330c00470d8b0011c002400470cf70011c005c004700190011c00a4004702d30011c266c004702e10011c0b7c0047022f0011c000c004700810011c27ac004700230021c288c00870a190021c285c008701ab024f4008e10e2002380708008e1336002381708008e05be0023803f8008e0102002383168008e0462002381178008e15f2002380118010e19ea004380c18010e1b9a004383118010e00c6004380368010e02fa004384858010e117e0043830e8010e023e0043801d820da004702d30011c03840047062d0011c2b8c004707830011c1dfc0047077b0011c1ddc0047099b0011c0b7c004702d90011c010c004706170011c18640047061b0011c1894004706210011c188c00470023002fc017c011300ff0044c03f40113017f0044c203401130a150044c2604011302d10044c02ac011309190044c021c01130a7b0044c2abc01130a750044c09cc011308870044c26cc011302950044c2364173d008781dc8021e071e0087826a8021e04e6008780ce8221a00bf00e1002fc18b400bf0ae3002fc1e0c00bf077f002fc1dec00bf0777002fc266c00bf02e1002fc0b7c00bf0231002fc08bc00bf022d002fc2be400bf06b5002fc305400bf071b002fc032400bf00ad002fc02ac00bf080d002fc05e400bf08f9002fc017c010f020b0043c1adc010f00870044c1c8c01130b430044c235c1391008782c58021e1baa04e8802fc169c00bf02ff002fc370c0a250023816f8008e05c2002380408008e109200228021c21c4008702b10021c03840087099b0021c0b84008702df0021c01fc008700810021c18b400870ae30021c08c40087022f0021c08b400870af90021c018c008700690021c01ac0087006d0021c04240087017d0021c006c00870c150021c24140087071b0021c218c008702c10021c0afc008700ad0021c02ac00870b690021c2034008708bf0021c187c0087061d0021c0b54008701630021c0594008709190021c017c00870c070021c2444008700430043c1f6c010f0add0043c1214010f021506f54017e0562005f81698017e1336005f81708017e05be005f81188017e045e005f857c8017e0d6a005f81658017e0076005f83778017e00be008783be8021e0ef2008784e98021e0eea0087854f8021e0ee2008784ee8021e13be008786d582aba00bf099b002fc0b8400bf02df002fc08c400bf022d002fc1ad400bf0781002fc1ee400bf07a3002fc1c8c00bf07a9002fc095c00bf0269002fc092400bf0243002fc229c00bf0709002fc089400bf0221002fc079c104d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x783b58001e0f3a000780418001e1986000782f18001e19ee0007857c8001e00c6000780328001e00de000780118001e0b62000781058001e11ae000786968001e1686000786f58001e0a4e000780f78001e09e60007821b8001e06260007800c8001e000e0029843c82382004701090011c01cc0047006f0011c266c004702e10011c0b7c004702310011c08bc0047022b0011c173c004700810011c27ac00470baf0011c34bc004705db0011c12b400470c8d0011c1594004707230011c0b4c004703790011c12ac00470a590011c1fd4004707810011c1df4004707790011c1dd4004707710011c1f0c0047076b0011c1e740047007f0011c330c004705e30011c33d4004700830011c17ac0047) (ReplayFast.packedGroup 2 0x1e1336000781708001e05be000781168001e045e000781188001e095a000785d78001e14b2000783fa8001e0f02000783be8001e0456000782e78001e0102000784f58001e191a000782b28001e002e000786978001e0bb6000783918001e05a6000781bc8001e0956000783bc8001e0eea000783b88001e0f86))))
def a6 : List (Nat × Nat) := [(1,0x3f81f80f9078030412407f03e8104060020), (3,0x3f01f20f0064830412407f03e01c00de04101e00e0060020), (11,0x32e03e41c80d406082bc14409204201fc08203f), (33,0x8003f81f40e806e02f013407c03b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d0043c17c4010f00650043c0424010f0a670043c248c010f03a50043c2a8c010f07bb0043c06cc12f5005f81be8017e0962005f82578017e1776005f852c8017e0fea005f83c08017e0efa005f83bc8017e0eea005f83b88017e0f86005f83b58017e0f3a005f80cd8017e0c5a005f83118017e00c6005f80328017e00de005f80be8017e14aa005f86228017e0ace005f82948017e153e005f810a834aa006f019b001bc18b4006f00e1001bc188c006f0063001bc01b4006f0109001bc05f4006f071b001bc02ac006f080d001bc22fc006f061d001bc19b4006f003b05964005e05a6001785dd8005e14b2001783fa8005e0f02001783be8005e0ef2001784cd8005e05c20017816f8005e0456001782e88005e00fe001782588005e0462001781178005e045a0017857c8005e056e0017800b800de058e0037867d800de1a820037821c800de0bba00378420800de1b4a00378125800de048a00378132800de0052003782d9800de1bd6003786ef8350a005304b10014c012c0053004d0014c166400530de702b34005e056e001781698005e06fa001782588005e095e001785dd8005e14b2001783fa8005e0f02001783be8005e0ef2001783ba8005e0ee2001783e18005e0ed6001783ce8005e0336001784cd8005e05c20017816f8005e0456001782e88005e01c2001780418005e0462001781178005e15f2001780038005e0b660017835b8005e002e00298158800a600460029818a800a601920029838d800a601fa00298082800a602fe00298622800a60a520029854f800a61a56002980ed800a611ae00298459800a60bba00298345800a6148e00298527800a60e120029827a800a6052e096e8011c07bc0047072906a24005e00c20017815b8005e05a6001785dd8005e14b2001783fa8005e0f02001783be8005e0ef2001783ba8005e0ee2001782f88005e1336001781708005e05be001781168005e0456001782e88005e00fe001784ec8005e045e001780408005e13d6001782588005e04620017857c8005e0ace001786a18005e1a720017802c8005e00a60017859b8005e17a2001782ee8005e0d96001783dd8005e170e0017838c8005e1a6e001784208005e19ae001781e98005e1b4a001785518005e053a001783028005e057e0017806b82922000f02b70003c0df4000f04b10003c12bc000f0bbb0003c2964000f07f50003c1e04000f077d0003c1de4000f07750003c1dc4000f07c30003c1dac000f079d0003c066c000f099b0003c0b84000f02df0003c08ac000f05d10003c0384000f00830003c08c4000f022f0003c2be4000f004b0003c0134000f004f0003c1664000f05670003c10e4000f0a2d0003c3574000f04f50003c001c002f0315000bc0324002f071b000bc03f4002f0105000bc05fc002f0a47000bc3114002f05dd000bc14a4002f0a9f06954001e145a000780f78001e038e0007801b8206a000700090001c266c000702e10001c0b7c00070d8b0001c08c40007022f0001c08ac0007022d0001c330c00070af90001c1ad400070cf70001c000c000f05cf0003c1e24000f0baf0003c178c000f04ab0003c17ac000f03790003c12b4000f00830003c0204000f007f0003c28c4000f078f0003c2964000f09eb0003c1fd4000f0cf50003c1e04000f077d0003c1de4000f07750003c1dc4000f07c30003c1dac000f079d0003c001c002f00170011c00a400470023002fc186400bf0625002fc188400bf0623002fc0e8c00bf0597002fc13cc00bf0273002fc067400bf0969002fc234c00bf03d1002fc10dc00bf00e3002fc017c010f05b10043c1adc010f06a90043c0824010f0d250043c3754010f01890043c062c010f05650043c21341ad9005f84cd8017e1092005f80108017e1306005f80348017e030e005f849a8017e1b9208f48014c266c005302e10014c0b7c0053022d0014c08bc005302310014c005c005300070014c0de4005304ad0014c12ac00530baf0014c2964005307f50014c1e040053077d0014c1de4005307750014c1dc4005307c30014c1dac0053079d0014c08ac005305cf0014c01fc00530cc30014c178c00530cf50014c2764005300830014c33dc00530af90014c1ad4005302b50014c18ac005306270014c18a4005303d10014c16c4005305270014c015c005304f30014c00a400bf0565002fc2a7c00bf020b002fc36b400bf0d2d002fc0c4c00bf05db002fc032400bf0a47002fc03f400bd0057835a8015e03e20daa8014c16c4005303790014c12b4005304ab0014c2ebc00530a590014c1fd4005307810014c1df4005307790014c1dd4005307710014c1f0c0053076b0014c1e74005302e10014c0b7c0053022b0014c173c0053007f0014c33d40053022d0014c27640053022f0014c0204005309eb0014c020c005302310014c00a400af00570043c017c010f01930043c041c010f08f30043c23d4010f0d750043c165c010f015d0043c20c4010f067105964017e175e005f852c8017e0e36005f84838017e058a005f806e8017e13ee005f83d38017e01ae005f80de8017e0eca03a2802bc12b400af02bf002bc032400af0313002bc1f9400af01cb002bc07cc1599002985d7800a614b2002982ed800a6017a0029869e800a60fe200298083800a6017600298510800a6014a00b68011c2ebc00470a590011c12b40047099b0011c24dc004700630011c0644004708f50011c0064004705b10011c1adc00470d750011c165c0047015f0011c0574004709f70011c05ac16590019852c8006602da001980b780066165a001980ad827da002f0baf000bc2964002f07f5000bc1e04002f077d000bc12b4002f005b000bc005c0ac9000784cd8001e05c20007816f8001e045e000781158001e0b9e000780408001e13d6000782568001e175e000781188001e05a6000786978001e191a000782ed8001e0aca000783918001e0032000780038008e0c42002383118008e0b2e002386b8813ca00330627000cc18a4003305b1000cc235c0a4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7c3002fc1dac00bf079d002fc266c00bf02e1002fc0b7c00bf022b002fc174400bf007f002fc020c00bf0231002fc08bc00bf022d002fc0b1c00bf0cfb002fc350400bf0439002fc177400bf0841002fc369400bf02bf002fc093c00bf024b002fc09bc00bf0315002fc017c010f04f50043c021c01130a390044c159c0113021505a14021e1336008781708021e05be008781168021e0456008782e88021e00fe008784ec8021e0336008783168021e01c2008780438022600c60089830c802260c4a0089862380226074a008984b480f4a010f04390043c0df4010f04b10043c12bc010f0bbb0043c2964010f07f50043c1e04010f077d0043c1de4010f07750043c1dc4010f07c30043c1dac010f) (ReplayFast.packedGroup 2 0x21e0336008784cd8021e05c20087816f8021e0456008782e88021e01c2008780848021e0e36008780648021e015a0087818a8021e16d2008785e68021e0d4e0528802fc0df400bf04b1002fc12bc00bf0bbb002fc296400bf07f5002fc1e0400bf077d002fc1de400bf0775002fc1dc400bf))))
def a7 : List (Nat × Nat) := [(1,0x1fc0fc07c83c018209203f8104060020), (3,0xfe07c83c01dc0c906082480fc07d03801840bc04101f80ec060020), (11,0x3f81f20f0064830412407e03e81c00de06102080fc060020), (12,0x1cf8e2a07f03d81dc0a803b), (17,0x3c81dc0e406082f81760af0510248122084), (20,0x7f03e41e40f0072035019e0cb064827c12407e038010407e03b), (27,0x73e38a81f40de06102f013408a04101f00c0052020), (43,0x1f20c906082ec15a0a90510274124084), (47,0x7f03c81e00ee064830412407e03e81c00c205f02080f8060020), (67,0x5041fc0f007403241820a903f01f40e006102f0104060020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298115800a60ba200298118800a6017a002982ee800a60052008780318021e0c4a008783118021e074a00878051813d20053099b0014c0b84005302df0014c08ac005305d10014c0324005303150014c02f4005305dd0014c02ac005300ad0014c066c0053062d0014c0384005304b10014c08c4005300690014c05f400530b690014c2034005305290014c187c005301f30014c36f4005309190014c072c07a5001780cd8005e0c5a001784cd8005e05c20017816f8005e0456001782e88005e0212001780318005e0c320017830d8005e0c4a001783118005e0112001781d28005e09ea001781e98005e04e609688003c0df4000f04b10003c12bc000f0bbb0003c2964000f07f50003c1e04000f077d0003c1de4000f07750003c1dc4000f07c30003c1dac000f079d0003c266c000f02e10003c0b7c000f022b0003c1744000f007f0003c020c000f02310003c08b4000f0af90003c1ad4000f02b70003c001c002f02c7000bc33ec002f0d41000bc10e4002f05dd000bc2e1c002f03d3000bc005c005305670014c350c005300a10014c367c005303150014c0324005303a50014c28e40053060506234005e0962001784cd8005e05c20017816f8005e0462001782ee8005e10820017815b8005e045e001781168005e15f2001783928005e1bd6001786d28005e0b66001781228005e005202648003c0adc000f00170003c2eec000f0a590003c1fd4000f07810003c1df4000f07790003c066c000f099b0003c0b84000f02df0003c08ac000f05d10003c0384000f04b10003c08c4000f022f0003c08b4000f0af90003c001c010f04f50043c021c011f00bd0047c0324011f05dd0047c0c54011f0b4300504021e04f20087815b8021e06fa008782588021e095e008785dd8021e14b2008783fa8021e0f02008783be8021e0ef2008783ba8021e0ee2008783e18021e0ed6008783ce8021e1336008781708021e05be008781178021e0456008782e88021e0102008784f58021e0106008781188021e045a0087857c8021e0d6a0087838d8021e01fa008780868021e010e008f85a18023e03da008f82ee8023e1512008f818a8023e179a008f84148023e0e52008f83578023e0d56008f84668023e1ae2008f859e8023e0df2008f80f48023e0b32008f83778023e0096008f837f8023e040a05b28043c0adc010f037d0043c12c4010f04af0043c2eec010f0a590043c1fd4010f07810043c1df4010f07790043c1dd4010f07710043c1f0c010f076b0043c1e74010f099b0043c0b84010f02df0043c01fc010f09d90043c020c010f0af90043c159c010f0d430043c34e4010f00590043c0134010f05b30043c023c010f00a10043c34dc010f03150043c2a8c010f0a3905334001e056e000785dd8001e14b2000783fa8001e0f02000783be8001e0ef2000782588001e1336000781708001e05be000781158001e0ba2000781188001e045e000781168001e15f2000780438001e013e000780648001e062a000780508001e0e4a0007800380296004605b28050c0adc01430d430050c34e4014301c7069b4027e010e009f815b8027e1776009f852c8027e0fea009f83c08027e0efa009f83bc8027e0336009f84cd8027e05c2009f816f8027e0456009f82e88027e01c2009f82588027e0462009f81178027e045a009f857c8027e0e36009f807e8027e020a009f80bf8027e013e00a18158802860e4a00a18003802860b6600a18011802861a5a00a1818a80286188a0a9e804fc0adc013f037d004fc12c4013f04af004fc2eec013f0a59004fc1fd4013f0781004fc1df4013f0779004fc1dd4013f0771004fc1f0c013f076b004fc1e74013f0567004fc350c013f0d39004fc2954013f0d37004fc071c06290087815b8021e002e008781be8021e0962008782578021e17760087852c8021e0fea008783c08021e0efa008783bc8021e0eea008783b88021e0f86008783b58021e0f3a008784cd8021e05c20087816f8021e045a008781158021e0ba20087803f8021e13b2008781178021e0102008784f58021e0336008783168021e01c2008780418021e04620087857c8021e0d6a008782ee8021e017a0087838d8021e01fa008780828021e021a008785238021e062a008780438027e0b66009f835b8027e011e009f80f78027e0e52009f804f80286087200a180e380286103600a1801b80286052e00a1802f802860a5200a180ed802861b5a00a1856680286105e00a1845a8028607a600a18127802860d1a00a185b380286115a03a4804fc16cc013f05dd004fc0adc013f037d004fc12c4013f04af004fc2eec013f0a59004fc1fd4013f0781004fc1df4013f0779004fc1dd4013f0771004fc1f0c013f076b004fc1e74013f0055004fc1f9c013f0599004fc02dc013f0d8d004fc027c0f4d008f82ee8023e1776008f852c8023e0fea008f83c08023e0efa008f83bc8023e0be2008f82588023e0ace008f86a18023e1a72008f80298023e0fe2008f85e88023e016e008f805a8023e0f76008f80508023e011e0b2c8043c18b4010f04b10043c266c010f02e10043c0b7c010f022b0043c1744010f02310043c012c010f004d0043c013c010f05990043c159c010f04390043c07bc010f07290043c071c010f081b0043c0a5c010f005f0043c14a4010f0acd0043c20bc010f024f0043c091c010f01d70043c06d41135005f809383742006f0251001bc092c1155001785dd8005e14b2001783fa8005e0f02001783be8005e0ef2001783ba8005e0ee2001784cd8005e05c20017816f8005e045e001781158005e0ba2001780408005e13d6001780cd8005e0c5a001780708005e0962001781188005e15f2001781698005e002e0037802f800de006e0087827a8021e04f2008780438029600c600a5830c802960c3600a58312802960c4200a581d2802960b3200a5813980296033a00a584b48029611a600a581e980296087200a5804480296124200a5838d80296014605dc8044c03fc0113017f0044c28541231) (ReplayFast.packedGroup 3 0xaf90001c0b84000702df0001c362c0007022d0001c08ac000702310001c0024000700030003c1744000f05e50003c2eec000f05ed0003c12c4000f007f0003c0384000f0a590003c18b4000f019b0003c2764000f05f10003c001c002f00170014c00a4010f09230043c1c6c010f09f70043c1eec010f0cfb0043c3504010f06450043c191c010f04390043c1774010f0bd70043c1664010f06210043c018c010f00690043c01d4010f017d0043c26a4010f08bf0043c242c010f05b30043c02cc010f061f0043c0834010f08df0043c2e1c07a5002985dd800a614b2002983fa800a60f02002983be800a60ef2002983ba800a60ee2002980cd800a60c5a00298258800a6133600298170800a605be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17839e8005e00c6001786ad8005e03e2001783538005e0c36001784e78005e1526001786028005e055a001784058005e0f320017838b8005e0cce001780f08005e16e209d28004c18b40013029b0004c265c00130d870004c0644001302a90004c23d400130b8f0004c0b5c13590007815b8001e00a20007864e80d2a00070cc30001c266c0007) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17803d8005e046a001783d68005e0ef2001785428005e0c5a001786618005e00060017839f8005e15f20017862e8005e1b1e001780aa8005e032a001780a88005e0302) (ReplayFast.packedGroup 0 0x17835c8005e13360017816f8005e05c2))))))
def a8 : List (Nat × Nat) := [(1,0xfe07e03e41e00c10490104060020), (3,0xfe07e038018209303f818008203f), (4,0x31a03f817009304001fc0fa07103701a00c805e02a010407c0300148088040008), (11,0x1d58e0665c07f03f01f20f0066830415a07f03e81c40a004902080f8060020), (27,0x3641920c5058028012208e), (47,0x9601f409a03c01800b405200c), (68,0x58410007d03a018409a04501e008003a014)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b70057c1d24015f01ff0057c0824015f020b0057c0ab4015f09d10057c273c015f0c4d0057c057c015f09770057c1eec015f016b03d44028e0f1200a385188028e0d9200a383638028e02de00a380b68028e0f5200a384bb8028e02b607ba8043c04a4010f012f04bb4016e056e005b80288016e193a034e800bc000c002f0877000bc1e0c002f0cc3000bc1cfc002f099b000bc2be4002f02df000bc021c002f005b000bc005c014700c70051c1d14014700cd0051c030c014702e50051c1e4401470a770051c0d64014707790051c29f4014707750051c1dc4014700a30057c0424015f01550057c05f4015f01910057c02bc016702c70059c03d4016708590059c21bc016701a9039a402be064a00af814d802be18c200af81a4802be166200af8104802be041600af819e802be066e00af809b802be1b520da08051c21dc014707830051c1e44014707790051c1dd4014707710051c0b940147062d0051c1a5c014706950051c265c014700630051c1cf4014706250051c0c640147087503854005e1986001780018005e010e0017802d8005e0c5a0017843b8005e0f060017839f8005e0d92001783638005e0d86001784cd8005e15f20017816f8005e0146001781638005e01ea001784d28005e015e001782688005e002e00b383c8802ce14ee00b38058802ce148600b385f8802ce02fe0d54800bc330c002f0003000bc1cfc002f04d1000bc03d4002f09a5000bc03c4002f00ed000bc03a4002f02c7000bc266c002f0af9000bc023c002f073d000bc1b24002f06c7000bc1a5c002f06c3000bc1a64002f02e1000bc0b7c002f0079000bc2764002f09a3000bc1eec002f0781000bc2784002f09db000bc1ea4002f077d000bc1de4002f00b1000bc005c016709cf0059c0854016701ad045c402c613a600b1835b802c6041a0748800bc1de4002f0775000bc18b4002f0cc3000bc000c002f073f000bc266c002f0af9000bc0b7c002f0849000bc3534002f09df000bc1ae4002f00170058c07c4016306a70058c1e3401630a930058c19e4016307ff0058c0ab40163018f0690402be0d2e00af834c802be05c200af816f802be025200af809b802be025e00af804f802be135e00af810a802be035a08b88051c000c0147099b0051c2be401470cc30051c1cfc014700870051c016c0147008f0051c1cf40147062d0051c21dc014707830051c0b84014702df0051c0b64014704330051c028c015f00af0058c0d84016303550058c1e4401630a770058c1e34016302350058c1de401630a7d0058c0294016307750058c064c016301590058c2fe4016303490058c366c01630d9303d6402be0c5a00af8661802be000600af839f802be0d3600af834b802be133600af857c802be05be00af835a802be1aee00af84ff802be11ea00af85fc802be0f1a00af816b802be015e00b18084802c602b200b18031802c618ba00b18310802c614fa00b183c0802c60efa00b183bc802c613a600b18586802c6041209d08057c330c015f00030057c1cfc015f099b0057c0b7c015f0d770057c23cc015f01650057c2be4015f09ff0057c1e34015f06c30057c0b84015f00790057c2764015f04330057c18b4015f06c90057c1b1c015f06830057c1c6c015f09070057c05cc015f01710057c0364015f00d50057c2d1c015f0bab0057c1eec015f01550057c0604015f07810057c2784015f07a90057c018c015f077d0057c005c015f06170057c1de4015f077506a9402960d3200a586aa802960e3600a5848380296058a00a5806f8029601ca00a585d580296063a00a5806b802960eca03188051c330c014700030051c1cfc014700870051c016c014704330051c18b40147099b0051c0b84014702df0051c04a4014701370051c04bc014709af0051c028c014b08690052c01ec014b0d990052c059c014b03490052c082c166100a386618028e000600a3839f8028e086600a384cd8028e15f200a380478028e0e7a00a381708028e05be00a383c08028e14ee00a384f08028e0efa00a3811a8028e1ab600a383bc8028e0eea00a383b88028e13be00a380918028e014200a386a78028e13a600a3835b8028e041607488050c1a0c0143071b0050c241c014300e50050c036401430aaf0050c21b4014306bb0050c07240fed009f809a8027e00ba009f803d80d62011f06c30047c1b1c011f06c90047c27cc011f06970047c1a64011f099b0047c0b7c011f09970047c0424011f01550047c36ec011f0d550047c36bc011f008f004fc0b1c013f09a3004fc03d4013f00f1004fc1e04013f0a77004fc2694013f09db004fc1df4013f0cd3004fc1de4013f0c8b004fc273c013f0215004fc06b41171008f83618023e05be008f84cb8023e0212008f86aa8023e13b2008f80aa8023e1b5e008f86dd8023e0322008f83648023e0d8e008f84ff8023e0e36008f84838023e0f1a008f806f8023e011e009f80948027e025e009f85428027e10d2009f83d48027e14ee009f806a81eea011f09970047c0554011f0d95047440176026a0c96802dc21dc00b70783002dc1dfc00b70683002dc0adc00b70061002dc016c00bb005d0047c0144011f0c9d0047c2694011f03490047c0ccc011f07c90047c2174011f07750047c071c011f01c50047c070c011f07710047c2e7c011f0a750047c2a2c10c9008780018021e0d86008783638021e0d92008784f98021e19860087839f8021e0d06008784cd8021e15f2008781708021e05be0087835a8021e06ba008781b98021e134e008783df8021e00ee0087803d8021e0f1a008783c08021e06ce008785428021e0efa008785a88021e0ef20087835c8021e0eea008783b88021e000e0087800b8021e057e008783a28021e01820087804e8021e012a008784358021e06de008780d28021e03e6008780148021e0e7a008783538021e1782008785598021e12ce008786108021e0fd60087812d81d2a005306230014c265c0053006d0014c0554005308fd0014c2d1c005302a70014c0b441119) (ReplayFast.packedGroup 3 0xb386c0802ce0efa00b38542802ce0e7a00b383bc802ce04f200b383ba802ce0ee200b383e1802ce179600b38031802ce02aa00b38474802ce153200b38056802ce015200b386dc836d2000f062d0003c1cfc000f02b70003c001c01670c950057c031c1b65001786618005e00060017839f8005e0d92001783638005e0d86001784cd8005e05c20017816f8005e002e00af81b1802be0f1200af81ba802be00f200af803d802be146200af84ec802be00b600af8051802be01d200af8076802be0f5207ba8051c021c014707890051c28c401470a7d0051c1e040147077d0051c1de4014706c90051c1b1c0147069b0051c1a6401470d770051c23d4014708f30051c0b6c014700a30057c0d3c015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbcb005bc018c016f0109005bc0554016f017d005bc0644016f0907005bc36bc016f0c61005bc348c016f07ad005bc364c129100b38316802ce133600b38170802ce05be00b38115802ce0d8600b38363802ce0d9200b384f9802ce0d0600b3857c802ce06e600b38194802ce134e00b383df802ce06ce00b383c6802ce0f0200b384fc802ce0242) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22b005bc0aec016f0877005bc1a0c016f0af9005bc10cc016f0a77005bc29e4016f0327005bc0da4016f0a7d005bc1de4016f078d005bc1dd4016f0771005bc1f0c016f) (ReplayFast.packedGroup 0 0x5bc18b4016f099b005bc0b84016f02df005bc08bc016f))))))
def a9 : List (Nat × Nat) := [(3,0x1fc0fc070033018209303f81f40e204802080fc060020), (11,0x3f81f80f9078032018207f0388104060020), (20,0xbc05802b411808003e81c40dc068024811408203e01800a4040008), (45,0x7f03f018209303f81f008203f), (46,0x7f03c819c09303f81c40de064), (67,0x3f012607f03e01c40de064), (71,0x7f03c81e00c104982000fe07d03881840a004101f00c0052020), (79,0x1fc0f2067032018a09303f81c40de045), (80,0x2e8058019a0c104982000fa06102f0140092020), (81,0x6c307f03f018209304001fc0f807103201840bc04902280f8060020), (82,0x6af0b0032018209304001f40c205e028012008a020), (87,0x10007f03e81c40c204d01f80f0060020), (88,0x19701fc0fc060827c12603a), (89,0x1f20e0064830412608003f81f40e206002080f8060020), (91,0xf907803241820a904982000fe07d03881840bc05002080f8060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770046c0334011b099b0046c0b7c011b02e10046c01f4011b00790046c0004011b078b0046c28c4011b0a7d0046c1e04011b077d0046c1de4011b07750046c1dc4011b03830046c18b4011b09ab0046c17cc011b032d0046c0dfc011b073f0046c1ccc011b00630046c023c011b061b0046c1894011b06210046c2ec4011b031b0046c0d1c011b008d0055c086c0157021f0055c216c0157072d0055c2194015702c105b7402360d36008d834b802360536008d85868023603fa008d83a68023605ae008d8154802360f5e008d80878023615be008d80a8802360302008d84c2802361212008d848f8023617d2008d8046802ae0bf607d4800bc000c002f06c3000bc1b1c002f06c9000bc27cc002f099b000bc001c002f078b000bc28c4002f0a7d000bc27e4002f02e1000bc0b7c002f0743000bc08d4002f07ab000bc330c002f0377000bc2964002f0bbb000bc1e04002f09cd000bc0334002f0001000bc1df4002f0779000bc1dd4002f0383000bc26ac002f073f000bc2be4002f02d3000bc3264002f0853000bc325c002f033b000bc023c002f006d000bc01bc002f0155000bc05f4002f00170055c27740157062300554005e0d86001783638005e0d92001784f98005e14b2001785dd8005e1356001784cd8005e0f16001785188005e14fa001784fc8005e10a60017819d8005e05c20017816f8005e0e860017811a8005e07060017857c8005e1ab60017800b802ce065e00b385be8217a015709ab0055c1b0c015706c70055c1b24015709f30055c296401570bbb0055c044c01570b410055c1c4c0157032f0055c0b440157011b0055c1e5c015702550055c07741191008f83168023e132e008f80318023e0e7a008f83108023e068e008f81088267200370003000dc1b0c003706c7000dc1b24003709f3000dc266c00370007000dc1e2c00370a31000dc29f4003709f9000dc0b84003702df000dc1d0c00370235000dc1eac00370cc3000dc296400370bbb000dc000400370781000dc1df400370779000dc0e0c0037062d000dc26ac003705f3000dc0ddc0037073f000dc1ad400370109000dc056400370997000dc018c0037073d000dc188400370347000dc005c003707af000dc0a0c003701d304d64005e0d86001783638005e0d92001784f98005e14b2001785dd8005e0f16001785188005e14fa001783c08005e139a001780668005e1336001781708005e05be001783a18005e046a001784fc8005e0706001784d58005e15f2001780878005e15be001785f18005e10a6001781978005e1ab6033a8000c1e2c00030a310000c29f4000307810000c1df4000307790000c1dd4000307710000c0e0c000303770000c1a0c0003099b0000c0adc000300610000c005c0003004b0000c01340003004f0000c0d1c0003033b0000c26940003099d0000c2174000309dd0000c0714000301c30000c21bc00030a750000c219400030a8b0000c034c00030001000dc312c14ed0017864e80d42000f0cc30003c000c000f073f0003c1b24000f06c70003c1b0c000f099b0003c0b84000f02df0003c001c002f0371000bc2184002f099f000bc2e74002f037b000bc21c4002f062d000bc005c0037008f000dc0aec0037022b000dc2f2c00370a77000dc1d3c00370063000dc01fc003709d9000dc006c015700e90055c03b4015707a903dd4006e02fa001b80848006e00d2001b81bd8006e01c2001b85ce8006e0f02001b83be8006e0c5a001b84cd8006e05be001b800d802ae0e3600ab81a6802ae016200ab8064802ae015a00ab8055802ce0d6e00b384d2802ce05ce00b38406802ce0e7600b3830f802ce1316031e8047c2184011f08710047c1b24011f06c70047c1b0c011f099b0047c0b84011f02df0047c0d7c011f00790047c2764011f008f0059c03a4016700ed0059c1ea40f75008f81af8023e1336008f841e8023e002e008f81bd8023e0c5a008f84308023e0d86008f83638023e0d92008f84f98023e05be008f802d8023e0212008f80c98023e02fe008f80318023e0c42008f80288023e068a008f86938023e069a008f835b8023e04120748802dc2e7400b70781002dc1df400b70779002dc1dd400b70771002dc205c00b700a1002dc039400b700cf002dc0c7c00b70873002dc1aec0fed0051819c801460c420051831180146068a005181088297a002f02b7000bc0144002f0c9d01a64001e1986000780018001e0e7e000783648001e0d8e000783618001e0d06000784cd8001e05c20007816f8001e002e000781158001e0e9e000780038016e0f12005b81ba8016e0656005b802d8023e06d6008f85188023e0102008f803f8023e14fa008f80438023e13b2008f83c08023e0efa008f83bc8023e0eea008f83b88023e0f86008f85e58023e011e00b38031802ce18ae00b38074802ce01da00b383d481eea011f02b50047c18ac011f06270047c0c84011f034f0047c1d1c011f021f03a44001e1336000781708001e05be0007800b8001e04560007815d8001e1986000780018001e0e7e0007843b8001e0d060007857c8001e0c5a000780038023e0166008f8047802de018e00b7853b802de14f200b78193802de14fa00b783bc802de0eea00b783b8802de0f8600b785e5802de00c600b78084802de02aa00b780be802de032200b7805b802ee01ea00bb84d1802ee134a00bb85e4802c2016f0327005bc0a6c016f0da7005bc3184016f0b31005bc2524016f0209005bc082c016f033f005bc273c016f0137005bc36a4171d008f86618023e0006008f839f8023e002e008f815d8023e1336008f81708023e05be008f81158023e000e008f80598023e0c5a008f843b8023e15f2008f8047802de0e7a00b7805b802ee01ea00bb84d2802ee017600bd8268802f614ee00bd853c802f6134600bd8058802f60c6600bd833d802f60c6200bd80b382dfa017702c7005dc1a5c01770699005dc04a401770137005dc04bc01770183005dc36640177005d005dc219c01770215005dc06b41171) (ReplayFast.packedGroup 3 0x775000bc1dc4002f0383000bc1b0c002f06c7000bc1b24002f09f3000bc2964002f0bbb000bc330c002f0377000bc1cfc002f099b000bc0b84002f02df000bc1d0c002f09cd000bc01e4002f00cd000bc2764002f001b000bc0284002f00170046c02c4011b09a50046c03bc011b00eb0046c1ea40f750017800d8005e0006001783618005e0d8e001783648005e13e6001784cd8005e000e001783c58005e14620017853e8005e13f2001781708005e05be001783a18005e046a001783d58005e1986001781bb8005e14b2001785dd8005e0f02001784e68005e019a001781c18005e0e7e0017835a8005e10920017849e8005e002e008d80468023e02aa008f84748023e15be008f808d8217a011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1853e800060f02000184fc800060efa000183bc800060eea000183b8800060f86000180008005e002e001b815d8006e1796001b853b8006e00c6001b80908006e018e001b80708006e09a2001b865d8006e02fa001b845f8006e0cb6001b83368217a002f0003000bc001c002f078b000bc28c4002f0a7d000bc1e04002f077d000bc1de4002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18001800060d0600018361800060d8e00018364800060e7e000184f98000614b2000180038000606ee000183c58000617760001819680006070600018518800060c5a) (ReplayFast.packedGroup 0 0x18661800061336))))))
def a10 : List (Nat × Nat) := [(0,0x7f03f01f20f00608104060020), (40,0x3c0182093038010407202e), (45,0x160078033418209304001f40e006102f012408a020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb8059802ee03de00bb80d5802ee1b0600bb805d802f6047200bd858b831b2017706b5005dc266c017702e1005dc2be401770291005dc286c01770a9b005dc1e840177077d005dc1de4017700b3005dc09ec017700bb005ec023c107d00b3815b802ce1a8600b3869c802ce050200b3813a802ce0eb200b383ab82292011b02b70046c0004011b02910046c330c011b099b0046c2be4011b02e10046c0b7c011b06b50046c08cc011b02350046c2d44011b001b0046c023401670c530059c1f8405e1008d815b802360aae008d81868023600b2008d866780236038e042c8003c001c011b099b0046c0b7c011b02e10046c01f4011b00770046c0adc011b0cc30046c2a6c011b01990046c0004011b02910046c2be4011b06b50046c0234016709e10059c286c016705c90059c1254016707a10059c0d94016707f50059c1e340167077d0059c1efc016707790059c3174016707750059c0524016701470059c055c016707710059c1f0c0167076b0059c1e74016700b3005ec02f4018b02390062c08ec018b0c6d0062c07b4018b0b430062c2c5c018b05c10062c2c94060d00bd854d802f6133600bd816f802f605c200bd803b802f60f4200bd83be802f60ef200bd83ba802f60ee200bd850d802f6056e00bd8148802f615f200bd835a802f6017600bd841f802f60d6e00bd805e80316047a00c583ad803160eb200c5836a80316050200c5845d803160b0200c5814f8031600aa00c585518031619c60426805ec266c017b02df005ec0b84017b0077005ec286c017b00bb005ec20fc017b0365005ec1254017b0a9b005ec1e84017b077d005ec1de4017b0775005ec1dc4017b07c3005ec1dac017b079d005ec01f4017b02b7005ec2be4017b06b5005ec1af4017b0c53005ec2c54017b0685005ec1a1c017b05c1005ec224c017b0755005ec2c94017b0427005ec250c017b0055005ec07bc017b0819005ec22dc017b0581005ec0734017b09390594402ee056e00bb8148802ee133600bb857c802ee05c200bb835a802ee009600bb8027802ee0b0200bb8213802ee050200bb83aa802ee0eb20b148059c2a6c0167099b0059c0b7c016702e10059c01dc016707a10059c1df4016707790059c1dd4016707710059c286c016700610059c0adc016702910059c2be4016706b50059c153c01670d430059c34e4016700590059c014c0167004d0059c0a040167083f0059c1d64016706b70059c2ca401670bd10059c20cc0167029d0059c06c4016703970059c24ac016706050059c0f0401670aa90059c06e40167096d05c540236000e008d815b802360002008d8661802361336008d857c8023605c2008d816f802360466008d811a8023616a2008d800d80236011a00b38029802ce016600bb8580811f20167099b0059c0b84016702df0059c08cc016702350059c02340167004d0059c014c016700590059c01f4016702b70059c2a6c016707830059c1dfc0167077b0059c0664016702910059c2be4016706b50059c314c016700ab0059c02cc017700b7005dc350c01770591005dc11ec01770343005dc104c017707d1005dc162401770779005dc1e3401770771005dc1df4017707c3005dc1e040177076b005dc1fd40177079d005dc1efc01770c5d005dc051c01770157005dc2c9401770943005dc071c199d00b78170802de05be00b7811a802de0d6a00b78140802de165200b78354802de03f600b7837c802de0d1a00b783f7824fa016704190059c15c4016707550059c0a04016708a10059c30ec016706ef0059c1be4016706f70641402ae0d6a00ab8628802ae0eaa00ab820c802ae082600ab8594802ae12fa00ab836b802ae050e06ca800dc006c015701eb0055c28741089008d84cd8023605be008d81708023600fa008d803080236056e008d854d802360f06008d83bf802360ef6008d80cc802360522008d857c802360d6a008d84e78023608da008d82b0802360f9e008d8605802360ef2008d8629802360f1a008d83b8802360efa008d82ab802360f02008d83fa802360f7e008d862e802360292008d80a38023602ae008d8592802361286008d867580236199e008d80e380236039a008d820280236070e008d802a80236009e008d8302802361256008d84f6802360a7e008d814e82ca2000f099b0003c0b7c000f02e10003c01ec000f00770003c0adc000f0cc30003c2a6c000f00010003c0a44000f0af90003c1ad4000f02d30003c001c011b008d0055c278401570a1b0055c1724015707a10055c20fc015707f50055c1e340157077d0055c1efc015708070055c1de4015708130055c1704015709cf0055c023c015702390055c08ec01570b4306364023e0ea60b888046c0b4c011b02b70046c0004011b0cc30046c266c011b0af90046c0b84011b02df0046c08cc011b02350046c2d44011b001b0046c005c011b00530046c04e4011b012d0046c04cc011b08150046c314c011b0b01023e4006e0522001b835a8006e1ab6001b85a98006e03d6001b850e8006e0036008d83658023604fe008d836980236117a008d8642802360d62008d8684802361a1a093a800dc1b7c003706dd000dc22f40037027d000dc1bbc003707ed000dc07741191001782368005e0ac2001784e78005e18a6001783c68005e0ef2001782ab8005e0efa001784038005e0f02001783df81fd2000f02d30003c266c000f02df0003c0b84000f007b0003c01dc000f02b70003c0004000f02910003c330c000f0af90003c012c000f004d0003c013c000f0007000bc2784002f05c9000bc1604002f0427000bc1fd4002f078d000bc0a04002f07bf000bc2294002f0807000bc09d40b81000780008001e0522000786618001e13360007857c8001e05c20007816f8001e0d6a000781198001e046a000785a88001e0d72000780018001e1ab6000785a98001e03d6000783aa8001e143a000782098001e0502000784be8001e16aa0007836f8001e1522000785728001e04e206ca8001c11b4000704050001c1d5418a1) (ReplayFast.packedGroup 3 0xbb8594802ee055200bb80a3802ee029a00bb80a7802ee036200bb81ca802ee14c200bb8181802ee038e00bb8667802ee045200bb828c802ee03ea00bb8421802ee09be00bb8564802ee0c1a08fa8046c330c011b0a9b0046c1e0c011b07910046c1de4011b04910046c0adc011b00010046c266c011b0af90046c0b84011b02df0046c08cc011b02350046c2d44011b001b0046c1524011b0d430046c0164011b00530046c0134011b00ab0046c02dc0b410007815b8001e19860007854d8001e0002000781488001e13360007857c8001e05c20007816f8001e0d6a0007803b8001e000e008d815f8023601a2008d806080236011a00bb850d802ee0f4200bb8183802ee0b8200bb83be802ee0ef2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61816f8018605c20061804080186139a006183c0801860fea006183df8018615f2006182df801860f1a0061854d801860f06006183c8801860ef2006182488018600c200bb815b802ee052200bb835a802ee0a9200bb86a1802ee1a7200bb8059802ee00a600bb8026802ee102600bb8140802ee0b7a00bb82d0802ee149a00bb8388802ee0d6e) (ReplayFast.packedGroup 0 0x1861336))))
def a11 : List (Nat × Nat) := [(1,0x1fe0f907903b81c80e006a030417c0ae049018005c01e), (3,0x1f80f9078032018209203e81c40c004902080fc060020), (11,0x3fc1f20f207203801a80c105f02b812407103781900c002e), (13,0x3fc1f80f907903c01c80d4066832018a0c105f02bc15a092), (48,0x55407f83e41c00c806082b8100071036018009a04802080fc060020), (70,0xfc07c83c019a0c806082480c004802080fc060020), (71,0x2000ff07c83c81dc0d406782ec15e092), (85,0xe283fc1f20f207703901c00d406082f814409203000e806c01e), (89,0x31a04001fe0f9079033c18a0b8057028808203f), (91,0x38a0ff07c83c81de0cd06082f81760b705702b4144036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b0049c0afc012700950049c024c01bb00c1006ec0be401bb02cb006ec263c01bb07b9006ec1f9401bb0ab3006ec2dec19f900db81078036e042600db84cd8036e05be00db81708036e00f600db811a8036e046600db80cc8036e0c5a00db857c8036e016e00db83a98036e019200db80968036e026600db80678036e0c4200db80318036e00da00db80398036e00ea00db806d8037613a600dd82d6803760efa00dd8515803760f0200dd83df81fd201b7099b006dc0b8401b702df006dc08d401b7007b006dc084c01b700cf006dc0b8c01b702d3006dc083c01b7021d006dc1ae401b70233006dc0a4401b702dd006dc2be401b702d9006dc183c01b700d7006dc2d8c01b706a7006dc31ac01b70a93006dc2bfc01b702ad006dc0b6c009100d783078035e0c4200d785fe8035e004e00d783038035e008200d7860c8035e0c820b728067c2744019f05910067c1de4019f0a2b0067c1df4019f07bf0067c1fd40f0100c9831680326139e00c982b0803260a7e00c9829a803260ef200c98307803260c4200c983be8032600c600c983c08032600e600c9803a803260fea00c983df80326018a00c985158032602d200c9833780122018b06630062c1994008100b7805b80316027200c580968031602660814805bc273c016f0561005bc155c016f0779005bc1e34016f0807005bc1df4016f07bf005bc1fd40f01008d854d802360f06008d83bf802360ef6008d84f680236027205888030c266c00c302e10030c0b7c00c302350030c01ec00c309c70030c1bac00c306ed0030c129400c307e10030c11b400c30a1d0030c1e3400c302f10030c07c400c307fb0030c034400c30cd902244011613360045816f8011605c20045803d80116046a00458119801160332004583168011605220045857c801160d6a0045862980116002e004580228018600c2008d8068802360126008d806080236061a008d82c480236199e008d80e5802360c42008d80e380236039a008d81e48023600c6008d821680236073a008d803382f1200c3099b0030c0b7c00c302e10030c01f400c3007b0030c1ae400c302350030c2a6c00c307830030c1dfc00c3077b0030c1ddc00c307730030c066400c3062d0030c336400c300bb0030c055400c301510030c018c00c306250030c188400c3038d0030c27b400c3047b0030c0d0c00c307d10030c133400c307c50030c1dc400c301f10030c329c00c306a70030c30cc00c3076d0030c2a8c00c30a930030c250c00c30ca50030c0ab416d9004584cd8011615f2004581708011605be0045811980116046a0045803d8011618a60045800b8011600fa0045803c80116033200458148801160d6a0045842b8011605020045805e80116058e004583aa80116018a0045866c80116008a0061805d8018600c2008d80a58023602a2008d80ab80236011a00b78064802de015600b7805b81062019300150064c2c6c01930d6d0064c1aa40b5900c5835c80316153600c580cc80316133600c5857c8031605be00c5835a8031601a200c5804e80316012a00c5806080316061a00c583dc80316034a00c580f9803160efa00c58014803160ef200c58273803160eea00c5861682aca008b099b0022c215c008b02df0022c0b84008b007d0022c01ec008b00790022c08dc008b02350022c0664008b062d0022c2be4008b06b50022c3364008b00bb0022c0554008b014b0022c051c008b01510022c055c008b01810022c018c008b061b0022c1894008900bd8140802f6052200bd835a802f618a200bd8450802f6187600bd8377802f60df200bd837b8320a008b09870022c2a6c008b07830022c1dfc008b077b0022c1ddc008b07730022c1ad4008b00610022c0234008b0045005ec2f6c017b03e9005ec2ed4017b07f1005ec2e14017b0b25005ec329c017b01cd0408401160d720045815e80116002a004585098011611ca0045848480116055a004581548011603f6004580fb801160d560045814e801161526004585ae801160e72004580f88011601ee0045830180116008a00bd8010802f609de00bd84028242a01770bf5005dc23a401770d51005dc043c0177011b05b1402360d72008d854d802360f06008d83bf802360ef6008d835a802360f9e008d860580236097e008d83b8802361aa2008d80f880236028e008d80ab80236185a008d859280236156609428030c1ae400c30a9b0030c1e0c00c3077f0030c1dec00c307770030c1dcc00c306b50030c155c00c3036d0030c127400c304e70030c10b400c307c50030c354400c301f10030c1a9c00c3076d0030c054400c30a930030c2ac400c302ad0030c2acc00c30ca504724005e002e0061809c80186025a0061809982052000f0cc30003c2a6c000f07830003c0664000f00010003c0a44000f099b0003c2be4000f02e10003c0b7c000f06b50003c0adc000f00070030c273400c307910030c124400c3048f0030c0d6c00c307790030c1dd400c307710030c1f0c00c3076b0030c1e7400c3008d0030c1e8400c301210030c0184017700bb005ec1b3c017b06cd005ec08e4017b023b005ec31b4017b08c5005ec2114017b0281005ec2cf4017b057b005ec28b4017b00550211402ee153600bb83c1802ee0f2200bb83bc802ee0eea00bb83b8802ee092200bb815b802ee052200bb84cd802ee15f200bb8170802ee05be00bb835a802ee017600bd811e802f60eb600bd83ac802f60daa00bd845d802f6050200bd814f802f60af600bd8025802f600aa00bd82d0802f6084600bd8551802f60d6e0ce2805dc2a6c017709cd005dc1e8401770121005dc266c017702df005dc0b8401770081005dc1e04017707f5005dc1efc01770af9005dc16fc0177078d005dc1244017702b7005dc06640177062d005dc20cc01770c53005dc2114017706bd005dc2c54017705bd005dc1a2401770755005dc02fc01770807005dc108c017708e9005dc01540177004f005dc06040177057b005dc16840177097d005dc1c9c017702db005dc0b541219) (ReplayFast.packedGroup 4 0xa613360029816f800a605c20029803e800a600f6002985a8800a60d720029811b800a6046a00298119800a6000e002980cc800a60c5a00298000800a619860029857c800a60d6a00298030800a6008a0029810e800a6043e0029810c800a6042600298107800a601b600298049800a601ba00298310800a600c600298038800a602aa002985a3800a605a20029808d800a601760029815f800a601a20029804e800a6012a00298060800a601c6002983a9800a60eae00298073800a6005200e98447803a6110600e98156803a6184e0b628073c266c01cf02e10073c0b7c01cf02370073c069401cf025d06634038e0d7200e381868038e102a00e380d28038e15b600e384418139a0177099b005dc0b7c017702e1005dc01ec01770235005dc066401770cd9005d40376153600dd83c1803760efe00dd83bd80376033200dd84e8803760b2200dd823d80376068600dd83e880376082600dd82b8803760ef200dd83c6803760ee200dd83be803760f8600dd83c0803760ed600dd83fa803760f3a00dd83df80376109a00dd852b8037600e200dd80a880376132e00dd85a380376150e00dd826680376157600dd84288037605960ab28049c2a6c012701990049c18b4012709cf0049c1584012704050049c14d4012707790049c1e34012706210049c1df4012700630049c1e04012700670049c0554012707f50049c2d1c012707bf0049c046c01270c5d0049c2a1c0127))
def a12 : List (Nat × Nat) := [(3,0xfc07c83c01900c104901f40e206002080fc060020), (11,0x3fc1f20f207203801a80ce06082f815c09203881bc0c8060), (20,0x3f01f20f006683201820ae04901f40e20600248104060020), (70,0x70033816c0ae03881bc0c0036), (91,0x79038019c0ae03881bc0c8060), (94,0x7f83e41e40e406f03501820be05b8288124036), (98,0x9b02d80de06701f00e006e032), (100,0x3901c00ba05b02b810007d03781900c004101f00c005c020), (103,0x72038016c06a03301900c0036), (107,0x9b04a016c07e03c01bc0d4064024810407c03b01b80c005e029), (115,0x7703781a00cf066830415c0ad051024811a041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95803b8025613c2009583fa802560f7e0095854d802560f42009583be802560ef20095857c802560b92009583c680256092a0095803d80256033200958316802560d6a0095816980256100e009582e0802561afe009580378025602aa009580be80256160e009585be80256060e009584078025603de009580d58025619f20095808780256104e009581e0802560e260095815680256165e0095815f8025611620095868b80256072e0095814b8025612ca04e08049c085c0127099b0049c0b7c012702e10049c01dc012703650049c286c012704950049c2a6c012707a10049c1df4012707790049c1dd4012707710049c1f0c0127076b0049c1e74012709e10049c1fd4012707bf0049c2be4012705c90049c1e340127007b0049c0664012702910049c1ad4012706b90049c07ac012702290049c024c012b0095005dc35fc01770061005dc055401770239005dc1d6c01770759005dc2a1c017706d5005dc0c1c017701cd045d4025613360095816f8025605c20095803b8025613c2009583fa802560f7e0095803e80256033200958316802560b82009580608025618ba009580aa80256028e009580ab8025600c600958592802560c4a0095818380256039a03968049c07ac012706b90049c085c012709e10049c1fd4012707bf0049c266c01270af90049c17240127078d0049c286c012702910049c0b84012702df0049c1ad4012702d30049c201c012705c10049c0184012706f30049c08e4012706f50049c1d640127088b0049c1d4c0127008f0049c0a04012702ad0049c228c0127083f0049c1604012702db05bc4018603d60061810b8018618a60061811d834aa008b0cc30022c00a4008b099b0022c0b7c008b02e10022c01dc008b03650022c286c008b04950022c2a6c008b07a10022c1df4008b07790022c1dd4008b07710022c1f0c008b076b0022c1e74008b09e10022c1fd4008b07bf0022c2be4008b05c90022c1e34008b007b0022c001c008b01990022c0004008b06b50022c153c008b08130022c35cc008b00610022c1474008b06b90022c07c4008b06a70022c0114012702130049c083c01270cbd0049c32dc01270b970049c20cc012706bd0049c1b3c0d65006184cd8018605be006181708018600ee006184f0801860fea006183df8018615f2006182e4801860f1a0061803d8018610260061803e801860332006183168018605220061809180186168e006180aa8018602a20061803180186147e00618312801860c420061814c80186109a006181cb801860b02006182138018612ba006183aa82562008b099b0022c0b7c008b0af90022c330c008b02e10022c01dc008b00290022c153c008b01990022c001c008b09e10022c1fd4008b07bf0022c1724008b078d0022c01ec008b08130022c35cc008b00010022c0a44008b06b50022c07c4008b00450030c2efc1979004584cd8011605be0045857c801161986004581708011600ee00458014801160a9e004580cc80116000e004584f0801160fea004583df801160b92004583c68011600f600458409801161ae6004583538011603e20045835c8011614360045831680116000200458148801160d6a0045841980116008a006182c080186196e00618310801860d7a00618031801860d9e006183668018602aa006183598018610fa006185a38018618ba006185cb801860dde006181688018610f6006180f082b02008b01f10022c0aac008b09e10022c1fd4008b07bf0022c1724008b078d0022c204c008b0a9b0022c1e84008b077d0022c1de4008b07750022c0a44008b06b50022c0a04008b0c2d0022c3194008b010f0022c011400c306cf0030c1b341189004580f8801160d720045850d8011618a600458657801160b82004580a881c82005300070014c06640053062d0014c0004005302910014c330c0053099b0014c2be4005302e10014c0b7c005306b50014c0af4005302330014c08d400530b510014c0114005300290030c16fc00c30a770030c152400c3078d0030c1fd400c307bf0030c01840127021d0049c087c012702190049c084c0127020f0049c108c0127057b0049c1684012706210049c018c012700710049c05540127017d0049c024c012b0da9004ac0254017702bf005dc027401770299005dc002c01770303005dc06941151009d84848027616ca009d80178202a012b062d004ac0664012b057b004ac1884012b0063004ac0554012b0549004ac363c012b0847004ac2fd4012b04df004ac2aec012b02cd004ac1a9c012b02cb065f4024e0b7e009383c68024e05a60093809c8024e1026009382de8024e1b5e009384008024e0ea60093815f8024e05b60afe8030c0d6c00c304910030c123c00c30a9b0030c1e0c00c307910030c1de400c307750030c1dc400c307c30030c1dac00c3079d0030c266c00c30af90030c16fc00c3078d0030c152400c302e10030c0b7c00c302350030c08cc00c301990030c18b400c302910030c1ad400c30c530030c16f400c301390030c01840127057b0049c024c012b0bdd004ac0c0c012b0ceb004ac333c012b01c7004ac0734012b0395004ac1814163d009383168024e0332009382bd8024e0c42009380318024e02aa009380388024e00ca009382a48024e02720093815e8024e13360093853b8024e0fea009383df8024e05be009386c78024e108e009385fa8024e09be009386ab8024e059a00938612836fa00c3099b0030c0b8400c302df0030c08cc00c304910030c2be400c302350030c314c00c305bd0030c04e400c302bd0030c29dc00c307f50030c1efc00c305bf0030c1e3400c301990030c18b400c302910030c1ad400c308570030c02f400c302c70030c1d5400c304230030c005400c30b1d0030c0e5400c300610049c363c01270bdd0049c0c0c012701cd0667401861536006183c1801860f22006183bc801860eea00618248801860d720061835a8018609be006180f8801860d4e006184af80186185a006183f4801860fda088c8022c085c0035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x95850d80256000e009580cc80256000200958629802560b7a0095805f802560e22009586c78025602a20095826f8024e03e20cae8022c330c008b00290022c286c008b00070022c2a6c008b01990022c18b4008b00010022c0a44008b02dd0022c266c008b02e10022c0b7c008b00770022c1e84008b04950022c0d94008b077d0022c1de4008b07750022c1dc4008b07c30022c1dac008b079d0022c0114012702170049c024c012b051d004ac048c012b0095005dc2d1c01770155005dc051c0177014f005dc265c01770d7f005dc018c017704e1005dc170401770893005dc185c01770625005dc30a4017708f9005dc0e5c01770307005dc0a5c12c9009580918025613360095816f8025605c2) (ReplayFast.packedGroup 2 0x5dc06640177062d005dc1b3c017706cd005dc231401770cb3005dc0a0401770063005dc18840af50095835c8025619860095802280256139a009583c0802560fea009583df8025613360095857c802560b7e009583c68025605be00958170802560052009582dc80256010200958409802560242))))
def a13 : List (Nat × Nat) := [(20,0xfc07c83c019a0c806082480fa0710300104060020), (34,0xfc07c83c01900c104901f40e20600248104060020), (48,0x7f83e41e40e406783141820af0568288124045), (73,0x9703f01f20f006a03301900c506082f015a0a903700f806002f), (74,0xfc07c83c01c80d4064030417c0ad04901f40e206002080c005e020), (78,0x3ab1c0c25c071037019007c03b01b80c005e00e), (93,0x4001fe0f907003541900c505c01f40e206e030013409004502080f8060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41004ac1c6c012b0907004ac29cc012b02c5004ac0394012b00d9004ac0b44012b00950054c04e4015300270054c0f2c0153096102754025615ae009581c580256034e0b448030c14dc00c3013902c640116019a004580cc801160c5a0045840980116100e004584d8801160a66004583108011600c600458084801160e36004584838011601be0045806a82892005302910014c1ad4005308570014c0a040053097d0014c1b7c005306cb0014c1b4c005306d70014c2314005306ad00fc4007e1336001f81708007e05be001f811a8007e0466001f81698007e0522001f857c8007e056e001f800f800a60dd600298376800a6137600298580800a6141e0029841a800a61a86002983bc800a60efa002983c0800a60f72002983fa800a6137a002983a9800a60f56002983c6800a6114a00298451800a60ff60029813f800a608be00298365800a600960029814381182003f02b7000fc266c003f02e1000fc0b7c003f0235000fc08cc003f02d3000fc2be4003f06b5000fc314c003f0c51000fc1d54003f0d39000fc1de4003f077d000fc00a4003f001f0022c20d4008b07830022c1ee4008b077f0022c04e4008b077b0022c1f3c008b07710022c2e6c008b00550022c013c008b09ed0022c1f24008b097d0022c2ca4008b02870022c1b5c0d95002983bc800a60efa002984cd800a615f2002983aa800a6056e00298169800a60d6a00298563800a60f1a002983c1800a60f72002983bf800a6027200298204800a600aa00298027800a60a6e002983e4800a612fa00298594800a6050e0029836b81b2a003f099b000fc2be4003f0755000fc0adc003f02d3000fc1ad4003f0813000fc201c003f0403000fc2794003f0055000fc013c003f077f000fc14cc003f07c9000fc25f4003f0b29000fc0a1c003f06d703654001e0332000783168001e0002000781488001e1986000784cd8001e15f2000781708001e05be0007835a8001e000e001f80148007e1436001f80228007e0b72001f80908007e003e0061803080256017600958041802560a320095804a802a60eb200a98140802a60af600a98310802a600c600a980aa802a611d200a98056802a601520db8804ac1ad4012b099b004ac0b7c012b02e1004ac0a44012b05b9004ac0184012b00bb004ac085c012b09cd004ac1e04012b07f5004ac1efc012b0121004ac2be4012b05bf004ac1e34012b0a1b004ac0664012b0845004ac314c012b06bd004ac3144012b05bd004ac1a14012b0689004ac1d54012b00bf004ac1c44012b0423004ac363c012b0155004ac2d84012b04df004ac15ec012b01ed004ac073c11310083810b8020e05220083835a8020e0d72008380f58020e045200838041802560de600958382802560dea009583ad802560eb200958445802560daa009581408025603b60095845d80256172e009580db81aca010706bd0041c31e4010706850041c1a24010708d50041c258c010701dd037740186042e006184e6801860f02006183fa801860f7e006182dc801860242006184cd8018605be006181708018601020061857c801860b7e006183c6801861536006183c1801860f22006183bc801861436006180cc8018605a600618403801860b7a006186bf8018600de006180aa8018602fa006180308020e0a32008385be8020e10160083832d8020e0e26008380568020e01520db88030c085c00c30a1b0030c0a4400c3099b0030c2be400c302e10030c0b7c00c306b50030c1ae400c301eb0030c0184010706f30041c08e4010706f50041c1d640107088b0041c1d4c0107008f0041c0a04010702ad0041c228c0107083f0041c15ec010702db05bc4007e1986001f80228007e06b6001f80148007e1436001f82478007e1536001f83c18007e0f22001f83bc8007e0eea001f83b88007e0f86001f83b58007e0f3a001f84e68007e0f02001f83fa8007e0f7e001f84cd8007e05be001f81708007e0b72001f80408007e0106001f857c8007e0b7e001f83c68007e000e001f80cc8007e0c5a001f80008007e139e001f84098007e003e0095810c80256042600958107802560846009582bd80256107e00958426802560c42009585c88025600e20062800fc1ad4003f099b000fc0b7c003f02e1000fc330c003f0001000fc0a44003f0007000fc0114003f0029000fc16e4003f09cd000fc1e04003f07f5000fc1efc003f0af9000fc16fc003f078d000fc0204003f0a9b000fc1e0c003f0791000fc1de4003f09cf000fc204c003f00bb000fc0d6c003f0a1b000fc123c003f0775000fc1dc4003f07c3000fc1dac003f079d000fc0484003f0083000fc0664003f062d000fc007c012b0519004ac32ac012b0423004ac1d54012b00950060c08f40183075b0060c1d64018306d50060c0a04018308bb0060c15ec018301c50060c1884018300630060c01c401830b4f0060c28fc018305bd0060c0a641719009584e6802560f02009583fa802560f7e009584cd8025615f2009582df802560f1a0095816f8025605c2009582dc802560102009584098025606b60095850d80256091e0095854d802560f06009583c8802560ef2009583ba802560ee2009583e1802560ed6009583ce80256010600958629802560d7a009582de802560e22009580a78025602a20095842180256147e0095800982072003f06b5000fc266c003f02df000fc0b84003f0cc3000fc0004003f0291000fc001c003f0045000fc00a4003f05b9000fc2734003f0781000fc1fd4003f07bf000fc2be4003f05bf000fc1e34003f0081000fc2a6c003f0783000fc1e44003f0779000fc273c003f0813000fc02ec003f035b000fc286c003f048f000fc1dd4003f0771000fc1f0c003f076b000fc1e74003f007f000fc020c003f09d7000fc0664003f0095000fc1b94003f06f1000fc1bd4003f075b000fc1d64003f06d5000fc0b5c003f0281000fc1ef4003f057b000fc32e4003f0621000fc33fc003f0d1b000fc01c4003f0073000fc247c003f003d000fc007c1045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cb005fc2bf4017f0261005fc098c128900bb823c802ee08d600bb8223802ee05de00bb80138332a015b099b0056c0b7c015b02e10056c01ec015b001f0056c08d4015b02330056c0b4c015b00cd0056c01e4015b01990056c18b4015b0af90056c314c015b0c510056c0b1c015b07550056c00a4015b00950056c1e34015b00450056c20d4015b00a90056c04e4015b09db0056c1ee4015b0d790056c1df4015b01090056c1de4015b00630056c188413a100a9841a802a60f0600a983bf802a60ef600a984e7802a60f9e00a984f6802a60ef200a983b8802a61a220b9a804ac0334012b0199004ac18b4012b0675004ac19e4012b0061004ac1884012b0063004ac01cc012b0109004ac05f4012b) (ReplayFast.packedGroup 2 0x116008a00bb8409802ee100e00bb8201802ee136200bb8077802ee01d60a248056c1ae4015b00010056c266c015b02df0056c0b84015b007b0056c007c015b02330056c0b4c015b00070056c0a44015b0af90056c02b4017706eb005dc2c04017707e1005dc287401770a0f005dc07c4017700bb005fc1d4c017f08a5005fc09fc017f))))
def a14 : List (Nat × Nat) := [(3,0x7e03e41e00c806082480fa0710300104060020), (15,0x3fc1f20cd06082b8124071037819008203f), (20,0x7141fe0f907903b81be0d406082f816e092), (34,0x756381833816c0ae04f01f40e206f03201840a804902080f8060020), (48,0x33816c0ae03981c40de036), (65,0x1fe0fc07c83c81e00e006a03301900c506082bc15a0a2), (74,0xce066830416c0ae05681f40e607103781840bc04902080f8060020), (84,0x70206a032016c0ae051027810007d03081500a004502080c005c020), (86,0xfc07c83c019a0c806082f815c0ad04901f40e206f0248104060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9583108025600c60095803a8025615b2009583c1802560efe009583bd802560eee009583078025618c600958023802561892009583e68025600420b9a8018c1dec006309d10018c1f44006308510018c1f24006307710018c277c00630b9b0018c2e6400630031061c40016019a000580cc800160c5a0005805480016172a00058002802560c42009580318025600de009580398025602aa009580be8025615ae009583c68025600c20095827e8025615f602f48030c188400c3060f0030c2de400c300c50030c19bc1015000582968001610a2000581ff8001609f6000581d880016000a0cc88022c0334008b01990022c18b4008b00450030c04e400c3012d0030c04cc00c309db0030c2b6400c307b90030c1df400c307790030c274c00c307750030c274400c30aab0030c1dc400c306210030c2de400c30b9b0030c018c00c306770030c042400c30a2b0030c2f3c1af1004580668011603320045805480116008a006183c6801860ce60061833b8018600c200958204802560a0a009585b08025602fa091a8032c009400cb00010032c266c00cb02df0032c0b8400cb007b0032c007c00cb02370032c08d400cb02330032c0b4c00cb00070032c033400cb01990032c18b400cb02910032c2be400cb00390032c025400cb067f0032c1a0400cb06eb0032c1bb400cb0a0f0032c270400cb00ad0032c1d4c00cb08a50032c228c00cb02d70032c09fc00cb02db0032c1b2c00cb075d0032c2c0c00cb02c30032c0a1c00cb081f0032c09b400cb02990032c030400cb06210032c018c00cb00650068c01cc01a301090068c055401a3017d0068c034401b700db006ec1eac01bb07fb006ec1e3401bb0673006ec246c08b900db816f8036e05c200db803c8036e0fea00db869f8036e13ee00db83c08036e0c7e00db83be8036e17e609d28068c0ba401a30bd90068c238c01a3009b05f140306137600c1841a803060f0600c183bf803060ef600c18376803060dd600c184e88030613da00c1823f803060ef200c183c6803060efa00c183fd803060f0200c183d581fd2015b0a0f0056c1bb4015b06eb0056c11ac015b04a10056c276c015b078d0056c1fd4015b07fb03d54025605a6009580668025613360095816f8025605c20095803d8025600f2009580cc802560c5a0095857c802560d6a009586298025618a200958163802560eaa0095804a802b60f1a00ad8022802b6106a00ad8054802b6027200ad84ed802b60f7200ad86bc802b60efa00ad8084802b60ef200ad8031802b60c4209d0804ac0b1c012b00cd004ac266c012b02df004ac0b84012b007b004ac0664012b062d004ac193c012b064d004ac19cc012b0677004ac0184012b0621004ac018c012b0109004ac05f4012b071b004ac241c012b091b004ac0b14012b00e5004ac0364012b0c49004ac30bc012b0765004ac0724012b069d05ba400e605c20039816f800e6046a00398119800e610ae00398503800e6005200bc8012c0004004b099b0012c0b7c004b02e10012c01ec004b001f0012c08d4004b02330012c0b4c004b00070012c0334004b00790012c0664004b062d0012c0a44004b02dd0012c330c004b0af90012c0b64004b06b90012c02b4004b021d0012c0864004b02130012c083c004b0a1d0012c0254004b02e30012c1d4c004b00bb0012c009400730835001cc02a400730783001cc04b40073077f001cc1dec00730777001cc00e4018306210060c018c0183006d0060c01cc018300bf0060c035c018309dd0060c1f2c018307750060c2e6c01830d1103bc402fe106a00bf83c1802fe0efe00bf83e4802fe13a600bf83ba802fe1a2200bf83b882e6a00730835001cc1e0c0073077f001cc1dec007300cd001cc0664007309d1001cc1f4400730779001cc1dc4007309dd001cc1df400730b9b001cc265c00730781001cc2f3c0073010906bc40096055e002581708009605be0025811a8009600fa0025803d800960332002583168009605ba0025857c80096017e00258563800960f1a002583c1800960cea0025833b800960cf2002583bf800960ef600258012800e6018200398310800e600c600398039800e600820039801c80346004e00d185bc8135a018306790060c19dc0183064d0060c193c018301990060c18b4018304cf0060c15d4018307d10060c265c018301130060c1dc4018300650060c01d4018301550060c1c4c01830c310060c33c4018300490060c0b44018308510060c0ab4018301a50447400960cee00258326800960c9e002580cc800960c5a00258204800960a6e002582a1800960986002584898009616f2002584cb8009602860025803a80096129e00258012826a2017f0a31005fc0b4c017f0199005fc18b4017f02dd005fc204c017f00bf0060c1884018300630060c01b4018300730060c0554018300c10068c2aec01a30c650068c1c4c01a3027d0068c044c01a308810068c202c01a304b90068c0b6c01a3066f05bc40306018a00c18309803060c1e00c184cc812e2017f0199005fc12dc017f0623005fc265c017f0113005fc01b4017f0155005fc1c4c017f02d1005fc2aec017f0665005fc00ec017f0ccb005fc0a9c017f0851005fc0694111900bb835c802ee052200bb835a802ee0d4e00bb8635802ee152600bb857f802ee0e0600bb8377802ee127600bb83f581fca012b099b004ac0b84012b02df004ac08cc012b00cd004ac01ec012b0079004ac0664012b062d004ac02540177078d005dc011401770835005dc02a401770139005dc276c017707b9005dc1df401770779005dc1dd4017709d1005dc1dc401770621005dc2e6c01770063005dc2f3c0177010906bc402561336009581708025605be009581198025600f2009580cc802560c5a0095833a802560cee0095833c8025600c20095804a802ee0c4200bb8031802ee00e600bb803a802ee02aa00bb80be802ee008200bb8539802ee028a00bb84fd802ee017600bf809c802fe007200bf8024816a20177055b005dc27c40811) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x318136800c6161200318467800c612760031840f800c60d8a075c8002c0004000b00650002c083c000b02130002c0864000b021f0002c086c000b00250002c266c000b02df0002c0b84000b007b0002c007c000b02370002c08d4000b02330002c0b4c000b00070002c0334000b00790002c0664000b062d0002c0a44000b02dd0002c330c000b0af90002c1ad4000b00450002c0b8c000b07530002c2c14000b025f0002c0984000b02590002c098c000b026d0002c2c24000b02db0002c0a34000b0b0b0002c00140063012d0018c04cc00630ad90018c1e0c0063077f0018c00c4012b0621004ac018c012b017d004ac0254017f07c9005fc02fc01a307750068c28ac01a309df0068c048c14e5) (ReplayFast.packedGroup 2 0x1605a6000584cd8001605be000581708001600f600058000800160522000586618001615f20005811980016046a0005811b80016004a000580328001604360005810c80016041e00058002800c60cfe00318340800c60dd600318376800c6141e00318056800c61112003183a9800c6160a0031812f800c604b2))))
def a15 : List (Nat × Nat) := [(2,0x3f01f20f006683201820ae04901f40e206f0248104060020), (28,0x38a0ff07c83c81dc0cd06082f816e092), (48,0x1d58e0613605d02d810007a037819008203e01d80dc060020), (86,0x79039019c0ae05181c40de064), (93,0x3fc1f80f907903b81c80de06a033c19a0c806283041740b005682a414404e), (96,0xf207202d815c0a303881bc0c8036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe983bd803a60eee00e98066803a6146600e98514803a6020200e980ac803a6020e00e98086803a6168e00e9858d803a6024600e983e682e6a01c7099b0071c0b7c01c702e10071c01f401c7007b0071c01e401c701990071c18b401c70c5d0071c319401c701550071c052c01c7014f0071c054401c701570071c193401c700630071c2c6c01c706170071c2e6c01c70abf06c840376019a00dd80cc803760c5a00dd84cd8037605be00dd835a8037613be00dd8091803760e5e00dd85a380376058200dd806c8037602aa00dd80c080376118a00dd80318037605aa00dd830b8354a017306b9005cc07c4017306a704454022e019a008b841a8022e158e008b862e8022e02b2008b838d8022e120e008b806f8022e01aa0a248032c266c00cb0af90032c281c00cb02e10032c0b7c00cb02350032c1ad400cb02910032c215c00cb02810032c00e400cb00db0032c1bbc00cb02cf0032c02f400cb07550032c0b1c00cb0c350032c08dc00cb00cd0032c01f400cb007b0032c066400cb0d390032c0194011700590045c0134011703db0045c0c8c0117041d0045c1f24011709e90045c105c0117078d0045c1dfc011707770045c1e0c011707730045c20d401170ad90045c1f1c01170c5d0045c022c0173076b005cc055c017300b5005cc1e740fe1006584cd8019615f2006581708019605be0065811a80196140e0065842b80196017a006583aa80196058e0065814880196186a0065801c8019605020065835a8019601720064805fc1c34017f06b7005fc1aa4040900b9869c802e6019a00b984cd802e605be00b98170802e600f200b980cc802e6017e00b9806e802e60f9200b9827e802e60efe00b98091802e60f0600b98397802e6168e00b98048802e601aa00b980ab802e602b200b9805c8038e144a00e3832181c6a01bb00cd006ec066401bb004f006ec2e6c01bb03f1006ec1dc401bb0123006ec1f3c01bb0c43006ec1cbc01bb077b006ec035401bb077f006ec28940f0500db837c8036e0dee0c828068c225401a30c830068c336c01a3068d049f402fe133600bf8170802fe05be00bf811a802fe019a00bf857c802fe0d6a00bf805f80346058200d184838034602b200d18577803461aa200d181f280346009e04b8805fc1ae4017f06b5005fc2304017f08c5005fc1bdc017f0885005fc2254017f06b1005fc07c4152500658503801961a72006583bc801960efa0065816380196019a0065816f8019605c20065803c801960332006584f2801960f7200658201801960efe0065841a80196158e006580278019618ba006583e48019602b20065859480196120e0065836b8019601aa09ca8002c001c000b00cd0002c266c000b02df0002c0b84000b007b0002c01dc000b00010002c0a44000b02dd0002c330c000b0af90002c1ad4000b00050032c0194017f02b7005fc0874017f021b005fc0864017f0213005fc083c017f00bf0068c1b3c01a306cd0068c08e401a306d10068c31b401a3087f0068c1c1c01a3087d0068c0b3401a300d1006dc1bbc01b702e3006d402fe019a00bf803d802fe00f200bf803b802fe033200bf8316802fe05b200bf865a802fe017e00dd809680376026600dd856c803760f4200dd83be803760ef200dd84e98037613a200dd83108037600c600dd80368037600e600dd806b80376181e00dd865e80376196e06bc805fc278c017f077f005fc1dec017f062d005fc273c017f0553005fc27b4017f053b005fc02a4017f0779005fc1e34017f0621005fc183c017f077d005fc018c017f07a1005fc01cc017f00c5005fc0184017f066d056c4019613360065816f8019605c20065803b8019613c2006583fa80196019a0065803d8019605220065816e8019615f20065835a8019600ca00bf8367802fe0d9a00bf811c802fe0da200bf8636802fe10fe00bf843e802fe118a00bf83d5802fe059a00bf8140802fe017e00dd80688037605c600dd806d803760dde00dd824c8037608d200dd83c681fea01b70199006dc18b401b702cf006dc036c01bb0133006ec2b6401bb07a1006ec1df401bb0779006ec1dd401bb09d1006ec188401bb0063006ec055401bb0be3006ec1c4c01bb09df006ec0b4401bb06b9006ec07c401bb06a7006ec222c01bb06b3006ec0784172d00db84f18036e0efe00db83bd8036e033200db83168036e08ce00db82a98036e0f9e00db84f68036e101200db83108036e00c600db80398036e02aa00db80628036e17c600db81598036e13be00db835c8036e0d4e06b28068c02b401a300450068c1bbc01a309cf0068c153401a302cf0068c1de401a301310068c1df401a30ad903d0402fe133600bf8170802fe05be00bf811c802fe05a600bf803d802fe00ee00bf86a1802fe18e600bf8640802fe0ef200bf835b802fe0efa00bf8383802fe0f4200bf8377802fe106a00bf8563802fe050a00bf8403802fe114600bf813a8271200cb02d30032c266c00cb02df0032c0b8400cb007d0032c01ec00cb00790032c01dc00cb01990032c0a4400cb0af90032c1ad400cb0cb50032c009400cb00310032c0194017f02e3005fc314c017f0753005fc1b94017f023d005fc1d6c017f0759005fc228c017f06d5005fc22ec017f02db005fc1b2c017f0287005fc1b6c017f06e1005fc1b8c017f0765005fc0254017f0891005fc30cc017f01cd005fc344c017f0ccf005fc1d74017f0293005fc02fc01a3012d0068c04cc01a30ad90068c1e8401a3077d0068c1de401a309d30068c274401a30aab05bc402fe175a00bf8280802fe097a00bf829d802fe076a00bf8411802fe132a0996804ac09ac012b0a2f03ae4019613c6006583bf801960ef6006584f080196019a006580cc801960c5a00658022801960aa6006582a68019613da006583c680196100e0065869a801960c42006580848018a008b01390022c04b4008b01330604400c618e600318640800c60eaa00318452800c611460031813f800c6050e06ca8012c0a44004b02810012c00a41149) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65835a8019610ae0065814080196140e0065801c80196186a0065805e801960fbe00658163801960eaa0065806d801960dde00658068801960e020065837d8019605560065805f8019600ca00dd8045803760f0600dd83bf803760ef600dd805c8037601ba00e383bb8038e0eea00e383e78038e0ef200e383e48038e0efa00e383c08038e0f7200e380748038e01c600ed83c6803b60cee00ed8076803c6029600f180ab803c602b200f183fe803c6125a00f181fe803c6002a0b2a8076c033401db0b470076c2fd401db01230076c0b3401db00970076c0ff401db0c830076c241c01db00150076c0aa401db01070484403a6033200e98045803a60efa00e983dc803a60f0200e983c1803a60efe) (ReplayFast.packedGroup 2 0x1bb0199006ec0b1c01bb0755006ec022c01bb0783006ec1dfc01bb077b006ec27b401bb07cf006ec015401bb077105cd401961336006581708019605be0065811a80196000a0065800380196019a0065803e8019600f2006580cc801960002006581488019615f2))))
def a16 : List (Nat × Nat) := [(2,0x1f80f907803201820ae04901f40e206f0248104060020), (18,0x38a0ff07c83c81dc0d406082f816e092), (24,0x2000ff07c83c81dc0d406602f816c0ae049013008203f), (34,0x338198071037819009802f), (50,0xfc07c83c01a80cd064030417c0b705702480fa0710248104060020), (69,0x1ac410007d03881b80c205e02a0124060020), (74,0xee07303781ac0d0067832819004e), (92,0xec06082b41540a9), (95,0x3e81820be05d82dc154041), (104,0x10007c83d81e00e6072032017c0b805b82b8150036), (109,0x10007c83d81de0e705f02e016e036), (110,0x3fc1e40df06a02d815c0a204901f40e206e030815009204101f80c005c020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed83bd803b60d4a00ed8351803b6019a00ed84cd803b605be00ed8170803b600f200ed80cc803b60c5a00ed84e8803b613da00ed83e8803b6088200ed83bc803b60efa00ed83c0803b60f4600ed806e803b613be00ed8091803b601ee00ed85a3803b60f9200ed80aa803b602b200ed80c0803b60d6e00ed85ab803b600c600ed8514803b60f5200ed830d803b601be0d7a806ec07c41439005984dd80166106a005983c1801660efe00598352801660d46005980668016613360059816f8016605c20059803c801660332005983168016605220059857c801660d6a005986a1801660ef2005983be801660f02005983d18016600b200dd802980376009600dd802a803760f9200dd81ec803760d6e00dd85028037616ae00dd850480376040a00dd8150803760d9600dd83d480376075200dd816d8037604fe00dd806f80376183a00dd85148037616de00dd816080376012e00dd84628037611d600dd816a8037603020d7a802cc350c00b30779002cc1df400b30781002cc26ec00b30835002cc1e0c00b3077f002cc1dec00b306a5002cc1a8c00b300cd002cc266c00b302df002cc0b8400b30079002cc066400b3062d002cc0a4400b30af9002cc1ad400b302d9002cc27b400b30059006ec013401bb0a0b006ec1f2401bb0a09006ec1adc01bb0a05006ec2d5c01bb03ab006ec081401bb02a1006ec1b2c01bb00e5006ec0b6c01bb0c1d006ec09fc01bb0817006ec240c01bb02c1006ec025c01bb08c5006ec23ac01bb02d5006ec06041af5003f84cd800fe05c2003f816f800fe046a003f8066800fe00fa003f803d800fe00f2003f80cc800fe0c5a003f8148800fe15f2003f835a800fe18a6003f806e800fe19a6003f8071800fe01da003f8310800fe00c6003f8038800fe00e6003f803a800fe0212003f80aa800fe1006003f85a3800fe15be003f85fa800fe0236003f8091800fe059a003f804b800fe15b2003f8481800fe120e003f85b7800fe0f06003f806f800fe02e6003f8163800fe0efe003f8628800fe0ef6003f83bb800fe01ea003f83ba800fe0ef2003f83be800fe0f02003f83dc800fe1a6a003f8416800fe1456003f833a800fe0cf2003f84d0800fe007e00fb814e803ee009200fb8386803ee01f600ff86a8803fe0f9a00ff81fe803fe189200ff8554803fe0372070e807dc1adc01f70291007dc1ad401f703ed007dc0ebc01f700e9007dc33841181004983e480126009200fb8023803ee006a0a3a807ac03ec13b900ed835a803b601c600ed84cd803b605c200ed816f803b6046e00ed811a803b6019a00ed803c803b6033200ed8316803b615f200ed84e8803b60ef200ed83be803b60f0200ed8076803d601e200f583c1803d60efe00f583bd803d60fa200f584ee803d601ea00ff83e4803fe0d6e00ff807d803fe02aa00ff80c0803fe00c600ff830b803fe0c3600ff8312803fe1aa600ff80f88352a01f70b47007dc354401f7012304ef403d60ee200f58066803d6133600f5816f803d605c200f5803e803d600f200f580cc803d60c5a00f5807a803ee01ee00fb84ef803ee1aa200fb8653803ee02aa00fb8551803ee0c4a0062807bc066401ef062d007bc048c01ef0b47007bc055401ef014f007bc018c01ef0617055f403d6019a00f58079803d6002a00f58627803d613be00f586a8803d6029600f580ab803d602b200f5849682caa01db09d10076c1de401db077d0076c033401db099b0076c0b7c01db02e10076c01f401db01990076c18b401db09e50076c11dc01db07b90076c0d0401db04cb0076c1dfc01db08350076c2b1c01db077b0076c317401db07d10076c055401db01470076c060401db07710076c018c01db07c30076c185c01db061b0076c189401db0b110076c1dac01db0d530076c30cc01db079d0076c329c01db0b9f0076c2bd4154900e384cd8038e05c200e3816f8038e046a00e380668038e00f600e3803c8038e033200e383168038e139e00e38071803b60ef200ed8310803b60efa00ed8031803b60f0200ed8084803b602aa00ed85a3803b615be00ed85fa803b6023600ed8091803b6012e00ed856c803b6120e00ed83dc803b6142200ed8515803b60a0a00ed86a88130a01bb099b006ec0b8401bb02df006ec08d401bb00cd006ec01ec01bb0079006ec066401bb062d006ec0a4401bb0af9006ec1ad401bb0d43006ec1de401bb077d006ec037401db00590076c014c01db004d0076c03b401eb00f1007ac1e0c01eb077f007ac1dec01eb07c9007ac1f4401eb06b7007ac1dc401eb0b9b007ac1d5401eb0c51007ac03a401eb08a1007ac0b6c01eb0c3b007ac1bbc01eb06f7007ac230401eb08c7007ac0b0401eb0ce1007ac0b5401eb0b7f007ac0394173100ed8629803b6019a00ed8148803b6082200ed83dc803b60ade00ed83aa803b6106a00ed8563803b60f4a00ed835b803b618a200ed83d6803b618ba00ed8074803b6030200ed8450803b605b600ed861d803b6050e00ed83cc803b613aa00ed808d803b601be08be806ec350c01bb0779006ec1df401bb099b006ec0b8401bb02df006ec08d401bb0af9006ec314c01bb00cd006ec01ec01bb0079006ec066401bb062d006ec0a4401bb06b5006ec037401db0c510076c038c01db004b0076c015401db00ed007ac03c401eb0783007ac1dfc01eb077b007ac1f2401eb07cf007ac1adc01eb0771007ac2e6c01eb00e9007ac228401eb02db007ac30ec01eb06ef007ac1bdc01eb08c1007ac231c01eb02c1007ac338401eb02d5007ac2dfc01eb00e505cc403c615ee008a8076c314401db0c530076c033401db02910076c1ee401db04030076c14f401db08350076c2b1c01db07a50076c1adc01db07ad0076c317401db01810076c03a401db08a10076c0b6c01db0c3b0076c0a1c01db07990076c275401db011b0076c037c117d00e9813f803a604fa00e98145803a60d9600e98377803a6038200e983808080201c709ed0071c14cc01c7077b0071c1dfc01c707830071c2bdc0115) (ReplayFast.packedGroup 3 0x2d80aa800b6168e002d85fa800b605a2002d8091800b6059a002d804b800b60136002d86c8800b61206002d85b7800b60ede002d8162800b601be002d80b9800b60f6e002d835d800b601f6002d8016803fe006a00ff85ab803fe141200ff8365803fe0f8200ff813f803fe131e00ff8460803fe146e07b4801ac110c006b00dd0228400b60eda002d8310800b600c6002d803a800b600e6002d842a800b61336002d816f800b605c2002d803e800b600f2002d8424800b60c1e002d85bc800b6008e002d801a800b60542002d8301800b60f3e002d83b2800b6005a00ff84d0803fe0f6a00ff860c803fe0cea0824807dc10fc01f700dd0226403b619a600ed84dd803b6106a00ed83c1803b60efe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8002800b6000e002d8066800b60332002d8316800b60002002d8148800b61986002d857c800b60d6a002d8032800b6007e002d833f800b60d02002d8351800b60d4a002d8152800b61376002d842a800b6106a002d83b5800b60f06002d83bf800b60ef6002d83bb800b600b2002d8669800b601da002d8310800b600c6002d8033800b60212) (ReplayFast.packedGroup 0 0x2d84cd800b605c2002d816f800b6046e))))
def a17 : List (Nat × Nat) := [(22,0x7e03e41e00d406683201820be05702480fa0710248104060020), (26,0x7e03c01820ba05180e8058028), (36,0x1978c6a13a05d01e80b403e01e00c805e02200f007000c004), (110,0x1f80f006082b41520a3), (113,0x33819a0c105c02d815c0a204901f40e206e030812408203e01800b8050020), (116,0x1fe0f907b83c81de0e406a02f81780bb051027c12403a), (120,0x1ac410007d03881b80c20540278124060020), (122,0x2fc05c019a0c105c028812408003e81c40dc0500248114060028), (123,0x3e81c40dc049022810407c03b01800bc05a020), (125,0x7e03c01820ae05180b8058028)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f82a3800fe0ef2003f8061800fe0256003f8098800fe14f2003f86d782b620073052f001cc04e40af1003184cd800c615f200318016800c605c20031816f800c6046a00318119800c6057a0031815b800c61a8600318633800c60ef2003183aa800c614f200318628800c6137608348016c084c00710005800380016033200058316800160002000581488001613360005857c8001605c20005816f800160d6a0005803b8001600f20005806680016000a002d8016800c60d9e00318366800c604660031811c800c60da200318636800c610fe00318462800c610fa003184f1800c6059a00318140800c60efe00318475800c60ef6003180aa800c602a2003180c0800c60062003f8031800fe0c2e003f830d800fe0c4a003f8310800fe0a62003f823a800fe13a2003f83e8800fe0dde003f83bc800fe1aa6003f83be800fe0d72003f80f8800fe0f42003f8658800fe0116003f8078800fe172e003f8163800fe138a003f8107800fe050a003f83ab8228a0063099b0018c0b84006302df0018c08e4006302330018c01e4006300770018c0664006302b70018c350c00630c810018c1de4006306b70018c1df4006307070018c1e84006306ef0018c022c006300f10018c0a14006302c70018c2714006307570451400b6000a002d84cd800b605be002d8170800b600ee002d8003800b60332002d8316800b60002002d8661800b60d6a002d8016800c6196a0031801f800c60062004786698011e00b2004780318011e0c42004782648011e008e0065810e80196197a0065865b81af200b302df002cc0b8400b3007b002cc01dc00b30071002cc055400b30b47002cc2b7c00b3011b002cc048c00b30c0f002cc2b6400b307a1002cc1df400b30779002cc1dd400b309cf002cc277c00b306b900494011e13360047816f8011e05c20047803b8011e13c6004783bf8011e0ef6004780668011e00f2004780cc8011e0c5a0047857c8011e0d6a004784e88011e0992004782c28011e0fa2004783bc8011e0f1a004783be8011e0f420047841a8011e01e20047862e8011e138a004780aa8011e0302004786298011e00c6004783728011e0de20047837a8011e0c2e0047830d8011e0c4a0047865c8354a0063099b0018c0b8400630cb50018c0b7c006300790018c01dc006301990018c0a4400630af90018c1ad4006302b70018c350c00630c730018c3204006300310023c1de4008f07550023c1df4008f07a10023c03c4008f09c50023c1d5c008f023d0023c1d6c008f07590023c2104008f06d50023c22ec008f01c506d1400fe1336003f8170800fe005a003f865a800fe000a003f816f800fe00f2003f803b800fe000e003f80cc800fe0002003f8148800fe15f2003f835a800fe0426003f842b800fe0502003f8012800fe0eb2003f806d800fe01a2003f835e800fe017a003f8377800fe0d0e003f8163800fe0eaa003f83ef800fe0e02003f837d800fe1106003f8045800fe017e003f83d0800fe0efa003f83bc800fe13a6003f83ba800fe1a72003f84e7800fe01ee09de8016c0014005b00070016c0334005b01990016c18b4005b00010016c266c005b02df0016c1ad4005b002d001fc0adc007f021d001fc084c007f020f001fc334c007f003f0023c1a7c008f06eb0023c26ec008f0a1d0023c20d4008f07830023c1dfc008f077b0023c1ddc008f0047002cc188400b30063002cc055400b30b47002cc2fd400b30123002cc0b3400b30cbf04e44011e13760047841a8011e0f06004783bf8011e0ef6004784f68011e08e20047807b8113a007f0005001fc001c007f002d001fc0adc007f0cd3001fc0004007f020f001fc084c007f0219001fc086c007f021d001fc0334007f099b001fc0b7c007f02e1001fc01ec007f0199001fc18b4007f06b5001fc00fc008f00590023c1884008f00630023c019c008f00750023c0424008f01550023c2d1c008f0adf0023c2fd4008f00f50023c0b44008f011b0023c048c008f00970023c026c008f07750023c2b64008f09030023c2dbc008f07830023c0b14008f01730023c1dfc008f077b0023c1f24008f07770023c183c008f0b790023c011c00cb02ad0032c0a8400cb0d910032c2e6c00cb0aaf0032c263c00cb0765053a4016613360059816f8016605c20059803c801660332005984e88016600b2006583e480196081a006583bf801960f06006580458019601d6006580778289200b3062d002cc066400b306b5002cc266c00b302df002cc0b8400b3007b002cc016400cb01550032c018c00cb06250032c186c00cb01810032c054c00cb01510032c08d400cb00cd0032c01f400cb00790032c2be400cb00f70032c2fa400cb00650071c1f4401c7077b0071c1dfc01c707830071c022c01c700f10071c289401c702c70071c279401c700ef0071c1d5c01c703f30071c02ec07cd0065830d801960c2e00658401801960ee2006584ee801961aa6006583e180196173600658353801961526006583b580196055a0065847280196107200658426801960c06079c802cc033400b30b47002cc2b7c00b300f5002cc046c00b307d1002cc2b6400b3077b002cc1e0c0efd003f8002800fe000e003f8016800fe056e003f8669800fe0002003f8109800fe0432003f8066800fe1336003f816f800fe05c2003f803c800fe0332003f8316800fe0d6a003f8054800fe007e005983108016600c6005980aa8016601ea0059862e801660f9e00598563801660ef6005983c181dfa007f099b001fc0b7c007f0199001fc001c007f02e1001fc01e4007f00cd001fc0004007f002d001fc0864007f0213001fc02a4007f0b95001fc2be4007f06b5001fc0014007f02b7001fc334c007f00e3001fc1d4c007f0235001fc1d5c007f02e3001fc083c007f021b001fc0874007f0237001fc0a44007f0cc3001fc27bc007f0331001fc12dc007f03ff001fc1dc4007f00f5001fc02ec007f07c3001fc051c007f04fb001fc2c14007f076b001fc09b4007f079d001fc2a54173d) (ReplayFast.packedGroup 3 0x5984e8801660ef20059853c80166106a0059857c801660afa005983c6801660ada005981708016605be0059811a801660466005980cc8016602aa005980a78016603020059867f80166158a0059805d8141a008f02d30023c00c4008f099b0023c2be4008f002d0023c0b84008f02df0023c08d4008f02330023c0af4008f09cd0023c0664008f062d0023c0a44008f06b50023c314c008f00390023c1884008f00630023c01b4008f01550023c05f4008f003f0023c04e4008f012d0023c04cc008f07b90023c20d4008f0ac70023c2b64008f0abb0023c1964008f06570023c194c008f0daf0023c2034008f0bff0023c357c008f00e50023c1374008f01f50023c2c640779003f816f800fe139e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99b001cc2be40073002d001cc0b84007302df001cc08dc00730235001cc08cc007302bd001cc066400730291001cc330c0073052f001cc274400730039002cc04e400b3012d002cc04cc00b30779002cc1d4c00b30a79002cc2b6400b300590032c36bc00cb02bf0032c034c00cb0b050032c214400cb01a50032c1f9411510059815e801661336) (ReplayFast.packedGroup 1 0x730001001cc001c00730005001cc011c0073020f001cc087c0073021b001cc0874007302d3001cc00c40073))))
def a18 : List (Nat × Nat) := [(2,0xfc07c83c01900c105702480fa0710248104060020), (22,0x1c507f83e41e40ee066830416e092), (24,0x3fc1f20ee06683201820ae049012008203f), (28,0x7e03e41e00cd064030415c0a204901f40e206f02080d8060020), (31,0x1c50b803381900ae04001c40de061026012006002e), (35,0xff07c83341900c105f02b814409203e81c40de0610240104060020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5816f803d6046e00f5815e803d601ea0101853c804060ef2010183ba804060ee2010183e1804060ed60101807f804061742010184418040601c6010180ea81fa201ff0775007fc346c01ff09dd007fc291401ff0909007fc345401ff079d03f8403d617ea00f58166803d6033200f58474803d6023600f584cd803d605be00f586aa803d61b5200f5841a803d6158e00f5856c803d615ee00f586c7803d6059600f58643803d60e3600f58071803d605e600f58072803d6075a00f580f982c6201db09cd0076c066401db09e50076c1ee401db05170076c1e4401db08350076c2b1c01db0ad90076c1de401db0d8f0076c0b2c01db07750076c277401c706a7065c4024e0332009384cd8024e139e009382a58024e0a8e009383bc8024e0f1a009380618024e14f2009384748024e17ea0093841a8024e02460093855d8024e059a009386c78024e09fe009381658024e097600938353832e200b309e7002cc1dec00b30199002cc18b400b3099b002cc0b7c00b309d1002cc1f4400b3057d002cc15e400b30779002cc1dc400b3078d002cc030c00b30a79002cc20d400b30d8f002cc131c00b3004d002cc055400b30159002cc060400b30063002cc355400b30617002cc186c00b30625002cc2bdc00b30d53002cc1c6c00b30ca7002cc03941549004d8061801360a5e004d80cc801361336004d816f80136108e004d8494801360246004d855d80136059a004d8283801360596004d8353832e2008f099b0023c0b84008f02df0023c08d4008f02330023c0af4008f01990023c18b4008f02910023c2be4008f06b50023c0adc008f0d430023c319c008f0c690023c00c4008f0c530023c1de4008f07550023c1c34008f06b70023c03a4008f0a790023c1e44008f08a10023c20d4008f0ac70023c2794008f02db0023c30ec008f00c30023c1bbc008f02cb0023c1bdc008f0abb0023c231c008f08e90023c0b54008f0181055a400861336002181708008605be0021811b80086046a0021811980086057a002180cc800860c5a002181488008615f20021835a8008604260021842b8008605020021850380086186a0021801680086017a0021806d8008601a200218468800860e020021837d800860dfe00218163800860eaa002181678008601720021805f80086007e00218023800860042004d80aa801360296004d80a78013602a2004d80ac801360302004d8031801360c2e004d830d801360c4a004d8026801660186005982cf80166157e05168026c279c009b06b50026c241c009b0d530026c0b04009b07750026c2314009b07790026c1f24009b06ad0026c1e44009b0abf0026c2794009b03f50026c00541ad900218155800860d6a0021816c800861b52002180108013611d2004d85fa80136009a0059809180166122a0059828d8016608a607d88010c1ad4004300c30010c357c004304210010c167c004305170010c07d400430b190010c048c004303bd0010c23b4004300e50010c008400b302cd002cc2b2c00b3071d002cc0a7419b5004d84748013617ea004d809180136059a004d8330801360a2e004d81fa8013619b6004d800a80136053a0c588023c00fc008f09e70023c1dec008f01990023c18b4008f02df0023c0cd4008f09cf0023c118c008f04010023c1f3c008f05390023c151c008f04ff0023c1de4008f07710023c030c008f01230023c29e4008f07c30023c310c008f08e90023c1cbc008f076b0023c052c008f014f0023c18c4008f079d0023c2ccc008f0a250023c1f9c008f063b0478400fe13ce003f869c800fe0f92003f8026800fe009e0400801cc266c007302e1001cc0b7c00730235001cc08cc00730005001cc273400730781001cc1fd400730199001cc18b400730001001cc0a4400730af9001cc0b4c0073002d001cc00c400730039001fc1bac007f06ed001fc1194007f0493001fc11cc007f0a0f001fc1e34007f0621001fc1234007f07fb001fc018c007f0753001fc1eac007f0155001fc05f4007f0daf001fc2004007f02bf001fc0b6c15fd00398000800e6000a00398169800e60062003984cd800e615f200398016800e605c20039816f800e6046e0039811a800e604660039815e800e6139a00398003800e6033200398316800e6052200398661800e6008e0039810e800e604360039810f800e6043200398107800e60072003f8310800fe00c6003f8035800fe02aa003f80be800fe007e0059809c80166025a005980998016600b20093853c8024e0f72009383bc8024e13a6009383a98024e0eea009383b88024e1736009380328024e057e009380698024e160a009385cf8024e034a009383f2822a200cb07750032c18b400cb01990032c188400cb00630032c05f400cb01550032c042400cb00730032c01bc00cb006d0032c266c00cb02e10032c0b7c00cb02350032c08cc00cb02bd0032c0b7400cb0af90032c0b6400cb0d550032c36bc00cb001d0032c02ec00cb09df0032c048c00cb0b330032c25ac00cb0a730032c1f5c0c5d001d8307800760eea001d8310800761a36001d84ee800760082001d860c800761a2a001d800e801960c5e006580b08254a00b30235002cc08cc00b30291002cc20d400b30ac7002cc2b6400b30abb002cc195c00b30085002cc36bc00b30801002cc203400b302bf002cc0b6c00b302c5002cc037c00b300e5002cc289400b300590032c1d4c15fd00598210801661abe005981de801661372005981508256a007f062d001fc0664007f0621001fc018c007f017d001fc0554007f0073001fc01ac007f02d3001fc266c007f02e1001fc0b7c007f0233001fc0af4007f09cf001fc152c007f0401001fc00fc00b30539002cc1de400b3078d002cc0b8c00b30753002cc183c00b30a79002cc031400b30835002cc2aec00b30abd002cc264c00b30beb002cc0b1400b300e5002cc1e9400b30a25002cc275400b303b3002cc03bc00b3001d002cc26e400b30253002cc2d7400b302a1002cc0a6400b30821002cc098c04cd) (ReplayFast.packedGroup 4 0x2cc011c00b3099b002cc0b8400b302df002cc08d400b30233002cc0af400b309cd002cc066400b3062d002cc0a4400b30af9002cc1ad400b30c53002cc016400cf06210033c018c00cf00690033c019c01eb006b007ac01b401eb006f007ac01c401eb0155007ac36a401eb0093007ac200c01eb00f5007cc0afc01f300c3007cc034c01f30d5f007cc279401f307b9007cc0d5c01f30791007cc20d401f30ac7007cc1de401f30775007cc1dc401f307c3007cc1dac01f3079d007cc03e4020309df0080c048c02030b330080c28fc020308ed0080c2d2c020302990080c1084020301c70080c2cec020304dd0080c30dc020301110080c00cc15d900f984f2803e60f2200f983bc803e60eea00f983b8803e6133600f9816f803e619d600f98667803e6124a00f980e3803e6039a00f98415803e6072600f98426803e6178a00f9807c82f9a01eb099b007ac0b7c01eb0199007ac18b401eb0621007ac018c01eb0155007ac36a401eb0109007ac01cc01eb02bd007ac355401eb08e9007ac2fd401eb011b007ac048c01eb02cd007ac03b401eb00f50080c277c020307750080c1de402030a790080c2b6402030af70080c00bc0203065d0080c241c0203071b0080c00f4020300df0080c18ec144900f58316803d6033200f58310803d600c600f580aa803d617ea00f58166803d611d200f58168803d600e200f58401803d6021200f58039803d600da00f584cd803d605c2))
def a19 : List (Nat × Nat) := [(14,0x31a04d82500b605702a00fc07803301900a804c024011408203e01d80dc06001f), (16,0xff07c83c019a0c806082dc15c09203e81c40dc0610240104060020), (28,0x1f80f907803341900c105702480fa0710378104060020), (31,0x6402e815c0a204f012008203f), (35,0xff07c83341900c105b02b814409203e81c40dc061024010407e030), (38,0x75638185c01900c105c02d815c0a903e81c40c204f024010406c030), (44,0x1fe0f906683201820be05b02b814409203e81c40dc0610240104060020), (50,0xc680ff07e03e41dc0de06783341900c105d02d81600ae05101f40e206a03301840a004e024010407c03b01b80c004001f), (73,0x5c01e40ce06403041700b605701f40e206e030813009004101f00c005c020), (113,0x7403981820b805b02b815a0a9), (118,0x7403381900c105c02d815c07d03881b80d4064028013809004101f00c0058020), (127,0xc6857e09b04b82500b605702a0124084037013c08a03e01c00dc06002f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398512800e6196e003981dd800e613720039835e800e60542096c8019c04cc0067012d0019c2734006707810019c06640067062d0019c292c00670ad90019c01fc006701210019c10cc006707830019c1e44006707790019c1dd4006709d10019c1dc4006706210019c2e6c006700630019c2f3c0067017d0019c204c00670a7303c64009e0332002782a28009e139e002782008009e00fe002782198009e0ef2002780758009e01de002783c88009e144a0782800ac0044002b099b000ac2be4002b02d3000ac0034002b0199000ac18b4002b0291000ac0b84002b02df000ac1ad4002b00150013c04e4004f012d0013c04cc004f00210013c0b24004f06550013c195c004f083b0013c15dc004f05b70013c1884004f0c530013c018c004f0c6d0013c05f4004f080d0013c0394004f03bb0013c0554004f0daf0013c21ec004f01f5058c400860332002183168008615b200218525800860f0600218219800860f2200218163800860ef2002184518008613a20021816d800860c42002185f08008602fa0062800ac279c002b077b000ac0664002b062d000ac1514002b09ed000ac10cc002b0621000ac0b1c002b0063000ac228c002b017d000ac0b6c17c1000d810980032002302d30008c0a440023099b0008c2be4002302e10008c0b7c002302b70008c003400230d430008c319c00230c690008c1de4002307910008c1e0c002309e30008c20d400230ac70008c0204002308070008c2794002302750008c2294002308a30008c09fc0023027d0008c0a1c002302850008c1b2c002302390377400360522000d8170800360d6a000d814080036004a000d8367800360d9a08c48005c0014001709cd0005c1e04001707f50005c001c001701990005c18b4001700010005c266c00170af90005c0b84001702df0005c1ad4001702bd0005c08d4001700390005c00840017000b0006c0a94001b04650006c124c001b04730006c1e34001b06210006c014c001b00630006c01bc001b00710006c0554001b017d0006c36a4001b07ab0006c0034002309c30008c2f1c002304550008c048c00230b330008c23b4002309930008c18bc002302cd0008c26fc002304450008c2ab4002301110008c00cc0fad000d8376800360dd6000d84748003617ea000d8168800360236000d8091800360f32000d822a800360f5e000d85d180036022204448005c0004001700070005c0014001700390005c0084001709e70005c1dec001701990005c18b4001700470005c01640017021d0005c086c001702190005c083c0017000d0005c05540017014f0005c054400170cff0005c018c001706170005c18840017052f0005c1f440017040f0005c15b400170abf0005c277c001706a70005c2a4c001702ad0005c2394001700150005c002c1ab1000d800080036000e000d8002800360072000d80108003600b2000d8107800360432000d810f800360436000d810e80036008e000d84cd8003605c2000d816f80036046e000d811a800360466000d84f3800360ef6000d83bb800360ee6000d84e6800360f02000d80cc800360522000d86618003615f2000d835a800361b52000d802680036057e000d80618003601a6000d8006800460ea6001183ab8004615fe0011858280046051a0011805d8004601ce0011867f8004600da001180388004602fa001180328004605ee001181798004605fa001181828004610a2001185db8004605da0011831180046004e001185678004615720011853780046123e0011868a8004600220a3c8032c1f941151000d806180036057e000d84cd8003605be000d80cc800361b52000d817080036046e000d815e80036139a000d8316800360126000d86af800360af2000d84f2800360f72000d81ab800360916000d8210800360b3e000d8310800360f22000d841a80036158e000d8031800360ef2000d80368003600e2000d83ba80036013a000d83b8800360532000d8006801960f8600658454801961266006583b58019603420065826e801961a36006583ce801961a2a07928026c266c009b02df0026c0664009b0da90026c0164009b020f0026c0864009b021d0026c011c009b02e10026c08d4009b02330026c0af4009b062d0026c2be4009b06b50026c23a4009b0bf50026c046c009b01230026c013400cb02e30032c1d4c00cb07570032c03b400cb06210032c018c00cb00710032c042400cb0d550032c03cc00cb08030032c03d400cb0a790032c1de400cb09d30032c1dd400cb07710032c277c00cb082b0032c02ec00cb0065007cc044413b900f58316803d6033200f58310803d600c600f58039803d600e200f584cd803d605c200f5816f803d605c600f5811a803d6106a00f58563803d615b200f586c7803d60f5a00f58017803d60cba00f583cc803d6121200f58020803d604aa00f5814c803d60c1e00f58133803d60a1e00f586358134a01e7099b0079c2be401e702e10079c0b7c01e702350079c1d5c01e702e30079c08cc01e701990079c152c01e700a90079c13fc01e7078d0079c363c01e700bb025d403b605c200ed816f803b6046a00ed83ab803b6046600ed815e803b613ce00ed83bd803b60a5e00ed84e8803b60fa200ed8283803b60ef200ed805d803b614f200ed84ee803b6182e0ad88026c2fd4009b02cd0026c0664009b08e90026c048c009b011b0026c0b44009b099b0026c0b7c009b0da90026c0b84009b02370026c0af4009b062d0026c024c009b00ed0026c013401e706210079c018c01e7006b0079c01b401e700710079c01cc01e701090079c200c01e70d550079c019c01e70a790079c1de401e709d30079c1dd401e707710079c277c01e707c30079c20ac01e7076b0079c005401e700f3007ac03fc01eb0b6b007ac258417310067857b8019e15b2006784838019e0e36006780178019e0cba0067806f8019e007a0067831d82892009b01990026c266c009b09d10026c15f4009b07790026c1e34009b0a790026c20d4009b0d8f0026c0134098d) (ReplayFast.packedGroup 3 0x15801f800560eaa00158367800560d9a08c48008c0a440023099b0008c2be4002302e10008c0b7c002306b50008c0b4c0023000d0008c0044002b0cb5000ac1224002b0465000ac11cc002b0707000ac0204002b012d000ac04cc002b0053000ac086c0041001184cd8004615f20011816980046001a001184e6800460332001183168004605c20011816f800460d6a0011800880056002a0027810e8009e04360027810f8009e0432002781078009e004e00338019800e605920039832a800e60cb20039832b800e6010a0039841d800e60ca6003983d0800e60aee0039820f800e60b3a00398310800e600c600398035800e600da003980be800e617fe00398406800e617d60039826d800e601ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e10013c0b7c004f07830013c278c004f007f0013c0484004f00c70013c0384004f08e90013c0564004f01810013c306c004f071b0013c2f84004f0645051240056056e001581488005613360015857c8005605c20015835a8005610ae0015814080056140e00158006800560eb20015806d800560dde00158380800560dfe0015805f800561142) (ReplayFast.packedGroup 0 0x4f))))
def a20 : List (Nat × Nat) := [(5,0xfc07c83c019a0c806082b812407d0388104060020), (6,0xe283fc1f20f2077030416e092), (8,0xff07c83c01c00cc064030415c09203e81c40de0610240104060020), (10,0x1fe0f9064030416e0ae049012008203f), (16,0x2000ff07703301900be05b01f40e206a03301900c204802080f8060020), (19,0xd121c506602000fa0710370184060020), (50,0xd006782c01440a00490244118084), (51,0xd6216009b02d810007d03501a40c806102a014009e03e01c00dc05e020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b83be801ae02ae006b8589801ae0f72006b805a801ae0f96006b814c82cf200d301990034c266c00d302df0034c0b8400d300790034c022c00d307830034c1dfc00d3077b0034c033400d309d10034c1f4400d307790034c1dc400d309df0034c1df400d30b9b0034c048c00d3072f0034c1ee400d30a0d0034c2d1c00d300910034c025c00d30b130034c055c00d309dd0034c02d400d30299059e4004600020011800580046042e00118148800461986001184cd8004605c20011835a8004605a600118008801a600d2006b833e801ae0d42006b8351801ae0dd2006b863e801ae03da08b28034c266c00d30af90034c0b4c00d3000d0034c0b7c00d302e10034c01ec00d300770034c085c00d302910034c1ad400d300470034c013400d300550034c013c00d300590034c1b9c00d3023d0034c08e400d3075b0034c1d6400d30a2d0034c1d5400d306d50034c22ec00d30b890034c228c00d301c50034c251c11390059810b8016605220059835a8016600a60059811d8016618da005985168016603da084a8029c085c00a70755058a4013e084a004f81ef8013e1056004f80958013e0262004f83b88013e15b2004f83ba8013e0f42004f83be81de2009b09d10026c15fc009b07790026c04ac009b01310026c1df4009b0ad903d04011e13360047857c8011e001a0047810b8011e0522004781708011e05be0047835a8011e007e0047811e8011e0472004783ad8011e0eb2004783918011e011e004783a98011e0daa0047845d8011e18f6004780e28011e05460b8c801fc085c007f0291001fc1ad4007f0c53001fc08ec007f0b4306364004613360011857c8004600020011816980046001a0011800580046042e00118003800460522001181708004605be0011811980046046a0011811b80046003600118008800fe0cfe003f8340800fe0d42003f8351800fe142e003f8459800fe03da003f80f7800fe005e003f8025800fe007a003f8047800fe1712003f83aa81d02007b0443001ec0bac007b0c770228400be0882002f8227800be18ee08508008c266c00230af90008c0b4c0023000d0008c0334002302df0008c0b84002300790008c085c002301990008c0b74002306b50008c2c5400230c530008c0b1c002307550008c0044005f01550017c0564005f08170017c241c005f02c50017c037c005f00e50017c0364005f00d50017c2894005f07830017c1dfc005f077b0017c1ddc005f07730017c004c005f07710017c1f34005f07d10017c2d84005f0bb30017c2ed4005f0aa70017c1a74005f0b7503b24004e17320013853a8004e154a0013834e8004e16ea07648008c0b4c002300cd0008c266c002302df0008c0b840023007b0008c0ac4002301990008c00440027004b0009c015400270b9b0009c1dc4002707750009c004c005f012b0017c04c4005f0ad90017c1e0c005f077f0017c1dec005f07c90017c1ddc005f00230017c1dcc005f07cd0017c2edc005f0be30017c31dc005f00970017c026c005f07cb0017c241c005f01ed0017c212c005f00fd0017c0a6416b5001380668004e0332001381f08004e07f2001382178004e17c60013804b8004e021e001384838004e1012001380828004e02fe0b7c8008c0b4c002300cd0008c266c002302df0008c0b840023007b0008c0ac4002301990008c27440023000f0008c04ac002301310008c2b64002307830008c1dfc0023077b0008c1f44002307710008c277c00230b9b0008c2f8c0023004f0008c025c002301130008c026c002307c90008c20b4002309dd0008c008c002300fd0008c07b40023084b0008c21440023029905ad4003e019a000f80cc8003e0a16000f82c68003e08ee000f85f18003e012e000f80878003e120e000f84048003e020a000f80bf82df2001700070005c06640017062d0005c000400170cc30005c266c00170af90005c0b84001702df0005c0014001709cd0005c002c001f00110007c009c001f07910007c1de4001f07750007c273c001f07710007c00cc001f04d10007c1224001f03530007c121c001f05bb0007c1e84001f07c30007c1e34001f08350007c1dac001f079d0007c003c002709d10009c1884002700630009c01a40027006d0009c01bc002700710009c01cc002701550009c05f400270da90009c004c005f02bf0017c030c005f00d30017c16dc005f03010017c00bc007b021d001ec087c007b0219001ec083c007b0819001ec2e6c007b09d3001ec0194007b009d001ec2134007b0925001ec17dc007b03bb001ec2afc007b01a3028a400be13a2002f81a9800be0912002f83ba800be0ee2002f8243800be0f86002f83b5800be0f3a002f84e7800be0522002f835a800be005e003d811c800f60eb6003d83ac800f60daa003d845d800f605ae003d8619800f609b6003d868d800f6159e003d862d800f6123e003d868a800f60bf20822801cc228c007306e10133400be139a002f83d0800be106a002f82dd800be0f1a002f8244800be0522002f835a800be18a6002f8367800be0d9a002f8636800be118a002f843e800be03ea002f8619800be05ae002f8632800be1632002f81c8800be005e003981dd800e6123e0039801e800e6124a0ae08009c2734002707a10009c20d40027099b0009c2be4002705bb0009c1e34002704870009c0664002702df0009c1ad4002702d90009c363c002708e90009c2fd4002704db0009c358c00270abb0009c0b34002705150009c0b2c01c5000f81a98003e0912000f83bc8003e0eea000f83b88003e090e000f83e18003e0ed6000f83ce8003e0066000f84e78003e0332000f83168003e0522000f84cd8003e15f2000f81708003e05be000f835a8003e0426000f842b8003e0502000f80068003e0eb2000f806d8003e0eae000f80688003e0dde000f82db8003e0df6000f83808003e0dfe000f80618003e0172000f805f8003e13be000f84e98003e0246000f86278003e0e56000f80078004e0026003980a7800e6166608228019c00541a85) (ReplayFast.packedGroup 3 0xd3503c0401be0d46006f8350801be0d02006f833f801be042e006f8148801be1336006f857c801be142e006f8459801be03da006f80f7801be007a006f83a0801be0eaa0b888036c26ec00db00cd0036c274400db044f0036c1de400db01230036c1df400db0b470036c1e0400db01590036c35e400db0d350036c2f3c00db04790036c280c1415006b8066801ae1336006b816f801ae05c2006b803c801ae042e006b80cc801ae15f2006b858a801ae108a006b8629801ae00a6006b8163801ae0052006b8045801ae0f06006b83bf801ae0ef6006b83bb801ae00d2006b802a801ae1736006b83b8801ae0f9a006b83ba801ae0246006b8397801ae0ef2006b85a3801ae0132006b8048801ae012e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f8351801fe1336007f816f801fe05c2007f803c801fe0332007f84ed801fe0906007f822c801fe0f46007f835b801fe199a007f8102801fe0246007f83d4801fe05b6007f85a3801fe01be007f80c0822fa00e309bb0038c033400e307c10038c0f8c00e303d70038c1dc400e301230038c1dd400e30b470038c1de400e301590038c1df400e3) (ReplayFast.packedGroup 0 0x7f84dd801fe0d4a))))
def a21 : List (Nat × Nat) := [(5,0x7e03e41e00c806082b812407d0388104060020), (7,0x5c019c0b605601f80fa07103781900c205e027012408a04101b00c005c020), (8,0x1f80f9078032018209203e81c40de04902080fc060020), (9,0x17401e40df06e03501820b80510248038018), (23,0x7802d81580a805182400fa071024810406c030), (25,0xc680ff07c83201820ae049012008203f), (28,0x2000ff07703781b60d006782f811c04e), (30,0x7802e81580a805182400fa0710248104074030), (31,0xff07c83c81e00e4067832018a0c10578288124045), (35,0x3fc1f20f0077038019e0cc064030415e0a2049013008203f), (38,0x67033016c0710378190098036), (39,0xce066028813c071037819009801e), (41,0x1fe0f907903901a80c1057828813e092), (44,0x1fe0f907903c01dc0e406403141820af051027c124045), (52,0x7903c01dc0e4067030417c0b605782b014409e04902100fa07103701840bc04902080d8060020), (53,0x7f83e41e00e406a030415e0ac051024810807d03881b80c204902080fc060020), (54,0x3fc1a80be05b02bc1580a304001f40f007103701840a804902280d8060020), (55,0xff07c83c01dc0d4067030415e0ac05182480fa0710248104074030), (56,0x5a706a03381580a304f02000fa07103701840a804902280c004001e), (63,0x35019c0c105f02b014607d03881b80c204e0248104074030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8171800f6011e003d83a9800f6007a00698452801a6114600698307801a605ae0069816d801a6018a006985f9801a61342006984d4801a616f200698300801a60cde006982ff801a60fa609128023c1a8c008f06a10023c085c008f08b30023c07bc008f02230023c285c008f06ed0023c1a04008f067f0023c0a44008f099b0023c2be4008f006f0023c1d04008f08490023c1d54008f08a50023c228c008f02d70023c251c008f0bf30023c0a740e1d00418351801060d42004184cd8010605be004181708010600f20041810b801060332004180368010605a6004184598010603da004180f7800ba001f00110007c001c001f00cd0007c266c001f02df0007c0b84001f007b0007c01e4001f00770007c0004001f000b0007c085c001f01990007c18b4001f02910007c330c001f0af90007c1ad4001f000f0020c0104008f06e50023c1b9c008f023d0023c08e4008f075b0023c1d64008f00830023c0b04008f06d50023c22ec008f02810023c0154008f004b0023c1884008f00630023c0424008f01550023c011c00d30b6f0034c240c00d302c50034c01a400d70cd30035c2d1c00d70adf0035c046c00d701230035c312400d70c0f0035c07b4109d006984f0801a6019a0069810b801a6052200698169801a6171200698451801a6128e006983b2801a6077e006981e2801a6025600698098801a61a6a006983c68202a00ab06cb002ac085c00ab099b002ac0b8400ab02df002ac0b8c00ab027b002ac1c8c00ab0753002ac00e400ab08a3002ac224400ab06e1002ac07bc00ab0d13002ac1d4400ab068f03ae40106001e0041800880106000e004180668010613360041816f8010605c20041803d8010600f20041803b8010600020041800580106042e004180cc801060c5a004181488010619860041857c801060d6a0041842280106007e0041802c80106001a00418025801060c42004180318010600e6004180aa8010600aa0041835f801060d8200418367801060d9a004186368010610fe004183f18010610fa004184628010603da00418166801061146004183778010605ae004185f1801060dfa00418142801060e060041805c80106116600418288801060552004183078010200ab0217002ac266c00ab0af9002ac0b8400ab06b5002ac020c00ab0047058a4012e13a2004b80268012e0afe004b83bc8012e01e2004b83d081df2001f00110007c0004001f000b0007c085c001f00070007c0664001f062d0007c266c001f0af90007c0b84001f02df0007c1ad4001f02330007c08d4001f02370007c006c001f0b150007c314c001f00530007c2114001f02c70007c00a4001f00470007c018c001f06210007c003c00d1004781638011e019a004784cd8011e05be004781708011e00f2004780cc8011e0212004780aa8011e102e004784838011e058a0047806f8011e01ca0047806c8011e012e0047806a8011e0026004785f18011e144a004783e68011e0f06004783bb8011e0efe077a8007c0b1c001f00cd0007c266c001f02df0007c0b84001f007b0007c01e4001f02b10007c0664001f062d0007c0b74001f09d10007c1de4001f077d0007c1e04001f000f0023c04ac008f01310023c2b64008f07830023c1dfc008f077b0023c1f44008f09df0023c048c008f00470025c2c3c009701590025c060400970d350025c29cc1455004784228011e019a0047810b8011e012e004780898011e0136004784838011e13ba0047807e8011e03da0047858b8011e167a004784288011e05320b5a8007c0b1c001f099b0007c0b7c001f02e10007c01ec001f01990007c18b4001f09e50007c003c008f077f0023c0554008f01590023c1dec008f00630023c205c008f07d10023c1894008f02c50023c0394008f077100094004613360011816f8004605c20011803b8004600020011835a8004600d6001180088011e16020047865a8011e08ea004783838011e00960047835b812020023006b0008c0044008f00070023c0334008f099b0023c0b7c008f02e10023c01e4008f00770023c0004008f000b0023c085c008f02910023c330c008f0af90023c1ad4008f007f0023c1b9c008f023d0023c08e4008f075b0023c1d64008f00830023c0b04008f06d50023c22ec008f02810023c1b2c008f0047002ac021400ab00550048c02440127028f0049c024c01330a2d004cc07140133089d004cc227c013301bf004cc06bc0e11009380cc8024e00e2009382128024e0ef2009380788024e0f42077c8048c03340123099b0048c0b7c012302e10048c01dc012302170048c0a4401230af90048c024401270a2d0049c1d54012701c50049c2e24012708a30049c251c11390091863d8024607ee009185c48024602460091816381cba010b09d10042c1424010b057f0042c1de4010b01230042c1cbc010b0af70042c1e840ef90047813d8011a00ff099b003fc0b7c00ff02e1003fc01e400ff0077003fc066400ff0af9003fc211400ff003f003fc016400ff000d003fc01c400ff0779003fc1df400ff07a1003fc03c41389007183ba801c613a2007183b8801c600aa0b9a8035c004400d7099b0035c0b7c00d702e10035c01e400d700010035c002c00d702170035c001c00d701990035c0a4400d70af90035c1ad400d702d90035c08cc00d702350035c08dc00d7001b0035c01ac00e3067f0038c1a0400e30b010038c215400e3006d0038c012c00e300550038c020400e301590038c060400e30071003fc09ec00ff0a03003fc023c07b9007183b5801c6137600718352801c60d4600718066801c613360071816f801c605c20071803c801c6033200718038801fe00fe0085869a802160f02008583be802160ef2008584e9802160eea0085835b80216141200858102802160ee2008584ef8021605b6008583b78021602460085845f8021601ca07b68040c1a840103069f0040c0334010301990040c266c010302df0040c2bbc01030b470040c2fd4010301230040c0b340103043d0040c07b4112d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70007c0664001f062d0007c0004001f02910007c266c001f02e10007c0b7c001f06b50007c01dc001f00cd0007c0044001f000f001ec19f4007b06e9001ec2c04007b003d0020c32d4008304750020c31f40083087f0020c1884008300dd0020c0b34008300630020c115c0083015505f1400f60002003d8007800f61602003d8152800f60dd2003d8351800f60d42003d8008800f61336003d816f800f605c2003d803e800f60016003d810b800f60562003d8003800f60332003d8316800f60522003d816e800f615f2003d835a800f605b2003d8119800f60036003d8020800f60c42003d8031800f600e6003d803a800f602aa003d8040800f605a6003d8459800f603da003d80f7800f6008e) (ReplayFast.packedGroup 1 0x1185a680046164600118403800460cb2001186d780046152e001180a38004602b20011859c800460e36001181628004a001f))))
def a22 : List (Nat × Nat) := [(7,0x7e03e41e00c806082480fa0710248104060020), (8,0x7563819740aa80f206f835019c0c105c028812409004202000fa07103601840bc0500278114078030016808002200e), (37,0x19c0cc05b02000fa07103201840a804c02480d8060020), (42,0x10007f83c81e00e607003581a80cf06603201820af0510248108041), (56,0xc680b6051027808203f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1784 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1784 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1784 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1784 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1784 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1784 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1784 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1784 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1784 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1784 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1784 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1784 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1784 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1784 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1784 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1784 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1784 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1784 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1784 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1784 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1784 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1784 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1784 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1784 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1784 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1784 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1784 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1784 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1784 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1784 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1784 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1784 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1784 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1784 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1784 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1784 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1784 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1784 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1784 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1784 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1784 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1784 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1784 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1784 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1784 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1784 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1784 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1784 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1784 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1784 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1784 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1784 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1784 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1784 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1784 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1784 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1784 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1784 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1784 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1784 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1784 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1784 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1784 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1784 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1784 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1784 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1784 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1784 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1784 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1784 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1784 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1784 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1784 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1784 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1784 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1784 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1784 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1784 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1784 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1784 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1784 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1784 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1784 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1784 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1784 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1784 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1784 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1784 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1784 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1784 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1784 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1784 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1784 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1784 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1784 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1784 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1784 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1784 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1784 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1784 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1784 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1784 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1784 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1784 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1784 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1784 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1784 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1784 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1784 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1784 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1784 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1784 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1784 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1784 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1784 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1784 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1784 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1784 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1784 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1784 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1784 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1784 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1784 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1784 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1784 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1784 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1784 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1784 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1784 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1784 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1784 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1784 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1784 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1784 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1784 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 60, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1784 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8700) : outRef i%2≠0 → outRef i/2<1784 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8700 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8700 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8700 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8700 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8700 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8700 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8700 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8700 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8700 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8700 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8700 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8700 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8700 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8700 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8700 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8700 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8700 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8700 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8700 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8700 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8700 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8700 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8700 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8700 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8700 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8700 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8700 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 56, newAt (1728+i.val)<8700 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1784) : newAt i<8700 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
