import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x14e853929c055622888a11488b8115808b622d45282938a4d1528891888220b87c0b801d3e20a87bca740c5094809fc946251427d87b88df1d581661d307491d2016215e02010f5426809943c70efc14b09882610c1831b0c38308097025a0964255094c21a083820708181430508140 else (if page < 2 then 0x2f9537d31890f5316124143ad3372e3cb9441ad0712e351f02e44b9d41e4b8e4804b9341a92db2e5907047bc9253bdc9571d8cdba43f05b31660e9d165c5a53ea45a43a0ce8216a505e3a2c58f3a2859f3e421f341f905d8928fac0a4c2913ba8ee73b9a1f105c817136b4dac15e88dd else 0x5a6157723e890423e550c240550b240167054285c754185c355cc5c617155d616fd50254045c255c156f88da1f90ed14a50ed43bc0ee54b188d43290ca148b0c9d4870c9948454a0299548151f08a822951f017905e14ab040948a03fd48151fe27a89ca2688976233889a2112f88c0c)) else (if page < 5 then (if page < 4 then 0x4c062d48b2a28988e622b885a1fc482d20d483121248562c98aca2ad8a2227e89b2262894a23888aa21587ed08742790a057f508642895fa3eed5835608fc55604eb53af55143ae95135d122b18ab2287898625188de22988521fa2eacba72ea0bbe2ea95ea2a2ca942a2957955e0a92 else 0x7821ac173b5de773add7e761d9e0677dd7f7515ce46419ce9739990265b596f6b15ab66ac9a446965a4c6915975662197d65e1977507d421509d70150ad42250a17025c1a2d98b622d68b322b58ac228b89be265895623b88b621887fa2d78b562cb8abe28a88ea22c4bc969e4bc52fc) else (if page < 6 then 0x77f9e0180892b14add2b44ac92b34c3d30d7f69cda47151cc47191c7488dbb16e59f0d6e51ba46e8db8f7bd5ed26b29f376b39ecc698da5f6981f3567bdf3167adf2e7cb5f0e664d98d7b2998f6639ed07b25ec57b11e3e6dcdb417495b3b77a1b626d85d3b74e9b3e7699da56d39d17 else 0x6f05bc06eea0cf8339bbd83de0f66ab15bf56e960e585561769a1a678295a66828e0a269960a182819f667d60e3665e09e665a09c826d995825e096647a0b282c5498528d4a1527de1c4fed40d4ff145b5159464515d45f5199458518146751854635195dff7e15e027e21df87f61dfd))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x86ae16a85ba03280f216380ee03e85961a2804615a86e5fdf7f95fe4853619484be1318659f937e561a47da5f687dc610e862210d7dbe10c8661f1d7c720df7c6df228379f218639e45790de487845e13845de158465e16784211b7725dd0840e15375a5d7075a20d78355bbc6efdbbe else 0x5e017725d957585d2d7385c256c45abd6a15a4166758d558454593964d2925644d90aa3f24efe3af8dc535e8c892f04a96257c76b1c0069417303f40cb429e08c017b8216086822617c821e08a85f608c85fe1ac822208b85fa08d86021ad823a18286ba1bb819606686a606781b217a) else (if page < 10 then 0x1900f803df0f723da0f533d20f3c3c84f0f349ccfb2d78b582d38b402c7ca3028b0a212850a0127cc9e527289bb26a887c21e087321a085e211883d20b080a1fd47e61e3c489110450414044fd13e44f013944d213204b812184611138434504e09351c981860298015fb17ce5f257ae else 0x3ff4ffc3f54fd23f44fd03c0cf0037b0de8379caed2b98add2b58ad52b0cab02ab89c026bc9ae1ffc7ea1fa477b5f617d25ed97925e397895bb16e65b816d5559d564558154a53bd4e753293e54f813d94f513bf4ea51ad46a51a5468519c464118345e916e4589048410d02d4010ff6)) else (if page < 13 then (if page < 12 then 0x35d5492524574654b495c5a6876a52e06fc523569f59e16725970a8629f933d2a10fb12a04fad4b2c8f23aa08e94910ea747b4ea547ac6ff35e46f64d206fb494cd7348f914b1be4d724514d6a039c6ed098c25d0948156051828b0335269469119445d1170459d16640c10094019000 else 0x84fe13b84dd86a7709f6076ee04c7705f5f8079dbe7d7201d7581f14754e00a757df137f51d597c3dfd372b9ccd7aba0107ab60077f19cc47ab1fc37f05ea57989e6172e5c827065c0770199e467859cf671190963d18e870e99e7675d91463fd8ee62a58915f18efc370d4bd5d214bb) else (if page < 14 then 0x362cc3d2ab4c3f43593cb4f610cb7351b2e607950086ddf3e7d0a0ef86820ed867a19c7b61edb8309eda8649ed9830218f8635eaf82ba0ad82b1e5e7a25e87864e190861e183765dd9483b1d96858615f8575d0173f60bf7402149851a14473260ab82aa0a96ff5c9c725dc96851dc95 else 0x8321e280a91aa1637a05f7825a1b7fade5d80e03696f85e5f6ff1b184f85c866a8993646fd93531d93fe50ed4504ab9c907191c2170fe10b60498138371803718d43c6024e6670d5b2070720032f71c9470ddc116a091b9727597f2f5dc442df5a80703a0cd794d0d33105bdf1e002c4)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x610d9b7850e17517685e61b451e1414940f4b0ca9a32c0b715bf964059b95cf22117295ca1695595965555b05f55e117a35d74035013d4f95f6d7d75f857b05ebd7b1504a06e4ed15c7806d2c67f451e660217ff8c623118c4230f8c3630c8c2e30a8c263088c1e3068c1003a744d2b9 else 0x84cc9274e2d715690a315659986f39c8a40290c8862a7197c29d9a0c6a9d82a012c0366095f5586d1a1a56ecb6f47c88bd6ed99fc76682cd68a9b5766c4c2a304d7d486ce0627b2109316bd0cd4c915f632712c06855c205d3e3134ffd5f75e0908b23f5e517a5908301c9e5c7ea5f0c) else (if page < 18 then 0x1084fc48c7168348444522c389062a21c525145c6d5c45c9a72488352db11094c957a05f71ae4708dc1a7181c5d71b05094891e22607dca0126d8286ff985683e4bd94d2e0414c4123880490596f818416119e2950b4c6e4dfd79c5f993c34fc5815682dc746041f1e70f1c893db557e else 0x6499a9f7eb61267e99de20bdd96464ed93a651192c67f5e2b78bdfaa7ea1ffe6069af3816a05b8175a906a25a8a6a5d81b6539e8f831dee87ba60f37d25a3068b5e9960b182b7d21b196c8df3f6c9e08368be16662e9e0b0735ffb57b45aa23717f70461c2b727d7eb07d57e74f202ce)) else (if page < 21 then (if page < 20 then 0xb1818c69e8464628593162c603a6571ff5650a036729da107755dd37dcddd87dd5e3184941b36baa06f6839d0981c207281c607385ee0466badaf86561955653debf68adf296bdda3c853e0068005ffd5a8a05985be045818204a811dd11743a0c47435939076967e7671d9d83c5a8c else 0x7f359ac806601780598d384da03730490df619488b3069b3f29a88d36b8922f03c5f56055cba383e996569413f36a2d2345ad53674cb93260e4cc405878c3e074cd4d0ba41d5074923148dc30106141874d7d3600d7436b0e3838d587d0d8436439e066c2a706b869d06ada7577946b6) else (if page < 22 then 0x23b92fb48b42a5368cede24d0246368893c1cf80b8091c6b930e4fb87e81f198055067829df157dade307031b1f6045b976305d736d59ec080a1f9d75e99d564cda076e9995480b0eb106e13f26c79b226c75a8364d1ef8709c80c7bf1d917029a0d73fa02d6c85fcf7f398d866bd8db else 0x29a61343f74fde47890534b114fa574156d55b8f8d39ad5d15a59411478d05453ed6415a4526508798207a3203958f1e984ca1e8b0b3124941b11b860109315be4b144ab10942da979e704db1a46edc1043bdf7d6f69a1162f590a23f1f617214a4a06e4d8922a8d814b912fa1ad42c0))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x6810dbe6fe8ef8143c9721dd07ac5bf05ce7a5de4902090c71544fc372794cc2209ff014cc119473c8d98c68f117bbda9501ac2c20aec07d7a6d5f90381d210cf1c2f34c40db1a597bf056e31d4d4de4d16505825c2df5415cd63d0a99e810c9568278b1aec0db1e2e5ce959259115e1 else 0x306cc110799a6d71a8a6b47fc3700df48ec3065c7d0d701994ba01d6789205623bd21429784ac612c56b020449c3d7c8cf15d41964e0d38901a8532577de527370eaf6f0cd8e0df909824856b15e890ca5c512ce434039a55fda708c58d321a5cc3a1ab418f6dd5b056c1cc4528f850a) else (if page < 26 then 0x160cf9948aca3655ed5566e24f814e8452621f49e62c41fa370a941d7f3070439e1f5b225054d22252055fc57994f41d1912e845131244201ec07b125ddef7413d3ac58e5c0d71657f4143179f28f4b6d28fdbb84659f9f34d1b254c7005b176585a2da1f441cb9866615c8f40d8931e else 0x4abd4198325bb34dc93712fe9efd4dc17180ce0342072c8eb3034bd22f990c9793907359f426f0d0cc006fc1bf14319a7c6fe089023d57fc30eca991aa017c0d19c570f0542e722ca6447c42c930dc72030d45931484d4014588a91cc427916212fe48b06ba48212ef1ab83643ac054c)) else (if page < 29 then (if page < 28 then 0x7828d37041d725850979b7899a290d4c525299d47802114764309726430c43a30c0bf8015434b526d8502fd92a20cf807702015ae0d1cc052f7878e3011ef42fc8c02300c3a42f9c2f64300c2e56d4c263cc4c2c2f44c244e28c295c7cdc64a9d3784e113744df10bc7a4524d42f55f4 else 0x71f95f022816f804952ab4ab51b557705540d0135971c1c536ca80ad2319c310ad406f2de5c804c7541e52080995c9c5773a61ade0cd433971bc34f632d1be46e9c5b470007457602dd2e91ae171551bc2e8436a59a5b1329fd73958b5cb16c35a0631ddc0f711ceff6db1c335e043ba) else (if page < 30 then 0x69c911971c4e9c6a1979d7f29e8e69d8d921269c3b7131c4e44410f0443cb9c3cc1a876cb0ece11e1c4d4b7ced36ca599b62fd1120004ea0441d0f971e111a3a7d95b43a07fc446179a69c5a8550d89be44189bf46dd117713d0ea4d047fd440911372454d77171b284420c0a43b40a0 else 0x8c89c2c719d1056a2195a4459c68445110e448849d364df8b3ea91015c64fcc6c54f16)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x8dd113c32c23742f2d3c40000b98161d1221605ab6174a1de429518c42085bd15cd3c84b992ec30610f91bf93147159cc842a08b14f0d3be1ef8b8d4f08bc26ca4a9d45096ca2e990d25770540429834753f10a90659b6b429cbfe2ab966366613bf0a448b841f11eb300421a50a0349 else (if page < 2 then 0x4df1cca3b34fe331a19032ef51208dd053f8dd23748dd124216ea3748dd23743ffd432864a1dd45f15bb30963748dd1313238d3c73b192dd8dd129d4f013c54814c312f38be78dd114726c23748dd2374445e3748dd02328dd142a2e023740b9e3748dd23742ef23748dd23746266374 else 0x8dd23748dd23748dd23748dd237423548ce316e3742341baf8dd237426363748dd2374228a3748dd12e78dd23748dd0354315203781ca3748dd23740d9a3740e0c5170d3cc59305e3748dd23748dd035743752d28dd0b821ada374041a37401923748dd11442ca5acf20b13158dd0c3b)) else (if page < 5 then (if page < 4 then 0x8dd23748dd23748dd23748dd23748dd2374223e3748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd237449923748dd23748dd23748dd23748dd23748dd23748dd13528dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd19028dd23748dd23747936374 else 0x84623748dd1c3e8dd23748dd23748dd237460863748dd2374314637470e1ab88dd23748dd11308dd23748dd1ab98dd23748dd23748dd23748dd23748dd13c18dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd237470f512f8dd23748dd23748dd2374) else (if page < 6 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd20166dc63748dd1ea045163748dd1e9e8dd23748dd23748dd23747f1dee570e4c248dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd1feb8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23747b99edc8dd0a4f8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23743b151378dd23748dd23748dd23748dd23748dd0fae8dd23746cba3748dd23748dd23748dd1f528dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374) else (if page < 10 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd0b838dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374)) else (if page < 13 then (if page < 12 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374) else (if page < 14 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374) else (if page < 18 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374)) else (if page < 21 then (if page < 20 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374) else (if page < 22 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374) else (if page < 26 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374)) else (if page < 29 then (if page < 28 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374) else (if page < 30 then 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374 else 0x8dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd23748dd2374)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0xc202100c804608084032011c204101080770808403a011c202100e80660808403a0198403a019008e1020808403f8404201f008e1010807c0330404201f00cc201f00c80470808403e01d8202100f8076100f80740230807c03a0198f84763e1198f8446080fc04201ffc03e01b00bc742331d088e102e808403bd00d805401b6c07601d00ddb00e806c0176c03e01d00df601f00e806fe01d00d802e32111c20590108067f01b807c02f5c03e017003d701b806402f5c03e01900bee01f00c805fe01900b801e080c4042011a20110078026780bc03e00f9e02f007802ef00f803c0173c05e011007de01f008803ef008803c00f3c02200f005de011007802e100e804401b3405a01d006cd016804401b3403a011006cd01680340173403a00d005da01d006802e6804401a00be804401a00b9202900c8026480a4022009920190088026900c804401324032009003d2019004801e48044012007,0xad80aaa0a7c0a4e0a2009f209c409970969093b090d08df08b208840856082907fc07e607d007ba078c075f07490733070506d906ab067d064f062205f605e005b205850557052904fb04ce04a204740446041803ea03bd038f03620335030702da02ad027f0251022301f501c7019a016c0140011200e400b60089005b002e0000) else (if page < 2 then (0xa0030010004101e00e0060020c1040810407f8204101f80870408203f018c101f80c40438204101f80e6080fc072031c102080fc07bfc07e02f00fff01f80dc03ffc07e037017ff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f3a05d00f807803b01900a80357607b01d80afd80fc07601bee03f01b805fb80fc06e027810388104063c4082031008f101880a4023c4082031014c101880a4023c406202d008f102080c405b0406202d008f101880b40530406202d014f101880bc023c4082031017f101880bc053880bc0520118203101780a7101780b40230406202f016cbc223fc0de03f017c101f80c405f2d094f103680c405bac07602b005f602f015802f580ec05a02bd602f01680afb01780b405729088e701b809c00f9c05e027003e701780a404fb80bc052027c2041010804708104042019,0xba40b400b110ae20ab30a850a560a2809f909cb099d096f0941091408e608b9088b085d082f080107d307a507770749071b06ed0689065a062c05fe05d005a105730545051704e904bb048d045f0431040303d503a70379034c031e02f102c302ad027f0251023b020d01df01b2018401560129011300e500b70089005c002e0000) else (0xfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049f205902b8067c81640ae049c205902b8067c81840b2057c205902b8127881840a2011e206102881270814409a011e206102881378814409e011c20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781370814409e04da7847e9e111a701b80bc050027812808c00ea703380dc05e028013c094046a703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf027812c08f4d08fed026811401b7409a045006ed02e813408b4409a045006dd028813408b34096045006dd026812c08bac0b604f025cf026812c017ac09e04d025db0278134097a4092045004d90248114013640a2049022e7027811c00f5c09e047003d7027812408f8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b68211fa0847682119a0020008203e01e00e0060020a0030010004101f00f0070020,0xc100be20bb40b860b580b2a0afc0ace0aa00a720a440a1609e809ba098c095e0930090208d408a60878084a081c07ee07c007aa0794073006cc0668060405a00571055b052d04ff04d104a304750447041903eb03bd038f03610333030502d702a9027b024d021e01ef01c001910162014c01360120010a00f400de00c800640000))) else (if page < 5 then (if page < 4 then (0xfe07d03d80eef2171bc8586f2141bc847ef211dbc8466f2111ee06702b80dff81dc0ae037f207702b80dfc81dc0ce037fe07903b80dee2161b8853ee214db88506e213bb884bee212db884a6e211fb88476e2119b88447f81bc09e02ffe06f03380bff81bc0d602ffe06f035813f881bc09e02ffe07103780bf881bc0ce04fe206d02680b7e81c40da04dfa06d0358137881b40d602de206d0358137c81a4092029f207103480a7c81c40d2049f206903380a7c81a40ce049f2071034819ec214fb08536c2141b084b6c2129b0847ec211db08466c2111fe05f027807ef815c09e01fbe05b027807ff81840be01fc205f027807f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8137081740b601d,0x8e008b2089c08860870085a0844082e081807ea07bc078e07600732071c070606f006da06c406ae06980682066c06560640062a05fc05ce05a005720544051604e804ba048c045e0430040203d403a60378034a031c02ee02d802c202ac02960280026a0254023e022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x7f837c17e09fdf04f826c11fbe09f04d825f7c17e0a104fd0827c136097a104f8274137b60bb04f826f6c13e09b045dd827c13608bbb04f8274137b20b905082668413e09904beb827c12e087d705b826412fae09f04c825e7c132097043e8824411a089a1048823c1139e0af04f823f3c15e091047e7827c12208fa104e824411b9a0ad04e82373415a091046d6827412208da104c8244113920a904c822724152091044e48264122089a904c8244113020710308106040fa061020c081f40e20418103e81c40c30207d03c8106040fe061020c081fc0e20418103f81c40c30207f03e8186fe17dbf85e6fe171bf8586fe14fbf8536fe141bf84befe12dbf84a6fe11fbf8476fe119bf8446fa179be85c6fa161be8536fa141be847efa11dfe07b02d80eff81ec0d605bfa07b02d80efe81ec0d603b,0x9af09800951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860270025a0244022e0218020201ec01d601c001aa0194017e01680152013c0126011000fa00e400ce00b8008a005c002e0000)) else (if page < 6 then (0x6082fc16e09fc105f82ec13ffe0fb05f82eef81780bb05902a813403afa05f02f01760b204d00ebe817c0bc05d82a813403afa05e02ec1640aa04d00ebe817c0bb05902a813403afb05f82ec0777e0bd05d80effc1ee0bf05bfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f816e0b2053025806dee0bf05b80dfc41820b1048f882c4152091f106082c4153820b10548247c41620ad048e082c415a091b105682a4123620af05682a7bc17e0af053df82bc14e08fef05f82bc1577e0af055823efc15e0ab053f682f415a08ded056829411b620ad0558236fc1760af055f582ec15608beb05d82b4157760ad055822fac15e0ad055dd82bc15a0abf107482c4153d20b90548227a41520a5044f482e41520a7b9054829c113620a90538226fc16e0af053f382dc1520a7e705782a414f6e0af054829e020e10608287841820a1048e08284132091e105082741334209d04c8247841820a104ff0828413e091c1050827c123c20a104f82670414209f04cd0827c132091e1050827c13b820a104f82768413e09d048d0827c13a099,0xd470d180ce90cba0c640c0e0bb80b620b0c0add0aae0a7f0a2909d3097d092708d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf1068833c123c20d106782474419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdee06f034019e0ca063023bb81bc0d0067832811c04eee06f033c1940c6047013b7c19e08f027ef833c18e04fd1067832c09fda0cd06282377419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062e6832c18a08ded066832c18bba0cd0658317ac19e0cb045ed833c19608beb0678334197b20c90628227a41b20c9062e8832418a089e9068832418bb20d106483172418e0c5044f4832418e0c5d9064831c18b9e0c9063821f9c19e0c9063eb833c1920c7d5062821408bca0d506281175419a0c5022ea832418a04580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e01600408003041780b80580280081010608284083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e8284083820bd0588106020c105f81070417e0b1020e082fc172041c105f82f4083fe0bf05b827ffc17e0b7057ff82fc17609fff05f82ec15f7e0bb057827ffc17e0bb05bdf82ec16e09f,0xcd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b0a0ab40a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc0485042f03d803810351032202f202c3029402640235020601d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x10107f83ec1dffa0fb0768376020fd07d8377fc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb07582effc1fa0fb05dff83f41f60dbff07e83ec1d70107c83dc1730107c83dc1b30107f83e41effe0f706b82dffc1ee0e705bfc83dc1ce0b7ff07c83dc1affe0f907b839e020f10748346020f10768346020f107683a7bc1ce0cf057f883bc19e0af8083f41e20edfd076833415be20ed06682b7f41e20ed056fe83c41da0cdfd07883b41cbfa0ed0758337c41da0eb056f883b41d60cd8083e41e20e9f90748324153e20e906482a7e41e20e9064f4839c1920a9f9074839c153f20e90738327c41d20e7054fc83c41d20e78083841b20a1e106e836414301070837c143fe0df067827ffc1be0d704fff837c1ae0cfff06f836c13ffe0df06d833ffc1c20df04ff0837c19e09fff070837c19ffa0dd0668277f41c20dd04efe83841ba0cd8083e41c20d9f906c8324133f20e106c8267841b20c904cfc83841b20c9e106c835c193e20d10648247c41a20cd048f0834419a091,0xbcd0b9d0b6e0b3e0b0f0ae00ab10a820a530a2409f509c5099509650936090708d808a9087a084a081a07ea07bb078c075c072d06fe06cf06a006710642061305e405b405850556052704f804c9049a046b043c040c03dd03ad037e034f032002f102c2029302640235020601d701a801780149011a00eb00bc008d005e002f0000) else (0x7781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d502ae881473409b92049bf01fde80f6e407362031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e5c02f2a01593009c880463c01f1a00d8b005c480261c00f0107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f3fe0f706f82fffc1f60df05fff83ec1ee0ef8083fc1be0bf8083fc1ee0bf8083fc1f60df,0x7fb07e607d107bc07a70792077d07680753073e0729071406ff06ea06d506c006ab06960681066c06570642062d0618060305ee05d905c405af059a05850570055b05460531051c050704f204dd04ad047d044d041d03ed03bd038d035d032d02fd02cd029d026d023d020d01dd01ad017d014d011d00ee00bf0090006000300000)) else (if page < 10 then (0x5b02b806c02e009fe02b012607c0167c02b01260780167802b01260700167002b01260600166602b012604c0166402b01260480166002b01260400165b02b01260360165702b012602e0167c024c0f0023c00498100047f809e04981f003df009e04981e003de009e04981c003dc009e049818003d9009e049812003df809c04981f0039f009c04981e0039e009c04981c0039c009c04981800399809c04981300399009c04981200398009c04981000396c09c04980d80395c09c04980b80395809c04980b0039fc09804981f8031f809804981f0031f009804981e0031e009804981c0031c009804981800319809804981300319009804981200318009804981000316c09804980d80315c09804980b80315809804980b0031380980498070031740ae04800e805c010ae04f024005c01e0087f024c12007e0087e024c12007c0087c024c1200780084982400e6010f004982400e0010e004982400c0010cc0498240098010c80498240090010c00498240080010ac049824005801093048008c0213c09304800780213809304800700219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfb81dfd40ebe2071,0xd970d5b0d1f0ce30ca70c6b0c2f0bf30bb70b7b0b3f0b100ae10aa50a690a2d09f109b50979093d090108c50889084d081107d50799075d072106e506a9066d063105f505b9057d0541050504c9048d044403fb03bf03830347031802dc02a00264022801ec01b001810145010900c000aa0094007e00690054003f002a00150000) else (0x67032015c04e02400bb301900ae026012005d6c0ae03980d805d9c0b6057013806c02ecc05b02b80980360176402d815c04801b00bae815c0ac01d00b80596c0ae05600d805c02ccc05702a009802e0145d02b815003a01700a2d815c0a801b00b80516c09e03980d803d740b604f00e806c01eae04f01cc05c01eba057027807402e00f5b02b813c036017007ae815809e01d00b003d740a804f00e805001eae054027805c02800f5d02d813803a01b0072e815c09c01d00b80396c0ae04e00d805c01cba05b026007403600c5d02b813003a0170062d815c09801b00b80317409c04c00e8038018fe07c024c0fc078fc07c024c0f8078f804981e00e7f80f004981f00e1f00f004981e00e1e009303981c3f81c009303f0183f01c009303e0183e01c009303c0183c01c00930380183f819809303f0133f019809303e0133e019809303c0133801980930300133e019009303c0123c01900930380123301900930260123f818009303f0103f018009303e0103e018009303c01030012607302070030012606002066030012604c0207f02d812607e01b7e02d812607c01b7c02d812607801b5b024c0e6036f005b024c0e0036e005b024c0c0036ce05b024c09c036cc05b024c098036c805b024c090036c005b024c080036fc057024c0f802ef8057024c0f002ee0057024c0c002ec8057024c09002ec0057024c08002e,0xff70fae0f650f290ee00e970e4e0e050dbc0d730d2a0ce10ca50c5c0c200bd70b8e0b450afc0ab30a6a0a2109d8098f094608fd08b40878083c080d07d107950766072a06ee06b20676063a05fe05c20586054a050e04d20496045a041e03ef03b30377033b02ff02c302940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 13 then (if page < 12 then (0x6502280976819408ba40ca045d6067be05b025dd02d806fd81740b7dc0ae017b2057023d50228056c815408bcc0b7cc0af6c0af6c0abf407a01df405a01dfa04101ec101e8076080f405be80ec03be80ec05b0407a03bf203900cf901c80a790148067c810407304072029f203901bf2037014c101c80dfa8057a8096500af501efa015ea039e404be80e7a80cf300ae6025ec06e033b4052025e805400bd00c8057600f005cb006802fc01a00b8e00f003c7004801e3005d8017301900ba0260120075fc0f805b01f80f0036f307002d80c0036cc05b01cc098036ce06602d809c04c01b67032016c04e02400db301900b6026012006de60e0057018005d980ae039813005d9c0cc057013809802ec805701cc09002e,0x8b3089208710850083c081b07fa07d907b80797077607550741072d0719070506e406c406a30682066106410621060005df05be059e057d055c053b051b04fa04e604d204bf04ab049804840471045e044a04370424040403e403c503a60387036603480327030602f302e202990250021401d8018f014600fd00c10085003c0000) else (0x1e60d5db06aeb8357901a80cc0640314109fa0bd04efe82f415b7a0ad04efe830417b820bd04ee082f415bfa0bd05dde82ec13b7a0bb056e082f4177f20b904cfc82e4153720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504ade8297d4173720a5bd05cfa82cecc12b660a5bd059dc82ceb41520a5a7051d2828e74132095b3049cd824e5c1272a093cb04d822eac13608bab047822eac11a08bc704b821e5c11e08797044821e8c1274608b93045d1821e4c10f16087a3042c98217e81e40ebec0d602bee067013f7033811fb81bc0cfa40ce047,0x7690754073f072a06e106bf069d067b06590637061505f305d105af058d056b05490527050504e304c1049f047d045b043903f003db03c603b1039c03870372035d03480333031e02fc02e702d202b0029b02860271025c023a021801f601d401b20190016e01590144012f011a010500f000db00c600a500840063004200210000)) else (if page < 14 then (0x12e03700f806002f015009ac006102f01700b00500106082c413c07001700a003d6003c81c40c205e02c01400417004001c40d806802800c3c018008a04302100e0040f8060022810c08403c0102e008003881b80d804f02680c37817c0a004f826812d520a004c8258128091a2049022810c084e28134093fa0f907af5832c157f60eb055fd83ac197f60ef075f683ac197f60ed075f783b41d7ce0c7053fb839c14fee0e7063f7839c14fee0ef073f4839c14fd20e7063fb83a41cfde0e9073f2831414bea0e5062f6839418bd20e5062f903a81cc0e405179828f9c147e60e7eb073f583979c1cbf60db04ded832c137f60db065ef836c137f60df06dfd83741b7be0dd06dfb835c12fae0c704bfb835c18fbe0d704bfb837c1afee0d906bef83641afaa0c504afa835418bba0d5062ec835418be40da06b0350125e6093db049eb824f6c1afaa093,0xa4d09f6099f094908e5088e083807e2077e073506ec06b0068d066b06490627060505e305c1059f057d055b0539051704f504d304b1048f046d044b0429040703e503c303870372035d03480333031e030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00e900c700a500690054003f002a00150000) else (0x3e01e60f00748322000ff070837019e0cd0504400e204d017808002200e0067702ec1600af053023b981ac0c8063821a000ff07983b817d0107e03e01be0cf060027f7017209d04d0232000f907b039418a0b8ff07903bc1c80cf0514001fa0fa07c83701770006102f01600a003e010007c03400eff079037c1a809f0497f83c81e20ef072028bfc1e40df06a033c125b00b704c824c123f80f104981f0081ca0c505e02e0127dc0be05802bc14c08ef806402e01320930447382f81700b704980db8416e09904982227813809804981040430006082f81780b70500103f81f00f00498204083e20c105d82c4126041fe07e02f81780bb04980ea000f807083781b80d0064024fc41d40c105882ac127b80bc0500274127c80ac0540294127c50728337f81f00f0060024c103fc0f80780380126081e28394193c507f033019009303f7502b81580ab049ff03f01f00930408107e01c00c004982040ff500930147f833c15e09f049ee02f013a093048fe838413e09d049c001f20f6078839417140060020008203c01c00bc041e20ef072033c127fe0e1060827c127b00c10500264127bc0a004f824c11d7c0b805b82b815009301b554049e402a0130093044f103701b00c205e02c014008202d0107302b81500a7049d8010006102e013c09a02000fdf028013e0930476c02e0140099049f1419a0c9f2077839019e0af0515c00f207103701a00c205001858010006102f01700a0020f206f835019e09f04960028413e09302000700310006102e01600a003c010007402800c,0x11de11a2114b10e7109e106210250fce0f920f480eff0eb50e380def0da60d5d0d210ce50ca90c600c170bce0b920b490af20aa90a600a0a09a6095d092108e508c208790830080d07c30787073e06f506d30697065b061f05d50571053504f904bd0481042b041303d7035b031f02bb027f0243022001d70173011c00d3007d0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x33c144092048823c109d40da066032c115fc0f807b83981adf80fb077837f901a80cc06402d01580a80220094c40e405a02b01500253703a00f007003201200531b17e416c036c6c5f905700bb2f18d4180040cbc63505d00eae9169c14409e011007ae8169c144022ba05a704f007b811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04c0063961c0c1c8064e2c6ed0720193811b641b405adb46b106a01536c1abc1a8054d606870660132bf1554124012ed473f07903c00e4070eac74107801c3ab1cb41d406aafc08a04302100140060025540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c76a3a083c80e5da0e7e0f203975707901cb8a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57faa80860420018009b80c104e8268133e60be05d827c13a03a,0xbba0b710b350af90aca0a5b0a1109ba09880956092408f208a608740842081007c407920760072e06fc06ca069806660634060205d005840552052004c704880456041703d803b30381034f032a030702e402c1029e02880272025c0246022101fc01e401cc01b4019c0184016c0154013c0124010c00f400dc00c4008500490000) else (0xe046af06d03581a93a05d00f8076039015006b8804101ff4037681a80cc064cc056024c12008de046b1c505482881240910450227c41c80d4068833c18a0849701b807c03701800bc054029ba00f304e0072d30270039698130018ba00a204f008803dc80d40660314152091044e0027812609001080777017809d0498233b817c0b005782a811d9809c0480234114084e405a02a00dc04401900b802800955001400600268033014009c04882381140880427883b01d00d006782bc15bac41e7b80bc050027413408cee06f033c19a0c6047013bcc19c09e00f7f03e81e409e04d01d80de000f207603081780a003700f8067cc182091c9058028012208e0467f83f41e60e00608272f00ec06e01f00e8064019780b005682a814808cb905802b415409d048f982b81580ab04558010006102f01700920450104001e40ec07403081780b805801c0083b5840418207c03c70235783cf880c105ff903a81c80b7054829fab1c0c0e206f03200bee008003881b80d604d0180046e008003881b80d004d0185f010007d03a01b00b803ceac70303881bc0c804ffc07c03d81a80cc06402d008bcc17c0bc05d82a80758209d04d02641199a0bc0500274127d58e060e403c81c40d4069dd86aff106082f81780b80500103ab1c0c1c807f037819009fd042020f206081f80e4070e80717037813c05f7803e81e40e204900cf903b41cc0cd056828b9c18e0b805802a4149d58e060e4037819009e02faa8084027807c01e004f207883bc1c80cf0517c83c41dc0ec06802c3c41d80e7068033c1600a9,0x120c11cd11761153111410d810c0106a10140fb00f7e0f590f340ef50e9f0e560e1a0dd10d880d190ce70c770c210c090bc00b6a0b3b0ae60a760a540a0b09c2096d092408db089f083b07be077f075a073706ee06a2063e05e70590054404e20499045d042103c803b0035a030102a80269021f01d6018d013400e8009f00560000)) else (if page < 18 then (0x2e8030414209300c0043ab1c0c0fa06d03300b7a01c0f57838012607902d0166f008003c81d00e206701bdd0060828412601e0087f833c1800be049823808001edb46af04981e40b2019d5e09302e815809a01de203f41820ad054824f88093020fe83ac17c0bb056824f57824c0d40660327c83c41d40e9049f883a81d20c9049fc83801b2093030012003174013c09300f634057024c120041018df010007d0398170079d041e009303874107c024c0f1c4057028013e0930487e03801780a004e824f801ba0cc04e024f880fd07c83c4152093e203f41f60f907202a4127fc0f707503981780b8056824f8a0e50498240021c505b80dff41c20de06e03401820a0afc0920450218109b00b8050026412c094b604800d8021bc0be051028013e0960490224109fe0f2070837c1a8092f206a033c17c0a2050027c13a0920427e83e41e20ee074033c19b4003f818408203c01c00c005e0208003f81f40dc06c02f016c09a03e8003f41f40f40668314179c505d80eef008003e81e40ec06801c7f83b81ce0de06b82f8175d58e0617004001c40d805002280c005fe40e106f835013e092a204f824812208f04267828813e0920478213fc1e20e106f037019a0a0c004982040f20419c04c024c120041010dd02d815c09302080ff8a0f00660320126070fe060024c102079e283001260650207141ca0c0049810388093040fe033017809d0498233e41ce0be05b82bc127f00f007003001260818003c41dc0ec06802a7f41f20bb05c0290127da0eb05f02f0176093e282b01260650167140ca04d,0x121611ca117e1166111a10c3107710140fc80f7c0f320f0f0ec60e870e4b0e0f0db90d870d3b0cf10cbf0c8d0c430bfa0bbe0b740b1d0aba0a7d0a5a0a0409c5097c094d08dd0894081707c1075006e006890666060f05b9053904f004a7045e040803cc0383033a02f002b40277023a021701ce0185013c00f200a9006000230000) else (0x6802c012208e0460223b81600af055029811d0007883b81d80e80584001e20ee07603a01a1e20ee07603a01a00b0fe070037c1b40d604f4b00d803001680a8019d00d8068032418c088d805c026412c0940446c028013209604a0223601700a004c8258111a00b0050024411c088d0058028012208e0467083781b80d80680282000e106f03601a00a08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3201300900448218109c00c005082781380908003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede050027c1340960476f02f814009f04d023b201500900448218109700b00548298148088e805c02c01520a60527c03c01d20e60720323c01d20e60720320151f00e907303901900a8fc07803b41d40e40667e03b41d40e406602b3b01780b005682a8119d80bc05802b414808cec05e02c015a0aa0526602b013808d0450213301580900468228109e00ed07503901980acd805c0264126091fd0708274126091f207783a41c80abe1067827c126091fd07d03e41b80c1ec06082b415208c8003f41f40ec06e714192085ff07083701b00c104fc600ea05801000640110007f83e41e80e706c02e35883540c205f027f1018009301880bc023c40498080033d041f809303e57e049807402200d00371013a093d62093e203e41e20bc04981fc0f75f81260190088028013c404981e7f012607c03801023803b00f807403200c,0x112b10e21099104f10050fbc0f730f290ee00e970e4e0e050dbc0d730d2a0ce00c960c4c0c020bb90b700b260adc0a920a490a0009b7096e092508dc0893084a080107b8076f072606dd0694064b060205b90570053404f804bc04800444040803cb03a8035f031502be027f0235020501d301870164014c00f500a90086004a0000))) else (if page < 21 then (if page < 20 then (0x23805c01e008003a0140064400a00300100044018008ed06683141600a0048823a6007001880b80580280086282f014009d04d0216dc15e0a905202441118a0bc05802b41540858003f41e80f107582efc41920b805682a41110007c83d81e80c905c7082e013a09904b0222000fd07d03d01b80bbdc05e028013a09a04a6e02f013a09a04a0233f81800bf05b02b813d800bf05d02d815c09efe06002fc1740b60577f030017e0ba05b027bc01de0ea073033815d0007083781b80d00504001c20de06e03601a11802c008003201600470030014209c04c0242020fc07c03c01c00c0bc05002741340940467c03001720b60540262020fe07c03c01c00c08083f81f80f80700302020fe07e03c01c00c08083f81f80f80780302020fe07e03e01e00e08003f41e80ec06e02f3801800a104f0260121e00b105702b0150090e805c02c01520a60447402e01600a90520223a01600a90530290111ec0ee074039c18c0a6ec05802b41540a40467d03b81d80eb06502ab001620ae05602a0121d80dc068033419408c8003e41ec0f40740362000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601717c04001f40f406c02e7f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80ec05e4001fa0fa07a0370179f00e006c83581a8098f806c83581a80c804c7c03801b20d606a0323801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03741b40d40660273f01c00dd06d0350199bc0be04f826812c08e,0x128e123711e0118a113310ea10a11058100e0fc50f7b0f320ee80e9f0e560e0d0dc40d7b0d320ce90c9f0c550c0b0bc20b780b2f0ae60a9c0a520a0809be0974092a08e10898084f080607bd0774072b06e206990650060605bc0572052904df0496044c040303b9036f032502dc0293024a020101b8016e012400db009200490000) else (0x3e01ee0e606b02db6817409c04d822bf81f80fb06d02ebf81f60ea06d02ebf01f60ea06d02eb5816c09804b821bf01f00f50720352000ff07e83d01b80bb8003c81d80e806102f01600a00380104001e20ee07403401800ae0540240061bc0cf05d828814009f04d82641091e02f00f806e02000f8068033f40f4071030817809a03c0104001e20c105f02f013e099048d80100071030817809a02000ed8010006102f013c09202000cc001fa0f4078837013a0930485e010007903a017c0ae0388e01f40c2045010007400bfe0fd07883b81a00b0056c6006e02000c8050022007b001f40c204f026810403f0007e83c41dc0e80678337e41ce0d8068033c192088fc07002b414009d0498236000e106082f81760990207f833c17c09f04d025811d7804001e40ec07402c00e2fc08003f81e80ec06e02f5f810007f03d01d80dc03ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840b805802800825006801c00a404c0240044b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240045e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d025003220050010004401c00c0044400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d2e03700c005e02a013003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c0140046783241600a004c824411dc20dc06b83401920a004fc700b803c0100074034014,0x15a21566152a14ee14b21476143a13fe13b4133712b9124911e51183111f10bb10570ff30f9c0f450eef0e980e410dea0d940d3e0ce70c910c3a0be30b8c0b350ade0a870a3009d90982092b08d4087d082607cf0778072106ca0673061c05c5056e051704c00469041203bb0364030d02b6025f020801b1015a010300ad00570000)) else (if page < 22 then (0xbc01fc0f207102480dc0337c04001f40e807103580eef008003c81d80e804901c440092030010004401c00cb881d80dc068033811804d7103d01b80d806b02500aa3a07a02f01700b604a00d47409402a00d003801800bb081d80dc068033811804d6103d01780b805b025006ac207602f01600ae04600b44408802400a00300100058f812805401a00700300171c02e00ec04001f00e8052c007f03881840b004f0105f010007d03a018409a02d8003c41ca0cf06282c2000f907a03601920a9fb07503841ba0cd05d78030015809301880bffc1e20e106a833c18bf20f107703b01820a98003c41dc0e806802b7e41c20de06e0340141f00e00548280132093fc06602b413a093048fe03e01e00c00498206000f10770324152091c806282a01200890436a83141780a004e826bb015e0ad0520274123ec0f1073833c1920a6fd07a03c41c20cd05df101fa0f106082e0161c5079830417c0bb04d5d82c015a0a4048822ee015a0a90530244111d80bc05682a412208c8003c41dc0cd05682479c1700b005482901110007e83e81f20cd05dde00fa07903081240531802c010403a0190044001820bb04f8264081820ad04e824c123fa0cd04e824c1235a0a004e824c123c406f027c12608ed805b8264126088ec05d82bc15a0a9e106682b413a093d505b026006c018f107382dc15a0a9fc07d83a817409bf90708274132093fd070827412608cf206f83741a8097ff07e83e419a0bbe10668274126091fe07c03dc1ac0b6fe07b83981ac0b6b605702a014e086ea05702b015608ae605b02b814e086,0x122811d1117a112310cc1075101e0fc70f700f190ec20e6b0e140dbd0d660d0f0cb80c6e0c240bdb0b920b490b000ab60a6d0a2409db0992094808ff08b6086d082407db0791074706fe06b5066c062205d9058f054504fb04b10475043903fd03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x35885801a8080030815009e04d01000777603681ac0d4bf20b605700d805d8d816c0ae01b00bafd82d806d7ec15c02ec6e0ba01d65f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60da02d65c06001031a02d806d8d015c02ed0c0c80246b106b03500ac054db20e006d01800b59781800ba02000eafc02a014609000c8026aa022810c084e060a3ff07e83e41b80bbe046af02d01580a9f80f007503901780b005682a81497c04001f40f407902e00f3a01bb41471c01e008003a01a00c8032d813009302080e6fc08003f81d80bc04f01b80bf1a03d81700a604980dba083f812607ee284e80f403e01e00ec06e01ad5e0e00498183f813c093020807aec16e0af056824c075abc12607f037819005fc5072827812601eb4e0f004981c3841920a904c824f841920990498246f816e0af054824c06d920c10500264127fa0c906002e815a09304800e80630007883b01a00cf05802be000f207083781a80d0064828013a092e105e027413409404671419a085ee06f034019e0ca04b821ef008003c81d00e204900cc001e20ee06803341820ad8003e41e80e705f02dc1271c03e815407602000f807630079030810403a0190044b809e03e01800bc054026fa079030812408a01d00cca00d006501c00c0052026be02000fa06c02d81340777c04001f40f206c03580ee3804d01e008003a01a00a4700b803c00f807402800c,0x10760ff60fc40f850f460f210efc0ed70eb20e8d0e680e430e1e0df90dd40daf0d8a0d650d400d1b0cdc0c9d0c5e0c120be00bc80b8c0b4d0add0a860a610a0a09ce096a091e08ec08880856081a07d107850748071606da069e0655061905a9055204d4048b0468041203bb0364030d02b6025f020801b3015c010500ae00570000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0xbb05782b414809104663405702a006e027f207083741ac0cd04963405702b007602bafc0900085d0060828814209200f0072e903041440a100f00700317401820a2050824803c018d620e00307f03f01f20c00510047341780b005682a8149e40e607203341760b0056829014555029c11004201b80bc04f02681140600200088013ab1c0c2e007f03e81c40c805002480c2aa044009e049018008003a011e806ed03e81b40cc02de046af049eb032e8714098048ba00a204c0062000f907283601920b8aa80c0040013c09a04101e00c0040019008d54026804401a006f907382f81760b704b00dac008003f81840ae05001000679f1bb71a03b01760a901700b3b01760b005682a8153c20de05f027c13a09a047554027804401e0048003081780a004d01e008003a014006554088014009e045018008002200caa8110027813408a0300148080022004f107602ec15e0ad05274037681fc0de064027d002480f006002d0150080022005db06682ec14009d04cc4009e049018008003201100770833c15e0a004f824fb51abc0471002800c00400110070017811abc027c08d5e07388014009e0300148080022007ed4703e0617e07f039010007f03e81980c805e02780fbc81e20e406783341760ad054828a5006702480dc060029008ca00d004901800a404c011e060e403901a80cc064f1074033c19a0af056d8010006102f015c092020008eb102d01580a90006102f01700a0030010004401c00cfe07e030417c0bb051df010007d03a013408a03c006f0235781e40c205a02cff83841b80d80680282000e106f03601a00c004f02601211e03f818407c02000f806801dfa0e106f03601a00a0d5c1c5032e7024c0d4066032013b58835c0b4054d5e09303f817c0a804f,0x144013f713b8136f1330130b12b21259120011db1192114910d910320fb20f4c0f000edb0e9c0e6a0e200d930d540cfe0c9a0c820c360bed0b970b580adb0a6809e8099f095308e4089b083707ee07c90772074d072806c406ac061205a2054b04f404a8045f03fb03c9034c0303029f0253020a0199013500ec00c7007e004c0000) else (0x8003e81e80e806102e01600a003c0104001e40e806803081780b005001c0082f012804001e40ec06801800a4011a00cd0580288140099049024411dfa0f9075030417c0b7056824ec007d03881840b00500100076fc07f03c81c40dc05e01f00de3c05e01f00ec04001f00e803a5c06e01b80c005e02900f803be81e40e206e0280124060019fa07403881840bc04d01e0083f41f20f1068033c18a0b0049c780bc03b010007c02c00e88014005a02000880380117c04001fc0fa07402680ee5007902480c00520240044001c20de06c033418a0a0ff07c83d81dc0e106782faf008003e81e40ae03700cde010007f03c81d00d0037fe07d03b018407601f00efe02e812004101e80433418a0c1054828814009f04c8248122084aa814f0480210100071037013c092045018008002355029c11006701b80a004f02481140600200088012e815c09002080fc06e0108c02d815809e04e02601260580166002000c205e027812408203e01e00800336004001840bc0580248080023b80a003e01800bc04c0200088038011e60b6057027808203ffe07982d815c04101ff982b809e01100780122004f02480c005e02000c80475881840be054027fe83c81da0e6056828b880f907903a81c80be054825ae00f004001c40dc0610248104053c407c82478811f04001fc0dc05e01f00c005e026e202000fe06e02f00c005e02a00f803ba01bb40fe06f03200bff81c40d603e01d80c005a02400d75638187102fc08003f81c40c805ed620f00385c0100071037019c0c20490186b103501980c9d58e0614107f02000fe07d02f013c09a03e01ddc0100071034019c0c204f0184b80e206e01f00dc05e0290076b103e81b40cc04dd006482c015a0a2050024812208eeae6b1d62023d62013b002000e206102e016c09e0208003081780ae05001b8080032014a0038018008003201600a004401c008f207303341780ad0548288123a00ad054828814009f04902478419a0ad054828813e092048f100fe07d0105d00510270039c407c024c120010,0x176816eb166e15fd158d152a14c6146213fe139a133812d61273121c11c5116e111710c0106a10130fbc0f670f1e0e940ded0d460cf00c7f0bf50b910b150acc0a830a3a09d60997094e08ea0879085607d8075a070e069f062c060705a3057104d70473040f03d0036003480330031802b4024401c801650102009f006f003d0000)) else (if page < 26 then (0x8003881b809202901300478807f03e81c407c02f016de00fa0790388160092038aaa0fe05102700fc01cbe01f40f40710308136aa83c01980a20380133c419e0bb05782981235541f80ac05101f00595541900c005101200811c03e813403a019008d5507f028813007e00c555060028813804000e555060028813c04000f7c83c41dc0e106482c3f41e80f107082741277803e81e40ec058020fb83c41d20d606482da3005802080740320169401a006e02f01680a78810007883041700ad8c016006e01f00e80678802f016807c03a0118e017008201d00d0066f007f03e81e4092037e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01800700206482dc13e09d04ce5e0600240080010ba409e0480078021c40600260126020ba4098048006002155413c09800f0062e9027813001e00c5d204f027003c01ccd05d82bc15a0a9aaa0fe05701f805d5541980c0026010357824c0b405602a6482e0140099049fc83941780a9049c041e20c104981f2e80288120010d5e0f004981c3880c00498072e8028813c01eba00a204e0073881000608246d812606501b7101c20c1058703011ef02f813e093048dfa2e885f01e20e8068033c15e08003e81d00c204d01e4b815c072037019007c03701800bc05a0120070012fc07f03e81e40e406e03301900bc05401f0088025f80f206e835019e0cc05f028814009f0490213c81bc0d406782f81440a004f826411c08400f7f03f01f00ee07683a81d00e407003001600acb604001fc0ec06e02f00f8070037019005a000f207883a01a80cf06282c0144084f206a033c1820be051027c13a0920426002000c205e02e014008203e01e0066d80bc05801f00dc04c02000f806401d0007d03d01d00e206e03601a00a003c,0x141813c2136b131412c8127e123211e9119d1151110710bb106f10230fda0f910f470efe0eb40e6a0e200dd60d8c0d420cf80cb90c7a0c3b0bff0bc00b810b440b050ac60a870a480a0c09cd098e094f091308d7089a08680836080607d407a207720743071306fb06bf060b056604c1042a039302fc027201f4017700fa007d0000) else (0x3f81f80c105f02ec12603abe02000fa074038817009a0418003fc1f80e106d03601a80cf0660326000e106f03601920c1048e602e816c0ae026010407f980b6057027809804101ffe03e41e00e1066830408203001068833418a0c105682a7201740b6057012008203feac70307303900cc06490037014007c03701780a4040019008803a400dc05001f00ec05e02d010007402200ec004001e40d005802080f807802000c80230010006102f013c09204101e00bc0338007d03081780a004d02080f8070020ba04001e808203b01b80c005e02d0106001f40c205e02801340820380180083ab1c0c2e008003e81c40dc05002480c2000f207883b81c80d006682c01520a2eac7030bf02000fe076032017807602feac7030bc03900fe07903881a80c8058ae037014007c03001780b4040011005d5408802100a0049018008003a01100750410007103701840bc04d02280c0041fe0f907903901a80cf06082f8144092ff07c83b81c80de06a030417c0a204976a35785c010007d038813c092030f7070035017c0a004f825812408e8003fc1f60f907583781a80be0495e02480f8076037010007c03a019c003c81d00d006102080f8078019fd07c83c41dc0e507082ec17007ce003f81e80ec071030817009e020ba01c407f0380126091011007a000c205702800dc03e01900a55408c016006e02000c8028011100278124082029010004401dc408003f41f20bc05882a412755022004f02280c0040011007fe83341820bc05682740f8041e204001fa0f907b8390178093be047010007d02d80ec04001dfe07d03c817809204101d80dfe81840bc050020807402800cb001f40e206102b81340413605b0104076037013005ac007f03e818409e04d0104a00e204901b80bc0520118e01f409a02000e80640232802480dc06002f01480923807d026808003a014008c7013806102d80ec03a019e284d80ec04101d80dc02d1c02680ec04001d00c802f8817f01f00bc05a029008df010007f03e81d00d803bbc01e40e807103081240711c03e813405a02000e8052f008003e81e40b005701bdf010007d03a01840b603b8c01600ae03701000640291e02f010406e01f00c803ae007903881b009e041014f1006002f016807c03a011,0x19c61970190c188e183717e1178b171b16d2167c163015a6151c149214151398131b129e121e11a0112010a010230fa30f250ea80e2b0db80d480cd70c680bf80b880b180ab20a4f09e90985092108bb085807f40790072e06cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 29 then (if page < 28 then (0x35883fc1f20f1072035018209fd1065d09403c41600a004882300700300148098049ab838a005e060f207803900e0064d6065d0e283575783c01b40d606a02480e1ac438a0ff07883841b00c90505d82c015a0aa0520232f016008203e00f80740320160074600b00490208074032011d6216004001840a804f024811404001dcbe0c5026012008b5f825c08a04302100dc03e01800bc04c01100267031412604e026012008babc2e00f204982000fa071032014009e0490186af04981cc0c9d58e0617004001f40e2064028013c092030ba00fc070030412601c0086af0b0024c10007d03081780a80500248083f01f20f006082480820300105540a7044019c05e028013c09a045018008002200e0026702000dc06102f013c092045018008002200eff07c83c81dc0cd062830414409f04901173c19a0b005682881400920488213f01f20f006082480e20410180083b817c0bc05d82c015e0ad051024811e08401d702357955010006102f014009a030010006402200eaa804f017803c00955022008404001c40dc05e027813408a0300178080022004f207703901bc0d40678324144092048821009d10038813405e02d010004401da2438a0ce06602000fa07103080c00419c0cc05b02000fa07103201840a804c02480d8060020ba00f206f83701a80c105c028812401c00c6890e2833010007d03881b80c20300107403981820b805b02b815a0a9fc07c83c01900c105702480fa0710248104060020d6208003e81c40dc06102a013c0920300106b104001f40e206e03081780a80490180083ab1c0c25c071037019007c03b01b80c005e00e8003f81f40e206102680fc0780300104b00d803c01800b405200cb802000e206502801140616004001840bc0550228083c81dc0e406f03501a00cf064828812408e027702357858010007d03081780a80500248114041fc0b605702b00fc04101f80b2c008003081540a00450105d02000fe07d02080ec06e0300150082e8058019a0bb051027c10007d030817809e04902280831a02d815c04101feb10b002000fe07d03081500a004902280834383380fe07103781931a02d815c0a8013fa836c17c0bb050027c11c03afe05d02d815c07e02080fff816c0ae04f010407ffc0e005b02b80c004101fe3605b02b80fe04101ffd03a01c40dc05c0280134082030e807302e016c0b005702a4149aa0b604c01040730007d03a01c40dc05c0280134082030d5e0fe03881bc0c804f,0x1c261bc01b191af41aa81a761a1d19b7196e18ff18a8182817e9174f16f9165f162d15a0154714ba145713a3130c1282121211a2110b106410250f640ecd0e690de90d380cab0c2b0bc80b240a970a0a097008f3089c084507ee075706bd065a0603058604d20493040603ba037b031802c20279022301d70168010500c9004c0000) else (0x2000f9078839019e0c5058024f8a0e004981fc0be04fe2858012608003f81840bc050024008003a019e283941c00930305d0096024c0d804501e00c005a0240034001fa0fa07a02b012603aba04980eb1a02bc15209f04980db57824c0c205f02a013f2e87142c009304001840bc05001000740237e0b4c110070824c0a0030010006402200ed5e17e072024c10007f03c81c80dc06402f015007dfa0f9078839019e0c906282b4127fa0f905682a4127c80c506082e816c0ae05682a4126091afc12e04981b809e03e01800bc04c004ba00a204801b80a004f01f00dc05e02901000673c17c0a004f824ebf044012605002280c004001f0088032bf024c05e01f00780131a07141e20c1058824c08202000fc001fa0f107703901a00c5058024fab1c0c2f80e404001fc0fa07403901980c804d01e5f010007d03c81b00b8041eac7030b8039010007903881b80a004f026812c08babcafc09302a011c03e01b00b8013ab1c0cc680e4054824c0fe07903b81932e87142c009303f81f40c205e028013c040011eac703358197438a17004001c40c805002780c00538a0b805402801320930484400e2050014807c0320110074400e205001480800320110074001e20e406783141820ad049f0307202000fe07203881b80c805e028013c07c030017804401dda0eb05b02c015e0a8047021bc41c80cf062830417c0b7054824c06d8d01ce0b805802b415209301b4001e20e406783141820a9049ff03e017c0b805b824c06d5f812604f00f803c009ac0cba1c5030814409f1c02e008003a01a0066af049817c0a804f00fe082f01580a004e824c1210007883b81c80cf06282c0152093c680be05782a4126036c681c506082b815009301f807f57847812607f02a00f804001f00d003b58197438a0558003f41c20de0648304124091a002000c204101f00e006001dcbe1c5032e5f0e281c40c2051f405e02dc1640ad0548253a01760b805682a4148092048fe83341780ad054824411974014409c04c024c082021f807003141820a004c824f8a0c105f02dc15c0a8049e5c05d02b815802bf9078830417c0bc05c0280123c506082ec15409f049eb107383901a80c1050027c13008603f01c80e1ac429c0ce03701900bc054028013c09200e,0x19da1976192c1894185717d71780175e171216c6163915ac15051495145913dc135c12c21286120611ba114710d6102f0fd80f310ebe0e3e0da40cfd0ca70c430bdf0b7b0aad0a4a09cd0967090308ad0861081507cb077f072906b8066c06060586055404f0048c0467042803d2036f031902c0026a021301d401710127008d0000)) else (if page < 30 then (0x1d20e4068033018a0b0056024c12208e8002fc17009302080c7c41da0e9072031415a093fe078037c1920bf05d02e012604d02080c4053cc0e406782d81600af05682a012608ee283c01ca0930387b83981be0d605f82db2418a0b805802a414c0a4e406a033c1980c906282c01520a0048823a820fc07303901980b604e024c100079038810407c03b01c00dc04dfc0fc07c03c01980b6049824009e04101d80c4021f00e607202f01700b005682a8148093e406482fc1700b005782b41560a9049f1417e0bb05c02bc15a0a9049f8039019e0cc05782b015209302080c7f01e00c806002b013c09804981840bc04101f00f0063f80fb078039019a0bf05c02bc1580a904981040637e08f03f81e00cf05b026012608003d01c009e04101f007f201800ac04e0260126080030817808203e0167703a81c80ba05802bc1580a9049823a000ff07e83b81be0cf06683141800bf05802bc126091fe07e03e01e00c805d02d8126090040010407c03801880abf81f80f806402e812609004000f807803801b80a8021f80e406682fc1780b805802bc15a0a9049df82f00fc07c03801900b604c024c0fe07102781040773a07f03f01e00ba05b024c0e003e01e00ab981c80cf06682fc1600af0568290126091ee07383781a00cf06683141740b805802b815a0a90470230115700b605802b815a0a9048822010de00ef07202fc1700a90498104063820bf0498104063e00ae0498104062029f0056024c120041018f80380158093030010406300078833c18a0c105e02e0160093ce05f824c082031ae0498240082031014f402e01600ad0548223c016c093048010406c031f004c024c1200410188062fc16e09302080c78a0d1067824c122070f107203401900c505802b4150093048823b981c80cf05802bc15a0a6049823bf81f00e4068033c1600930408106b0138093048010406201cae056024c120041018f802b813809302080c4039d40e405b82c01520a404980dbc01980c8057024c082031e283ac1cc0bb05802b4152093fe07c03801900c005702b013809804982000d404101f00e00635809c049810407b5c0ac04c024c08203100c7c02b815809303c0104063e00ae056024c0820318003fc1ec0ee07583841b00cf066032412797438a17007e03c012608003501a009e048f9074833018a0a9049fc83d81d00cc06282e01600a9052024c123e00ae0498240082031c004001fc0ec06e02f010407c03c01c0082fc12604101c80c757974023c09e04e024c0bc05402780f8040004,0x1cd51c581c0e1bb81b211aa41a671a1e19c8193e186517c1174416c7166315e61535149113d2133b12be120c114e109d10130f610ed60e4c0d810d110ca10c650c1c0bd30b7d0b0c0ad00a870a3e09e809920956090c0882081207a2074c070306ad064a05f4059004c50489043303dd03940309027c023301a9016000d6009a0000) else (0xe283c81e20d0067832418a0bf05c02d81600af051027812609002080c78a10107883b41c80d006783241800bf05b02bc15a09e049f141f80ed05f82ec15e0ad049f8834017e0b804f824c120041018f883a41c80cf06482d81600af056824c11dd80bf05e02e01600af05682a4111e20d005f82e015c09302080c7c41ca0d006783141800bf05c02d81600ad049f8834017e0b8056024c0820318083fc1e20ee07683901a00bf056024c122041018e3405702b0082031fc070030013c09304802000f204101f00f00700109b02d80fe07901f00ec0700370134041fe0ee07603ac1a00cf065031817e0af8083c41dc0e9072034017e0af04982400f204101880b7e015809304801e0082031fe05b024c0f20770350193e019a0c806002d815c0ac04c024c12208003501a008203e01e00e006202ef806402e01520990498246020f107703a41c80d005f82bc158093048810406202c,0xaac09c6090708a3083307a9073906d6063f05dc053704f8045403e3035802a6025001fa010800b20000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1940 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8994 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000006000000018220814180044009000000000000000000020002000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8995 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8995 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8995 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8995 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8995 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8995 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8995 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8995 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8995 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8995 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8995 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8995 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8995 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8995 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8995 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8995 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8995 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8995 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8995 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8995 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8995 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8995 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8995 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8995 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8995 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8995 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8995 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8995 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8995 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8995 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 20, refAt (1920+i.val)<8995 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1940) : refAt i<8995 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8995, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1940) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8995, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1940
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97d024fc3b9c093f0679024fc0dd4093f0251024fc259c093f044d024fc0404093f01f9024fc0444093f0105024fc18e4093f0945024fc0ed4093f0ab7024fc0914093f0437024fc1154093f02c3024fc3abc093f0ed1024fc2744093f0673024fc249c093f0341024fc1264093f0047024fc0334093f05ab024fc12e4093f050d024fc1464093f017b0555412660e36049982728126609c6049982738126609be04998407832fa068304d901a0c136c068304dd01a0c12cc068304d301a0c182c162d02cb816180b2e1dfa02cb876180b2e1d7202cb875780b2e08b602cb847580b2e092202cb834480b2e0c3602cb874380b2e1d7e02cb81ec80b2e07b602cb839880b2e0c7202cb877280b2e0596034181a08126606b6049981ae8126606e2049984d981266126e0499815a81266058a0499833a812660d7a049984a281266076a09d081a0c23ac0683049101a0c116c06830eaf01a0c3ae406830ec301a0c3bf4068302c301a0c3a1c06830ebf01a0c0f64068303db01a0c1cc406830ee501a0c0b2c0683070d01a0c39cc0683063901a0c3acc06830e8301a0c11840683068901a0c186c06830341024cc251409330479024cc127c0933080d024cc0f3c09330477024cc0ed4093309d1024cc27140933072f024c4127e0c1a049f83098127e11d6049f82488127e08b6049f87578127e1d72049f87618127e1dfa049f81618127e1d0e049f875f8127e07b2049f81ed8127e0e62049f87728127e0596049f83868127e0c72049f81a08127e128e049f84ad8127e128a049f823c8127e1ce6049f87598127e1d06049f82308127e1272049f823b8127e076a049f853d8127e0e5e049f824c8127e13a2049f85678127e0cea049f84ac8127e04a60936824cc23ac0933070d024cc3afc0933048d024cc104409330a9b00f5c07ac09330033024cc218c092901eb82e9807ae11d601eb8340807ae0d0e01eb8342807ae16fa01eb8080807ae020e01eb8088807ae03f201eb8106807ae03d6049980608126619520499846c812660a8a0499826c8126609c6049985c381266008e0499843c8126604020b3880f5c124403d7048f00f5c242c03d7079d00f5c1e6403d7079500f5c1e4403d7078d00f5c110403d704a500f5c126403d704a700f5c12ac03d7049500f5c12a403d7049f00f5c331403d70b1100f5c34b403d708ad00f5c182c03d7011500f5c07ac0fef0afd03fb429ee13ba0a7b84e5829ee051a0bb4849cc186c12730689049cc1c2c12730685049cc184c127306bd049cc1ddc12730ea9049cc0d3412730f0d049cc096c13b90341831c80d060c360341834480d060e160341834380d060d0a0341830980d06058a0341815080d0617d60341835e80d06101a034183bb80d060cea034181a680d061e1a0341853d826c2059706390165c186c059706890165c1c2c0597060d0165c1a04059706790165c3b9c05970ef10165c0efc059702cb01a0c0a84068306bd01a0c30e4068306dd01a0c0d140683093901a0c26e406830341064bc0dbc192f0405064bc2774192f039b04e3424e6067e09398745824e606de0939820282712068b0345049cc0d1c137103bf81df824d207b700bd01edc02ec094903d9847580f661dea03d980608232205870efd0161c3ae405870eaf0161c116c058708eb0161c12440587060d0161c1a04058702c301ecc0dfc07b303db01ecc21c407b3037301ecc0de407b303d9049cc2324127306b1049cc1b141273075d049cc02ec127300b5049cc1cc412730945049cc361c127302c5049cc0efc127304f5049cc1ba409e503bf830b80efe0c1a03bf833980efe10ba09b28161c3bf40587048d0161c23ac05870ec30161c1eb405870eb90161c3abc05870e830161c116c058704610161c12440587071b0161c1a24058706870161c18c4058706170161c18ac0587060d0161c1a040587061b0161c3c5c05870f190161c201405870f1b0161c0efc058702590161c1b3405870b9d0161c2154058706790161c11f4058703d10161c0f0c058704630161c3c9405870f230161c2b34058706bd0161c1ff40587072f0161c249c05870e730161c0ce40587036f0161c11c4058702790161c259c05870cb10161c10ec058702c10161c0b0c1273064f049cc120c12730939064bc33ac192f04bf064bc131c192f04c1064bc12cc192f0c63064bc01ec192f02110691424e60ba609398475824e60f5a09398485824e60f3a093983cc824e60f2a093983c8824e60c360939849c8325e19f20c9786018325e09aa0c97826e8325e09ae0c97864b837be01020def81088348a19f305d3067cc23ac19f307ad067cc01d419f30101067cc069419f3020d067cc344419f3053d067cc14d419f30151073d424e60e360939830d824e60a6e0939829f824e619f2093980a8824e60102093982d282f120d9b02590366c18340d9b06810366c3c7c0d9b06790366c3aac0d9b06390366c0ec41d9503bf878d80efe1d7203bf834480efe0c3603bf847580efe092203bf822d80efe1d5e03bf876180efe1e2e03bf878c80efe100a03bf877e80efe091a03bf874180efe08c203bf834280efe0c2603bf830680efe0d0203bf879080efe1e4e03bf833c80efe173a03bf81e680efe077e06cd8366824e6083609398207824e6060e09398739824e60ba60939849c837be01760def8398837be07620def835e837be0eee0def81a683c3212730f11025441b360d0206cd847581b36092206cd830681b360cf206cd876181b360f5a06cd875781b3608b606cd823081b36121606cd83ce81b360f3206cd83ca81b360f2206cd83c681b360c2606cd84ee81b36166a06cd815e81b361dca06cd833381b360e6206cd849f81b36158e06cd849c81b36017606cd8366837be0eb20def8129837be117e0def8256837be09520def8660837be093e0def84be837be092a0def80cb837be02f60def801b837be087a0dee8793c3c841e4f0f1b0793c3ae41e4f06890793c186c1e4f08eb0793c12441e4f045b0793c3abc1e4d) (ReplayFast.packedGroup 4 0x55b08eb0156c1244055b045b0156c0b2c055b03d50156c127c055b0eb90156c0964055b02c30156c3bf4055b048d0156c3b0c055b07ad0156c3abc055b04610156c1a24055b06850156c18b4055b06130156c18ac055b061b0156c1c2c055b06bd0156c3b8c055b034d0156c0f14055b070d0156c0dd4055b0aa50156c1ddc055b0e970156c3c34055b036f0156c2a1c055b04710156c0ab409bf066b026fc277409bf0927026fc09e409bf0ebd026fc1bb409bf0edb026fc02dc09bf04c3026fc14b409bf0081062440ab604b202ad831680ab60c5602ad826f80ab613ba02ad849380ab604f202ad84b480ab60dda02ac826fc18c409bf062f026fc22bc09bf02bd026fc0fcc05e502ad834280ab60c6202ad831580ab60d0202ad84e580ab6131e02ad837380ab6134a02ad81568193a093f0689024fc1a04093f061b024fc19d4093f0c39024fc1d74093f0f1d024fc302c10c903d5875c80f56059603d5812c80f5608b603d5847580f56092203d5830680f560d0203d5835880f560d6a03d581ea8127e0542049f83bc8127e12fa049f876c8127e1dce049f833c8127e04a2049f824f8137e0cea0e10824fc3b0c093f0efd024fc1234093f0e83024fc3ae4093f03d5024fc0b2c093f0259024fc116c093f02a1024fc1de4093f0e73024fc174c093f0461024fc1a04093f08eb024fc1244093f06b1024fc1834093f06b5024fc3b64093f))
def a0 : List (Nat × Nat) := [(245,0x1f80f8078032018009e04e024c120080034019808203e01d80e006e031), (342,0xfd07202fc1700af054824c082031), (353,0x1e20bf05c024c082031), (357,0x17e0b80498240082031), (416,0x2f00fc07c03c019009c04c024c10001c), (418,0x3441920c505c02c01520a4), (479,0x7603301600ad0550290126090), (490,0x7382fc1700af054824c082031), (492,0x1e00e50498240082031), (493,0x1e00930480104062029), (588,0x17807e03e01e00c804f026012601e), (591,0x3f41cc0c505f82e01600af05682a4126091), (870,0xf107483901a00cf06282fc16c0b005782b4126091), (1180,0x10107603981c80d006783341900c005f82e816c0b005782b414c093)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcf011cc1c6c04730689011cc185c0473060d011cc186c04730541011cc3bd4047304f9011cc1f2c0473070b011cc3bdc0473025d011cc1ad404730679011cc1ff404730cf5011cc0ce40473036f011cc11c4047302390156c2ca4055b0a050156c0a24055b05390156c1134055b02950156c25d4055b01510156c261c055b04050156c1024055b0d630156c265c0f410239830d808e61d7202398344808e611d602398398808e6017a0239877a808e60e1602398756808e604b20239822d808e61d5e02398058808e609f20239877b808e60d0202398248808e60c1a0239812e808e60cf20239819c808e60d6a0239830b808e60d0e023983fe808e606de02398238808e60e360239867a808e6021a02398324808e61d86023984e6808e60986023981d9808e6055a0239811c80b2e0a7202cb849380b2e073202cb81c480b2e13ba02cb84d580b2e0daa0778811cc11c40473061b011cc3ae404730689011cc23ac04730ef5011cc1c2c04730681011cc1a1c04730685011cc2df404730bcf011cc1504047307cb011cc2cb404730787011cc32a404730dfb011cc3abc04730515011cc043404730649011cc3b0c047307ad011cc118404730081011cc0b2c047302390166c1e8c059b040b0166c1cbc059b09b50166c26ac059b04e30166c1144059b046b0166c38c4190502cb804080b2e11d602cb876180b2e0f5a02cb80a880b2e08e202cb830d80b2e1d7202cb834480b2e1dea02cb838580b2e195202cb85c380b2e11b202cb808680b2e1d0602cb822d80b2e08c202cb834080b2e0d0e02cb834280b2e16fa02cb85e780b2e059602cd815e80b36058a02cd873980b36136a02cd82e980b36090a02cd820580b36199a02cd85de83a12059700810165c191c059706450165c20f40597083f0165c13640597043b0165c176c059705a505e240ab6098602ad865480ab60f3602ad83cb80ab60f2602ad83c780ab60f1602ad835a80ab60c3602ad875c80ab60d1202ad847580ab61dea02ad838580ab6021a02ad832380ab60c8a02ad876180ab60f5a02ad822d80ab6091a02ad81f580ab6136a02ad816280ab6107a02ad841f80ab6169202ad826c80ab61c1e02ad821d80ab6084602ad82ed80ab60b4a02ad829c80ab602a20bc48086c23ac021b0ec30086c1eb4021b0eb90086c3abc021b045b0086c1184021b04910086c1a04021b06870086c1a14021b0b7d0086c2f3c021b071b0086c1a24021b06310086c185c021b060d0086c18bc021b061b0086c3bf4021b048d0086c0b0c021b02cb0086c0434055b07310156c02f4055b00b10156c3b04055b05150156c32a4055b08d90156c2cb4055b0ef50156c3ab4055b04f90156c0964055b0dfb0156c2e1c055b07870156c1c2c055b0ef70156c1ad4055b025d0156c19e4055b07fd0156c33d4055b03390156c0dbc055b04710156c1014055b0ccd0156c3be4055b0bbd0156c22bc055b03050156c0af4055b06670156c0bcc055b09750156c2cd4055b04870156c2ca4055b0e310156c2884055b04c30156c08741a09025d83868097604a2025d84bf8097612ce025d812681c62021b02cb0086c0b0c021b0efd0086c1234021b08eb0086c3b0c021b07ad0086c3ae4021b0eaf0086c3a0c021b045b0086c1184021b04910086c123c021b06810086c1a1c021b06850086c2df4021b06310086c185c021b06130086c18ac021b02ad0086c3a44021b0ec70086c18e4021b02450086c0924021b0e9d0086c1d04021b03750086c0944021b0ec50086c0b34021b03d50086c10f4021b03690086c095c021b025d0086c2784021b0aa30086c199c021b0df10086c3a84021b07530086c3844021b0ab50086c193c021b04550086c176c021b047d0086c0d7c021b04830086c29cc021b01010086c2b44021b03b50086c043409bf020d026fc251409bf0451026fc127c09bf0115026fc1f5c09bf04df0281c02b40a070a1b0281c2364102104df82828137e0a1204df80c48209a093f052d024fc02b40a0503d5812880f5606ea03d584b380f5607aa049f82028127e04f209e281eac18e407ab080b01eac094407ab037501eac0dbc07ab0ec901eac0d5407ab0667055a40b3606ea02cd834480b360d0a02cd830980b360c3602cd83bb80b3617d202cd835e80b3613be02cd84f080b36069a02cd820280b3604ae036e8156c0b2c055b02c30156c3bf4055b0ec30156c3ae4055b0eaf0156c116c055b08eb0156c1244055b06890156c1a14055b06130156c186c055b02590156c0f54055b02ad0166c0b34093f070b024fc1af4093f049f026fc1c3409bf0375026fc0d3409bf0777026fc0dbc09bf0405026fc271c09bf0927026fc0ea409bf09dd026fc27ec09bf02bd026fc3b9409bf0edf04d84127e07aa049f83448127e0c36049f81668127e0d7a049f823d8127e055a049f875c8127e0596049f812c8127e0586049f877e8127e091a049f84758127e1d86049f83d68127e1d5e049f87418127e08b6049f82308127e0922049f83068127e0d02049f833c8127e1dc6049f84328127e1dde049f82318127e1dca049f87548127e1d6a049f82268127e1ce6049f82288127e08f2049f81a48127e1d16049f82e98127e125a049f84e88127e0202049f84938127e021e049f80ef8127e1d1a049f83c98127e0f1e049f85af8127e0f16049f86928127e17b6049f801b83292059b02ad0166c0f54059b0eb90166c0b2c059b02590166c0b0c059b0efd0166c3b0c059b0eaf0166c116c059b08eb0166c1244059b06870166c1a14059b06170166c184c059b06b30166c1cec059b07410166c1b04059b06bf0166c1b14059b0ef50166c1ddc059b07fd0166c26e4059b09450166c02dc059b02c50166c0b34093f03c5024fc26cc093f025f024fc0dbc093f0405024fc3bcc093f0e8904e240f1609e603c58374813d2055b03d50156c0b2c055b02c30156c116c055b08eb0156c1244055b049f0156c0ab4078b073b01e2c1d04078b0ef501e2c02dc078b04f301e2c1ba409e9) (ReplayFast.packedGroup 3 0x9a30166c0834020102cb82e980b2e11d602cb83d680b2e0d0202cb834380b2e0d0a02cb85be80b2e110202cb816580b360a7e02cd83f180b3609ae02cd829e80b3603fe02cd85d380b36031602cd81188268a059708eb0165c1eb4059701510165c0b2c059b0d630166c01ec059b0081025940b2e11d602cb83d680b2e02a202cb826380b2e09ba02cb80c383212055b06c10156c1afc10a9026b812c809ae0e76026b878f809ae048e026b8502809ae04d60970811cc23ac04730731011cc02f404730eb9011cc3ab404730259011cc02c40473010d011cc192404730645011cc3b0c047307ad011cc3abc04730e83011cc116c04730461011cc124404730681011cc1a1c04730685011cc2df40473))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef70135c3aac04d706cd0135c1ad404d704770135c0ce404d7026b0165c3224059709770165c1ff4059709cd0165c123405970f250165c11f4059703d10165c0dbc059704150165c3394059703050165c2b34059704710165c39cc059705d30165c0b2c059b05350166c14c4059b05370166c1354059b04bf0166c07fc059b00750166c0624059b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2590135c043404d70ec30135c3abc04d70e830135c116c04d704610135c124404d706890135c1a1c04d706170135c183404d706810135c186c04d7025d0135c0ab404d7) (ReplayFast.packedGroup 0 0x135c3ae404d702390135c0f4c04d708eb0135c1cc404d700bd0135c3ab404d7))))))
def a1 : List (Nat × Nat) := [(134,0xbf05c024c082031), (284,0x7802fc15e0a80498244082031), (302,0x1c506803341600ad054024c12208e), (309,0x5f82bc15a0a80498244082031), (342,0x3c41ca0d0067831415e0ad), (482,0x38a0cc06402b012602c), (591,0x3c01900ae0498120082031)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b384db80ece090a03b3854480ece069603b381a380ece0e5e03b3820580ece171a03b3844580ece076603d5825280f56095203d5825080f56198a03d5825180f5602a603d580c7821220767071b01d9c186c076700c101d9c150c07670cf501d9c138c0767053901d9c05540767018f042440ab60c3602ad834480ab607b202ad838580ab61d7e02ad875980ab611d602ad83d680ab608b602ad834080ab60d0e02ad834280ab616fa02ad85e780ab60e3602ad830b80ab60c1a02ad835e80ab614fe02ad861c80ab6056a02ad874d80ab60db602ad841f80ab61ce602ad842e80ab6055a03b3877580ece018203b382a180ece19ea03b382a280ece10960ccc8156c1cbc055b099f0156c0e64055b09bf0527400ce11d600338386800ce0c360033875c800ce0d120033805a800ce07b200338385800ce021a0033805d800ce0cbe00338758800ce1d7e00338757800ce1d6600338330800ce1d8600338741800ce08b600338230800ce0d0200338343800ce0d0a003385be800ce091a00338166800ce07620033835e800ce18720033823d800ce1d36003384e2800ce1ce600338397800ce055a003382e9800ce01820033801980ece020203b3865480ece11b203b382a180ece09c603b3808780ece170e03b3843c80ece006e03b380f48345a055b010d0156c02ec055b065f0156c02d4055b0eb10156c242c055b079d0156c1e64055b07950156c1e44055b078d0156c0ab40767006b066240ec6054203b1819c80ec6076e09b48166c100c151102ad830d80ab6195602ad83c580ab60f1e02ad83c980ab60f2e02ad83cd80ab617be02ad847580ab6094202ad844080ab60d1202ad825380ab60f6a02ad808680ab6017602ad833080ab6095202ad805a80ab6094a02ad81ec80ab61d7e02ad875780ab61d6602ad876180ab61d0602ad823080ab61e4602ad849e80ab6095602ad862a80ab60d6a02ad830580ab6020202ad86b680ab603f208f6805ac0434016b00bb005ac1984016b065f005ac1914016b0ec3005ac3ae4016b0eaf005ac3a0c016b045b005ac1184016b08eb005ac1244016b090b005ac1e74016b0799005ac1e54016b0791005ac1e34016b0617005ac1834016b03d3005ac0ab4016b0f09005ac227c016b02cd005ac1c34016b073b005ac0de4016b03bb005ac24c4016b0e27005ac25dc016b03d1005ac223c016b0ea5005ac3a5c016b089d005ac0404016b0107005ac02d40763049b01d8c3304076304a101d8c12ac076305a50686402d6016a03b1825a80ec609fa03b1868f813d2059b08eb0166c116c059b0eaf0166c3ae4059b0ec30166c0434059b00bb0166c0ab4059b03d30166c197c059b06470166c1244059b06890166c184c059b060d0166c1a04059b061b0166c256c059b02cd01d8c0da407630e2701d8c19e4076303b101d9c0f04076703d701d9c1af4076702a104db40ec60d0203b1847580ec6092203b1830680ec608b603b1875c80ec607a603b1875780ec61d8603b1808680ec6017603b1815680ec6059a03b181b480ec60cf203b1871380ec60cc203b1878480ec6113e03b1832f80ec61d0603b1823080ec60d1203b1834280ec60c2603b1830d80ec612ee03b1840080ec608f203b1878580ec60eee03b1835e80ec6110603b1824d80ec6096a03b1827980ec608f603b181a680ec61e1a03b1801980ec602f603b1800480ec61e0e03b184c480ec61ace03b180f980ec60b720a0a81b4c1b0406d306bf04bb40b3611d602cd824880b360c1a02cd834080b3610e202cd81b980b36119202cd805a80f12055b06610156c197c055b06470156c1914055b04910156c184c055b060d0156c1a04055b02390156c256c055b026b0156c21c4055b06c10156c1afc055b09350156c0b14136d026b81e9809ae0d12026b8306809ae0d02026b830d809ae055a026b8713809ae0cf2026b85ce809ae079a026b85d2809ae0762026b8155824e2047303d3011cc124404730689011cc1a1c04730617011cc186c0473070d011cc1cec04730379011cc0b3404730e27011cc0f2c047303c3011cc3c94047306bd011cc1ff40473025b011cc1dcc0473033901b7402ee021a00bb8323802ee0c8a00bb8475802ee1d8600bb83d6802ee1d7200bb8757802ee1d0600bb822d802ee08c200bb8248802ee121600bb8344802ee0d0e00bb830b802ee0c1a00bb8340802ee0c3600bb8398802ee016200bb805d808e60472026b824d809ae07b6026b8464809ae1956026b8253809ae07a6026b8438809ae0f16026b83da809ae0f1e026b83c9809ae0f2e026b83cd809ae17be026b813580da608c60369838680da617ba0369816680da607960369877d80da607860369825580da61e460369862a80da619120369835e80da60ffa0369873980da6091a0369879280da606720369839780da604b6036981b780da6095a0369823880da60ee60369813c80da607360369861080da60cc60369846980da6113a01008166c2154059b09350166c0b1c1e3d026b8306809ae1d72026b8340809ae0e62026b811c809ae07b6026b8475809ae0922026b805d809ae1192026b8438809ae07a6026b8757809ae117e026b8058809ae0936026b8086809ae0c92026b8323809ae0c8a026b8741809ae08b6026b8230809ae0d0e026b833c809ae173a026b81e6809ae17d6026b8590809ae1006026b849b809ae177e026b822a809ae058e026b815a809ae091a026b849f809ae06c2026b81ab809ae1ce6026b8365809ae0ba6026b81b7809ae080a026b8769809ae14f2099c811cc1cc4047300b1011cc02f404730eb9011cc3abc0473045b011cc23ac04730491011cc096404730ead011cc08e404d703d30135c09ac059b02cb0166c0f14059b07410166c0934059b0b210166c3c0412ed024d81b18093613f6024d84bf80936049a07188165c0f4c059702590165c1244059706890165c184c0597060d0165c1a040597061b0165c1c340597073b0165c3bfc05970c890165c25dc059703d10165c38ec1275) (ReplayFast.packedGroup 4 0x7ae0c3601eb875c807ae0d1201eb805a807ae07b201eb8385807ae021a01eb8323807ae0c1a01eb8309807ae017601eb832f807ae006601eb84ad807ae08b601eb8322807ae1d7e01eb8340807ae11d601eb8248807ae0cf201eb85f5807ae058a01eb84db807ae056a01eb835e807ae0d9601eb8156807ae058e01eb81a3807ae06de01eb823c807ae08ee01eb865c807ae1ce601eb8757807ae1d6601eb8330807ae0c9201eb8761807ae1d0601eb8230807ae0e5e01eb8202807ae073201eb8204807ae111601eb84df807ae116201eb840e807aa068f035b01a3c0d74126d02ad81ab80ab606aa09368019c186c00670eb90019c1a24006700b50019c0f640067070b0019c3afc0067010d0019c02ec006706610019c191c006706450019c3abc0067045b0019c23ac006704910019c1a1c006706850019c185c0067070d0019c00cc055b09350156c0b1c055b02b50156c0b14055b06bd0156c1ff4055b03390156c0edc055b03b10156c26dc055b0a890156c0d1c055b040b01b7400ce11d600338386800ce0c360033875c800ce0d120033805a800ce07b200338385800ce021a0033805d800ce0cbe00338758800ce1d5e00338759800ce0cc200338323800ce0c8a00338761800ce0f5a0033822d800ce092200338485800ce0f3a003383cc800ce0f2a003383c8800ce0f1a00338342800ce006602ad815680ece054203b381db80ece0762))
def a2 : List (Nat × Nat) := [(25,0x32417e0af0498240082031), (90,0x3c417e0af0498240082031), (93,0x17e0af054024c082031), (245,0x3fc17e0af0498240082031), (284,0x7141f00f106783241800bf05e02d81600af05682a4148093), (294,0x1da0d0066832018a0b0054024c12208e), (309,0x1e20d0067832018a0c005f82e416c0b005782b4152093), (342,0x3341960c505e02c015a0a4), (357,0xe283c41a00cf06482d81600af05602a0126091), (358,0x2020f807b835817e0b6), (419,0x34419a0c505e02c015a0a4), (436,0x1e20ee072834018a0b0), (472,0x3d81dc0e7067832415e0a9)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb581cc802d6133e00b58208802d60836093c8019c0434006706470019c191400670ec30019c3ae400670eaf0019c3a0c0067045b0019c1184006708eb0019c12440067048f0019c1c6c006706890019c185c006704410019c1834006706810019c186c006704590019c02ec006704530019c197c006706610019c00cc016b043f005ac0964016b00b50061c1c340187073b0061c0dec018702490061c3bbc0187070b0061c25fc0187044d0061c0954018709330061c115c018702390061c097c018709350061c25f40187047d0061c1144018702a10061c1af401870c390061c3a6c01870e730061c174c018700c30106c2b2c041b05450106c0404041b05430106c33d4041b04c30106c27e4041b05150106c1504041b01f90106c083404f30119013cc2c1c04f30c5b03fa4030e0ba600c384758030e092200c382478030e018602798080809e6020e02798087809e6041a0279813c80af609d602bd82a380af60a3202bd82a480af60a6602bd826280af609b602bd869280af6023202bd808d80af6160e02bd868a8216a04f3020d013cc3bb404f3050f013cc146c04f304cf013cc062c1ca1025f83448097e0c36025f815a8097e058a025f835e8097e076e09b6805ac00cc016b00bb005ac0434016b0647005ac1914016b0eb9005ac116c016b08eb005ac1244016b060d005ac1a04016b00b5012fc19e404bf06c1012fc1afc04bf0279012fc3ab404bf00b7012fc0f1404bf0935012fc2ad404bf02c5012fc097c136d02798475809e6092202798340809e60c1a0279805a809e60cf20279835f809e60d820279805d809e61d720279822d809e6055e0279844c809e6016e0279813c80af6078a02bd854e839ca055f03d304bb409e60ba602798475809e6021a0279805d809e60cc20279805a809e604d60279832f809e603d60279830b809e60d0e02798340809e6092202798306809e60cf202798359809e60ffa02798342809e60c2602798358809e60eee0279835f809e60d820279875c809e600660279812c809e60c8e02798322809e61d86027983d6809e61d5e0279822d809e608c202798061809e6016e027981e2809e6126a02798561809e6156a02798162809e605920279821d809e6136e027981b7809e6086e02798238809e604f202af829580abe0a1a02af826980abe02a602af842080abe00ea02af82d280abe165e02af85e280abe124e0e78813cc23ac04f306e9013cc05ec04f301b1013cc135404f3007506b3409ae0a5e026b8374814ca03d704bd00f5c1ba4097d00b5875c802d6006600b5812c802d6021a00b5805d802d60cc200b5832f802d60c8a00b58475802d61d8600b583d6802d61d5e00b58741802d608b600b58230802d6092200b58344802d60c3600b583a0802d606ea00b58385802d6016a01eb8084807ae0d7a01eb8150807ae03d6026b83bc809ae12fa026b8739809ae1db2026b822a809ae0ba6026b8128809ae12fe026b84b3809ae1c22026b855a809ae086e026b8226809ae1596026b81af809ae0202026b8396809ae020a026b8088809ae03f2026b8112809ae0682026b8135809e6019a02798023809e6093202798397809e6124e02798766809e61d9e027982a5809e6099202798587814fa04d705b10135c16ac04d704b90135c143404d705150135c2c5c0a3101eb8344807ae0c3601eb835e807ae054201eb8385807ae04b201eb8135807ae19e60ed88084c1a14021306130084c1ad40213034d0084c1ddc06dd00b5830d802d61d7200b58344802d611d600b583a0802d60e1600b58019802d606ea00b5812c802d6021a00b5805d802d60cc200b58761802d61d5e00b5822d802d6092200b5805a804261c4e01098084807ae0ee601eb813c807ae07a201eb84b4807ae055e09768084c1014021302590084c1a1c021306850084c25d4021309dd0084c0ea402130cf30084c0aa412d100b5875c802d611d600b58761802d60f5a00b581b3802d608e200b5830d802d60d1200b583a0802d60e1600b58019802d606ea00b5812c802d6021a00b5805d802d60cbe00b58323802d608b600b58230802d6092200b5805a80426060e01098397804260816010982028042607320109876b804261ce6010982e980426021201eb8128807ae1d9601eb84bf807ae054201eb8157826d202130ee1075e402d608e200b5830d802d61d7200b58344802d611d600b583a0802d60e1600b58019802d606ea00b5812c802d6021a00b5805d802d60cc200b5832f802d60c9200b58322802d61d8600b58757802d608b600b58230802d6092200b58340802d60d0e00b58342802d616fa00b585e7802d60e9e00b5805a80426021201eb8182807ae124e01eb813c807ae1ce601eb84fd807ae12ce01eb840e807ae04a201eb81b0807ae1d7a01eb84e0807ae1db601eb805b807ae0a2a01eb82a1807ae0a8a01eb8666807ae1a56052c8084c0434021300bb0084c19840213074f0084c00cc0213065f0084c1914021308eb0084c3b0c021307ad0084c3ae402130eaf0084c3a0c021304610084c1a1c021306850084c18c40213062f0084c25d402130b350084c277402130a8b0084c22bc021302bd0084c32e4021307530084c0bcc02130e970084c121c021301010084c04140213010900f5c089403d70edd00f5c02dc03d704b500f5c312c03d704fb00f5c05ec09e500b5812c802d60cc200b584e5802d6124e00b581d4802d613ba00b584b4802d6055207788019c0434006700bb0019c19840067065f0019c1924006706470019c191400670ec30019c3ae400670eaf0019c3a0c0067045b0019c1184006708eb0019c1244006706890019c1a1c006706130019c1834006706810019c186c006700b50019c3afc006703d90019c1c2c0067003300f5c256c03d7067900f5c32e403d70beb00f5c115403d702c700f5c0ad403d702c500f5c1af403d709b700f5c1b2c03d702ad00f5c0d1c03d7036f00f5c07ac06ab074f01aac3b5406ab09dd01aac29e406ab039b01aac272c1161) (ReplayFast.packedGroup 3 0xc3823b8030e067200c385608030e0f3600c384408030e055200c385ef8030e1bc200c384738030e12e200c3847d8030e193600c383da8030e132a00c3846b8030e122200c3820d8030e0bba00c383058030e167600c380e38030e1ca600c385c08030e04620c92805dc1c3401770491005dc1b0401770647005dc1a240177061b005dc0dec01770249005dc02d4017709b7005dc0cfc017703b7005dc1af4017706d9005dc3a6c017706dd005dc277c017709e1005dc095c0177027f01b7402d6049200b581bd802d60cc200b5832f802d60d0a00b58309802d60d0200b58540802d6055600b5836b802d60daa00b5835a802d60da200b584b8802d6132a00b58493802d613c600b584f0802d605f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8019802ee021a00bb8761802ee0f5a00bb875c802ee1d5e00bb822d802ee08c200bb8485802ee0d1200bb8342802ee088200bb8340802ee0c3600bb832f802ee0cc200bb805d8030e1d0e00c3846e8030e100a00c387138030e06f200c381dd8030e079600c381e18030e0f2600c382468030e059a00c3835e8030e0f2e00c3870f8030e17ba) (ReplayFast.packedGroup 0 0xbb8231802ee11d600bb8248802ee0d82))))
def a3 : List (Nat × Nat) := [(25,0xbf057824c082031), (90,0x1da0e406783301920c005f82e416c0ae054829c126091), (93,0x76832417e0ad054824c082031), (132,0xee07583781a00cf066832012608e), (245,0x38a0cc0640260126018), (309,0x38a0f80660320126078), (343,0x3c41d80e8068033c1600af)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7670049c11bc012700fb0049c03d4012700fd0049c15ec012705d30049c21d401270ba90049c23ec0127048b0049c123c012704610049c2554012709a10049c10640127041f0049c104c012708130049c1214012707bb0049c2fbc012707a10049c385c0127060b0049c024c012f0465004bc37a4012f0afb004bc05d4012f01fb051c4024e0472009383cc8024e0f3a0093843a8024e1752009383d08024e0c16009385f78024e10f6009382488024e0d1e009382378024e01f60093807a8024e01fa009382478024e1aee009384c18024e0232009386be8024e18d6009382368024e042a0093852e82e62009b00d30026c033c009b00d10026c1584009b089b0026c08e4009b07990026c1e74009b08530026c02ec009b087b0026c1244009b068f0026c1d9c009b046f0026c03ec009b00f90026c03d4009b00fd0026c15ec009b05d30026c21d4009b0ba90026c2d3c009b0c170026c3864009b04610026c1a94009b068b0026c0134012708ab0049c024c012f0d77004bc1ba4012f0575004bc247c012f073b004bc1af4012f0d6d004bc3534012f03ed004bc1eec012f07a1004bc260c012f0985004bc182c012f041f004bc0a1c012f0387004bc321c012f0b1f004bc37cc012f0b6f004bc119c012f0df9004bc07041b05009382438024e0f32009383ce8024e10a6009382488024e0d1e009383b38024e08de0093843a8024e1752009385a78024e11f60093860b8024e1c32009382458024e091e009382328024e0e82009386e98024e1bd20093835e8024e1ada009383dd8024e07da009380d68024e0f42009385a38024e04260093810a8024e038e009384568024e0246009382428024e0c06009386ae8024e102609568026c1e64009b079d0026c214c009b04910026c1a3c009b06a50026c1a2c009b04870026c11bc009b08750026c2d3c009b0c170026c3864009b048f0026c0ffc009b06df0026c29dc009b03fd0026c024c009b05770026c37a4009b07410026c2b6c009b03970026c044c009b076d0026c1d94009b07d90026c2fbc009b05550026c2e0c009b0b6f0026c37e4009b07c70026c0634009b0c110026c0134012f012f05764024e08fe009383ce8024e18260093860a8024e10ea009385a78024e16f6009383c58024e0fce009383c38024e0f9a0093860b8024e10a6009382488024e091e009383748024e02320093808d8024e0aea009385c18024e0e76009383b68024e0eca009383ec8024e16de009386fc8024e0f8e009380a98024e0252009380db8024e0de20093857a8024e039e009380f08024e03ca0093804b8024e0126025f85148097e1822025f842c8097e0ae2025f821d8097e17de025f84918097e1c3a025f85b38097e175608be811cc366c04730795011cc1fac020b00cf0082c034416f1010183058040602ea0c7e806ac1e7401ab0b6f006ac309c01ab0db505f7402ee1b2200bb806a802ee16e60d8a805ac182c016b0175041b402b6015a00b58019802d6021a00b58761802d61d7200b58757802d61d0600b5822d802d608c200b58475802d60d1200b5830d802d60e1a00b583a0802d606e600b58402802d612c200b58401802d612ee00b58246802d608f200b5805a802ee1d4600bb8789802ee018600bb83c9802ee0e6200bb83cb802ee0cbe00bb8400802ee0f3600bb835e802ee17be00bb823d802ee11f600bb8051802ee122200bb8207802ee084e00bb855283a6201470e930051c23ac0147090b0051c119401470f130051c1e4c01470bdd0051c3a540147017b0051c3a8c0147070d0051c17740147060b0051c071c01470f050051c350c014701f90051c028c017704f7005dc040401770927005dc2a2c0ea500b58056802d608b600b5875c802d60d1200b5830d802d611d600b583a0802d6100a00b581b9802d612c200b58246802d608ca00b58019802d6021a00b58323802d60c8a00b58761802d60f5a00b58757802d61d0600b58230802d6121600b5849b802d604a200b58129802d61d6e00b5846e802d60e6200b583c9802d60cbe00b585d2802d60f2e00b5870f802d617ba00b5844e802d61ce600b584ef802d60f3600b582e9802d6083600b58207802d617be00b58080802d6166e00b5847d802d6034a00b58717802d61cde00b586ed82442015b00330056c23ac015b04910056c1834015b06810056c1b04015b00b50056c19e4015b00ad005dc1cc401770ec1005dc0f34018500ad8317802b6021a00ad8475802b6092200ad8340802b60d8200ad8306802b6016a00ad833c802b606be00ad81b1802b60ee200ad8019802b61d8600ad875c802b61d0600ad822d802b608c200ad832f802b60cc200ad805d802b6079a00ad81e7802b61d0e00ad824f802b61d4200ad8565802b60bb600ad8106802b6047200ad8080802b603f200ad812a802b6020a00ad80bd802b6098600ad8056812da04ab0545012ac02b40a1102398475808e6092202398226808e60ea60239812b827ea020b05db0082c23ac020b048f0082c071c020b0cfb0082c049c020b04c30082c01d4020b0aab0082c04140201020d82a180836015a050680e3c182c145900bb8086802ee0cc200bb8475802ee092200bb8340802ee0d8200bb8306802ee016a00bb833c802ee06b600bb8019802ee1d8600bb875c802ee1d5e00bb822d802ee0d1200bb830d802ee1d2200bb8751802ee100a00bb86ad802ee078200bb81e4802ee1e2a00bb81eb802ee191a00bb84938278a016b08eb005ac1244016b06c1005ac00cc016b010d005ac191c016b0ec3005ac3ae4016b0eaf005ac116c016b070d005ac02ec016b0e91005ac3a8c016b00c3005ac1cc4016b03bb005ac0924016b00b504db4030e014e00c38058813b2017708eb005dc1244017706c1005dc00cc0177010d005dc3ae401770eaf005dc116c01770689005dc1a1401770613005dc183401770681005dc186c017700bb0061c1cc401870a850061c3b0401870efb0061c0f0c01870c890061c1af401870ac10061c0fac0599) (ReplayFast.packedGroup 3 0x60b03dd4048e0ce2012384cc8048e0906012383738048e0f76012380d58048e1456012380fe820a2012f047f004bc1e64012f079d004bc214c012f0491004bc1a3c012f0767004bc11bc012f0875004bc2ea4012f0b4f004bc305c012f0e19004bc123c012f0465004bc1d04012f0359004bc37a4012f076d004bc1d94012f0113004bc2dbc012f0df9004bc025c02470bef0091c035402470c3b0091c1e84024708390091c104c024701e50091c254c02470c250091c1b3c1ad90097820f8025e17f6009781498025e12a60097834b8258a0127004d0049c034c012700cf0049c0344012705610049c226c012702390049c1e640127079d0049c214c012700bb0049c21ec012704910049c1a3c0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d805d801361136004d82488013608c2004d8237801360d1e004d83b380136009a009380498063608fe018d804b806361aee018d8374806360aea018d839d806360eda018d83b28063616de018d86fc8063602a6018d8097806360826018d84a980636090a018d83678063613b6018d86b6806360db201228097c1e84025f0dd90097c3624025f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d807a8013601fa004d806980136019e004d8068801360ac2004d811c801360f32004d83ce8013610ea004d85d480136169e004d860b8013610a6004d843d801361c32) (ReplayFast.packedGroup 0 0x4d807d8013601f2))))))
def a4 : List (Nat × Nat) := [(38,0x6e83041740b6057010407e03b), (75,0xcbe1c507f83e81de0dd066830417c09f0490200060020), (81,0xf806783341800b605702b013009304001f40d406802080f8070031), (86,0x1e20cd05f824c082031), (90,0x10007d03c81d80c205e02e0124070020), (93,0x1fc0ba05b02b808203f), (97,0x15c0ac0498104062029), (106,0x1a241e00e006702000fa06e02a0124060020), (128,0x10007d03d01e40c205c0280124078020), (130,0xc6c0b6057010407e03b), (145,0xed610007e83e81d80c104001d80e206e0338134070030), (151,0x76b07e03c018209203881b80b80500268104060020), (227,0x5e010007d03c81a00b0038), (262,0x3e01e00ae04981e0082031), (284,0xcbc0ba05b02b808203f), (298,0x3f01e00ae04981f0082031)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc10163c02f4058f09d10163c15c4058f08bf0163c15ac058f06750163c09441c21027f822d809fe10a6027f843a809fe169e027f83b6809fe1146027f81d3809fe041e027f813c809fe17de027f820a809fe1876027f86fc809fe016e027f8060809fe0ae2027f845f809fe06ea027f8128809fe1ba2027f84bf809fe0512027f8141809fe086e027f82a7809fe0aaa027f8530809fe02ee027f80cd82aaa03f3085300fcc21d403f30b4f00fcc1db403f30ba900fcc305c03f301f9013fc1eec04ff020f013fc2fbc04ff0279013fc105404ff040d013fc37e404ff07a1013fc20941b69027984aa809e612ae027986a3809e607ba06bc8107c1db4041f04170107c3174041f09550107c0f74041f0d47035e407e610ea01f985d4807e6182e01f98429807e60b9601f9807f807e6034a01f980ef807e603f2020f8107809e60f4202798305809e615f602798242809e612ae02798131809e617de0279820d809e61bf2027980ac8377a04c70c3b0131c055c04c70175051e4083e10ea020f85a78083e10a6020f81558083e081e020f82088083e1bf2020f815482fba009b089b0026c08e4009b07990026c1e74009b0c130026c3054009b08750026c2d3c009b00cf0026c0344009b0b7b0026c1e2c009b07e70026c1e1c009b07cd0026c034c009b05610026c2ea4009b08530026c21ec009b0e190026c02ec009b04910026c123c009b04610026c03f4009b00f50026c03e4009b00fb0026c0134041f020f0131c119404c7070d0131c2c6c04c707410131c0cc404c70de90131c1d9c04c701130131c098c04f30279013fc09fc058f0bef0163c0aac058f076d0163c2dbc058f02c50163c1d94058f07bb0163c0aa41bf102c5832e80b16124a02bd837380af607da02bd820380af60d7a02bd8363826a2055301670154c06c405530175015440aae04be09548154c305c055308750154c209405530c3b0154c2854055301e5051e409fe0ce2027f8247809fe0922027f808b809fe0e82027f858d809fe0f3a027f843a809fe1752027f860b809fe10a6027f8149809fe0efa027f8450809fe13b2027f85b7809fe1bf2027f8233809fe0702027f81ad809fe104a027f845f809fe18a2027f84e0809fe189e027f8373809fe039e027f83dd809fe03620a14813cc158404f30263013cc1e7404f30853013cc1d9c04f30875013cc2ea404f30c17013cc1e8404f30279013fc2fbc04ff0293013fc1df404ff091d013fc228404ff09d9013fc2dbc04ff046b013fc37e404ff0dd9013fc119c04ff0ddf013fc1eec04ff01fd067d409e60f3a0279843a809e61752027983d0809e60ac202798131809e60fa602798429809e60ece027985bd809e60f16027982bd809e60ba6027985a7809e611f60279860b809e609160279813c809fe0f92027f86ff809fe0eca027f83dd809fe12aa027f84ab809fe02ea027f8305809fe090e027f8242809fe1492027f810a809fe168e027f8684809fe0312027f85b1809fe1706027f82aa809fe17ea027f8357809fe14fe027f83c1809fe0dde027f84a5809fe0c3e0e02813cc1e7404f30875013cc2ea404f307a1013cc2d3c04f30853013cc120404f30167013cc36dc04f307bb013cc06c404f30175013cc182c04f30cfb013cc31f404f301fb013cc30ec04f30c75013cc2dbc04f30c8702aa4098e0af6026383ce8098e10ea026385d48098e169e0263847d8098e10a6026382458098e08320263820f8098e0826026384098098e0f76026385f78098e0f42026380b38098e0362026380ba8098e0c160263867d8098e18fa026380fd8098e18760263863a8098e16de0263864381552041f004d0107c03ec041f00f90107c03d4041f00fd0107c034c041f00cf0107c0344041f05610107c15ec041f05d30107c08e4041f07990107c1e74041f08750107c2ea4041f0b4f0107c23ec041f0c170107c214c041f087b0107c3864041f00bb0107c122c041f089b0107c1244041f048f0107c1184041f0d770107c1ba4041f05750107c247c041f073b0107c0cbc041f07670107c083c04c703250131c106404c7041f0131c104c04c708130131c1eec04c70bef0131c1e8404c70dbb0131c370404c701bd0131c061404c7047f0131c209404c70c870131c228c04c70dc50131c394404c705550131c323c04c708bf0131c082404c70d1f02a74083e0ac2020f83cc8083e0f3a020f84298083e091e020f82488083e0dd2020f82ba8083e065e020f83b38083e0e76020f848f8083e0232020f843a8083e1752020f85a78083e182e020f870c8083e0126020f82438083e0306020f85f78083e04c6020f86fc8083e031a020f870b8083e08fe020f84128083e1a9a020f812f8083e16de020f83dd8083e0f42020f86438083e1b8a020f80de8083e19ee020f80c28083e14ce020f83058083e0aaa020f845f8083e041e0279810a809e614ba0279800c809e61732027982fb828a204c704870131c158404c708530131c1d9c04c70b7b0131c1e2c04c708750131c2ea404c70b4f0131c37fc04c707650131c1eec04c709570131c121404c7025f0131c1e8404c701850131c2d1c04c702150131c338404c7046b0131c05e404c7016d0131c2fc404c7054f0131c2d6404c7065b0131c098c04f308bd04b54097e07da025f81f78097e0d7a025f845581a2a031b049100c6c123c031b011900c6c1e64031b079d00c6c1f4c031b0e1900c6c21d4031b07d900c6c2ea4031b0b4f00c6c305c031b085300c6c385c031b0dbb00c6c1e84031b03ed00c6c0fbc031b06bd00c6c1f1c031b068b00c6c2d8c031b01b700c6c22ac031b017d00c6c284c031b076d00c6c0794031b0c1105b74060e05260183848e8060e068609d88049c1e74012708750049c2ea401270b4f0049c305c012708530049c254c012709550049c1214012706cf0049c11fc0127076d0049c1d94012709db0049c35b401270b6f0049c37e4012706d90049c054c012701230049c1e8401270dd90049c04bc01270a7f0049c060c1705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf38079806b604fe01ad83dd806b6035a02c784aa80b1e12ae02c7815580b1e090e02c7824280b1e0f4202c7830580b1e15f602c780fd80b1e042a02c7813180b1e168e02c785f780b1e08de02c781b880b1e0efa02c784eb80b1e051a02c7834b8264a035b087500d6c2d3c035b085300d6c06b4058f041b0163c37e4058f00b70163c0304058f00bd0163c15c4058f08bf0163c301c0ad501ad843a806b6175201ad83dd806b608b601ad8429806b6169e01ad83b6806b611f601ad860b806b617de01ad80ba806b604c601ad80fd806b6042201ad8163806b60f9201ad8207806b610e201ad83d0806b6038e01ad823c806b6035a02c984bb80b26184602c9823e82c12058f04810163c02dc058f) (ReplayFast.packedGroup 2 0xf3805d803ce01a600f38067803ce01a200f382b0803ce10f600f38026803ce0f6200f381d3803ce0f5a00f382e9803ce047200f383cc803ce0f3a00f3843a803ce175200f385a7803ce10a600f3870c803ce113600f38248803ce091e00f38230803ce08c600f38374803ce022600f382bb803ce163600f383a0803ce066200f383b6803ce03f2))))
def a5 : List (Nat × Nat) := [(38,0x3041740b6057010407e03b), (73,0x1a242000ff07d03901bc0c105f02d815c09204001900a804d02080e0060020), (121,0xba05b02b810004902080fc076020), (193,0x10007f83841bc0dc064831418209f), (198,0xcbe1c507f83ec1c80de06a033017c0ba04902000e206e0308134060020), (252,0x1ac41fe0e406f035019e0c005f02e8124080032015009e04902080f0060020), (263,0x3fc1f20f207203841bc0d406782f8144092), (303,0x7f83f41f60f207703901bc0d405f02e8144092), (305,0x6b10b002000f206102a013c092020), (316,0x4001fe0f907903b81c80de06a02f8144092), (340,0x1ac410007903881900c20540278124060020), (341,0x8003fc1fa0f207703901bc0d405f02e8144092), (350,0x2000ff07e83ec1f20f207783901700a2), (354,0x2000ff07e83e41e40ef07203701820a2)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20381bb8080e0f5a020386fc8080e06de020384128080e0de2020383ff8080e013a02038060812c2040304870100c11840403087b0100c123c040304910100c3864040307990100c1e74040306e90100c2dc40403091f0100c1cec040308750100c2ea4040307bb0100c03440403060b0100c1774040304890100c214c04030b4f0100c1db4040301190100c305c040306830100c22ac04030b830100c0cdc04030a770100c35b4040305e90100c11ec040306e10100c080404070bef0101c107c0407041b0101c1eb404070df90101c0704040701530101c06f40407081b06404080610f602018247808060bba020183cc808060f3a0201843a808061752020183dd80806035a0201810880806042602018244808060dd2020185b8808060e760201848f80806182e020182398080601e602018240808061c2e020180de808061036020184e88080601f206f68079c177401e708530079c21d401e70b4f0079c1db401e704910079c123c01e701190079c23ec01e70c170079c122c01e707c90079c204c01e708710079c1eb401e7036f0079c295401e702c90079c1ffc01e708a30079c020c198900d182ee80346091200d182e58034610a600d1843a80346169e00d183b680346023200d182328034611f600d1860b8034612aa00d184ab80346090e00d1824280346035a00d1810a8034619c200d184568034608d600d1823c8034604fe00d185f78034602da00d185ac803460d0600d184558034614ee00d186b6803460db600d180d5803460f9200d18438825e2019f02390067c1e64019f079d0067c21d4019f0ba90067c2d3c019f08530067c02ec019f089b0067c21ec019f04910067c123c019f04610067c1234019f02010067c35dc019f06e90067c2dc4019f073b0067c0cbc019f076d0067c0aac019f02790067c1e84019f023b03dd40326047200c983cc803260f3a00c9843a80326175200c985a78032610a600c9805d80326113600c9843d80326092200c982478032608c200c980678032601a600c98068803260ac200c98026803260f6200c981d38032601e600c980648080e091a020381008080e1aee020383748080e0aea0203839d8080e065e020383b68080e05560203813c8080e0f420203811d81eea0403048d0100c12440403048f0100c1d04040303310100c1db4040302ab0100c09e4040307a10100c08ec0f7500f3805d803ce01a600f38067803ce01a200f382b0803ce10f600f38026803ce0f6200f381d3803ce047200f383cc803ce0f3a00f3843a803ce169e00f38429803ce113600f38248803ce091e00f38230803ce089a00f38079808061ade02018374808060aee0201858d8080606620201845180806117202018647808060aaa0201803a8153a01e7044d0079c158401e704910079c123c01e7091f0079c0cbc01e708a30079c22e401e70c8f0079c155401e7007502a740326017600c9806980326019e00c98068803260ac200c9843d80326009a00c983d880326074e00c983d6803260ba600c9811c803260f3200c983ce8032610ea00c985d480326169e00c9860b8032610a600c9870c80326113600c9824880326091e00c982308032601e600c982ba803261bd200c9838680326123e00c9839d80326065e00c9808c80326114600c983ec803260eda00c9816380326040200c983d080326081a00c9812f80326081e00c98208803260f7600c984d0803261bf200c985f7803260b9600c9870b80326104a00c9861d8032601920203810180bee16b202fb853f80bee02da02fb835a80bee0daa02fb836480bee147a02fb83e380bee034a02fb80f280bee036e02fb807f80bee1a0602fb838b80bee08b602fb806080bee0ad602fb82b880bee117e02fb831c80bee049209b68101c30ec040706a10101c2e0c04070a4b0101c05f4040701290101c111c04070aed03834032610f600c9824880326091e00c9811c8032601e600c986f480326023200c98026803260f5a00c983cc803260f3a00c9823080326113600c9805d803260ba600c983d88032601a600c980678032601a200c982b080326074e00c982ba803260e1a00c9839d80326065e00c981638032610ea00c985d4803261c3200c98100803260f4200c982088032617de00c9861d80326182e00c9842980326081e00c986fc80326104a00c9870b80326169e00c983b68032604be00c984d080326081a00c983dd80326123e00c9845180326091600c980648080e040602fb834180bee115602fb835080bee170602fb835e80bee1ada02fb84a880bee149602fb82f980bee035602fb813a80bee14fa02fb831380bee0e0e02fb831480bee136202fb80f280bee08fa0a168101c1214040708750101c2ea4040707bb0101c172c04070b4f0101c3054040708530101c1a2c04070b590101c29fc0407046d0101c05b4040704770101c208c04070a3d0101c29bc040701b70101c0674040701e50101c170404070a130101c2c0c040700c10101c1554040708bf0101c0a0c1171020184298080610ea020185a7808060eda020181d3808060af6020182e98080605f6020182438080604060201810080c161342030585c180c16173e030581f380c1608ee0a7e817dc21d405f70ba9017dc2d3c05f70c17017dc214c05f702c9017dc2fbc05f70417017dc106c05f70377017dc1eec05f70df9017dc06b405f70153017dc209405f701bd017dc084c05f70a13017dc340c05f700b7017dc030405f7056b017dc15c405f708bf017dc0a44181102c9843a80b26175202c9847d80b26182e02c9861d80b2602a202c980c280b2614ce02c9838380b260f9202c9810880b26082a02c985a381eea058f08530163c21d4058f0b4f0163c1db4058f0ba90163c2554058f09570163c0aac058f02790163c121c058f04850163c1e84058f07bb0163c06b4058f02150163c3384058f046b0163c09fc058f02110163c2fbc058f0c3b0163c0544058f01850383409fe06ee027f84eb809fe0d4a0d7a80d6c182c035b0a4300d6c04e4168d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x201810880806042a0201807d80806115a02018693808060356020185ac8080611560d6c8079c118401e7087b0079c123c01e704910079c386401e707990079c1e7401e706e90079c2dc401e7091f0079c1cec01e708750079c2ea401e707bb0079c034401e7060b0079c177401e705cb0079c1f6401e701190079c2dcc01e707910079c1e3401e70b4f0079c305c01e708530079c121c01e701ad0079c084c01e702110079c085401e702010079c1a2c01e70b590079c1aac01e703f50079c179c01e70a5d0079c1af401e707c70079c0ce401e701bb0079c080c01e70bef0079c061401e7016d0079c03cc04770e17051d4080e169e0203843d8080e0e76020383b68080e123e0203820f8080e0836) (ReplayFast.packedGroup 2 0x101c06140407060b0101c1774040704770101c22ac04070c1b0101c2d64040708270101c05b404070215067040806030a020182398080610ea020185d4808060f7602018305808060912020182e58080610f60201824880806091e0201808c80806182e02018230808060902020186be8080613a2))))
def a6 : List (Nat × Nat) := [(100,0x1740b6057010407e03b), (103,0x6f033c1740b6057020408203f), (104,0x1ac42000ff07203781a80cf064831417c0ba04202000fa079032013408a041), (121,0x32f83fc1f60f806f035019e0ba057024810007d026810407e03a), (214,0xbe02000fa07a03c813408a03c), (256,0xd6210107f83e01dc0e406f035017408003e81d80e2064030813408203f), (257,0x35883fc1dc0e706f035017c0ba04001f40f2076030815009a041), (319,0x4001fe0fc07d83841bc0d806a033c1980c9), (356,0x35884041fe08003e81e80c20540278134078020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59806080166017a005985bc801660fde005982b9801660962005982b6801660f16005981ba8016604a2005986e8801660512005983f38016612fe005982a8801660f0e0059821b8016610e6005985308016602ee005983e6801660872005980cd834e2008308a30020c1134008300810020c01ec008308b90020c323c0a9900118067800460472001183cc800460f3a0011843a800461752001185a780046182e001184298004610f60011870c8004601760011844d800460922001182478004608c200118374800460232001185b8800460e76001183b6800460022004186a780106041e0041813c8010607ce0041820a80106081a004183d68010617de004184d0801061bf2004183d080106104a00418243801060bba004180de8010619ee004181648010604260041807b81bc20023089b0008c08e4002307990008c1e74002308750008c2d3c0023087b0008c1ba400230b710008c247c002300c90008c2dcc002300f30008c06bc002308a30008c214c002300bb0008c1cec0023076d0008c033c00230ba90008c305400230c130008c3864002304910008c123c002304610008c1eec002300110020c0274008300d70020c1fc40083078b0020c1f9c008307870020c1f34008300590020c1134008300750020c369c008304930020c010401a30bef0068c0a4401a3028d0068c0a1c01a30cab0068c2f6c01a30c030068c176c17ad0041811c801060f32004183ce8010610ea0041860b8010610f60041870c801060dd2004185b8801060e76004182308010611360041805d801060192004185b98010601e6004180d780106019e004180088010610a6004185a7801060eda0041848f8010611460041804e8010601ae004183f8801060f1600418247801060922004185d4801060f760041802c8010600ea004186d38010610120041824980106089a004182e5801060232004180208034602a200d1861d803460f4200d181558034604be00d1820780346134200d186fc80346090a00d186a8803460e4e00d182dd803460bb600d1853780346194600d180bc8034605020bda803ac113400eb0799003ac1e7400eb0c13003ac305400eb0875003ac2d3c00eb07e7003ac1e1c00eb07cd003ac214c00eb06e9003ac2dc400eb073b003ac1db400eb091f003ac124400eb048f003ac046c00eb0119003ac119400eb0c17003ac386400eb0467003ac21c400eb037b003ac0ddc00eb0df9003ac32ac00eb0bef003ac20b400eb018d003ac255400eb0325003ac1eb400eb0c3b003ac371c00eb0199003ac073c00eb0707003ac04e41151005982e58016610ea005985a780166114600598429801661172005984a8801661296005986478016618060059822280166088e005985ed801660bb6005982d28016600ea005985818016600aa005980838016619ba005983938016602f2005982498016617de005981bb8369a002308750008c2ea4002307bb0008c2d3c0023091f0008c228c002308530008c1cec0023076d0008c1194002304910008c004400b308b9002cc254400b3094b002cc323c00b30557002cc111400b30447002cc154400b305db002cc169400b30075002cc2c0c00b30055002cc337400b3046b002cc05e400b30bef002cc0ddc00b30b89002c4004618260011860a8004610ea001185a78004616e6001183f7800460f16001183f3800460f0e001183e68004616f2001185d4800460f760011848f80046114600118429800460e76001183b6800460922001182478004602360011808c80046089a00118090800460d16001185ac80046035600118375800460f860011819d80046002200d18356803460d5600d184c08034612aa00d184d08034604d200d18192803460f5a00d181b28034601a201c181d682652002301190008c21d4002308530008c0dac0023036f0008c119c002308710008c0dec002303770008c37e4002304b10008c2fbc002300c10008c004403830c3b00e0c05b403830bc300e0c0664147901ab8308806ae04e201ab84c0806ae04d20a748090c1134024308750090c2d3c024308a30090c214c0243076d0090c305c024308ab0090c2e0c024303370090c1af402430d6d0090c07a4024302010090c10e4024303510090c21640243036b0090c0dbc0243012100d5c022c0357087100d5c0ddc03570df900d5c2fbc035701ab00e0c07040407017d0101c2bbc182102018341808061146020183758080604ce020185258080604ea0a7c8079c036401e700dd05bc40346114600d183458034614fe00d18364803460da600d184b88034606de00d181a7803460d5a00d18375803460c3a0980802cc228c00b30377002cc324400b30b8f002cc280c00b3094b002cc0cf400b3068b002cc1ab406dd0041805d8010608c20041811c801060f32004183ce8010610a60041843a80106169e0041843d801060dd2004185b8801060e76004183b68010611360041806480106019e004180798010613420041824280106091e00418248801061c320041848f801061752004183dd8010601a200418305801060bba004182e58010602320041847d80106182e0041823980106030a00418100801060f920041820e8010610e2004183d6801061876004180a8801060406004186b68010614fe00418350801060d3a0041834b801060082005984138016615c20059823e8016600b2023b8456808ee03f6023b852a808ee0e0e023b8226808ee035e023b845183522035f00c900d7c158c035f00d702b34016610f6005983d68016602a2005982e580166123e005985b9801660f22005983c68016608c20059823c80166035e005984b88016612ee0059822d801661abe005982268016600b2023b8041808ee117a023b82af808ee0aba023b816883312008301510020c0614008305cb0020c2dcc008307910020c1e34008302110020c085400830a550020c1c1c00830a3b0020c22b40083044d0020c010404770083011dc11e4047701af011dc25c4047708bd011dc157404770cbd011dc09141989) (ReplayFast.packedGroup 3 0x40f003a4031e03f600c780cd8031e0b9600c7843d8031e091e00c786708031e038e00c7806380346024e09d4803ac2ea400eb07bb003ac2d3c00eb0df9003ac274400eb01b1003ac097c00eb0989003ac12141341005982308016611360059811c801660f32005983ce8016610a60059843a80166169e005980648016616e60059807980166035e0059843d801660022005986bb80166163600598020801660176005983a0801660eda0059845180166091e00598248801661bd20059808980166019e005985d480166182e0059860a8016618260059870c801661ba60059813c80166082a00598206801660f5a005986fc801660f4200598412801661876005986d98016608b60059804e80166016e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1802c803460f7600d180ba8034608c200d1844d8034610a600d185a780346019200d185b98034601e600d180d7803461aee00d1858d80346008200d1805d803460e8200d183b680346022600d18067803461c3200d1824980346187600d181318034603f600d1803a803460f4200d182ee80346018e00d186b282de200eb0b4f003ac0aac00eb) (ReplayFast.packedGroup 1 0x346047200d183cc803460f3a00d185f78034610f600d1824880346091e00d18008803461bd200d1843a803461752))))
def a7 : List (Nat × Nat) := [(8,0xde06a033c1740b6057013408203f), (32,0x3c81bc0d406782f81740a204f824810806102080e804201e), (44,0x1f20de06a033c1740b6057018408203f), (58,0x1c0c2f00ff07e83e01e40ee07203801bc0d406002f817409204001900b0049), (99,0x58410007d03c816009204101f80dc040019), (104,0x3801bc0d406782e816c0ae027810407e019), (121,0xc6c0b6057010407e01f), (215,0x2e816c0ae04f010407e01e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97837d8025e174604ae803ac2dd400eb078d003ac199400eb0695003ac1a2c00eb0991003ac263c00eb065d003ac2ee400eb0e07003ac32ec00eb0be30257401660fe20059806b81fba0083089b0020c02ec008302390020c1e640083079d0020c214c008300c90020c2dcc008300f30020c06bc00830041002cc1d9c002300410008c032400230b730008c03cc002301af0008c08e4002307990008c1e74002308750008c2d3c00230c170008c214c0023087b0008c3864002300bb0008c226c002304910008c123c002304610008c004400b307b1002cc2dbc00b300fd002cc03d400b300f9002cc03ec00b30059003ac119400eb0741003ac37a400eb0075004bc0a4c012f041f004bc317c012f046b004bc025c01a300d1006ac1d9401ab08a1006ac255c01ab069705fd40346175200d183d0803461bf200d186b98034602b200d186ef803460f7600d180fe833ea012f041f004bc317c012f046b004bc2ea4012f0b4f004bc0e4c012f0671004bc0aac012f08c5004bc2284012f02c5004bc11fc012f0467004bc0d6c012f0df9004bc1eec012f09c1004bc06c4012f0483004bc2854012f01fd0516401d6091e00758248801d608ca007586f4801d60226007583a0801d60f32007585b7801d60f62007583ce801d610ea007585d4801d6169e00758429801d61c32007585f7801d600ea009783d08025e0826009781558025e0eca009786fc8025e0552009783dd8025e0cba009781628025e057a0096803ac1e7400eb0bef003ac2dbc00eb00cf003ac107400e900cf85b78033e0f3a00cf860b8033e10ea00cf84298033e1bf200cf84128035200eb0875003ac2ea400eb0b4f003ac214c00eb0dff003ac1d9400eb07bb003ac255c00eb0263003ac182c00eb0485003ac07ec15f50059843d80166008200598008801660f620059807d8016601e20059807c8016601ea0059807e801660472005983cc8016616de005980648016616e60059807980166035e005983ce8016610ea005985d48016611f60059860b801661c320059805d8016611360059824880166091e00598230801661aee00598374801660232005985b8801660e760059802c801d617de007580a8801d618760075803a8033e0f4200cf86e08033e030a00cf83e48033e0e0e00cf86ff8033e083a00cf81088033e0f7600cf80498033e090e01ac803ac1ba400eb0b71003ac1cec00eb0491003ac123c00eb0119003ac1e6400eb079d003ac21d400eb0b4f003ac214c00eb0e19003ac104c00eb0093003ac0aac00eb047f003ac1d9400eb018d06fc4016610f60059811c801661c32005983cc801660f3a0059843a801660dd2005985b8801660e76005983ec8016600820059824880166091e0059808c801660fa600598008801660f620059807d8016601f20059807a8016601fa005985b7801660192005985b98016601e6005980d78016617520059860b8016610a60059805d801661136005982308016605260059820f801660126005980c18016608de00598352801660d16005985b180166070e00598094801661af2005986f98016612c6005986fc8016608ce0059841280166025e005981f680166072a005983e380166036e005985098016603c2005985148016600b20075800c801d6189a08be802cc032400b30557002cc035c0ab10041843d8010609220041824780106065e00418198801061ade00418374835da002300cf0008c032400230b730008c03cc002301af0008c08e4002307990008c1e74002308750008c2ea400230b4f0008c305c002308530008c21ec00230e190008c02ec0023089b0008c12440023048f0008c1184002300110020c35dc00830de90020c2c6c008307410020c044c008308a30020c1db400830041002cc083c00b307bb002cc016400eb0493003ac01d401a3044d0068c0a4401a3028d0068c0a1c01a301070068c05ec01a300d1007bc255c01ef02ab007bc121401ef07a1007bc177401ef0ce1007bc07e401ef01f3007bc027401ef0557007bc37b4096100d185d480346083600d18208803461bf200d183d08034602b200d184128034618da00d1804e80346018204b0803ac118400eb087b003ac02ec00eb0011003ac35dc00eb089b003ac08e400eb0799003ac1e7400eb0875003ac2d3c00eb00c9003ac2dcc00eb00f3003ac06bc00eb0b1b003ac228c00eb0853003ac1d0400eb076d003ac010400eb020f003ac016400eb0ba9003ac1eec00eb05cb003ac124400eb048f003ac37a400eb0c17003ac386400eb08b9003ac254400eb0c8f003ac111400eb0107003ac05ec00eb00750068c106c01a304110068c37e401a307a10068c056401a308250068c33ec01a30c6d0068c07cc01a3009d0068c33740aad007584ab801d60efa0075835082fea00b30371002cc124400b307ad002cc03dc00b3036d002cc107c00b3035303be401060472004183cc801060f3a004184298010610ea004185a78010601760041843d801060022004186bb801060e82004183b6801061136004180648010616e60041807980106035e0041858d80106114600418230801060082005984a880166191e005980838016601a200598427801660c420059834f829d2008302390020c1e640083079d0020c2fbc0083087b0020c12440083048f0020c004400830de90020c21d400830ba90020c0164008307bb0020c05d4008305cb0020c11840083089b0020c214c00830b4f0020c032400830b730020c03cc008301af0020c35dc00830b1b0020c010400eb00bb003ac1d0400eb076d003ac228c00eb0113003ac033c00eb08fb003ac305c00eb0e19003ac03dc00eb0493003ac098c00eb00d1003ac07ec00eb00750090c041c024307a10090c09a4024305dd0090c33ec02430ce10090c071c02430a4b0090c07e4024307c90090c1214024304790090c116c024308710090c2684024309770090c0f041529010780648041e0aa20107806b8154a01ef07ad007bc213c01ef0325007bc255c01ef069d007bc1b4c14fd) (ReplayFast.packedGroup 3 0x9784d38025e0c9a08c0803ac21d400eb0b4f003ac214c00eb0765003ac107400eb090b003ac22ec00eb0bef003ac055c00eb0c13003ac305400eb0767003ac2dd400eb078d003ac1fa400eb0787003ac1f3400eb0ba9003ac11c400eb0a3d003ac066400eb01a1003ac07ec00eb0075004bc025c01a30b830068c1a6401a3017f0068c266c01a304870068c0fdc01a301010068c31fc01a306bd0068c1eec01a304830068c0ebc13550097843a8025e169e009784298025e0eca0097820e8025e0902009783328025e1752009784858025e0ece0097860b8025e0d16009785ac8025e0d52009783538025e1a160097817b8025e1336009783dd8025e0c76009781ee8025e065a009787038025e1ada))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f004bc266c012f0839004bc121c012f03f7004bc0844012f0101004bc2904012f06bd004bc1eec012f0483048c401d6083a007585ba801d60f1a00758429801d612160075845d801d617de0075843a801d61752007583b3801d600ea009782358025e02ea009780bb8025e02d6009783dd8025e197a009785ac8025e0cba009781ef8025e0d36) (ReplayFast.packedGroup 1 0x12f0875004bc2ea4012f0b4f004bc214c012f0471004bc2e0c012f0699004bc1a54012f))))
def a8 : List (Nat × Nat) := [(8,0x1bc0ba05b02b808203f), (32,0xba05b02b808203f), (44,0xc6c5f905b02b808203f), (58,0xd620ff07883901be0d406683201820be05d82b814008003e81900a804f02480f007403701800b804001e), (75,0x1ac42000ff07703901be0d705f02ec17008003e81840a80500248114078020), (103,0x34483c01c80e006702000fa06402a0124060020), (131,0x2e816c0ae04c010407e018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb59004bc11b4012f090b004bc214c012f0763004bc2dbc012f08bb004bc2fbc012f0157004bc1d04012f003b004bc0364012f00dd004bc15ec012f07b1004bc03ec012f00f1004bc03e4012f00fd004bc21d4012f0ba9004bc2d3c012f0e19004bc11c4012f0041004bc1184012f00cf004bc05fc012f041d004bc1d94012f0839004bc0354012f00970090c0844024304870090c197402430b4703dd400ee10f6003b83cc800ee0f3a003b8485800ee10a6003b83b1800ee0f62003b807d800ee01e2003b807c800ee01fa003b845d800ee17de003b85b7800ee10ea003b85d4800ee169e003b847d800ee0ece003b860a800ee1826003b870c800ee0916003b8238800ee0922003b8247800ee0076012185bb804860ad2012182b0804860f1a012183f4804860f0e012183e680486031a0121820c80486102601218209804860f76012183d0804860c16012186e08048618d601218090806ae1bd201ab82f180aa2031b079900c6c1e74031b090b00c6c304c031b087500c6c2d3c031b0c1500c6c214c031b076700c6c00ec031b0b7700c6c1e34031b07e900c6c1e1c031b07cd00c6c1584031b087b00c6c1d8c031b07b100c6c03ec031b00f100c6c03f4031b08bb00c6c2fbc031b0b6f00c6c2ea4031b047100c6c0104031b049100c6c123c031b046100c6c06340357048700d5c0fe4035703f100d5c1fe40357068b00d5c1e84035701ab00d7c35d4035f0de900d7c1d04035f012100d7c044c035f015700d7c025c035f017f00d7c1974035f010103dd406ae0f3201ab85b7806ae0f3a01ab860b806ae10ea01ab870c806ae092201ab8247806ae0dd201ab808c806ae023601ab80a8806ae030a01ab85b8806ae170601ab86e4806ae0e0e01ab839d806ae025201ab80d4806ae1012014480c6c1e64031b079d00c6c242c031b0c1300c6c21d4031b0b4f00c6c3054031b085300c6c1d9c031b003b00c6c2ddc031b078d00c6c1fa4031b078700c6c1f34031b056100c6c15a4031b087b00c6c1d8c031b07b100c6c03ec031b00fd00c6c22ec031b0bef00c6c2dbc031b0ba900c6c305c031b0e1900c6c11c4031b049100c6c123c031b00f700c6c1e84031b00d500c6c11b4031b012100c6c2db4031b06e900c6c0464031b011b00c6c0544031b018500c6c2dc4031b0b9900c6c3724031b070700c6c1cec031b01a900c6c2024031b014500c6c050c031b012d00c6c047c10b1012183cc8048616de012183ce80486182e0121843a804861c320121824880486091e01218232804860e82012186f48048610120121808980486022e012180ab804861732012186e48048602d6012187008048603520a3c806ac1e6401ab079d006ac21d401ab0ba9006ac03dc01ab07a1006ac21ec01ab090b006ac214c01ab0763006ac1ec401ab00fb006ac03e401ab00fd006ac22ec01ab0bef006ac2d3c01ab0767006ac386401ab0471006ac124401ab048f006ac118401ab068b006ac1a6401ab099b006ac035402430d750090c37a4024307410090c044c024307650067403de008200f7843d803de0f3200f783ce803de121600f78429803de0ec600f783d8803de0cca00f7807d803de01f200f7807e803de117600f785f7803de16de00f7843a803de175200f785a7803de0ece00f7870c803de08e200f78457803de092200f78247803de08c200f7803a803de0d1600f7834c803de133600f7806a803de1aea00f786f4803de0e8200f78546803de022600f783b2803de0f7600f78154837e200770041001dc21ec00770799001dc1e740077090b001dc214c00770763001dc1ec400770665001dc03ec007700f1001dc03e4007700fd001dc22ec00770bef001dc2dbc00770875001dc2ea400770b4f001dc1d9c00770e19001dc11c4007708af001dc12440077048f001dc1184007700d7001dc15940077003b007bc1e8401ef03f1007bc104c01ef0075007bc1a2c01ef0699007bc266c01ef00d5007bc35d401ef0de9007bc1d0401ef0a8d007bc044c01ef0765007bc1eec01ef02a906fc4035608fe00d583cc8035616de00d583ce8035610ea00d585a78035610a600d5870c80356092200d58247803560dd200d5808c8035602a200d585b8803560fa600d5839d8035616c600d580be80356025200d58383803560eca00d580f280356035200d580a4803561bf200d5837880356142a00d580db803560c020b9e803ac1aa400eb06a3003ac0bdc00eb064304f4400ee0f32003b83ce800ee1216003b8609800ee10ea003b85a7800ee182a003b8429800ee0ece003b85ba800ee0f1a003b83f4800ee0f0e003b83e6800ee0aca003b83b1800ee0f62003b8332800ee1176003b85f7800ee16de003b847d800ee182e003b870c800ee0916003b8238800ee115e003b8248800ee091e003b801d801d616da007586e0801d60dd20075808d801d602a2007580c2801d60f9200758409801d616e200758383801d60e76007580cc801d60422007583ec801d60eca00758068801d613360075834c801d60d1600758354801d605ee0075831d801d600ea00d5816e803560df600d585e0812ba01a304870068c0fdc01a309a30068c06ec0f8d00758248801d6091e0075808d801d60ec6007583d8801d60cca007583b3801d6115e00758345801d60d5200758353801d605ee007584cd801d60c7e0075866f801d612be007581c2801d6068a00758257801d61782055a801dc1e640077079d001dc242c00770c13001dc21d400770b4f001dc305400770853001dc1d9c00770b75001dc1e34007707e9001dc1e1c007707cd001dc22ec00770bef001dc1d8c00770b6f001dc1ec400770e19001dc11c4007708af001dc12440077048f001dc11940077070d001dc1d0400770de9001dc044c00770157001dc033c0077041d001dc1d9400770075001dc0c7c00770097001dc1a2c00770b59001dc1a9c0077011d001dc05ac0077099b001dc28f400770485001dc066400770aeb001dc00ec01a30bf30068c32f401a30be30068c0a641989) (ReplayFast.packedGroup 3 0x8af001ec1244007b048f001ec1184007b0465001ec2c6c007b0741001ec37a4007b0113001ec045c007b0157001ec1f4c007b0807001ec033c007b0097001ec1074007b0765001ec2d8c007b0b99001ec1aa4007b06a7001ec1a8c007b011d001ec05ac007b02f7001ec266c007b0a3d001ec18ec007b0485001ec0674007b01a9001ec2bac007b0147001ec015c007b0039001ec00f402430dbd0090c2164024301890090c16841c5900f7801d803de01b200f7806e803de0af600f7843d803de0f3200f783ce803de121600f78429803de0ec600f783d8803de008200f781f8803de082600f6804bc21ec012f048f004bc1244012f0465004bc37a4012f0113004bc1e64012f079d004bc1794012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x799001ec1e74007b0875001ec2ea4007b00f7001ec1e84007b090b001ec304c007b0c15001ec2d3c007b003b001ec0364007b00dd001ec2dec007b078b001ec1f9c007b0787001ec1f34007b0041001ec21ec007b0853001ec1d8c007b07b1001ec1994007b00fb001ec03e4007b00fd001ec22ec007b0bef001ec2dbc007b0e19001ec11c4007b) (ReplayFast.packedGroup 0 0x7b))))
def a9 : List (Nat × Nat) := [(29,0x65f07f837c1a80b6057010407e01e), (30,0x65f07f837c1a80cd05b02b808203f), (58,0x10007e83e81be0db05f02f017603a), (104,0xeac72d0be03fc1f60bb04001f40b804d), (106,0x32f84001fe0fa06f83681a80b605701c808203f), (123,0x65f07f83f41be0d405b02b808203f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf78452803de0c4a00f78655803de150600f780a4803de1a6200f78319803de0f9e00f786e5821a201ab0041006ac21ec01ab003b006ac363c01ab0c41006ac1c1401ab07b1006ac199401ab00fb006ac03e401ab00fd006ac229c01ab0d8d006ac112c01ab0471006ac22bc01ab0d9b006ac1e4c01ab0797006ac124401ab048f006ac118401ab0b4f006ac326c01ab0ba9006ac1f9c01ab07a3006ac1e8401ab0787006ac036c01ab00df006ac362c01ab04ff006ac15ec01ab0579006ac1e5401ab07cd006ac1ed401ab0799006ac386401ab079d006ac051c01ab00f7006ac1a2c01ab069b006ac035402cb0bf500b2c328c02cb026d00b2c253c02cb043d00b2c229402cb0cab00b2c057c02cb014900b2c190402cb02f700b2c0be402cb03f300b2c189402cb0a8300b2c2d4402cb0d3100b2c10d402cb057700b2c046402cb0bd500b2c2e0c02cb017d05cb4052613ce014984e78052608de0149821d82e5a01ef06a7007b4051e16360147848f8051e0aee0147837482dc201ef07a1007bc199401ef046d007bc1aa401ef06a3007bc01d401ef02f7007bc10a401ef0835007bc190c01ef0c27007bc267401ef0d97007bc057401ef047d007bc284c01ef01e5007bc368401ef0ae3007bc05b4173100d583cc803560f3a00d5870c8035608e200d5824880356091e00d5834d8035601aa00f786f4803de16e200f7808c803de023600f780a8803de030e00f785bf803de0e7600f785c1803de033a00f780d4803de102a00f78094803de029200f780a2803de0b3a00f7842c803de002a00f78025838b201ab079d006ac1ec401ab0491006ac123c01ab06e9006ac044c01ab0117006ac055c01ab0b6d006ac37ac01ab0b83006ac1d0401ab019d006ac066401ab01a9006ac060401ab0815006ac313c01ab0e01006ac22fc01ab043d006ac0a3c01ab094f006ac111c01ab026f006ac38b401ab059f03e1400ee10f6003b8020800ee115e003b86cd800ee0f26003b83cb800ee0f36003b8230800ee007600d583ca8035601e600d5802c803560f1600d5807b803560f6200d583328035601aa014780908051e023a014784198051e109a014783c08051e1752014781ce8051e108607a08090c2f7c024300570090c23ec024303f10488404760ece011d8652804760c1e0096807bc00ec01ef0795007bc016401ef078b007bc03cc01ef03a7007bc0e7c01ef03a3007bc310c01ef08df034540356007600d583ca8035601e600d5802c803560f1600d5801e8035608e200d5843d80356008200d58457803561b3600d583c9803560f2e00d583cd80356092200d582478035608c200d5807e8035601f200d5807d803560cca00d5807b80356083200d5820080356083e00d5819080356083a00d5802b8035601aa011d8231804760dd2011d808b804760f9e011d858d80476012e011d81d2804760742011d83b380476074e011d843f804761bea011d835d804760d6e011d855d804761042011d8423804760efe011d83ee804761752011d8137804761076011d8655804761b72011d83dd80476187e011d85b3804760362011d869b804760016011d8046804760332011d80f8804761316011d863d804761b3a011d80628164201ef0041007bc199401ef00fb007bc03e401ef00f5007bc03f401ef0489007bc366c01ef0793007bc21ec01ef003b007bc1e5401ef00f3007bc016401ef078b007bc00f401ef0e1f007bc1e7401ef0471007bc22bc01ef0797007bc1e6c01ef0461007bc03dc023b0689008ec2f7c023b08df008ec3814023b0057008ec1c8c023b03a7008ec1b8c023b07f9008ec2cdc023b07dd008ec1cdc023b0e2f008ec047402430bdd0090c1f04024308810090c06140243073b0090c3784024307070090c1f64024307b50090c084401a1011d8344804760c36011d8332804760f36011d824880476091e011d837480476022a011d86ed804760f9e011d80f2804760342011d86f1804761952011d83a680476162a011d81e6804761566011d81a3804761ae2011d84bd804761956011d8227804760e62011d823c8047600160a30807bc03ec01ef00f9007bc03f401ef003b007bc1e5401ef00f3007bc016401ef078b007bc00f401ef0471007bc366c01ef0793007bc1e5c01ef087b007bc124401ef048f007bc118401ef00d5007bc1ba401ef0117007bc1f3c01ef0b1b007bc025c01ef0767007bc0e7401ef03a7007bc1aec01ef0847007bc1dd401ef07dd007bc32ac01ef047f007bc30fc01ef0dd5007bc164401ef00d702c34035601f600d5807e80356007600d583ca8035601e600d5802c803560f1600d5801e803560f3a00d58020803561b3600d583c98035610f600d58230803560f8200d5806a803de123e00f7804b803de0ece00f781ce803de0b2200f7806b8161a01ab003d006ac1e7401ab0471006ac22bc01ab0bdd006ac1f0401ab0185006ac247c01ab0097006ac1d9c01ab06bb006ac2aec01ab0847006ac1e0401ab0447006ac32ac01ab086d006ac006401ab0e2d006ac059401ab019d03834025e194a009783f28025e0c2a0097830c8025e0f0e08c2802bc18bc00af0631017b400f610a6003d843a800f61216003d860a800f60ece003d85a78219a0077048b001dc11c400770041001dc21ec00770491001dc123c00770461001dc1e6400770e19001dc1e7400770853001dc21d40077090b001dc304c00770c15001dc305c00770763001dc23ec00770b4f001dc2ea4007708bb001dc1ec400770b6f001dc2fbc007700fd001dc03e4007700fb001dc00ec007b00d9001ec0374007b0b7b001ec15ec007b078b001ec1f9c007b0787001ec1f34007b00f7001ec1e84007b003d002bc2db400af0dc1002bc1ba400af011b002bc054400af0185002bc295400af07c9002bc204c00af0b71002bc066400af01a9002bc084400af091f002bc1cec00af0807002bc1f6400af0765002bc375c00af00d1002bc22fc00af00d5002bc266c00af0385002bc0b7400af0683002bc337c12bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16583cb80596172e016580b2806ae003201ab858d81f3a031b087500c6c387c031b079700c6c1e6c031b018700c6c0604031b0bdd00c6c2d2c031b0be300c6c066417350165838380596172e016580cc805960032016586a982f7201ef079b007bc2ebc01ef0787007bc1f3401ef0705007bc21d401ef07dd007bc199401ef044b007bc11c401ef0bf5007bc328c01ef026d007bc27dc01ef00f700b2c190402cb09e700b2c273c02cb046f00b2c2a3c02cb043b00b2c1c1c02cb094f00b2c066402cb08a500b2c2f0c195500f78136803de0f3600f785d7803de0f0e00f783e6803de10ea00f78332803de08e200f7817b803de05f200f78353803de07e600f78345803de0d3600f784a7803de087a) (ReplayFast.packedGroup 2 0x18d83ce806360f2e018d858d80636123e018d83e7806360dd207c0803ac199400eb0819003ac2f3c00eb069b003ac2a3c00eb068b003ac1a9c00eb007500c6c2674031b042900c6c11f4031b0ccd00c6c36ac031b0d8105094059610ea0165871780596091e016580c6805960e0e016580cc805961a66))))
def a10 : List (Nat × Nat) := [(29,0x3fc1be0d405b02b808203f), (30,0xd625d007f837c1a801e), (43,0x1f40be05e02ec12603a), (58,0x35785c01fc0fd07a03c81be0d406082f817609704902000fc0500278114074030), (75,0x5d004f024810801e), (106,0xe065d006f835016c0ae04901f008203f), (123,0xe046872e816981fa0f206f835018a0c105f02ec15c0a204f824810007c030814008a04101d00c004001c), (142,0x17401fe0f206f835012401e), (144,0x35783fc17c0bc05d824c0f803a), (163,0x197c38a0b6057021406c02e), (164,0xbc050027413409404001840bc050018008002200e), (178,0x3811974aa81c504001840bc04f018008003a011), (198,0x358197438a085)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11380a28044e025a011380948044e10b20113808f82e6201b70491006dc123c01b70331006dc0cbc01b70575006dc1ba40aed00d5843d80356092200d5824780356066200d581978035601b600d5806f803560aea00d58374815da00eb0d9b003ac1e4c00eb0797003ac1e6c00eb003b003ac031400eb078b003ac01d401ab090b006ac2f7c01ab079d006ac23ec01ab0799006ac2cec01ab079506c54031600b200c583ca803160f3200c583ce8031610ea00c585d4803160f4600c5806d8031601be0b7a803ac21ec00eb003b003ac363c00eb0c41003ac1c1400eb07b1003ac03ec00eb00fd003ac229c00eb0d8d003ac11c400eb0041003ac124400eb048f003ac118400eb00750062c1224018b0b950062c031401ab0875006ac2ea401ab07a3006ac036c01ab00df006ac362c01ab0579006ac1e5401ab0147006ac035402270da90089c348c02270de90089c055c1b3100d5843d803561c3200d5860980356182a00d583f3803560f0e00d583e68035610ea00d5847d80356182e00d58382803560f6200d583328035601f600d580788035601f200d5807e8035608e200d5845780356092200d582478035608c200d580ce80356033600d580f28035602be00d5865580356051e00d584528035601aa011384a78044e088a0113834d8044e151e011383458044e0d4e0113817a8044e05ee011383208044e13ce011384358044e02ca011386f48044e02ae011280b2c119402cb06e900b2c36bc02cb0b7100b2c1f2402cb038500b2c0b7402cb0c1900b2c211402cb062304994044e0f320113843a8044e11f60113860b8044e1bd2011385b68044e0226016585f28059616b2016583e48059602d6016581c18059605ba0165866e8059618f20bda80afc06a402bf019900afc386402bf079900afc124402bf048f00afc057c02cb0d3300b2c2ec402cb0dd700b2c37a402cb0b6d00b2c313c02cb0741040a4031610f600c5801d803161b1e00c58620803160e0a00c583d880316008200c582308031600ea00c5824480316172a00c5807d8031601f200c5807e80316114e00c586c68031608e200c586cd803160f2600c583cb803160f3600c58247803160f3a00c583ee803161c5e00c580c6803160f3200c583ca803161b1600c583d180316175200c585d980316175e00c583f3803160f0e00c583e68031601ee00c580cc80316035200c5806280596087a016584528059604fa016586558059602ca016f85e1805be1762016f8651805be0876016f86eb805be103e016f85ee805be176e08688062c21ec018b0d9b0062c1e4c018b04710062c00ec018b0d8f0062c3104018b08a70062c3634018b07050062c1ec4018b00fd0062c03ec018b00750062c1e5c018b07dd0062c38bc018b079d0062c1e64018b07950062c362c018b07a30062c2ea4018b00f70062c0664018b019d0062c1e6c018b0baf0062c0104018b04610062c1224018b0b950062c2ecc018b07e70062c1e1c018b07cd0062c1994018b00f10062c03e4018b044b0062c123c018b00c500b7c32ac02df016500b7c2f0c02df0bf500b7c328c02df043b00b7c035402df085100b7c2a3c129d00f7870f803de0f2e00f783cd803de091e00f786d2803de0e0e00f780c282f72018b003b0062c363c018b087b0062c3104018b07050062c1ec4018b028f0062c366c018b07930062c1e5c018b079b0062c1e74018b07990062c1e54018b0d8b0062c1e8c018b0ba90062c2ebc018b00410062c1184018b00750062c1224018b0b950062c2ecc018b07e70062c1e1c018b07cd0062c1e7c018b07dd0062c387c018b06650062c03ec018b00f10062c03d4018b08a70062c3634018b04710062c22bc018b019d0062c066c018b00d50062c253c018b04450062c1a6c018b0a8f0062c1a2c018b07e10062c1a9c018b02f50062c0bdc018b063b0062c1904018b09e70062c21ac018b00c5007bc21a401ef016f007bc1694141100c580c480316033a00c5807d8031610f600c582478031614b600c5822a80316088a00c580fd80316034600c580d08031603ca00c586c780316051e00c58620803160f3a00c583cc803160f2a00c586c5803160f4600c586cd803160f2600c583cb803160f3600c585d480316175a00c583dc8031600b200c580c680316008200c5823080316091200c585ca803160cca00c580788031601f200c5807a8031601fa00c5840c80316179e00c582488031604c200c58375803160f0a00c5815b80316057600c5831180316023e00c586d18031601ee00c58027803161a1a00c583e78031617ba00c58629803161a9600c580b58031616ce00c583e58031615d600c58556803160b5200c5816e803161c0e00c586fe80316018a05928027c16f4009f004f0519403de0f3600f7840c803de140200f78716803de0b7a00f7800e803de146a00f783e7803de17c200f783a0803de08ee06bc806ac111c01ab026d006ac09ec01ab0273006ac21ac01ab068b006ac062401ab0695006ac280401ab0cd3006ac110c01ab0bdb006ac196c11810075843d801d60076007586c7801d6188200758382801d60f620075807d801d601e20075807c801d601fa00758453801d61b1a00758238801d6008200758457801d61b36007583c9801d60f2e007583cd801d61032007585e7801d6092200758247801d608c20075806a801d610ea007585d6801d6175e007583ce801d61c3e007583ee801d61c5e007583cc801d60fa2007583ca801d61b1600758667801d60f46007585d9801d60f72007585a2801d60fce007583c3801d60f9a0075807b801d602ca00758655801d6051e007580c6801d6114a0075803a80606129e018182238060604e601818345806060faa0181834a80606030201ab8383806ae033a01ab8669806ae140201ab85ed806ae088601ab832d8230200eb0819003ac2f3c00eb0bad003ac1edc00eb0471003ac1a6c00eb0a8f003ac1a2c00eb046d003ac1a9c00eb0925003ac1efc00eb0d93003ac01d403570b9100d5c07941479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8fb00a2c305c028b049100a2c1a44028b048f00a2c0cc4028b033300a2c0cbc028b068f00a2c11a4028b067f00a2c11c4028b004100a2c1184028b00db00a2c0374028b009d00a2c219c028b039d00a2c0e9c028b0bef00a2c1ec4028b00fd00a2c03ec028b066500a2c050c028b07a100a2c0514028f058d00a3c1624028f058f00a3c0454028f011700a3c055c028f0dbf00a3c2024028f0dc900a3c1f24028f0e0100a3c3754028f01a900a3c32ac028f0a6100a3c2a64028f0813053240516182e0145843a80516092201458247805160dd201458440805160236014580c2805160b16014586e4805161012014580a8805160226014580d481c1a0287066500a1c0fc40287041304cb4044e0286) (ReplayFast.packedGroup 2 0x2bf066500afc1a0402bf0bf500afc328c02bf026d05624051e147a014783838051e02d6014780bf82e62028b007500a2c1a04028b087b00a2c366c028b079300a2c37dc028b0c1300a2c3054028b087500a2c2d3c028b07e700a2c1e1c028b07cd00a2c2ea4028b00d500a2c1e8c028b))))
def a11 : List (Nat × Nat) := [(39,0x9600f006002d0150074036015), (58,0x1be0d405b02b808203f), (98,0xbf20fe05b02b808203f), (106,0x1aa0b605701fc08203f), (109,0x38a0d505b02b806c02e), (123,0x1c08d6065d0e2858010007d03081780a0020), (137,0x358955029c0ce03701780a8050027813401c004), (161,0x1fe0fd07a03701820bb), (162,0x17401be0b6057010407e036), (163,0xd6216004001f40c205e02a0140092020), (175,0x5d006a83141820bb051027c03c01c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7930049c21ec0127048f0049c12440127032f0049c0cc4012700830049c2db4012707c10049c059c012704810049c37dc01270c150049c21d401270b4f0049c035c012707950049c03cc012700590049c1e2c012708670049c035401270ba90049c1e8c012706910049c1a3c012704690049c1a04012700410049c024c016f0c3b005bc1eb4016f00f5005bc03e4016f0143005bc057c016f0dd9005bc1e84016f07bb005bc182c016f0175005bc343c016f01fb063a4024e1b36009383c98024e10f6009382478024e0922009381978024e0662009380418024e16da009383e08024e02ce009381218024e09020093806b8024e0f2a0093802c8024e01aa009386fb8024e10ea009385d48024e0f46009385a78024e182e009383488024e0666009383478024e08d2009383408024e0cfe0093803a8024e0082009382308024e012600b783dd802de169a00b783d0802de028e00b780f2802de016e00bd83d6802f601f20dce805bc059c016f0243005bc21ec016f0491005bc123c016f0115005bc1e2c016f0b4f005bc377c016f0825005bc116c016f009d005bc02f4016f00b700a2c0304028b056f00a2c2da4028b0cab00a2c18e4028b066100a2c384c028b047900a2c0ed4028b0a1700a2c1af4028b047d00a2c0ae41795009380b38024e0486009382e58024e02ea009380d88024e147a0093863e8024e03f6009383058024e1312009383d08024e090a009381f88024e0286009384d08024e0eda07b08041c1a040107087b0041c366c010707930041c37dc01070c130041c3054010708750041c2d3c010700d70041c1e54010700590041c1e2c010707e70041c1e1c010707cd0041c03cc010708670041c035401070ba90041c1e8c01070c170041c1244010706910041c123c010703310041c0ccc010703350041c1a3c010704690041c19fc0107067b0041c01d4010700410041c1184010708810041c046c010707d90041c024c010707ad0041c1ec40107076d0041c228c010701450041c1e84010703f10041c19ac010709970041c2d34010709a10041c26740107048d0041c10440107040f0041c1eec01070a7f0041c11f401070bef0041c309c010706b50041c1b54010706c90041c245c010701510041c2094010707c70041c24bc0107008300b7c32ac02df016d00b7c05ac02df01e500b7c1bc402df0d0300b7c116c02df0b6700b7c18e402df09b700b7c2ae410e5016d8226805b60102016d84a5805b614d60bda80b5c1c1c02d706f900b5c05f402d7016d05cc4020e018200838041805ae1056016b80e7805ae03c60be680a2c1a04028b087500a2c2d3c028b08a300a2c2ea4028b0c1700a2c1a34028b068f00a2c051402d70bef00b5c2b5c02d70c2700b5c209402d7015300b5c059402d70cab00b5c030402d7016b00b7c062c02df0ca300b7c09b41791016b811f805ae037a016b8509805ae0426016b86c1805ae0c16016b8068805ae0f76016b84aa805ae07ce09a080b2c0df402cb029104b2405160d020145843a80516169e01458451805160cf60145848b8051602a20145812080516030a014580a28059604220165838380596089a016580408059612960165853582f6a028b018500a2c0904028b087500a2c2ea4028b0c1700a2c0344028b095500a2c2684028b03e700a2c29fc028b07bb00a2c11dc028b0c1b07284024e10f6009386cd8024e0f26009386fb8024e10ea009382488024e091e009381998024e1102009383ec8024e065e009383748024e0f820093860a8024e169e0093806b8024e0f2a009380798024e00b2009383c58024e10ce009383f38024e01aa009385d48024e0f460093847d8024e182e009383488024e0d1a0093819a8024e0d1e009383408024e0cfe0093803a8024e0082009382308024e01fa0093807a8024e01f2009380788024e01f60093848e8024e0286009380af8024e17de009383d08024e031200938049805160eda0145845180516028a016581048059602ca016b8147805ae17e2016b8676832aa02cb094b00b2c111c02cb0a6b00b2c334c10d1014583d18051611b6014580688051612aa0145820c805161026014583dd805160c160d7c8049c21d401270ba90049c12440127068f0049c1a44012701430049c1e840127048f0049c0ccc012708810049c1f64012708fb0049c305c012703310049c11a4012706810049c2dbc01270dc10049c245c012701510049c1f24012707070049c1074012702110049c0344012500d782488035e091e00d781988035e065e00d783cc8035e16e200d7837482db200eb087b003ac124400eb048f003ac01d401af032f006bc0cc401af00d700a2c1e2c028b005900a2c1e54028b079900a2c2dc4028b06e905b64035e10f600d786cd8035e0f2600d7803a8035e1bee00d7843a8035e175200d7806a8035e0f4600d785a78035e11f600d7860b8035e182a00d786098035e092200d783488035e091e00d781988035e066600d781978035e0d1e00d782348035e0d0200d7833f8035e08e200d780208035e115e00d782308035e0fce00d783c38035e0f9a00d780a28035e01b200d7806b8059610ce016581ce80596074e016585f7805960f620165807e8059601f20165807d805960cca016580a1805960f42016580af805960312016580b2805ae0dd2016b8440805ae0236016b83e0805ae0afe016b82c0805ae0fb2016b86e0805ae02a2016b83e4805ae1026016b8383805ae033a016b80cc805ae0352016b8108805ae01a2016b80b7805ae1956016b8147805aa02df0d3306eb405ae0cca016b816e805ae14ca016b8196805ae10d2016b831d805ae19a6016b822380bda02cb07b100b2c305402cb087500b2c2d3c02cb07e700b2c2ea402cb08fb00b2c305c02cb049100b2c123c02cb058300b2c161402cb057d00b2c045402cb015700b2c051c02cb019900b2c079402cb0ddf00b2c1f2402cb081300b2c2f8c02cb0cab00b2c0a3c02cb02dd00b2c299402cb032d00b2c21a402cb065d00b2c2c2c0f75) (ReplayFast.packedGroup 3 0x91d003ec1eb400fb07b1003ec056400fb08a3003ec059400fb0cab003ec030400fb0bc7003ec01f4016f00b7005ec252c017b0981005ec2f24017b028d005ec1114017b086b005ec3614017b0869005ec1694017b00090606402de088e00b78136802de04de00b78435802de0f8600b782ed802de17c600b78007802de00a600b785a1802de17b600b78146829aa00fb044d003ec01f4016f094b005bc29ac17b50093843d8024e1b36009383c98024e1bee0093860a8024e10ea009385a78024e01ae009383ca8024e01e60093802c8024e0f16009384338024e091e009382488024e066a009383408024e00ea009380208024e08c200938049802de01f600b783d8802de1146016c8049c366c0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32f003ec0cc400fb0083003ec2db400fb07c1003ec045c00fb0681003ec37dc00fb0c13003ec305400fb0875003ec2d3c00fb00d7003ec1e5400fb0059003ec1e2c00fb07e7003ec1e1c00fb07cd003ec03cc00fb0867003ec035400fb0ba9003ec1e8c00fb068d003ec0cd400fb068f003ec01d400fb0041003ec118400fb0093003ec2fbc00fb) (ReplayFast.packedGroup 0 0x3ec21ec00fb048f003ec124400fb0d9b003ec1e4c00fb))))
def a12 : List (Nat × Nat) := [(58,0xdf05b02b808203f), (62,0x1aa0b605701c408203f), (65,0x1aa0b6057013408203f), (107,0x197c38a0d5), (178,0x3841bc0dc06c033c13e091), (181,0x1ac42c008003c81c40c205e02a014009a020), (182,0x2e8037819e0be05d828813e08e0420184082021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13870f8004e0f2e001383cd8004e1c56001384498004e112a001382478004e029e0013802f8004e17be001385d48004e0d12001382918004e0f6a0013830b8004e0c26001383068004e0bbe0013800e8004e1606001385808004e008a0013809a8004e0262001384778004e120e001383e28004e198e0013808f8004e0006001380a58004e16ce0013823f8004e104a0013840a8004e0dea001383d18004e08360ac88002c10dc000b04e90002c186c000b090b0002c1e74000b07990002c1fb4000b078f0002c1e2c000b07e70002c1e1c000b09130002c1ebc000b0b610002c045c000b0e310002c224c000b07b30002c1244000b048f0002c016c000b005d0002c017c000b071b0002c185c000b06130002c1834000b06810002c33bc000b06790002c0014002700090009c0034002701250009c0dc4002701770009c1f1400270cc70009c2d9c00270ca30009c0114002705a50009c335c0027050b0009c05fc00270b690009c177c0027001305a1405fe0ca6017f8449805fe0f66017f8485805fe0f3a017f83cc805fe0d12017f830d805fe04a2017f855b805fe0c72017f8168805fe0546017f8417805fe17d2017f8406805fe069a017f85aa805fe135a017f823782b9202ef078b00bbc186c02ef0a8b00bbc2a6c02ef0cab00bbc2da402ef015b00bbc002418c9011b82e68046e001a0a0a808bc1244022f048f008bc045c0237011b05ee405be1216016f8717805be0f2e016f83cd805be1c3e016f80cb805be00da016f85e8805be14c2016f8383805be1966016f80be82f7202db003700b6c064402db0d3b00b6c07b402db05af06454059e00da016780c88059e040a016785108059e043a016781158059e14d2016782fa81c1a02af004700abc169402af05d700abc018402af0a6900abc351402af005f00abc2c0c17b9015183a5839ca028b06bf00a2c1b0c028b076f00a2c0e441349010b82738042e048204e0807fc1c6c01ff0631007fc18bc01ff061b007fc177401ff05d3007fc176401ff0e73007fc0be401ff02b30678403f60c6200fd8316803f6118e00fd832b80b9201f70483007dc1a0401f707bb007dc29cc01f701b5007dc0fc401f707a3007dc1d3c18b100f98473803e603720ca88058c1774016305a90058c02c401f308fd007cc03fc01f3010b051a403d6123e00f5858d803d60f3200f585b8803d60dd20b6c8078c1adc01e306b10078c1ae401e3087b0078c118401e3045b0078c03e401e307b10078c1c2c0eb500d583cc803560e7600d583a08035616e200d5837482db2018306670060c0acc018309f30060c373410bd00bd8248802f6091e00bd8197802f606620594805bc0f94016f02650172402760f16009d83c4802760c2a009d830c802760c6a009d831b802761186009d87788027616a607da8049c17b4012705eb03804020e1146008385358252a00fb0c9907434014e0bba005380d28014e04220053807f8014e0b6e0a408021c01d4008700410021c366c008707930021c21ec008704910021c123c008704610021c19fc0087068f0021c0cbc008703330021c0cc40087068d0021c1a4400870df70021c0354008708750021c305400870c170021c23ec00870b4f0021c2ea4008707a30021c035c008707950021c03cc008700590021c1e2c008708670021c020c00870b6d0021c1f040087007d0021c1f24008707650021c010c00a700fd0029c03c400a7091d0029c050c00a7015f0029c107400a70bef0029c1e8400a709550029c255c00a701890029c121c00a703f70029c121400a706bd0029c0f7400a707bb0029c05d400a70b470029c085419c10043843d8010e1b36004383c98010e1bee0043843a8010e169e0043833f8010e01aa004385d48010e0f46004382488010e091e004381998010e182e0043847d8010e00fa004383e48010e0eca004381978010e0662004380418010e16da004383e08010e182a0043806b8010e0f2a004380798010e00b2004383c58010e10ce004383488010e066a004383478010e08d2004383408010e0cfa0043833d8010e00ea004380208010e115e004382308010e0f5a004383d88010e11460043856b8010e17de0043848b8010e02da004380218014e1956005381bf8014e00a6009384a58024e1302009381448024e14ea0093858c8024e0c22009383fe8024e0dca009381fb8015605e20055831e80bd200a7037f0029c055c00a70c150029c21d400a70b4f0029c1e2c00a707e70029c2ea400a704470029c09b400a7026f0029c21ac00a70053002ac015401270bdb0049c0a2414d50055843a801561752005580bb8015615560055802a8024e0336009386698024e1bd6009380c48024e091a0093853881e8200a7086b0029c10dc00a708570029c0a2400a708690029c169400a7000d0029c2d9c00a702db0029c25fc00a7043b0029c24cc00a70d290029c29640f41004382308010e00820043803a8010e10f6004382478010e09220043819a8010e1b36004383c98010e1bee0043843a8010e169e0043806b8010e0f2a0043802c8010e0f160043860a8010e01e6004384338010e0f62004383408010e11460043860b8010e11f60043803e8010e0f920043806a8010e1752004383d18010e15ae004385f78010e02da004383d68010e065e004381988010e0106004385b68010e0f82004380ab8010e022e004386098010e0fce004383c38010e0f9a004383488010e0d26004383468010e0d1e004382348010e087e004385e38010e0086005382238014e04da005381378014e10d6005383e18014e001e005380298024e17c60093869b8024e144e0093804e8024e0ade0093821b8024e012600b78004802de14d60bda8049c09dc012709d30049c197c12dd0053843a8014e1752005380298024e0332009387168024e1bd6009380c48024e091a0093853881e820087043f0021c252c008709810021c1114008702690021c21a4008709d30021c05dc008700090021c19a4008709e50021c27540087043b0021c010c144d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f0024c2f7c009306890024c148c009307b50024c011c009300490098c39cc02630cb30098c049402630b010098c16cc026305e10098c2824026305270098c05cc02630e6502924049608760125809980496026e012585ff8049602960125840482d72023f0b61008fc1e5c023f079b008fc2f7c023f0ba9008fc1a24023f0523008fc1ed4023f0617008fc184c023f060d008fc04d4023f018b008fc04c4023f0527008fc052c023f047f008fc2094023f0815008fc1bd4023f0a5903d14004e0b4a001384898004e16c2001384858004e000a001382318004e17ba001382748004e0c36001383ce8004e0f32001383f68004e0f1e001383c58004e0fce001383c38004e0f5e0013808b8004e1c62) (ReplayFast.packedGroup 2 0x9306390024c1694009304e90024c186c0093090b0024c1e74009307990024c1fb40093078f0024c1e2c009307e70024c1e1c009309130024c1ebc00930b610024c045c00930e310024c387c009307970024c1e6c00930e2b0024c224c009308950024c123c0093014f0024c01740093))))
def a13 : List (Nat × Nat) := [(2,0x23e0e10640300126040010007c032009), (9,0x47c1c20c0049810005a02000f8074032009), (33,0xd505b02b808203f), (36,0x8f830015a0a904982440b804d023010004001f00e806c032016), (41,0x16106002000fa07a02e0104060020), (42,0x1f40be05d82a813403a), (62,0x78037817c0ae04f824c082031), (65,0x1bc0cf05f02ec1440a004f8264124084), (73,0x10006102e01540a004501e008003a00c), (78,0x17e01920c505c02c01460980490240108009), (88,0x3ab1c0c18008003e819808203801680a8052020), (91,0x7f835c17c0b805b82c8132036), (94,0x38a0d505d013009003a), (96,0x1dc0c505f02ec1600af056828812403a), (106,0x197c38a0e5), (120,0x39c15e0a6047010407e031), (122,0x197c38a085), (124,0x1abc1e009303681980c802d), (125,0x76b0bc03ec1f00f50780390176093024810406e029), (126,0x38a0f907b02f816e093), (127,0x3f017c0bc057824c08203d), (133,0x3f01c009e049820408201e), (139,0x358197438a005), (141,0x4600b00490148080032014), (143,0x14e07203401800b0056824c0c805e02e813c09a046022810003a00e), (146,0x75638198d029c0e405d82b4148091032017809e04d023011401c00d), (162,0x1f20f6072838418a0b8), (168,0x1fc0fc05f02f012603a), (171,0xd6065d0e2817807c03b01b807c03a019), (179,0x2000fe06e03581840b605001f00dc03e019), (182,0x5b02000fe06e030815c0a003e01c00dc03e019), (183,0xcba1c50b0024c10007f030813c03e019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12587378049602ba012585ef80496112a01258344804960a46012583da80496104a012583ce804960f32012583f6804960f1e01258057804960e12012580eb8049603ca01258690804960df2012585b380496089a0125803f80496159e04ba808fc242c023f079d008fc1e64023f07ed008fc1834023f0617008fc184c023f06f3008fc2414023f07b3008fc1cbc023f0b5d008fc0e9c023f0b61008fc1e5c023f079b008fc2f7c023f0895008fc1a24023f0523008fc1ed4023f07af008fc2094023f0893008fc1244023f078f008fc1e2c023f061b008fc249c023f072b008fc32ac023f0ca3008fc00a4023f0161008fc02bc023f005f008fc073c023f011f0092c2f74024b07cf0092c118c024b03930092c0dc40e91011f83068047e0d02011f82328047e0032011f833c8047e0ef6011f81bb8047e089a011f80398047e12c6011f81c5812ea00bf048f002fc22a400bf0a15002fc06c400bf081b002fc06dc17b900498344801260c36004984ab8012612aa004981f18012607da06bc8022c242c008b079d0022c1e64008b071b0022c186c008b00610022c01cc008b0ce70022c249c198d003980cf800e616c2003983cb800e60f36003985ef800e611f600398344800e60a46003983da800e60c5a00398315800e613de003983e4800e600720045825d801161656004586588011612de0045829080116089a0045823580116071e004580c38011602c600458445828e200730b61001cc1e5c0073079b001cc2f7c007308fb001cc1a2400730523001cc1ed4007309ef001cc1f2400730465001cc067c0073005b001cc017c007304e9001cc186c0073090b001cc1e7400730799001cc1fb40073078f001cc1e2c007307e7001cc185c00730613001cc1834007300390022c1bcc008b00450024c2414009305d10024c19d4009304910024c1ecc009307af0024c2254009308930024c387c009301530024c00d4009305210024c0124023f048d008fc1cfc023f011f0092c116c024b02cf0092c0b44024b0b5d0092c32ac024b00290092c01cc1cd5011f830d8047e0d12011f83b68047e0732011f831c8047e0c26011f87788047e1562011f84dc8047e1dd2011f835e8047e0692011f83718047e056a011f87478047e12aa011f817582a0200930bdf0024c2094009301d50024c18e400930049008fc17e4023f01b7008fc35b4023f06f1008fc116c15610049831c801260c6200498315801260cea00498327801260906004985ef801260fb2004980fb8012603aa004985d4801260d1200498473801260f8e0049840d8012608ee004984148012614560049822d80126090a0049872580126137200498774801260f4600498494801260dc6004981cc801260822099e8022c2d84008b07970022c1e6c008b0bdf0022c23ec008b06890022c148c008b07b50022c1f24008b060d0022c185c008b06130022c1bcc008b09050022c1ebc008b01530022c2254008b08250022c224c008b048f0022c082c008b01d50022c04fc008b05270022c2b2c008b05e10022c062c008b01bd0022c182c008b0b930022c393c14510039831c800e61216003983ce800e60f3200398732800e6077a00398293800e6137200398676800e605a20cc6801ac1ebc006b0b61001ac1e5c006b079b001ac2f7c006b08fb001ac1a24006b0523001ac1ed4006b090b001ac38bc006b0e6f001ac061c006b0015001ac12ec006b0077001ac1bf4006b0707001ac05e4006b0525001ac1984006b0e65001ac27bc006b0527001ac08f40f9100158316800560c560015832f800561962001584b780056089a0015823581bf2002703b70009c0a84136d000584898001616c20005848580016000a001382318004e17ba001383d98004e06ee0013821b8004e09d20013830d8004e0f3a001383cc8004e0fda001383c78004e0f16001383f38004e0f0e001383d78004e022e001387188004e11260013802e8004e00be001383cb8004e0f36001383448004e0c620013830b8004e0c26001383068004e0c5e001382d28004e0026001585b480056006a00158398800560b9a00158001800560f8a0015868a80056002a00398096800e6008a00398573800e61ce600398581800e61c5a0039822a800e60cce003982f0800e611de00398179800e60a4e0039801c8012607e600498504801260d7a004982358012602e60049852881492006b090b001ac1e74006b0799001ac1fb4006b078f001ac004c006b0b69001ac1694006b0449001ac244c006b0b61001ac0014006b0463001ac2f74006b070d001ac13a4006b061b001ac1e2c006b07e7001ac1e1c006b07af001ac045c006b0e31001ac016c006b005f001ac185c006b060d001ac18e4006b00350024c32ac0093085d0024c346c009301550024c39ac009300190024c241c009305270024c116c009309010024c04b4009300450024c2b9c00930b230024c11541be100358485800d60f3a003583cc800d60fda003583c7800d60026003585b4800d60b4a00358489800d616c200358002800d608c6003585ee800d60f66003581bb800d609d20035830d800d60f16003583f3800d60f0e003583d7800d6022e00358718800d61c3e003583cb800d60f3600358715800d611260035844a800d6091e003580a7800d600ba0035802f800d60c2e00358309800d60c1a00358168800d6006a004983e280126002a00498022801261c5a004985a18012611de0049808f801260b660049801c801260bde0a08801ac242c006b079d001ac1e64006b07ed001ac1e3c006b0013001ac2da4006b02d1001ac18e4006b05a5001ac244c006b0b61001ac0014006b0463001ac2f74006b07b3001ac0ddc006b04e9001ac186c006b078b001ac1f9c006b0787001ac1ebc006b0117001ac38c4006b0e1f001ac1e5c006b079b001ac38ac006b0893001ac2254006b048f001ac053c006b005f001ac2f7c006b0689001ac148c006b07b5001ac00d40093059b0024c047c009300490092c2b94024b0e2d0092c04941ce5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb28092c2d84024b07970092c1e6c024b090b0092c1834024b06170092c184c024b06f30092c2414024b0e1f0092c1ebc024b05210092c39bc024b015d0092c1e74024b07990092c1fb4024b07b30092c1cbc024b0b5d0092c0e9c024b05c70092c1e3c024b078b0092c18b4024b062f0092c186c024b0bdd0092c1f3c024b01750092c06c4024b01250098c331c026302570098c326402630aa50098c2534026303090098c328c0263044d0098c0a2402630b550098c28f402630c7d0098c12ec0263019d0098c170402630c0f0098c3464196501258306804960c2e01258309804960de6012580d8804960a42012580ba8049616c2012583cb804960f360125848580496120a0125870f804960f5e) (ReplayFast.packedGroup 2 0x13181d3804c61216013183ce804c60f32013183f6804c60f1e013183c5804c616c2013183cb804c60f3601318316804c60c5e0131830d804c604ae0131864c804c6129a01318184804c6089a01318141804c60512013185aa804c619460131825d804c614c6013182d2804c6181e013180ce804c61a32))))
def a14 : List (Nat × Nat) := [(2,0x23e0e1060024c08002000f8074032009), (9,0x39c1920b005782a4148088), (10,0x2c00c9054826412608803081780b8050), (26,0x1c50b003241800ad054824c11006102a013408001d), (28,0x47c1920c005c02b4152093044013408001d), (34,0x70833c180093020008403a019), (36,0x10007f83f41dc0e406f02f816e093), (47,0xeac703358197438a17007202000f2071037014006002f), (143,0x4001fe0fd07c038418009f04982000e2040), (146,0x7f83f41f00e0060027c1260800388130080037), (152,0x3fc19e0c004f824c12208003881840bc0540280134080037)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b82268012e0096006d80368053e00de014f80d38053e0976014f86638053e1476014f81238053e08d6096c809fc38ac027f0e31009fc1c1c027f019f009fc06a4027f014b009fc04ec027f003f009fc39341439013b8633804ee143e013b8739804ee08c20120809bc1194026f0677009bc13a4026f061b009bc242c026f079d009bc1e64026f07ed009bc1e3c026f078b009bc1f9c026f0787009bc1a24026f072d009bc2184026f0cab009bc10ec026f0877009bc1dec026f0e5b009bc289c026f0501009bc116c026f00bf009bc10dc026f0b67009bc18e4026f0013009bc1af4026f0c39009bc0ad4077d011f833b8047e120a011f83cb8047e1216011f85ee8047e0f9e011f80d88047e02b2011f81cb8047e142a011f850b8047e10c2011f804c8047e04a60b688028c19dc00a3090b0028c2d8400a309050028c387c00a307970028c1e6c00a307af0028c38ac00a30bdf0028c225400a306890028c148c00a307b50028c209400a3079d0028c1e6400a307ed0028c1e3c00a3078b0028c03b400a301e70028c039400a3021d0028c089c00a302290028c08b400a3022f0028c047c00a30bdd0028c1f3c00a30051009bc2bfc026f081d009bc1484026f0297025d4047e1216011f85b08047e120a011f870f8047e0f2e011f83cd8047e0f5e011f87158047e09d2011f830d8047e0f3a011f83cc8047e0fda011f83c78047e0f16011f83f38047e0f0e011f808b8047e1c62011f85ef8047e112a011f83448047e0a46011f83da8047e104a011f84498047e091e011f80a98047e1c9e011f80a58047e0096011f850f8047e1c9a0e208025c19dc0097090b0025c1e74009707990025c1fb40097078f0025c18ac0097062f0025c1134009709cf0025c279c0097043b0025c11bc009703950025c28a4009705210025c06fc0097006f0025c2da400970aa306634008e0c2e002383068008e0c260023837a8008e16c2002383cb8008e0f36002385ef8008e0de6002384828008e112a002383448008e0a46002383da8008e0f5e002384128008e12160023870f8008e1126002382478008e0f3a002383cc8008e0fda002383c78008e0f16002383158008e0c5e0023830d8008e023e002382948008e1702002380f38008e0046004b82908012e1396004b80ae8012e009601378268804de0cee01378028804de01ca01378113804de045601378116804de026201378727804de089a013784e7804de13ce0137821d804de08de01378514804de1476013780df804de036e013780bc804de16d201378473804de10360137825d804de15460137860f804de159e01378655804de017e07308072c079c01cb0c730072c291c01cb04610072c0394026f0487002bc015c1ce5013180ae804c615c601318383804c602fa08f88028c19dc00a309050028c1e5c00a3090b0028c186c00a30bdd0028c1f3c00a301750028c06c400a30aa50028c207400a309890028c32ac00a3044d0028c07ec188d004b84828012e0f5e004b80118012e0a42004b80ae8012e03ce004b85b08012e0f2e004b83cd8012e1216004b870f8012e1702004b80258014617ba005180ba801460362005184c48014603f6005185718014600a20a3a8025c1124009700230025c1484009701e70025c2414009707af0025c2d84009707970025c1e6c0097090b0025c387c00970b810025c2f7c009708950025c1a24009705230025c1ed4009708250025c224c009707b30025c12440097079d0025c1e64009706170025c1834009706810025c1194009706790025c012c02630cc70098c095c0263037b0098c04c4026f044d009bc01dc026f0857009bc091c0975013180c3804c603ce01318531804c61a7e01318115804c6090e01318639804c608c201318072804c61ce6013183358015a009704490025c1194009708d10025c061c0097015d0025c1e5c0097079b0025c242c009709050025c387c00970b810025c2f7c0097048f0025c01e4009700190025c39b400970d3f0025c0794009701a70025c121c00970e4f0025c24840097047d05144008e03ce002384828008e0f5e002385b08008e0f2e002383cd8008e12160023870f8008e1702002382748008e0c36002383ce8008e0f32002383f68008e0f1e002383c58008e0fce002383c38008e17be0023844a8008e0d12002382918008e0f6a002384128008e022e002384498008e0f66002383168008e0c5e002381cd8008e124e002383958008e1956002386518008e0262002381468008e0976002382d28008e089a0023809a8008e17ba002380118012e0432004b86398012e167e004b82308012e0a02004b812d82602004700190011c169400470b810011c2f7c004708250011c1a1c004706170011c184c0047060d0011c18bc00470a570011c1f140047012d0011c008c009701370025c23c4009701730025c2d8c009708ef0025c012c02770e2d009dc086c02770af3009dc2bc402770c73009dc121c02770207009dc115402770461009dc01541ce5013782d2804de17be01378683804de196601378477804de009601378716804de03ea01378579804de15e2013783048355a026b05c7009ac2bfc026b0009009ac05ec026b01f30505404c60c36013183c7804c60f1601318493804c61956013180b0804c6073601318344804c60f6a01318412804c61cba0131838f804c6176a01318230804c6087a013185ae80496015e0e3c808fc0494023f0411008f404961216012583ce804960f32012583f6804960c1a0125830b804960c260125837980496120a012583d9804960e5e012585ae8049616c2012583cb804960f36012585ef80496112a01258344804960a46012583da804960f5e01258412804961c3e0125844980496091e012583c7804960f160125830d804960a42012580ae804961cde01258092804c6026201358655804d6005201358057804d600be013580e7804d603b6013580f2804d6026601358226804d61cba01358230804d60612013586d882d520267077b0099c04ec0e0d) (ReplayFast.packedGroup 3 0x4b8025801b60282006d8727801b6025a006d8094801b60256006d83e2801b61966006d8473801b61036006d8045801b603de0af68025c054c009706770025c2d84009707970025c1e6c00970e2b0025c13a40097061b0025c242c0097079d0025c1e64009707ed0025c1e3c0097078b0025c1f9c009707870025c38c4009704890025c012c00db07450036c113400db01370036c016c00db014d0036c04ec00db014b0036c00fc00db0e4d050e4012e02a6004b833b8012e16c2004b83cb8012e0f36004b87158012e09d2004b830d8012e1216004b83ce8012e0f32004b83f68012e0f1e004b83c58012e0fce004b83c38012e0912004b83168012e0c56004b82378012e072a004b82908012e027e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b80288012e0f46004b82748012e0c36004b84858012e0f3a004b83cc8012e0fda004b83c78012e0f16004b83f38012e0f0e004b84828012e112a004b83448012e0a46004b83da8012e0f5e004b84128012e022e004b870f8012e1126004b83d98012e0922004b82478012e0c2e004b83098012e0c1a004b83408012e08ca004b80a98012e0cf2) (ReplayFast.packedGroup 0 0x12e16c2004b83cb8012e0f36004b85ef8012e1752))))
def a15 : List (Nat × Nat) := [(17,0xfd07c03c018009f0498200080037), (37,0x3f418009d04982000f2071026810006e01f), (43,0xfa05f02f012603a), (114,0x2fc0bc04982000fe07903881b80bc037), (143,0x32e97e02e00fd04e824c10007903881b809e04c), (146,0x1c0c1c808003f81c80e206e03201780a004f01f00bc02200e), (152,0x6af0b0038012608003f81e40e206102f013c09a020), (153,0x16008802000e206102f014009a045017808002200e), (154,0x7f03c81c40920370100064028011), (155,0x8803f41c80dc064830013a093038814009a045020008003e00e), (157,0x1abc23c0ff05e024c0f805e010007c02c00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117002ec38c400bb0491002ec32ac00bb0ac7002ec014400bb01d5002ec073c00bb0e81002ec283c00bb0461002ec02bc00bb0e250280401460c1a0051830b801460c260051837980146120a005183d7801460dea005180ac80146036200518231801460a16005185b0801460f2e005183cd8014617be0051844a801460d1200518291801460f6a0051841280146112600518485801460f3a005183cc801460fda005183c780146142e0051850a8014601320051822d80146015e005185b4801460a020051831c801461c6e0051814f80146128609448025c1a14009706810025c26440097070f0025c24b412b1003f8485800fe16c2003f8482800fe1c3e003f83cb800fe0f36003f83d7800fe0e36003f830d800fe19ce003f8715800fe09d2003f83ce800fe0f32003f83f6800fe0f1e003f83c5800fe0fce003f83c3800fe022e003f8718800fe1946003f8285800fe0caa003f85ef800fe112a003f8344800fe0a46003f83da800fe104a003f8449800fe0922003f8247800fe0c62003f8316800fe0c1a003f8340800fe08ca003f80a9800fe0cf2003f8658800fe089a003f801f8012e0a42004b84ac8012e14c6004b83b08012e033e004b80f28012e0352004b80fd8012e08d6004b87408012e1c9e004b82308012e0296004b81728012e0eae004b82428012e1ada004b830082622007f0655001fc32c4007f044d001fc186c007f0755001fc2cac007f0b29001fc10dc007f0731001fc32ac007f01b3001fc0064007f00bf001fc289c007f01cf04144008e1216002385b08008e0c1a0023830b8008e0c26002383798008e120a0023808b8008e1c3e002384498008e0f5e002382488008e0f3a002383cc8008e0fda002383c78008e0f160023837a8008e0e36002383408008e0c36002382e38008e0046003f8673800fe0096003f8651800fe00a2003f8232800fe0cf2003f802e800fe0976003f801f8022e00ce008b84318022e16520520801fc1ebc007f090b001fc2d84007f0e1f001fc045c007f0681001fc1244007f060d001fc224c007f0465001fc19e4007f008b001fc1cc4007f0153001fc1e74007f0799001fc1fb4007f078f001fc1e2c007f061b001fc328c007f0797001fc1e6c007f071b001fc339c007f0e2b001fc13a4007f07e7001fc1e1c007f0e31001fc2f7c007f0895001fc1a24007f0523001fc1ed4007f003f0071c067c01c701d50071c298c01c70e470071c148401c700bf0071c2ca4198d005d8485801760f3a005d83cc801760fda005d83c7801760f16005d830d801761946005d85b0801760f2e005d83cd801760e36005d8673801761c56005d8274801760fce005d83c3801761c62005d82d28017600c2005d801b80176007e005d802e8038e033e00e385038038e14c600e38002814820117008b0071c242c01c7079d0071c1e6401c707ed0071c1e3c01c7078b0071c186c01c70ca30071c2d8401c707970071c1e6c01c7071b0071c339c01c70e2b0071c13a401c707e70071c1e1c01c70e310071c18b401c7062b0071c2cac01c706ed0071c148401c7044d0071c298c01c7019f001f4022e02a6008b84858022e0f3a008b83cc8022e0fda008b83c78022e0f16008b830d8022e1946008b85b08022e0f2e008b83cd8022e0e36008b86738022e1c56008b82748022e0fce008b83c38022e1c62008b86558022e10c6008b800c8022e007e008b802d8022e033e008b85138022e14c6008b82908022e1656008b8002812ea00a3090b0028c1e7400a307990028c1fb400a3078f0028c1e2c00a3061b0028c183400a306170028c184c00a306f30028c1c6c00a30ce70028c012c00a30ca30028c2d8400a309050028c387c00a307970028c1e6c00a307af0028c38ac00a30bdf0028c225400a306890028c148c00a307b50028c209400a30bdd0028c1f3c00a304630028c06c400a301590028c014401170a150045c285c0117045b0045c11f4011700990045c2da4011706750045c01b4011706390045c24dc0117043b0045c022c01c702510071c12ec01c70cab0071c210401c700af0071c2f341ce5008b84858022e0f3a008b83cc8022e0fda008b83c78022e0f16008b830d8022e1946008b82748022e0fce008b83c38022e16c2008b83068022e0c2e008b83098022e0de6008b84828022e022e008b83d78022e0e36008b86738022e1c62008b870f8022e0f2e008b83cd8022e0cbe008b83ac8022e1e06008b821b8022e1956008b84318022e144e008b802d800fa00db045b0036c1ecc00db090b0036c1e7400db07990036c1cc400db00bf0036c02ac00db0cc70036c140400db03750036c096404b9005185b0801460f2e00518485801460f9e00518306801460c2e00518309801460de6005184828014617ba005183ce801460f32005183f6801460f1e005183c5801460c360051838d8014619ce005180258014619460051870f801460f36005183d7801461c5600518274801460fce005183c380146022e005187188014617be005185d480146112a00518344801460a46005183da80146104a005183d9801460c5a005183158014603aa005181168014603ae0051801f80146089a005180338014600c200518431801460a420051825d80146072600518376801460e6200518028801b601ca006d83d1801b60822077c8028c118c00a306450028c19d400a307590028c2da400a304370028c02cc00a305a90630400fe1c56003f85ef800fe1752003f8244800fe1d02003f8076800fe01c6003f801f801460f4600518739801460cd6013a8025c13a40097061b0025c242c0097079d0025c1e64009707ed0025c1e3c0097078b0025c1f9c009707870025c2d84009709050025c045c009707af0025c38c4009707970025c1e6c00970bdf0025c2254009706890025c148c009707b50025c2094009706770025c012c00a30bdd0028c1f3c00a3011f0028c2a9400a303970028c207400a301cf0028c32ac00a308610028c113400a3043b0028c094c00a30af90028c02e416d1) (ReplayFast.packedGroup 3 0x7cf002ec387c00bb079b002ec1c6c00bb061b002ec339c00bb0e2b002ec2f7c00bb0895002ec1a2400bb0523002ec1ed400bb0825002ec045c00bb079d002ec1e6400bb07ed002ec1e3c00bb078b002ec0174011707610045c3c0c0117046b0045c022c01c70a170071c285401c700990071c01b416d1008b83188022e0c5a008b80ea8022e03fa008b87408022e1312008b82308022e090a02e4802ec10dc00bb060d002ec185c00bb0613002ec1bcc00bb0905002ec1ebc00bb06f5002ec056400bb0463002ec242c00bb0b61002ec387c00bb0797002ec1e6c00bb071b002ec186c00bb0ce7002ec38ac00bb04e9002ec1e7400bb0799002ec1fb400bb078f002ec1e2c00bb07e7002ec1e1c00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b82918022e0f6a008b83d78022e104a008b84858022e0f3a008b83cc8022e0fda008b83c78022e142e008b850a8022e0132008b803682da200bb050b002ec195400bb060d002ec185c00bb0613002ec1bcc00bb0905002ec2d8400bb090b002ec1bd400bb003f002ec2f7400bb0463002ec1d6400bb07af002ec056400bb01b1002ec1e5c00bb) (ReplayFast.packedGroup 0 0x8b85b08022e0f2e008b83cd8022e17be008b844a8022e0d12))))
def a16 : List (Nat × Nat) := [(17,0x7e83e01e00c00498200080037), (31,0x30013c09c04c824c1000790388134080036), (37,0xf807003201800b804f0270132093), (40,0xb803e01e00c005c02a4126080024810006c011), (46,0x3e01e00c004f0270132093040010006c020), (54,0x1c5066830015a0a804981c4080031), (69,0x7142e00cd06002a012608003881a00a0040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39875a800e60d7a0039861c800e6126e00398241800e608f20039874d800e6087600398127800e6142e003985aa800e619460039809c800e60bae003982d2800e6007200518006801461456005180fa8014603f6005184ff80146006a0051802281482001b050b0006c194c001b04e90006c186c001b090b0006c1e74001b07990006c1fb4001b078f0006c1e2c001b07e70006c1e1c001b0b610006c1e5c001b079b0006c2f7c001b0ba90006c2414001b01170006c387c001b08930006c2254001b07af0006c1a24001b05230006c1ed4001b071b0006c18c4001b062d0006c1214001b0e4b0006c0b94001b07a30006c1184001b030d0006c339c001b0e310006c38ac001b0061063840026007e00098011800260c2e00098306800260c260009837a8002616c2000983cb800260f36000985ef800260de60009848280026112a00098344800260a46000983da800260f5e0009841280026112600098248800261216000983ce800260f32000983f6800260f1e000983408002608c6000980d88002602b20009833c800260012000d866380036001a0051850b80146142a00518045801460132005185b4801460cea0051812883842001b06810006c2414001b04910006c1834001b08930006c118c001b06790006c05ec001b06170006c184c001b06f50006c06c4001b050b0006c13a4001b061b0006c242c001b079d0006c1e64001b07ed0006c1e3c001b078b0006c1f9c001b07870006c2d84001b07970006c1e6c001b0bdf0006c2254001b06890006c148c001b07b50006c1ebc001b08250006c045c001b01d70006c076c001b01fd0006c2c5c001b09890006c16fc001b04850006c0144001b011f0006c194c001b07310006c003402530c610094c02cc0253006d05b44047e0f1e011f83188047e0c5a011f81718047e05ca011f82288047e08c2011f81528047e16ba011f87308047e0156011f856c8047e16ce011f81288384200a3050b0028c242c00a3079d0028c1e6400a307ed0028c18c400a3062d0028c191400a306750028c19ac00a302e30028c0b9400a30b550028c114400a304610028c0a9400a30bf90028c2d7400a30ad90586400260d0200098306800260c2e00098309800260de600098482800260922000984498002608c60009833c80026007e000980bd8002600460009837a800260012005180288047e03a2011f80fe8047e162e011f848d8047e00e6011f80768047e0cee04d08028c1a0400a3060d0028c185c00a306130028c1bcc00a309050028c124400a308930028c118c00a306790028c1ebc00a306f50028c056400a301b10028c142c00a3008b0028c194c00a100ed8226803b600e600ed840e81342007f0023001fc142c007f04e9001fc186c007f090b001fc1e74007f0799001fc1fb4007f078f001fc1e2c007f07e7001fc1e1c007f0617001fc1834007f0613001fc1bd4007f0b61001fc1e5c007f079b001fc2f7c007f06f3001fc2414007f0895001fc1a24007f0523001fc1ed4007f07af001fc2094007f0117001fc224c007f0491001fc1c6c007f0681001fc12ec007f0655001fc00fc01db04490076c19dc01db00ed008fc118c023f06e9008fc0564023f0679008fc1d64023f011f0094c2a94025303970094c2074025304370094c073c02530cab0094c21840253044d0094c1c0c0253043b0094c339c02530e310513403b60cee00ed8285803b60caa00ed8274803b60c3600ed8485803b60f3a00ed83cc803b60fda00ed83c7803b60f1600ed83f3803b60f0e00ed85b0803b60f2e00ed83cd803b617be00ed8482803b6112a00ed8344803b60a4600ed83da803b60f5e00ed8412803b6022e00ed870f803b6112600ed8247803b60e3600ed8677803b617ba00ed8658803b6199200ed80a9803b6089a00ed814b803b6052a00ed8673803b60a4200ed8655803b61c6200ed8715803b600ba00ed8071803b6039e00ed80f2803b6026e00ed823781c1a01c708290071c20ac1035005d8285801760caa005d8485801760f3a005d83cc801760fda005d83c7801760d12005d830d8017608b6005d805c80176017e005d80578017616d2005d85b3801760a02005d871b801760496005d87128017618720f1c801fc008c007f050b001fc1954007f0617001fc1834007f0613001fc1bd4007f0b61001fc1e5c007f079b001fc2f7c007f06f3001fc2414007f0895001fc1a24007f0523001fc1ed4007f07af001fc2094007f090b001fc387c007f0893001fc123c007f079d001fc1e64007f07ed001fc1e3c007f078b001fc1c6c007f061b001fc328c007f003f002ec017401c70cef0071c2f7401c7070d0071c32c401c701530071c113401c7028d0071c0a2401c705210071c32ac01c7085d0071c39bc01c701870071c298c01c700190071c079401c701a70071c393c01c70a290071c11f401c701bf0071c06dc01c70b690071c239c01c7081b0071c19d401c70c1f0071c116c01c700bf0071c24dc01c7063905b340176007e005d8485801760f3a005d83cc801760fda005d83c7801760f16005d830d801761946005d8285801760caa005d8306801760c2e005d8309801760de6005d8482801760f5e005d83d9801760922005d837a8017608c6005d80ac801760eb2005d821b8017600ba00e386558038e158e00e387388038e16ba00e380148038e015e00e3800f8038e039e0050800fc2894003f001f0507401760d0a005d834080176124e005d84c881d82007f090b001fc1e74007f0799001fc1fb4007f078f001fc1e2c007f061b001fc328c007f050b001fc1954007f060d001fc185c007f0613001fc1bcc007f0905001fc1ebc007f0b61001fc1e5c007f06f5001fc18c4007f062d001fc00fc00bb0bdd002ec1f3c00bb0463002ec06c400bb0159002ec1d6400bb0437002ec017401c7044d0071c218c01c7070f0071c3c0c01c7046b0071c1cc401c705cf0071c022c01c701d70071c07f401c709890071c28b401c704850071c16fc01c702e30071c1144146d) (ReplayFast.packedGroup 4 0x1cc185c0073060d001cc184c007306f5001cc2414007307af001cc054c0073050b001cc2d8400730797001cc1e6c00730bdf001cc225400730689001cc148c007307b5001cc20940073090b001cc1e7400730799001cc1fb40073078f001cc116c007300390028c2da400a30ad90028c06fc00a300b90028c02cc00a305010028c285c00a30cc70028c2d9c00a3029f0028c11e400a306530028c092413750039822d800e60a1600398482800e6092200398485800e60f3a003983cc800e60fda003983c7800e60f160039830d800e600720051865580146017e005180578014616ce00518280801460ca60051831c80146053e0ef0801cc116c00730905001cc1ebc00730153001cc142c00730b61001cc1e5c0073079b001cc2f7c00730893001cc2254007307d9001cc1a2400730523001cc1ed400730825001cc1ecc0073061b001cc00e400a307310028c06cc00a300ab0028c285c00a305010028c06dc00a3070b0028c096400a308e70028c1f1c00a304770028c0ad400a30ea90028c0a9410bd00398482800e60f5e003980a9800e60ba200398285800e616c2003983cb800e60f36003985ef800e6112a00398344800e60a46003983da800e6104a00398485800e61c3e00398449800e60f6600398247800e60f3a003983cc800e60fda003983c7800e60f1600398318800e60c560039830d800e60ca600398124800e61c6e0039831c800e61c2a))
def a17 : List (Nat × Nat) := [(4,0x7e83e01e00c00498200092040), (6,0x4781800a904981e40ee04001d80d803a019), (15,0x4400a003000e804401c008), (28,0x2e00fd07803241800bc04982000f204d02000d8062019), (31,0x7e83e01e00c00498200080018), (46,0x3f41920c005e026412607102000d8062011), (113,0x1d58e0617007202000f20710370134060011), (118,0x6683001780930200084032011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22d0001c073c000701d70001c0764000701db0001c0784000701e50001c07f40007001d0001c000c002f00170034c32ac00d300bf0034c02bc00d30b670034c01840a010017830b8005e0c1a001783098005e0dea001784828005e0f5e001780a98005e0a16001785b08005e0f2e001783cd8005e17be0017844a8005e0d12001782918005e0f6a001784128005e1216001783ce8005e0f32001783f68005e0f1e001780348005e0a02001780308005e0e62001780d98005e01660017800b82da200d3045b0034c185c00d3060d0034c184c00d306f50034c241400d307af0034c054c00d3050b0034c2d8400d307970034c1e6c00d30bdf0034c224c00d306890034c148c00d307b50034c242c00d3079d0034c1e6400d307ed0034c1e3c00d300ab0034c2b6400d30b670034c005c00d306390034c3a7c00d3047b040d4000e0c1a0003830b8000e0c26000383798000e120a000383d78000e02a6000382858000e16c2000383cb8000e0f36000385ef8000e112a000383448000e0a46000383da8000e104a000384858000e1c3e000382478000e0f3a000383cc8000e0fda000383c78000e00060069803b801a616ce00698329801a60c7200698030801a616ba006980348022e198e008b81248022e05a2008b800b8022e08f209b88034c054c00d304e90034c186c00d3090b0034c1e7400d307990034c1fb400d3078f0034c1e2c00d307e70034c2d8400d307970034c1e6c00d300290034c022c00d305210034c39ac00d30069004cc01cc1945008b80148022e02a6008b87378022e00fe01328034c13a400d3061b0034c242c00d3079d0034c1e6400d307ed0034c1e3c00d3078b0034c1f9c00d3071b0034c39ac00d3072b0034c01a419cd00778482801de0f5e007780a9801de0ba200778274801de0c3600778485801de0f3a007783cc801de0fda007783c7801de0f16007783f3801de0f0e007785b0801de0f2e007783cd801de17be0077808b801de11260077844a801de0a460077838d801de03660077800b801de195600778003801de13160077863d801de146200778303801de0b7e007785cf801de145a00778095801de036e007780bc801de02e600778290801de00ee008b82688022e0e56008b86738022e1c620e42803bc006400ef08ef05144005e0ba2001784858005e16c2001784828005e022e0017870f8005e0f5e001783d98005e0f3a001783cc8005e0fda001783c78005e0f16001783cb8005e0f36001782448005e0c360017800b801de1946007782d2801de00ee008b80c38022e11de008b82908022e02e6008b80228022e1312008b82f88282200ef090b003bc1e7400ef0799003bc1fb400ef078f003bc1e2c00ef061b003bc328c00ef0b61003bc1e5c00ef079b003bc022c00ef0521003bc39bc00ef007703834022e1216008b83ce8022e0f32008b83f68022e0f1e008b83c58022e0c36008b86518022e0b4a008b85b08022e0f2e008b83cd8022e0e36008b84938022e008a008b86738022e1c56008b85728022e1d02008b87398022e08c2008b85998022e0242008b85ae8022e01de0528800bc2d84002f0797000bc1e6c002f072d000bc2a8c002f092b000bc11bc002f044d000bc1484002f0e6f03834000e0c1a0003830b8000e0c26000383798000e120a000383d78000e02a6000382e88000e09d20003830d8000e1216000383ce8000e0f32000383f68000e0f1e000383c58000e0fce000383c38000e16c20003808b8000e091e000385b48000e037e000380458000e0e62000380d98000e0b52000385188000e000e000380018005e198e001783e28005e1cee001780968005e002e009982ef802661452009982688026608de072c8045c242c0117079d0045c1e64011707ed0045c1e3c01170b690045c142c011704e90045c186c0117078b0045c1f9c011707870045c2d84011707970045c1e6c01170bdf0045c1834011706170045c184c011706f30045c2414011708950045c1a24011705230045c1ed4011707af0045c2094011701170045c387c011708930045c1c6c011706530045c018401170b5d0045c022c01330ce7004cc026401730461005cc0c3401730529005cc2e041cd10099838d802660c3600998673802660a1600998306802660c2e00998309802660de600998482802660f6600998485802660f3a009983cc802660fda009983c7802660f1600998719802661cba0099847980266089a0099821e8026604ae009986e1832aa01170b5d0045c1a24011706310045c18b40117061b0045c38c401170e2b0045c022c01330e33004cc1d5c013302e7004cc1af401330451004cc0fb401330e61004cc039c00ad008b85ae8022e17be008b85d48022e08c2008b85088022e1cd2008b85fc8022e0f46008b8181839ca00c3050b0030c242c00c30b610030c241400c30e1f0030c224c00c308950030c1ebc00c307970030c1e6c00c305230030c1e7400c307990030c1fb400c3071b0030c186c00c30e250030c39c400c304610030c0c2c00c30ce70030c14a400c30e2b0734400761216001d83ce800760f32001d83f6800760f1e001d83c5800760c2e001d8306800760c26001d837a800760e36001d830d8007608be001d833a800760cd6001d833b8007616d2001d85aa800761946001d80df80076003a006184808018619ce006180308022e1b5a008b84b98022e16ce008b873882fe200c3090b0030c1e7400c307990030c1fb400c3078f0030c2da400c306170030c183400c306130030c1bd400c30ad90030c02cc00c305010030c39c416cd00398285800e60c2e00398306800e60c260039837a800e616c2003983cb800e60f36003985ef800e6120a0039844a800e60d1200398291800e60f6a003983d7800e6104a00398449800e61216003983ce800e60f32003983f6800e60f1e00398028800e6007200618325801860cea006185b48018615b20061805c8018601660061828080186198e006185b380186049209f48028c20a400a306f10028c06dc1035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x793001fc1e5c007f079b001fc38ac007f04c1001fc01c4007f0713001fc28f4007f017d047c400e611d600398248800e6091e0039808c800e6110200398070839a2004706b50011c11ec00470d6d0011c206c0047060504c4400760cee072c800bc1d4c002f092b0270400261216000983ce800260f32000983ca80026164e07f08001c242c0007079d0001c1e640007071b0001c1a24000706170001c184c0007060d0001c186c00070b610001c1fb4000705230001c1bcc000706f50001c1e5c0007078f0001c1ed4000709050001c1e6c0007078b0001c1ebc000708950001c2f7c000708250001c008c0007003f0001c002400070cef0001c2f74000700390001c074c000701d10001c07540007) (ReplayFast.packedGroup 2 0x1de0d0e00778342801de031e007780ca801de0326007785ab81f7a00e30b370038c1c4c00e30a3d0038c05f411f100698495801a60c2e00698306801a610ae006981a582e22007f08eb001fc1244007f048f001fc0464007f061b001fc2f6c007f078b001fc1e3c007f))))
def a18 : List (Nat × Nat) := [(1,0x3f41f00f0060024c100040), (4,0xbf20be05782a4126036), (11,0xfd04f0260126091030010404201e), (14,0xfd06e0274126091), (17,0x1d58e06178075839010007903881900b0047), (28,0x6af0bf039012608003f81e40e406e02f013408201f), (31,0xb0038013009304001e40a004f026810403e018), (40,0x1d58e0617007202000f2071037013c09a030), (48,0x2fc0c005782a412608003c81b8080036), (52,0x3f41c20de06803301920c5050024c12208e), (56,0x35785801c009304001e40bc050027813404001f), (59,0xd860e0049817c09e01f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x651003dc00b400f70e0b003dc01ec01030b310040c32a4010304750040c0454010308810040c38e41bc9007b8245801ee039a007b83d6801ee0ca2007b8463801ee1c66007b822c801ee1c16007b8248801ee0386007b823f801ee0d02007b8343801ee0d0a007b85be801ee170e007b85b2801ee185a007b846c801ee1c72007b836082b52005b01cd0016c23ac005b07ad0016c1244005b01c30016c1a04005b06870016c1a14005b0b7d0016c0c3c005b03130016c0c54005b002d003dc2e1c00f70b65003dc30b400f70ebb046c400b6039a002d83d6800b60922002d8247800b60386002d8598800b61952002d808a800b61102002d875d837920057090b0015c1e6c005707dd0015c3aec1951000f83d28003e1216000f83ce8003e0f32000f83ca8003e0c62000f83168003e001e002b83c5800ae0f1e002b83f8800ae0056002d83d7800b60fda002d8016801ee0ca2007b8508801ee1432007b8230801ee08a202e68015c242c0057079d0015c1e64005707950015c003c0057078b0015c1fc40057048b0015c1e94005706310015c18b4005700df0015c2844005706ff0015c00b40057002b003dc114400f707ad003dc2cd400f70651003dc0bfc05cd000f82cc8003e0b2e000f82458003e0f4a000f82488003e0c62000f83158003e0c36000f83f38003e0f0e000f805f8003e001e007b806f801ee046e007b8508801ee0dfe007b821e801ee1cb2007b8016801ee0042007b82cf801ee0b46007b859a801ee0f5a007b8655801ee11ea007b838f801ee0e22007b8238801ee05fe007b8187801ee0622007b817e801ee193e007b85af801ee0a22007b83ae801ee00f600818739802060f26008184938020609de008182ea802060f2e00818289802060f36008180408033601ba00cd8227803360b6a00cd82d6803360c9e00cd8066803860dce00e18088803861c360ddc806ec175401bb0c2b006ec28cc01bb08e7006ec088401bb060705114020616be008183c9802060f2e008183cd802060a2600818485802060f4a0081870f802060a2e0081864f8020601be00818248802061c1a0081828c8020616820081825c802061cd20081804080376044a08b48007c02fc001f04810007c122c001f07a50007c186c001f07b30007c1ebc001f000f006ec00b401bb0645006ec284401bb0461006ec03bc01bb00e9006ec329401bb0151006ec397401bb044d006ec036401bb0b5f006ec142c01bb0793006ec0a2c01bb08f5006ec0a4c01bb0285006ec197401bb0659006ec12e401bb0161006ec39f401bb0513006ec1cf401bb0c03006ec1cc401bb0e41006ec06641cd900d98328803660cae00d9839f8000a017f0459005fc122c017f07a5005fc1244017f0685005fc18c4017f062d005fc185c017f0613005fc18ac017f060d005fc1a04017f062f005fc186c017f00bf006cc1ecc01b307af006cc00b401b30a11006cc286401b30461006cc03bc01b300e9006cc114401b30ca5006cc39cc01b30e5d006cc034c01b302e7006cc0b8401b30645006cc194401b30655006cc195c01b307fb006cc1b2401b306cf006cc015c01b30151006cc0be401b30893006cc1bd401b306b5006cc21c401b30a83006cc2b4c01b303cb006cc109c01b303fb006cc25dc01b302d5006cc0afc01b309e504e94034e1ce600d383d28034e0f6600d382488034e0c2e00d382858034e0a2a00d386bf8034e1c0a00d383328034e085200d3802b8034e07e600d385418034e0e8e00d3856f838fa017f0599005fc186c017f07e7005fc1e1c017f0597005fc122c017f07a5005fc1244017f00df005fc2844017f043d005fc3964017f002d005fc0084017f0b35005fc1eb4017f08f5005fc1c44017f02ff005fc0c3c017f0313005fc0c44017f0315005fc1444017f0ebb028a401ee0b2e007b822c801ee0916007b83d2801ee0922007b8247801ee1216007b830d801ee0902007b805f801ee001e007b806f801ee046e007b8508801ee087a007b872c801ee005a007b8010801ee166a007b83d6801ee1956007b847a801ee0cda007b8553801ee0e3e007b8388801ee0eba007b8601801ee08e2007b817f801ee05fa007b85af801ee0a22007b8731801ee0f26007b8493801ee0e62007b8289801ee0b92007b861a801ee00f600d3870d8034e1aa20bdc8007c1e94001f06310007c18b4001f061b0007c1ecc001f07af0007c00b4001f0a110007c2864001f04610007c03bc001f04510007c0b9c001f0ca50007c2d7c001f050b0007c3974001f07930007c1134001f08f50007c0a4c001f02850007c0584001f0e7d0007c144c001f0c030007c08d4001f000f0069c39b401a701990506402fe0f4a00bf8247802fe121600bf8318802fe0c5a00bf830d802fe039e00bf80f2802fe017e00d383d98034e0f5e00d380168034e142200d3850c8034e08c200d380778034e08a200d381738034e194a00d385af8034e0a1600d3872e8034e0f2600d381458034e089a00d3847a8034e052600d3825c8034e02c200d3861e8034e1cfa00d382898034e17ba00d3811a804ca017f01dd005fc077c017f0597005fc122c017f07a5005fc186c017f00df005fc08dc017f0a11005fc10f4017f0e59005fc00b4017f0021005fc168c017f0b35005fc1eb4017f0cab005fc23d4017f0aa7005fc1c44017f0c03005fc0bfc017f02fd005fc1444017f0e73005fc249c017f087d005fc386c0a2500b98230802e600ea09568017c0714005f002f0637402ce0e6200b385af802ce1c4600b385ae802ce038a00b3801783072015704cb0055c133c01570cdb02664026608560099814d802660ce200998318802660c5600998373802660cba00998193802660eba009983278026605a60099816b81d0a011708eb0045c1c6c011706890045c18c40117062f0045c186c011704610045c0374011700d30045c0364011700e10045c39cc0117066b0045c0be4011702f70045c1b8c011703f10045c32dc011707390045c14740117088d0045c1cec0d79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4910040c123c010301c30040c11640103090b0040c18c40103062f0040c2cc401030ca90040c11d4010301150040c2204010305fb0040c17fc010305fd0040c327c01030de50040c2f74010305c30040c1e4c0103078f0040c1e2c01030081004dc38d401370e3f004dc1cc401370d95004dc2da401370f13004dc2c24013705d9004dc026c017f0a35005fc1154017f0bf9005fc3824017f0665017c4020617be0081847d8020609160081830d80206195a0081821780206064a008182148020608660081818d8020611ae0081872e8020602a20081846980206166e008180f380206166a0081862b8300a00f701cd003dc23ac00f707ad003dc124400f7048f003dc070c00f70459003dc231c00f7) (ReplayFast.packedGroup 2 0x6583c9801960f1e006583c58019611d6006582488019609160065830d801960cda0065818b801960ce2006583328019606320065818d801960cde0065873f8019612220065839a801961ce600658704801961cba00658601801961b3e0065803282cd20103007b0040c0734010308eb0040c1eb40103))))
def a19 : List (Nat × Nat) := [(7,0x12e04981fc0dc03601800bc05400b), (21,0xd0e10006283041780b8058024c0e004e), (22,0x2fc17009303f81bc08202f), (23,0x9701c409e03701800bc05201f), (50,0xe8265c078839019e0c105f02f415c09303f810406e030), (61,0x16e09303f81bc08202f), (64,0x1abc17c09303f81bc08202f), (69,0x3f41f20cc049810407e01f), (76,0x7e83e41c20c5060824c122040), (85,0x12805b02b815809c04981a005201c), (89,0x18d038a12e06082d815c0a804981c409e01f), (92,0x8003fc1ec0ee05b02b808203f), (105,0x1fc0be05b02b813e0930380100074036), (108,0x3f81fa0f005c82dc126040)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba90040c139c010307e30040c011c010300270040c064401030c2f0040c2e2c010300cb0040c08741441006b8650801ae0f56006b8332801ae1062006b83d3801ae1a6a006b84de801ae11d20c768033c1eac00cf06650033c1e9c00cf08310033c018c00cf07510033c113400cf0c050033c244c00cf0ca10033c241400cf05430033c131400cf05490033c29340101006383d28018e01d6006384868018e120a0063822c8018e0916006383408018e0d0e006383428018e16fa006385e78018e0d12006380358018e09b6006382a18018e0a8e006383db8018e00ce006383de8018e1386006386028018e19fa0063814e8018e193a0063827d8018e05a6006386008018e11aa006380318139200cf09050033c235c00cf08fb0033c2f7c00cf079b0033c1e5c00cf07930033c1e3c00cf078b0033c13ac00cf090d0033c136c00cf07a70033c194400cf048b0033c1a1400cf06810033c10ac00cf053b0033c020400cf043f0033c34f400cf0067004dc244c013704c5004dc23fc0137092d004dc2c94132100818482802060a760081846b8020611f6008185ef802060f36008183cb802060f26008183c7802060f160081822c802060c36008186008020600f60081805780206122600818262802060102009b86528026e051608d48040c2414010308d70040c23ec01030bdf0040c1e6c010307970040c1e4c0103090d0040c136c010307a50040c03ac010308910040c1ea40103002d0040c1164010300470040c3404010300270040c0644010304fb0040c2e2c010308ed0040c2ff41861006b83d5801ae0cca006b8418801ae0f4a006b8075801ae121a006b8448801ae0f52006b83d3801ae005a006b822c801ae1866006b8212801ae0862006b80358020600f60081848980206180a0081825580206098e0081826e802060a7a00818057802060102009b81458026e09ce009b80238026e004e009b80c88026e185e009b85c58026e0196009b810e82882010306510040c18c40103062d0040c184c0103062b0040c18340103032b0040c2c940103098d0040c1c84010309490040c0a9c010303e90174401ee121a007b8226801ee11aa007b8037801ee092a007b8251801ee00ce04968037c242c00df079d0037c1e6400df07950037c1e4400df078d0037c01ec00df0cbb0037c01bc09ad007b803c801ee00c604e08035c243400d704d90035c129400d709030035c14e400d700790602400b60916002d8340800b60d0e002d8342800b616fa002d85e7800b60d12002d80e6800b60386002d8016801ae0f5e006b8482801ae121a006b801b801ae00d6007b803d8020611b2008182a080206165a008182a18020609b200818616802060f96008183c38020618660081823a8020617ee008180408026e0862009b841a8026e0a72009b803c83012010309050040c150c010307ab0040c1994010307a70040c1944010307510040c0ca40103044d0040c3014010309030040c1b9c01030d2f0040c34d401030b130040c26a4010309ed04a0401ee039a007b8016801ee0f5e007b83d5801ee00d6007b8332801ee0f4e007b8328801ee0916007b80e1801ee006e007b8486801ee120a007b80e4801ee0396007b823f801ee102e007b8226801ee1226007b8602801ee1206007b8656801ee157a007b8650801ee19b2007b816c801ee00f60081826d80206098a008186008020609f6008181458020619aa04e4803dc1b9c00f70887003dc27c400f70743003dc239400f70475003dc0f1c00f70d41003dc2e1400f709c1003dc22dc11a1006b8245801ae0386006b8016801ae039a006b83d7801ae006e006b8482801ae0f56006b83d3801ae0d12006b830b801ae0c26006b8306801ae0c36006b85b0801ae0dea006b8292801ae0f2e006b8619801ae0f36006b824e801ae1662006b85f6801ae08ea006b8373801ae0842006b84f8801ae162606bc801bc2414006f07ab001bc1ea4006f07a7001bc1c6c006f0617001bc184c006f060d001bc186c006f0831001bc0c04006f02ed001bc0bbc006f06f5001bc329c006f0525001bc339c006f0c33001bc1274006f0915001bc3404006f0bed001bc13c4006f06e7001bc1084006f03cb04cc400b6039a002d8475800b60f5a002d801b800b60622002c801bc01ec006f01cd001bc23ac006f07ad001bc1244006f01c3001bc11fc006f0459001bc122c006f0681001bc1a1c006f0685001bc2df4006f060d001bc186c006f0081001bc1e6c006f0b87001bc2d94006f0797001bc30b4006f0793001bc2364006f078f001bc2d7c006f078b001bc0194006f0871001bc00dc00d706450035c0c7400d7031f0035c0c8400d7065d0035c196c00d70e550035c397400d70e3f0035c3a9c00d70bdb0035c244400d701510035c2cd400d70b690035c3c4c00d7006b004dc22bc013701ff06b0401960f360065839d801960e82006585ad801960dd20b6a801bc01ec006f0081001bc1e6c006f0797001bc1e4c006f0b5f001bc170c006f078f001bc1e2c006f01c3001bc1a04006f0687001bc1a14006f0b7d001bc23ac006f0b87001bc30b4006f08d9001bc0734006f0b65001bc1eb4006f0491001bc0724006f009f001bc122c006f0631001bc18ac006f061b001bc0194006f0e35001bc32b4006f042f001bc0c94006f0429001bc10cc006f031b001bc1774006f08d7001bc2b3c006f0e5d001bc29cc006f0151001bc234c006f0f07001bc182c006f0bdb001bc2cd4006f064f001bc16ac006f0c03001bc00dc0137044f004dc1694013707f3068b401960f26006585af801960b86006584758019609220065822c80196091600658398801961b2a006580538019600ca009b804d802fe091a00bf8656802fe085e00bf8192802fe085200bf8219802fe0bba00bf846b802fe1cba00bf80a8802fe1c1a00bf8787802fe11a600bf83a9802fe021e0102804dc23ac01370491004dc38fc01370ebb004dc0b7401370323004dc391401370e29004dc397401370753004dc395c1669) (ReplayFast.packedGroup 3 0x318448800c60f56003183d4800c6005a00318484800c60dce00318443800c613e200318227800c60e8600318472800c6078e00318394800c612ba003184e0800c6090a00318235800c608de003181d5800c6148a0031810f800c6044600318115800c6145e0031868e800c610de0031851f800c611c200318047800c61472003180188126a00c707ab0031c199400c707a70031c194400c708310031c1e9400c700eb0031c243400c708910031c1ea400c7002d0031c116400c706810031c1a1c00c706850031c2df400c700630033c328400cf07510033c0ca400cf044d0033c116c00cf09130033c301400cf00670035c01ac010304c70040c1e84010304dd0040c12ac01030aa90040c29340103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9050018c1eac006307a70018c20c4006306510018c1994006300630018c205c0063044d0018c244c00630c050018c1d7c00630cad0018c2af400630ca10018c33640063045b0018c0b64006300310033c136c00cf0c010033c131400cf04fb0033c2aa400cf0cd50272400c60f4a00318398800c60b8a00318042800c6089a00318489800c601d6) (ReplayFast.packedGroup 0 0x18c24340063))))
def a20 : List (Nat × Nat) := [(22,0x4981fc0de02f), (24,0x3880c104981fc08002f), (27,0x7101fc0bf04981c008002f), (50,0x1ab838a0e5), (55,0x1c009e04e024c042011), (61,0x3880e0057024c120021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdf0023c23ec008f062b0023c18bc008f09e50023c00dc008f043b0023c332c008f00af05064009e0e360027830d8009e0032002786748009e0042002783d78009e16c2002784858009e0a42002787178009e093a002780148009e0f2e002783cd8009e17be0027847d8009e1c3e002785c08009e11260027844a8009e0a46002783ce8009e0f32002783f68009e0f66002782488009e005a0027822c8009e0d12002783168009e1c92002782938009e0cee002780138011e147a004783838011e08de004780188011e0a4a0047801b8011e1996004780928011e08c2004780758011e01d2004785af8011e1ce60047802b8011e17a6004781f981af2006f06e7001bc108414bd003183cb800c60f3600318485800c602ea0031847c800c602fa0bdc8013c1834004f06810013c1234004f02350013c1ccc004f08d90013c1b9c004f07250013c21c4004f0e7f0013c297c004f045b0013c11bc004f03970013c1bf4004f06790013c11ac004f03b90013c2b7414d900198010800660f5e001985b080066121600198290800661c5e0019824e80066005200198274800660c36001983ce800660f32001983f6800660f1e001983c5800660fce001983c3800660f2e001983cd8006617be0019847d800661c3e001985c0800660d1200198291800660f6a0019844980066112a001983d98006609220019822c800660c1a00198340800660032002782468009e046a002781198009e0e660027846c8009e0ebe002783928009e10e20027873f8009e08b6002780008009e011a002780cc8009e004e00318398800c6135e00318536800c61cce0031823c800c6075e003183e0800c61ada0031804382e82004f06e70013c0ac4004f06610013c2574004f0a530013c11ac004f051f0013c061c0df900198010800660f5e001985b080066121600198290800661c5e001980148006609d20019830d800660f3a001983cc800660fda001983c7800660f16001983f3800660f0e001983cb800660f36001985ef8006611f60019870f80066170200198449800660f660019824880066005a00198245800660c1a00198340800661cda00198115800660332001980f280066004a0019846c800660e4a001984388006600020019822d80066015200198052800660e6200198278800661c4e0019800c8009e18d20bec800cc2d8400330797000cc1e6c00330bdf000cc0084003307af000cc242c00330e1f000cc2e0400330689000cc148c003307b5000cc224c00330895000cc1e7400330799000cc1fb40033002d000cc122c00330617000cc184c0033060d000cc1bcc003309c9000cc392c00330e69000cc19d400330d59000cc291c00330461000cc121c00ad0001848580006003e00018506800060032000184878000600020bdc8012c123c004b00af0012c2854004b001f0012c2834004b01270012c006417b9002180168008608b200218245800861216002183ce800860f3200218344800860c36002183d2800860f4e002183d4800860f560021848280086112200218075800860062002185b0800860fda00218274800860a4600218653800860a4a002183cb800860f1e002183da8008618660021832b800860f36002183c580086093a002185ef800860fce0021848a8008617da0021847d800860f0e0021844380086089e0021801b80086084200218211800861996002182908008600f6002180b4800861986002180138008606020021802380086153e0021821b800860042002586b480096188a00258278800961cca0bfc8010c22440043002d0010c185c004306130010c18340043043d0010c0094004300210031c2a8400c7090f0031c1f1400c704710031c27f400c705a70031c085c00c701cf0031c2ba400c70c290031c17ec14290047824e8011e16c2004783cb8011e0f36004785ef8011e11f6004782108011e1996004782118011e0a42004780b48011e09d20047830d8011e1216004783ce8011e0f32004783f68011e0f1e004783c58011e0fce004783c38011e0cae004782eb8011e08b2004783188011e0c5a0047830b8011e0c26004783068011e07d2004781c78011e05d2004783e08011e08a20047867f8011e0e62004787328011e09e2004785fc8011e1aaa004786b48011e17760047801281f12004f00310013c1164004f09050013c1494004f0c330013c122c004f061b0013c1274004f0bed0013c00dc004f04230013c01ec004f0cc30013c2d84004f07970013c1e6c004f0bdf0013c23ec004f04210013c332c004f05210013c05a4004f07a70013c195c004f0ca70013c1e94004f00eb0013c2434004f08910013c1ea4004f071b0013c339c004f09590013c011c004f00270031c064400c7070f0031c11ac0ed100378482800de006200378292800de09160037830d800de18660037824e800de17da00378373800de16c2003783cb800de0f36003785ef800de11f6003783d3800de0cae00378653800de121a003783d5800de0f52003783d2800de005a0037822c800de006e006386658018e00c6006781808019e05be006781778019e10c6006784d38019e155e006783b58019e1986006781c68234200c709050031c149400c706e70031c1eac00c7066b0031c30cc00c7049d0031c1e9c00c706570031c242c00c7079d0031c1e6400c707ed0031c224400c707a50031c1c6c00c706310031c18b400c7061b0031c2c4c00c700630033c1cc400cf0bfd0033c1c5400cf0cff0033c0ba400cf0cef0033c34bc00cf0bd90033c0e2400cf038f0033c01ec1985006383738018e0f56006383358018e0d12006383168018e195e006384668018e186e0063844282662006f0905001bc00c4006f0525001bc122c006f061b001bc30cc006f049d001bc2fb4006f06e7001bc1eac006f066b001bc1e9c006f0657001bc1e94006f00eb001bc2244006f002d001bc1204006f0909001bc233c006f09f1001bc00dc00c707310031c239400c70b130031c26a400c704850031c232c00c70a450031c344c09e1) (ReplayFast.packedGroup 3 0x787348001e08c2000780758001e01de000785af8001e194a000787198001e1cba000783298001e0e06000783988001e000e004780548283a00370027000dc079400370199000dc1c6c0037061b000dc006400370ce9000dc0084003707af000dc2d840037090b000dc148400370e2f000dc127400370029000dc1e5c0037079b000dc2f7c003708fb000dc224c003707b3000dc12440037048f000dc00b40037048b000dc183400370681000dc2fb400370047000dc0e5c0037051f000dc19e400370063000dc236400370421000dc39fc00370e67000dc116c003704f1000dc006c1419006380578018e046a006383bd8018e027a0a128023c19dc008f049d0023c2d84008f07970023c1e6c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7824e8001e0052000784858001e0f3a000783cc8001e0fda000783c78001e0f16000785b08001e0f2e000783cd8001e1c3e000785c08001e11260007844a8001e0a46000783d98001e005a000782458001e0c2e000783098001e0c1a0007830d8001e0a42000787178001e0032000780138001e0456000780cc8001e0036000783798001e0e66) (ReplayFast.packedGroup 0 0x780108001e0f5e))))
def a21 : List (Nat × Nat) := [(0,0x1974afc1c5088024c0a0030010007402200e), (3,0x70030012609003f810005e020), (16,0x1c404981fc08002f), (18,0xd6065d0e285c022008003881b80a002f010007402200e), (24,0x32e87141c009303c81840ba059), (27,0x3f41f20f106e0274126090)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2985ef800a611f600298485800a6004200298449800a60c1a0029830b800a60c2600298379800a60d1200298291800a60f6a002983d7800a600ce00298016800a609160029844b800a6008e00298116800a600be0029846c800a6045e00298111800a60052006b8274801ae0c36006b83ce801ae0f32006b83f6801ae0f1e006b83c5801ae0fce006b83c3801ae112a006b83ec801ae022e006b8342801ae0c16006b8668801ae16be006b8719801ae08c2006b86f3801ae1422006b8228801ae167a006b8242801ae0ff6006b857d801ae0d6a006b82e7801ae0f8e006b8398801ae0122006b854b813c200cf015b0033c055417b9005b85b08016e0f2e005b83cd8016e17be005b847d8016e0d12005b82918016e0f6a005b84858016e0042005b870f8016e1126005b844a8016e0f3a005b83cc8016e0fda005b83d98016e0922005b83188016e0c2e005b83098016e0c56005b83068016e0d02005b822d8016e0152005b80578016e014a005b83988016e11b2005b82788016e0c72005b83928016e10e2005b87138016e091a005b82138016e085a005b82938016e14e6005b83798016e0c16005b87258016e004e005b80238016e0c9e005b810d8016e045e005b81188016e0cce005b83398016e16aa005b82688016e18c6005b86888016e1a5a005b85ee8016e08fa005b86598016e12ee005b80b88016e08f209888013c0084004f08930013c242c004f079d0013c1e64004f07ed0013c2d84004f07970013c1e6c004f0bdf0013c2254004f06890013c148c004f07b50013c392c004f060b0013c1ecc004f04910013c1c94004f0e270013c1234004f060d0013c1a04004f08710013c1ebc004f0e1f0013c2e04004f002d0013c1174004f001b0013c194c004f065f0013c08bc004f050b0013c12ec004f0c5b0013c2bec004f08ad0013c03ac004f0cb30013c2f74004f04790013c22cc004f047d04bb40066000e00198010800660f5e0019824e800660052001985b0800660f2e001983cd8006617be0019847d8006612160019870f80066170200198344800660a46001983da8006611260019844a800660f660019824880066005a0019822c80066091600198318800660c2e00198309800660c1a00198340800660c5e0019800c8009e00b60027810b8009e0142002780e78009e004e00678033801ae0c8a006b8324801ae0036006b8035802060de60081844b802061cd20081802f8020608c2008180748020611b2008187398020602a20081817c8020600ae008183928020610e20081855f80206084e008183718020614da00818471819e200d700210035c127400d707af0035c00a400d700070035c006400d702170035c016c00d700a10035c009c00d700670035c006c00d707310035c242c00d7079d0035c1e6400d707ed0035c1e3c00d7078b0035c00b400d7061b0035c198c00d706570035c12ec00d7050b0035c03ac1cbd006780108019e0f5e006780148019e09d20067830d8019e1216006783ce8019e0f32006783f68019e0f1e006783c58019e0fce006783c38019e16c2006783cb8019e0f360067870f8019e17020067808b8019e11260067844a8019e0a46006780168019e08b2006782458019e0c2e006783098019e0882006783068019e008e006785f68019e0846006780318019e1d02006786f38019e142200678033801ae0a16006b86ca801ae192a006b8732813c200cf04510033c13a400cf061b0033c242c00cf079d0033c1e6400cf07ed0033c1e3c00cf078b0033c1f9c00cf07870033c2d8400cf07970033c1e6c00cf0bdf0033c1a2400cf05230033c1ed400cf01170033c224c00cf08950033c18c400cf062d0033c185c00cf06130033c183400cf08c70033c0b9c00cf02e30033c0c0400cf03e10033c2d5400cf0d6d0033c025400cf008903e24018e0dce0063822c8018e0d120063830d8018e08c2006380758018e01d2006385af8018e0eae0063838e8018e1ce60063835e8018e1cca006381f9839d2008f0b610023c1e5c008f079b0023c0084008f07af0023c242c008f0e1f0023c2e04008f08930023c2254008f05230023c1e74008f07990023c1fb4008f002d0023c122c008f06170023c184c008f060d0023c1bcc008f08970023c39a4008f04610023c03ac008f0e3305af4009e00420027824e8009e0f5e002780148009e000e0027800c8009e042e002785b08009e0f2e002783cd8009e12160027870f8009e1702002784498009e112a002782918009e0f3a002783cc8009e0fda002782488009e005a002782458009e0c2e002783098009e0c1a002780138011e008e006383798018e112e006387348018e08c2006380758018e1c660b5e8023c18c4008f062b0023c186c008f0bed0023c1b9c008f06770023c108c008f0ce30023c2a44008f03950023c193c008f09c10023c265c008f02c10023c0d8c008f06db04974009e00420027824e8009e0f5e002780148009e000e0027800c8009e039e0027810b8009e16c2002783cb8009e0f36002784858009e1c3e002785c08009e11260027844a8009e0a46002780168009e0036002783988009e004e004782928011e15260047832b8011e0976004782858011e01d60d6a8013c1924004f06450013c1e5c004f079b0013c2f7c004f08fb0013c1a24004f07b50013c242c004f0e1f0013c00b4004f048b0013c225c004f0e690013c017c004f04610013c03a4004f08d90013c338c02a1001b85b08006e0f2e001b83cd8006e0042001b83d78006e1216001b870f8006e1702001b84498006e112a001b82918006e005a001b82458006e0c2e001b83098006e0c1a001b83308006e0ca6001b83798006e0a16001b844b8006e01d60e68800cc13a40033061b000cc242c0033079d000cc1e64003307ed000cc1e3c0033078b000cc1f9c00330787000cc2d840033071b000cc18b40033062b000cc18bc00330001000cc39ac00330a0d000cc283c00330ce9000cc12ec0033043b000cc10dc003309eb000cc19141639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x61b0014c01cc005300ed0014c19dc19d1000b80108002e16c2000b84858002e17ba000b838d8002e196a000b83d78002e093a000b80338002e0032000b82268002e0f2e000b83cd8002e17be000b847d8002e0d12000b82918002e0f6a000b84498002e0f66000b82488002e005a000b82458002e0c2e000b83098002e0c1a000b83408002e0de6000b80238002e112e000b810f8002e045a000b81178002e00be000b846c8002e0e4a000b84388002e0052000b82938002e0792000b80358002e0e62000b87228002e0b9e000b80da8002e0016007f825d801fe1462007f80bd801fe0b7e0a2c8035c113400d708890035c109c00d705210035c2b3c00d7007f025d400a616c2002983cb800a60f36) (ReplayFast.packedGroup 0 0x738290801ce00f200738674801ce0cee081c8014c1c6c0053))))
def a22 : List (Nat × Nat) := [(5,0x1f00c005c024c12007f026010006002f), (12,0xc004982400fe05002000c005e020), (13,0xbf03001720a904981fc08002f), (19,0x3c41800b905802a412607f03e81e408002f), (20,0x7e83341800930200084032011), (35,0xbf03e01800b804981fc08002f), (45,0xe1060024c0fe04001880bc040011), (49,0xc6810007e83e41c80b804981fc07e02f), (51,0xd6065d0e2814409e011), (53,0x7e83e01e20ee07603401800a90498100042011), (57,0x15541fa0e006683001440a00498100042011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1940 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1940 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1940 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1940 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1940 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1940 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1940 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1940 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1940 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1940 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1940 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1940 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1940 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1940 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1940 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1940 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1940 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1940 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1940 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1940 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1940 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1940 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1940 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1940 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1940 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1940 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1940 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1940 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1940 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1940 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1940 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1940 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1940 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1940 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1940 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1940 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1940 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1940 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1940 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1940 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1940 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1940 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1940 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1940 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1940 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1940 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1940 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1940 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1940 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1940 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1940 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1940 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1940 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1940 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1940 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1940 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1940 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1940 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1940 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1940 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1940 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1940 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1940 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1940 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1940 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1940 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1940 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1940 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1940 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1940 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1940 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1940 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1940 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1940 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1940 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1940 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1940 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1940 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1940 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1940 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1940 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1940 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1940 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1940 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1940 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1940 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1940 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1940 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1940 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1940 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1940 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1940 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1940 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1940 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1940 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1940 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1940 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1940 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1940 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1940 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1940 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1940 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1940 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1940 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1940 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1940 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1940 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1940 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1940 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1940 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1940 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1940 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1940 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1940 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1940 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1940 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1940 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1940 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1940 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1940 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1940 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1940 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1940 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1940 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1940 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1940 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1940 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1940 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1940 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1940 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1940 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1940 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1940 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1940 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1940 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1940 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1940 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1940 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1940 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1940 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1940 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 52, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1940 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9076) : outRef i%2≠0 → outRef i/2<1940 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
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
      · by_cases he17_26 : i<1664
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
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
        · by_cases he26_30 : i<1920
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
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
              · by_cases he42_43 : i<2752
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
        · by_cases he44_48 : i<3072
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
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
          · by_cases he57_59 : i<3776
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
        · by_cases he62_66 : i<4224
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
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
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
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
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
        · by_cases he79_83 : i<5312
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
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
        · by_cases he97_101 : i<6464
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
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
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
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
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
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
        · by_cases he115_119 : i<7616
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
      · by_cases he124_133 : i<8512
        · by_cases he124_128 : i<8192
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
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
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
        · by_cases he133_137 : i<8768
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
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9076 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9076 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9076 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9076 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9076 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9076 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9076 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9076 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9076 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9076 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9076 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9076 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9076 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9076 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9076 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9076 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9076 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9076 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9076 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9076 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9076 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9076 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9076 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9076 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9076 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9076 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9076 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9076 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9076 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9076 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 20, newAt (1920+i.val)<9076 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1940) : newAt i<9076 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
