import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3d9245c913643291324314290fe90b00fe40af4fe090c024c3a941953a6c1923a68c4917389541640b05908a40d8fc87dd10ac42c27cc9fb0ac02af27d49f40ab07d31f9418906207d51f5018510d417305c82940a4c41f05b028e0d183570d1c3410d002830a0823208c41670584160 else 0xd882cb0b2025257b411d57e811a57c55ef91f247491aa45f914243590a24138fe0cb7352921447f94c34804c5a317cc573188c583174c6a3178c6191a645e90d24278fdc9d33f289dd28009fe91a244e90cc7a639fc628182cf93182861842886173dd45fc3dd115b186cf7f4229089) else (if page < 3 then 0x4cf93405ffa4cb922a46e919245490e98dd46a11a563b90b442cd0bf5bb18e03eb0fab3ed56813ec58d1922647f91b643990ae4168ff0c7f31f0c7d325cc7e324cc952d0cb422d316e126a09b3269d67926bd7f559dd67318f56dd5d1166f59b96da5b64413113044f11483650d915fb else (if page < 4 then 0x5009f6f874d2ff4b9dd6e754a0fe7541d60757dd4b7592173758dd4d83c9d5d8509c727499cef741dd067bddce56fa9b116c41d246be9c557159bdb6f65b176c1d5835611888561988a623592d936a4d8933a4b2923648391ee471915e43d900143750e5444933248b919643b9061337 else 0x8ef626389963a88db222c88e636587621d78d361b086261888c8a30c84361148b75fac7ec63007d062d57cfdd7e7601d7975f179b5e557985e69bfc8a7e29e6c9db268a6a2988a5e292583960c801955d55795d257515cf575d5c757461aa574e02685e217585f61d285da21b85ea1d0))) else (if page < 8 then (if page < 6 then 0x1bb06e21b6c6c61ae468b15a055e155854a14b450a13e84eb136849b8a395e2666d98e661597365c1954653d935642d8fe639584b60d982760598005f9d7b55bbd68253a94934e3124f46c0fb73868d743268a0e26e07fa1e28649115c369096e2828a1637d8a1e37f8eba2898e0a3b0 else (if page < 7 then 0x4afd2ba4ab92974a3527e49c9148450113544a910b44090f343990d541f507541ad061415904d4109036409d01c402cf4b3d04f3a3c98f1d3c34f003bc8ee32ba8ae02b58ac92ad8aa72a64a8b29b4a5c291891224248fe23d08dc234c8c0000089d222087721947171c4c70e1c206f4 else 0x3e7899a3e71310399878539847844db52641e0d261498125f395c7751b5067e0a2416f05a0166057c0f2039e5174f1195f650991f646591461d5868619185e5c216fa5b4d6c25add6a6598d65e5969656593953b54c552b549151453f94f64f4d3ce4f2d3c74efd3ac4e953974b252c3)) else (if page < 9 then 0x7dca35f7b25ec58d263468a99dbf8d1e33967c1fa5854a2478861f388415f2b8811f3784121cd7cc61008731e737a4e2097a2e201819605b814204f79f5dff6ddda9d68c0ff73fd98ef3fd58eb6340a0b60807f81fdd7f657f97f70328b372cf10aa2ce90a650389a03e7c9924dcc99f else (if page < 10 then 0x60697d55b5802c64ad8ea599993764e157454225189446510943e50d943250b942a5099422507941a505941250293ee4ef939c10a1778ca677083bd76f9a4c8628caf31162cb45582f2477cd1839e4cf334514aa34594b04789520563607a81460667aa606a8ee607481ce07281c5f74 else 0x667c9d90fb16e9174c9d594559f53d7cc426c2da5a2829c3e6ebe0a77381b8e0c09bbd74299b133f0ce5656909c4758d77361d1ab23de513321154d195dbbb74e1b486cf2343006c7555a116144950e5260fd30545350833d589cd55c540665458865fcd73d2bd491963218cf62d181b)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x4fe09a185a22417eeda4e6b760cc6f3e20087edf568dbe24089162428b05ac5600df7c70f1c3d869432f6bcdab86e3daad6aca1a286821f86675c8a89562568961adc81f20de83620d9821d9af84e63665058303258017c38dd34f81799a279884fe89c5f0076f4cb188f14576ed99f2 else 0x69759e874eccb6272d5092c889782ce461e1c811db0af0e3b1d2623d4d8d83c0facd173468e2038e41fd0c9935e4d7c33a06a54ab52b43a30e883a80ef83e6478579e47a11e447943a10fd81c086702d60758723074dc0c1cfc1b087bdacc6b3623179adfba7ee1fb97ef5ea78c8dba7) else (if page < 14 then 0x453cecf614d1ae74e42488180571668dd3281e1f2379c9ef85ef1eaa5f0c13e7d4d21d81dd3131c75ce87be807d45b2170557c36f3d74e311ca82b57a841df1cf40fe387c2d4278874252852fd6b441757a40a7f889dcfc888223e0cb21df89ea2286ee9acf69661c78725b378841b38 else (if page < 15 then 0x160a059620d5b062c005e86683ce3d56058016813b6b6df1c153977c6628f1081a062c7b360765689232357cd6187703cf3ecd96626c4799723907f569121b3559b05358c9c517a601b568d4af61451a900c04ce624524d491605763190d92bd891a5b610853d6173f5f5d5735021307 else 0x81c009c01807b910203b0338c5af3fb5db70a945d40a893270b4039925883c510143d630dc7450e9c1be07f82a138fd33f50060d06eb4116263c8f274320695df9bab87c0fa64cc53256ae83f20ae4eae3fc900f821563b58f0c5004b83de4c682f71ab837b03f029e05f80f61c6d945))) else (if page < 19 then (if page < 17 then 0xfb491c0fcc1b60c1c13a25c5989259c2dd07143ab0c7c970564459517c07aa3e19d052b5185c17fd133068cd8438a831555ac7bc4ce9e8627213580ed4afb73e907b43c4f4332252312585c91723d56d5fe8f677a582076b7c91e147082345295004434f5204f1cf1659205c7a7d564 else (if page < 18 then 0x18de23b3dcc3715d202da0ee97e973b5cda67bdcb676ecb380f883f18020ffa75c9d1f73903f774f962e0492340817d25879c439332b12b14945db57054e35640832e334d1c84724d0007e0cd133f8cf162a0eb732901143104f9b3240c8a742dd1e3150ee7834c93525f02db0e94cd2 else 0x738937632f5d3d4e113774e0c07057014ca572dc9a7260e2b012d19038b121e62bd3fc6cc8642702dd35191d8c7102440758e915819800a074d2342459d2ca626c54d5d2531865662c01f389400b7095743697ea4c987ab0ebd54b631174e19043863148123257495e24a92f9887e07b)) else (if page < 20 then 0x22825e0eca0757dd865e197dd2f261955b4bc5ed65e7c40d4bc892d558472d6ac5ed4818954815c16323a793fe74e852626d9ecb4218f63031c05d73cc05c75cdcf25e0d51981e5d332cd978448ddf5110e5d371f595b72a05c9947edab34815c0e81914d281857f18655d30016039d else (if page < 21 then 0x32092e55fc009b30f0c3e0f403b31e7d1d9482182e5d1924b81ac6511cf9f757be4d66738d87f7ffde657398c81739decf4fed7ee5fac7da528178152b124e31c0d12343c6ac04d012604cd15e3158487487c0670db4406724834b3ed8c6981486560dac575027e05d18740620ec418f else 0x94883914cb43bb3248c914ff4c6e16d9177317025d31dc43a7a783c231d92337d81fb681b5487569578d7c29e802c000011fa1f527e8df507e88c6f8169d084a09cf40e103c77d5dffe)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x952c3ba823654b0ed1d0b952d4a30a5d5852d1654b952c3b574ee54b0fe9efd0eed1db952e54b952e54b952e54b952e54b55b4669349956c952c3ad0004c630eb03b9952e07f952e54b952c33755b84137494d050e78c44577208f0d24c4d0e2c383333c27b326c0003274c7a0e3c15b else 0x952e54b952c3ab33e5d1b74ea54b104254b25a1201578159d52f841c340cd243eccc6132fcfbe33e852a572654b952d1dc952e54b952ccd157889790fc886e4c4a084730dd274cac1bf0e6841d0f58f884d61d03106959b952d83917b254b63613db952e54b49355e1142654b952c92c) else (if page < 3 then 0x952e54b952e54b952e54b952e54b952ccc732d8cbd0da254b472254b952e54b952e54b952e54b952e54b952e54b952e54b952e54b32f254b952e54b952e54b1f05371952e54b952e54b952e54b559a54b952d5c8329cf81333949c952e54b43f654b0fde54b45c93b2952c411329254b else (if page < 4 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952d4b2952e54b529254b329654b952e54b952e54b952e54b952e54b334254b952e54b952e54b952dd67952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952d321952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952cd06952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b))) else (if page < 8 then (if page < 6 then 0x952c5df952c3c5952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952cc3e952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else (if page < 7 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else 0x952e54b952e54b952e54b952e54b952e54b952c3c7952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b)) else (if page < 9 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952c2d2952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else (if page < 10 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952c5ea952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b4e6e54b952e54b952e54b952e54b else 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b) else (if page < 14 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b81e654b952e54b952e54b952e54b else (if page < 15 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b))) else (if page < 19 then (if page < 17 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else (if page < 18 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b)) else (if page < 20 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else (if page < 21 then 0x952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b else 0x254b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b952e54b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0xc405e02d014cbc25b2f094cbc23f2d094cb423fc40da031016eb01d80bc057d80bc05600bd603b01680aef01680ac017d80bc05a02b94847f1014809c0139c06e02f013ee02f013801f380bc052027bc052027003ee02f014809f0810404201fc202100f80470808403e0198403e019008e1010807c03b1f08ec7c2331f088fe01f00d805fe01b00b803e100f805c01f0807c03a01bb603b00f806ed807c03600bec03e01b005db00f8074037d807c03a01bf807403600b8403e01900bd701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003cf017807c01f3c03e00f003de01f007801e7807c01e00bbc03e00f005cf00f804401ff008803c00ff008803c017880b402200d9a02d00e8036680b402200d9a01d0088036d00e804401b3402200d005da011006802e48064022009a4032011004c9014802400f48044012007c8044012007,0xa840a570a410a2b0a1509ff09e909bb098d09600932090508d808c208950867083a080c07df07b207840756072806fb06cd06b706a1068b065e0632060505d805aa057c054f052104f404c8049b046d043f041203e403b7038b035d032f030202d402a70279024d022101f401c60198016a013d010f00e200b400870059002c0000) else (0x134096045006db027812c0173c09a04b005d10248114013a40a2049022e2813408a005c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a084468008002080f8078038018008304102041010e08204082031c102080f40638208102080ff0408203f018ff01f80bc03ffc07e03700ffe037017807ff80fc07601ffc07602f00ffe03b01b807ff810407e01f8203f01b807e080fc07601f9d84be7612d9d847e7611d9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006bd80ec05601bec06602b00dcdc25f37094cdc23f3605b00f8070037019009802d3605b01d807c03801b80c804dc4082031008f101880a4023c4082031014c101880a4023c406202d008f102080c405b0406202d008f101880b4053880b40520118203101680a78810406202f820310178047880c405e029e203101780b6080c405e02d,0xb310b030ad50aa70a790a4b0a1c09ed09be098f0960094a0934091e090808f208dc08c608b0089a0836080707d807a9077a074b071d06ef06c206940667063a060c05de05b0059a0584056e0558054204de047a041603e803bb03a5038f0379031502b102830255022701f901cb019d016f0141011400e600b8008a005c002e0000)) else (if page < 3 then (0x3f81dc0ce037fe07903b80dff81e40ee057b88586e2141b884bee212db884a6e211fe206f03681a7f81c40de02fe206f03580bff81c40de06be206d02680b7681ac09a02de206d03580b7881b40d604d8103c81c40d3e40d2049014f10348124053e40e2069014f903881a4093c40d2067014f903881a40cf610a0d8427761097d8423f6108ed8423361088ff02f813c03f7c0ae04f00fdf02d813c03ffc0c205f00fe102f813c03f840be05700fe102f816c03f840ba04d00edd02d813403b840ba05b00ee102e816c09be40b204900cf90308164033840b204900cf90308164093840b205700cf903081640af840b2057024f10308144093840a204d008f1030814409bc40c2051027f1028813c093840a204f024f1028813c09b840a204f026d380dc05e028013c09404600767813c08e00fcf027812c01f9e051027803f6813408a00dba04d02280376817409a045,0xa820a540a2609f809e209cc09b609a0098a09740946091808ea08bc088e08600832080407d507a70779074b071d06ef06c106ab0695067f06690653063d062705f905cb059d056f0541051304e504b70489045b042d03ff03d103a303750347031902eb02bd028f02610233020501d701a9017b011700e800b9008a005c002e0000) else (if page < 4 then (0x1f40be05e02ec1640aa01d7d82fc17609bff07b82fc16fec0be05c02dc1640a601b7b02e016e0b2053025806de20c10588247c41620a9048f883041620a9c105882a4123e20b10568247041620ad048d882b4152091f105882bc123e20c105882bf041620af048d882bc152091c105882bc153620af0568247041620af056f782fc15e08fe10608284123820a104c82478414209d048e0828413a091e105082741334209d04c82477413a09b046ec826412a089a104c8254113820b105082468412208d044d882bc12208fcf057824411f9a09d0488236b413a091046e482a4132089c904c8244113020710308106040f2061020c081e40e20618103f81840830207f0388186040fe079030c081fc0f2071bf85e6fe171bf8586fe14dbf8506fe13bbf84defe12fbf84a6fe11fbf8447d81ac0b603bfe07b02d80eff81ec0d603bbc8586f2141bc84b6f211fbc8467f81dc0ae037,0xaa10a4b0a1c09ed09970941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a5027602470218020201ec01d601c001aa0194017e01680152013c012600f800ca009c00860070005a0044002e0000) else (0x10107f83f41f3fe0fb07782fffc1f60f705fc041fa0f5076fe83ec1ea0ddfd07d836c177fe0fd07d82effc1fa0fb06dff83dc1ae0b7f907b835c16ffe0f907b835fc41da0e9058ff83bc19e0aff1077833c15ffe0f1077833ff41e20ed066f883a41920a9f907883a4153f20f10748327f41ba0cd04efe83741b609dfd06e836c19bf20d90648267e41c20d9064ec835c192099f10688334123e20d106782474419e0c9048e8833c19a091ef06f833c09fde0cf063813fbc19e0cb027f7834419e04fdd066831411bda0d10668317741a20cd062f4832418a089d90648314113d20d90648317a41a20c9062ec83441920c5e9064831c18baa0cd0628117541920c5022c001820be05e02e01600a0c105f02f01700b00500102000c105e02e01600a00204041820b1020c041820b9020e082e416204180830417e041c105f8284083820bf0588106020c105f82c70417e0b9020e082fc1720a1ff05f82dc15f7e0bb05b82bffc1820bf057ff830417e0b7c105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7,0xc3d0c0d0bde0baf0b7f0b500b210af20ac30a940a650a360a0709d809a9097a094b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f05700541051204e304b404850456042703d0037a032302f302c3029402640235020601d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x60028c080013ba05180e80276c0a301b004eb014602c009d4028c050013a304c0060027fc0a304801f8021460900398043c01460900380043801460900300043201460900240042e814609001d0042b81460900170042b01460900160042a014609001400428c13809000e00438a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a77c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fbd01edc80e6c40635e02fa9014d1808e840433e01f9b00dcc80665c02f2a01591008c7803e3401b120098083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f1,0x84b081c07ed07be078f0760073106f506c6068a064e061205d6059a055e052204e604d004ba04a4048f047a04650450043b0426041103fc03e703d203bd03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b001800150012000f000c00090006000300000) else (if page < 7 then (0x2d814607301b7802d814607001b7002d814606001b6602d814604c01b6402d814604801b6002d814604001b5d02d814603a01b7f02b814607e0177c02b81460780177802b81460700177002b81460600176602b814604c0176402b81460480176002b81460400175d02b814603a0175b02b81460360177f02b014607e0167c02b01460780167802b01460700167002b01460600166702b014604e0166602b014604c0166402b01460480166002b01460400165d02b014603a0165b02b01460360165702b014602e0167c02a01460780147802a01460700147002a01460600146602a014604c0146402a01460480146002a01460400145d02a014603a0145b02a01460360145702a014602e0147f028c13807e00e7c028c13807800e78028c13807000e70028c13806000e66028c13804c00e64028c13804800e60028c13804000e5d028c13803a00e57028c13802e00e56028c13802c00e54028c13802800e7f028c13007e00c7c028c13007800c78028c13007000c70028c13006000c66028c13004c00c64028c13004800c60028c13004000c5d028c13003a00c5b028c13003600c57028c13002e00c56028c13002c00c54028c13002800c7f028c0fc013f805181e0027e00a3038004f80146060009e4028c090013,0xeb20e830e470e0b0dcf0d930d570d1b0cdf0ca30c670c2b0bef0bb30b770b3b0aff0ac30a870a4b0a0f09d30997095b091f08e308a7086b082f07f307b7077b073f070306c7068b064f061305d7059b055f052304e704ab046f043303f703bb037f0343030702cb028f0253021701db019f0163012700eb00bc008d005e002f0000) else (0x2080e4053c80dc033c80dc05304072037ea025f402be8097900afa039ea033cc02be80cf9019f6037019da029012f4032015cc0277009d600d005dc01e0078e009003ce009003f802400f1401a0058a009002eec36cfc03c017407803800ebf81f00a303f01e3f814607e039ff03c014607e0387c03c014607803878028c0e6070fe070028c0fc060f8070028c0f0060e005181cc0c1e00e005181c00c1e00ce05181c009dc00ce051818009dfc0cc05181f8099e00cc05181c0099c00cc05181800999c0cc0518138099fc0c805181f8091f00c805181e0091900a30398123c01900a30380123801900a30300123f81800a303f0103e01800a303c01030014607302078030014607002070030014606002066030014604c0206403001460480207f02e814607e01d7c02e814607801d5d028c0e603af005d028c0e003ae005d028c0c003acc05d028c09803ac805d028c09003ac005d028c08003afe05b028c0fc036f805b028c0f0036,0xb520b310b110af10ad00abc0aa90a960a830a700a5c0a490a360a230a0309e309c409b1099f097f0960093f091f090108e008bf08a7085e082207f307b7077b074c071006d406a50669062d05f105b50579053d050104c50489045a041e03e203a6036a033b02ff02c30287024b020f01d301a40168012c00f000b40078003c0000))) else (if page < 9 then (0x3741b609bfb06e836fdc1ae097d7063825fdc1be0d7f706c835f741aa0c5f206d03581a8092db06bed8357901a80cc0640314109fa0bd04efe82f415bfa0c105efe82f4177f20b904cfc82e4153720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82e6e412b7a0b9b3051d5828e9c1474a0a39d04c82568c1274608ba3043d18217d81ac057bc0d602bf606f035ed03580af781b40d7bc0d2067ba05b00dfb02e816ef815c02f640ae017ee05902bdd02a8116d815e8806402a01300900450027a02d00ec101e8076080f405be80ec03be80ec05b0407a03bf203900cf901c80a790148067c810407304072019,0x83e081c07fa07d807b6079407720750071406ff06ea06a1067f065d063b061905f705d505b30591056f054d052b050904e704c5047c04670452043d0428041303fe03e903d403b2039d03880373035e033d031c02fb02da02b90298027702560235021401f301d201be016701470126010500e500c500a400830062004200210000) else (if page < 10 then (0x1bb0d860da02d6d835783500a9ac0d0e0cc026580049022810c084009002800c004eac74107801c3ab1cb41d406ad1065d0640123b51d041e4072eae0f203971419c040e28138081c08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698aff30893717086be50e8f761a7c7008a03c0100074034005a002000e204101f00f0070020008d000e206102080f80780290107c83c81c20da06c824a000c205e02c014007c02000f806801dfe0f206f835019e092ce04f024011e08a0434001e20ec074034015fc40dc06c03081780b005002080b40416004001840b804f026808003fc50668326e008003881a00c204f01800bef00f807602000f807402c0140065c00f207103701a00c205001858010006102f01700a00209701b807c03001780a804d0007f03d01d80c205e02c014007c020b001840bc05c02c01400417e03f81e80ec06e02f00fac007903881840bc0580280082fc08003f81e80ec05e01f5c010007103601a00a0030f0060022810c0840380103e01820a303c0107a01c5c147f00e906c83141500a3f807b836416c0a3d60518278130097d506282f01700a3fd07c83d7cc147d60a3e7051f2828fec1b609b,0xe290df70dc50d930d200cee0cbc0c8a0c580c330c100bed0bd50bbd0ba50b8d0b750b5d0b450b2d0b150afd0ae50acd0ab50a9d0a850a6d0a560a3f09e80977091308ca084d080407bb077106f50691066e060a059b053704e00489040c03b5035e02fa02a3024c01f601ba0195014c011000d4009800760061004c003700220000) else (0x1900a804c022410c0849d02e80f403e01d80a80352e01f00dc06002f01500a401dc5032813680079038810407601f008ce817403e01d80e405401ae046b1f107203501a20cf06282125c06e01f00dc06002f01500a6c0080030816009e049010007f901a80cc06282a4122089d604f026012e086cc05d028c13c09c026006fb817c0af055029811db80bc050027413408ccf05f02c015e0aa0536682f013a09a04c8247241600a004882381197807603700f807403200cbc05802b41540a40465c82c015a0aa04e8247401900b005402801300910460212c008003081780b80490228082000f207603a01840bc05c02c00e0041dac2020c103e01e2e008003881b809e04d01800b6e008003881b80d004d0187e03901bc0d4066032013805c022fc07c03d81a80cc06402d008bab1c5c1d40e603881bc05f7401c00980300063761abf761b0c0be04f00fc001820be05e02e0122040fe07903901c40dc06803201780a805001f00ec0600220097e833415a0a304666830415a0a3048f5036819c0cb0456d02e813c09b0457f03e01ee0e606b51404401200500180091f03a00f007003201200521a0fd41a00ca028012bf41e5831808dd10ddc1700b201c00cb4e19282900492688ba0de02f6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80146480a004d0080035978c6a0c002065e31a82e807530c1ec076e046ed07001836c1b0c1ac056d60687067013ad415fc13801cb5057f04c0063a01c541d40e6035019b961c5c1cc066e2c6ed0720193811b641b405a,0x11c91180112910c510a2104b0ff40fdc0f860f220ebe0e680e2c0dd60d8d0d440cfb0cb20c690c140bcb0b820b120aae0a3109f2098e093708c80866080d07ce07b6077707200663062705eb05af0573053704ed0496044a041903ce039d036b0339030702d502a302650233020101dc01aa01780146011400e20096006400320000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x3f41b60bb0518274075f00f60518258072019fe07783a81cc0ce0574001fa0f40760370179fc0c005f82e815c09ece057027811e08a0437402c01520a60520223c01800b105702b0151d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b8fa06f03701b60ca04d4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003f41f40f407602f2000fd07d03d01b80bcf807003641ac0d40645c028013209604a0222f008003c81d80d0058e006e83681a80cc04e5f02c015e0aa053023bb81600af055029811d0007883b81d80e80584b00d803001680a8019d00d8068032418c088d0058028012208e0446802c01400910470232c01400910470230111a00b005002441180888003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3201300900448218109800a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fae01600a90530290111d00b805802a414c0a4f807803a41cc0e40547803a41cc0e406402a3e01d20e60720320151d80bc05802b41540a4cc056027011a08a0427803b41d40e406602b2000fd07d03b01b97e04001fc0ec06102d80f80771c01d807c03a0190067f03c81840a003700f80663c03e01b808003e01a008801e5804d01e00c005a02a01271416e037cf06082dc1600af051d7e049022810c084d805c028013209604a5b024006c010fd07d03c41b80cd060c001820be0580274133e40e106f835019e092a001fc0c204101e00e006002f0104001fa0fa07a033418a0bce282ec077ea0dc0500274119fa0f5066032018a084,0x124e120511bc1173112910e01097104e10050fbc0f720f280edf0e950e4c0e020db80d6f0d260cdc0c930c4a0c010bb70b6d0b240adb0a920a490a0009b6096c092208d90890084607fc07b20769072006d7068e064505fc05b3056a052d04c9047f042a03c6036f034c030302c4027b024c020301b9017000ff00a8008500490000) else (0xd605b027812e086d404e026012a084f106782bc1460918003f81e80dc05e02080f807803801800823a0ba04001e808203e01d80c004001a8103f01f00f007503201800a8040b002000e206102f013404001db002000c205e02781240400199d02e80fe05b01f00ec06401da001fc0c204101e00dc0600118c012407002000c80580297004001c40d806802780c25c06e01f00c005e026005cb00e206c01d80bc05a0248e01ec0b603c01000740290007e83d01e20dc06682f2f008003c81d80e805801c5f810007f03d01d80dc05e9701b807c030017809801d6004001840bc0580280082c008003081780b80580104a00d003801800a404c0249601b007803001680a80492803400e006002901200225806c01e00c005a0240065e00f207603a01a00b0038bc02000f207403401600714c03601700a004d025003220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d2e03700f805e02a013003ae007103701b00d00500185c010007103701b00d0050b802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9701b807c03001780a801d1002800c00400110070022000fd07883b819e0cd0584400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c0140046783241600a004c824411d1c02e00f004001d00d005220050018008002200c0044001f20f607a03241716e0a004e826412c088b805002741320960444001fa0fa07a0370177b80bc0500274134094fe06002fc16c0ae04f6002fc1740b6057027bf817e0ba05b02b813dfc0c005f82e816c09ef606f03601ae0c604b4001c20de06e03601a1b80bc050027412808c,0x1570153414f814bc143213b4134412e0127c121811b4115d110610af105810010faa0f530efc0ea50e4e0df70da00d490cf20c9b0c440bed0b960b3f0ae80a910a3a09e3098c093508de0887083007d90782072b06d4067d062605cf0578052104ca0473041d03c6036f032502dc02930249020001b7016e012500dc009300490000)) else (if page < 14 then (0xc680ae0175fa05602a0058028e2c0e407001900c1d58e2e0a303f81bc05ffa0cd056828c1237e01500a30480064013fc0f005f02c015e0a3b000a30480042aa022810c084e805c02a4146091e060a3f906d0364146099fd07c82ec1700a304a7a02f016e0a304e8267811abc0b405602a6c828c13c09804bf02357835c0b40548e03f41800a302000f004001d00d005000dfa0db05f02ec14609aae056028c120041018f40376828fe01500a301c80df76004f601920c104e8264123e80c1051827413360012408a043021009e01f009003c0097e04001fc0ec05e02780dc05f0007883b01a00cf05802be000c105f02c01400408f00f806e01f00d006402200e96013407802f01680a805328038819c06e03001480923005801b808003e01900a504076030016808003a00be2830416e0b2057829812d1803c818408201d00c80223804d01e008003a01a00a4b007803001680a802200594012407003001480980491002480c004001100700322207a02f01700b604a00d4700b803b010007c03a014bf01fc0ec071030813c07dfc0f805f02e016e0a301b6c030414009904b02225006801800a401e007fd07c83c41b00c904add22bf82d813803600e4001fa0fa07c8334177b80cd0608274134091ff07e83b81bc0c105dff83f41e80e106d82f25803b01780b405200cff07e83e41d00b7fd07c83a01b00c1ff07e83e419a0bbec05e02b414608cc104e826412c088b604f026012e086fe07b83981ac0b6fe07c03dc1cc0b6ba04f027013608afe07d83a81b40bada04f027013608a,0x11f011cb118c114d110110c5107910300ffe0fcc0f900f780f3c0ef30eaa0e6b0e2f0df00d650d1c0cd30cae0c720c5a0c110bd50b550af10a9a0a5009ec0995093e08e70890083907e2078b073406dd0686062f05d80581052b04e20498044f040303b90370032702de02940258021c01e001a40168012c00f000b40078003c0000) else (if page < 15 then (0x4780bc04f01f008003e016008fc83c41820a9051f003301900a303077030415e0a304701075783f81460710378193ab1c5cb0012e05181fc09e03e01800bc0520120070013fc1f20f107703401920b08f016c09e03e01d808003e00ecc06402a0146028f907882c01520a3dd811e05181780a803e010007c03a0120070012c0028c056012006801bc41700a90518223c41920a905182668c12006500875638b828c0e206f027f4107f028c0fd500a30260120051fe0f905f02dc147e00ae0518104062011f405e02e014609c04c710147f00f0070028c102041f005602a0146041018f002ec14609b04c0104043c00a304f0260082021ff07e83e41b00b78f01840b603e01d808003e00ee800a303881a80d2029e820f805181e3811abc0f205a02c80663c05e01f00ec04001f00e805a000e106f03601a00c004f0260121f00e0056028c10207f0167f03e01c00a30408106b01500a30480104063c00a304f0240082021f0074828c132091044f0028c13c09c0208086000c205c02b814007c037010007c035800a304f0270080021008fe83841bc0d80680283f81e00e005182040837e04001fc0e605e01f70028c0fe07103781900c1d00e2a0a303881bc05f4609c00e002800c004c105882b814602e0140043f81e00c005182040c3e00c005702a0146031ae05602a0146071018fc03c01700b0054828f5707140cb8d816c0ae01b00bac08270039604130018d5c0cc0265f805600b2fc02a0051ab819c04ed840d402a65c06001032e02e80758d016c036,0x119f113b10ff10c3107a102e0f7a0f240ec00e840e480dae0d620d260cea0cbb0c6f0c3d0c010bc50b7c0b330b1d0ad40a8b0a3509ec09b0094c090008ce0882081e07ad0757070e06c5067c063305ea056d051704ce0485043b03e50399035002fa02b10268021f01d601b10172014d0128010300de00b90094006f004a00250000) else (0xe106a034419e0a3a082e80fe07202f015007803b01b808804001f00d00480092e05701c80dc06401f00dc06002f016804801c004b604001fc0ec06e02f00f8070037019005a000fe07103381780a003e01800bc01d6c05e02c00f806e026010007c03200e8003c81d00d006102f01600a00380104b023803001680a804001d00d0046000fe07103581780a003e01800ae000ff07d03b81a80cf05f02dc1257403c01d80c805e02000f80580176004001fc0c2058024807c0232e01f00ec06002f01300440177e03f81e40e206e02f00f806f10038818406001f00880380192e037010407c02f015004401d7f04001e40ec06101b807c0331e02f00f807602000f807401d2e03881ac07c03b01800bc01d2e03700dc06002f014807c01d4004001c4082037016808003f1c030816c07602000e80523c05e01d808003e0160074400a002d010004401c0089401e409203001480900112c01d80c005a024008802e5807103580ec06002d0125e010007f03c81d00d0037db05f02f01760b205500ea000fe07c83d01e00e607203581900b805b02a37018209d04c82325806c02280f006002d002ca00e204901c00c005a02900cf002e01600a905182440c001880030417c0b80580274123fe0f906082dc147d58e2e0ea07301c40de04fdc05e028013a0990467f83f41f20f606482e2e00f004001c40dc0610248104053b68d5e10007c83d01c20b803f81dc0a8037bf02000fe071033817807c037d805c02741320910444b80e206e01f00dc05e0290077a03600f8076030016809003e00bc680ae05400dc04f8d015c0ac01d80af1a030416202e0166682f01600ad055029358197438a04c0246ae0e2813009136033815c07c03801b80c804c01fe801c506401c80b405602a0048014006e046af08882000dc06102f01500a004f026811404000ebf02000fe06e03581780760378003081780a004d01e008003a0140064d816c03e01c00dc04c01388013c092030010006402200e88013c08a030016808002200588014009e030016808002200b88013c092030010004400f1002800c00400110070017811abc027c08d5e073,0x1868182c176d16c8163e15c1154414c7145613e61375130512a1123d11d91175111110ad10490fe50f810f1d0ec60e6f0e180dc10d6a0d130cbc0c660bce0b920b3b0ad70a740a1d09e10988093f08f6088507f80794074b06e70678063905fa05bb05720533050104900410035c02f8027b022401c0015c00f800a1004a00250000)))) else (if page < 19 then (if page < 17 then (0xae03400ec07003701800bc05a0290074c01e40c205e01f00dc03e01d00d0066b815007f03c81c407c03701780a401d8409e03e018007c02c0110070022000c205b02800f003e01d00d0032c0047014602d010007402400d0034001e40c205e028012405202000cc001fe0fd07083681760b705181faa010007902480c00520240100067700f807603001780b404800e0065e02c00f804001f00c805801c008b803e01e00dc03e01d00d006401d0004101d80e005e02d01200800190007903881240600290100067f419a0c105e02b413a07c020c4009e049018007c0320119401c409203801480900233605b0104076037013005ae0080038819c0a002f014f9035819a0bb0500274123748aaa0f004e02480e001caaa0f207803801240700304b00d804d01e00b4052011c6c55507802b812407001744005e02d0100044016008aaa0fe06402480fc0480114a00d003701800bc0520248e017007602000f8074019fe0f106082f016e0b002071426c07602080ec06e016bc02000fe07903a016006f0007c83a01b40b705182563c07f02b80dc04001f00d5e00f207403881840920388f017808203700f806401d1c030815407602000f8077f419a0a004e82681235541fc0ac04901f80595541800ae049010005d7e8b4e0f005401c0051c08d5e06102f815003f5c0ac054028c0820318c01840aa03700f8067c41820a90518260121f20b0054828c130090ff07e830416e0b00205e00fe07903401840af2803400dc05e02d014e4831418209d04c825a5003701780b4052008f906482a414c0a40444700b804100e80680339781800900200042e9027013001c00c55507f02b80fc02eaaa0cc06001300815541980ae02600baaa83f815007e014580051806c01a006b0054828c132091d506082f0146078fd07882c015a0a3f605f02dc146096cc0640300146040,0x154c14cf145213d5136612f61283121311a2113210c310540fe50f750f120eaf0e580e010daa0d530cfd0ca40c4b0bf40b9b0b440aeb0a940a3d09e70990093908e2088b083407dd0786073d06f106a50659060d05c4057a053104e8049f0455040b03c20378032f02e502a60267022801e901aa016b012c00f000b40078003c0000) else (if page < 18 then (0x2c008003c81840bc0490208046000fd07a03c41a20cd06282f258051026811407803001680a7881780a004f01f00dc05202000f806402200ed6065d0e281840a204fbc05c010007c03a01a00b00380190006102f015c0a004901b808003e01a0076b032e87140abea0d806482801320918003ec1b80c105e02ec1700b004e82501230007e83b01c80cc06403141780848003f41c20de06483041240918003f41f20ec07403501920c104950010006102080f807003000eeae0e282d815c0a8037013007c03001780a404800ecbc5d105d02d815c0ac03400e006002f014803bfc1fa0c105f02e01600a0cb80ba05702b0057fa0f10740334182091f9078830417c0bc05c0280123f00cd06082f01460a004e82641237e8ba212e07203501980c5060829012206e01f00bc05400ee406a033018a0c105802a414c0a4048e7028c09c04c0246ae0e2801758197438a0d5cf05f02c015e0a39d02e80de06b01f00f00760328003f41e80e106d833418a09d04a6702000dc06102f013c092045018008002200e8003881b80a004d02080f80700300168083c81c80b6057028c0e206f03200da6c0b6037819c07c03801b80ca000ff07c83c81dc0d406782ec15e092d906483141600a0048823a5006f03380e006002901274038a83c015c0a303f81c00df2c03600f006002d0148032fe08003881b80c205e0268114060020b802000e206502801140617004001c40dc06502280c2c008003081780aa0450104001a008203e01e00c00520260100022fe08003881b80c205e0248114060020b002000c20550280114041c08d5e17e0b002000fe06e03081500a004902280f8041fc0ae05181fc0e206f03263405b02b8150027f004001c40dc061024810407c03c01480825004501c00c0052026002f02357858010006102c014008a02000ff4109b03c81e00b605701c007c03801b80a77601fc0be05400feec030817c0a801f80030417c0b805782741230006082f81700ad0500246000fe076038813c09a03e01780b403ffc0a803881bc0c802f0144001f20f407803601900c505c02a3f81840b603e01e00ec05402000e8067811abc2c008003081780a004d0100066f017007c03c010007c03a01a00700337017807c030017809804001f00b003a8208003881b80c205e0268114060020,0x1a5619f2198e192a1894184817d9174f171d16d4164915d815741503149f13f8135e130812c91280121d11ad10ec106f1033100e0fdc0fa00f3c0ecb0e340daa0d3a0cd60c580c020bab0b450aee0a700a1909c2096b08ee087008190765070f06d0064605ef056f04e204a30464040d03b6033902e3027201f6017600fa007e0000) else (0x1a80d006602c01580a30500270132091bf00b00518244082039bf0140078828c12208002080f80780300107883501a20a3048dd1078830414604101cdf8078830414609102080e7c41820b6051810407360014601f009004401e0048003d01820bb05b82c014609e020dd02b814609e02080ff6c1820be05d828c0837c0b0057828c13c090c105b82c015e0a304f02435784a014606a02480e006002f0148092c004b814606e02780f806002f0148048014004cba0a3037813c05f2803c819c07003001780a4049e00ac0518240082031d5e0c105802bc1460710378193e81820be05d828c0759a0c105e02e813c09d04c8244115ab838a0510278047401920a305002701320910477c03c01820a905182478014607102880472e828c0d40668003d81c40dc06b02800f806002f00774005182000fe071037014009e03e01800bc01daa0a30260122e00e005182000e206e036013c06002fe8012e051813c07c03001780a402560025c0a3037013c07c03001780a8024004e806082a4146091d5c1c506af1410007903a01c40ce03e01d80e006e02ffe07c02f81700a303f00db57828c0d40660325182400d406603200435707140c2051027f1426c05f02b8104076037ed60ec06e03040f8078d6065d0e283301918d016c0ae05402000fe07902f013c02d0006102f014009a02d00e8066f017007c03c01d808003e01d0070032d810004101f00f007003701900c004c01f00ce3406082fc06c02ed5c1c502ac001fc0f207603a01b80d005e01f00de6c0b603b00f806e02600b6e02f00f806e030017809803e01d00c803a000c105e02a41400910206b032e87140cbac0cba1c5038814409fac0cba1c5028813c023ac0cba1c50b80440100071037014005e02000e804401d2e038813c06e03001780a403fac0cba1c5002db02000fe06e030815c0a003e01c00dc03e0198003f81b80d606102d814007c03700f806758197438a05e01f00ec06e01f00e8067fc1ae0be05c02dc16409901b7f83f41e80dc06082ef2418a0b805802a414c0a4,0x176d16f016a4161715db158f153614ed1494142313da1391134812f2127211d81199113510ec1086103d0fcd0f8e0f2b0ee20ea60e740df70d5d0d2e0cb00c3d0bb00b740b4f0ac40a6e0a2f09e609a70950090408c5084507e2076606cf0690066b05ee0597050e04b70485043903ed033902d502a3020c01820102009f00560000))) else (if page < 20 then (0x6af097028c120071037019007c03b01800bc03e01000265d2c004602200a3018007c032011007002b1a84781820bf051817806c02000f806401df80a3c105f02ec14609e04e65d2c004b814604f01f00c005e02b014804b2e96002e20a303c813c07c03001780a4025fe0cf05782a4146091e0051827813802100cc001f20e10518280081f20be05c02dc14609e04c00dbf81f00d606082dc146098bf017007c03c01820a304001e40e206e0360143f81f00f0057028c100078028013c07c0300077f830417c0b70518278130036c6a0ff06082fc14605e01b807c03a0198003fc1820bc05b82800818d02300ff060828c0b0038010007c032014d0060824411c08c0444001fe0f907a03c01c00d406402e01500a304c7f833c1820b0057828e000c105482741220409403fc1f20f106403041580a30480042500c805b02b81580a805181a0098048b605702a014606a014809f2e03fc1f40c105180ebfc19e0c1057828c123e00c8060828c0f20690240043801900a303c8164033e80c105f828c14209c04c4b82500ae054028c0e204f02480f806e03001780b65004901b80c005e02d014cb81fe0f906002dc15c0ac05181b80800300025701fc0e406e032012406e02f01680a402400e0027882a4146099048d701c80dc06803200f806e03001780b40520120070013fc1e20ec0678304123820a90518264123e00ae05181bc09ffc0a304881bc081c50147e00c906082a41460919603301740a805181b007803a01800b403bc541fc0f005181bc09f8d015c0a802080c7e81780bb051826ab814604f00f803fe41e20a905182471a030415e0a300f806402ff00f106a03201820b90518244083fe0c1051827813804101d0073041760b0057828c13c090c1056028c13c09002080e8063e20d0060828012208c0447883201820bc057828c13c0900240104063e20d4066830414609d048823bfc1e20c1057828ff81740b6051810407ffe0f105f02c015e0a3cba0db051815a000f107703b01920c50587883241600a90518247761b0cb0011e051815009e03e010007c03201200700123c03e010007c02600e,0x1843178f1702167516601617158a14fd14b4146b142113be136812ce123711d4115410fd107010270f8f0f460efc0e7e0e000daa0d5e0d150cb20c690c130b6e0b170a7f09db099f08ee08a50869082d07f107d90790070506b9067a063e060205c6056d04fd049a044403e1038b0301029e0262021901d0019e014700fe004a0000) else (if page < 21 then (0x32e828c0be04f00fff83e416e0a304b00db2e8358146056d5e58008f028c0a804f01f008003e01b00c805c024004b004782300a304c02000c204f02080f806e02000fe5d0b00478146098040018409e03e010007f811abc23c06102e81640a804f01f008003e00eb0011e070028c09e03e01d808003e0190074781900ba05182700bc04801f008003e016b803c01c00cc056028c10006002780c3c01980a805182700c205d02080c7c01980a304e01c00c205df0066028c0c2051027ff83c01800a80518244063fc0f907883341780ba051d800a0828c0c204f01f00f004001f00e80680250006102f01700a003c0100074034014be05e02ec14609e04e7a02e014609d04cfc838014609e0208087fc1f00de06c03241800a3050027813a099048f003741b20a304e82640c1fe0e1060028c141ae0b805b828c14009904a70835019e0a304e8264123fc0a302f813c03fc20de067828c13a099048ff03e01b20be05b828c13c098ff05f02f01760a301d6ec0e281680adf00a303c01680ad974b000a300f8074036017cba17e05182000fe07902f013c07d97414607f037813f2e85f814608003f81e40dc05e01f7c03c01800b705802b8146031c6a0a302080fc03f9742c00f805182000c205e02780832e858014608003c81840bc05a02780823c05e01f008003e013b000e00518180014006b0011e051818407c02000f806801c00a0036602a0146028005001af01500a3048810406202fc105f828c120036017807f0414609904800ec03e01b0086082e015c0a30480104063abc23c0a304e01780a803e01d808003e00e0026ed08f04401a80c1051827413205e01f00c003e018008803b2e974425c0c105c028c0dc03e01d80c005e00ec1056028c13a09a04c8242d403041740a304f026405a011006f2c376828c0e2069014df81fc0f0057028c0e603e00fe082e015a0a9051e5c2fc04b81820ba05c028c0dc03e01800bc05602700f804ad415fc23c11006082640bc03e01d80c004001f00c004401d974bf012e088030414607103700f806002f010007c024011d5e580051819005e02d015809c024004f106082b4147d58e825f805180c405e011d5e580097028c0dc06401f00ec06002f00900380091e080030417e0b605180ec06c02f010007c03200e9701b807c03001780a403e007,0x1a7a1a3b19f219c0190c186717da174016b3162815aa153a14e4149b144513ef135512d8128f1253120a1173111d10e1108b10350ff90fa30f400ef70ec50e890e300dbd0d7e0d0b0ca80c690bf60b760b2c0ae00a530a0a09b4095e08fb08a5080b074a06b0065a05e7059b053704fb043a037902b80238020901b0010900640000) else (0x4001fe0f906d03501740a301d0062f011007f83801820a302d0104074037018008002200edda17807a83801820a3030815c0820378f028c08203e01d008003e01a00770028c0fe05f02b007ff81c00a303f017c0ac01fff06082ec14603aae051810407e01fae051824008203e00f806c023d58cba17e07f038014607a02f010407c02fc105f82b814609001d00d803f6002000be05c028c13a09802d010407c03b018008003e019009004401c00ae1051810403f5c0a3048007c01f7c0b805b828c12dfc0f005b02b81500a304e01e407c01c00760028c08201fc680f1057028c082031e106e828c13c09b8003f81f00f107083501900c0051827a000f807883b81a80cf064028efc03c414609102080f77683e01c00a30408106000e1067828c14004f8003e41e20c005e028c13c099fd07c83c419209904ae5d2c0047814604f01f008003e01d8003fc1f20da06a028c133fc0b605182600fc01f00bff82f01760a304d4001fe0fd07a036c17809dbe05e02ec14609a8003f41e80f106682f013bf20bc051810407e01f8003e41920a9051fc83841800a304e8247e41e00e005e02e014609e040810406d00070835019e0a304c82472e844014604f01800b404001d008803b2e960023c0a302f00f804001f00e803bf41f40de06d833c19a09af907083001460a0,0xf470ed60e240da40d330cea0c940c580c1c0bb90b2c0ac909d409a50969092d08a30874082807ec076e070a06be0672062805c4057b050804b1045b041f03c8038c033502ec02af026601e9019201120092003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1386 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9506 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x18200000004100000040000080000000000000000000000000400000001000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9507 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9507 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9507 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9507 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9507 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9507 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9507 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9507 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9507 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9507 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9507 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9507 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9507 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9507 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9507 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9507 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9507 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9507 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9507 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9507 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9507 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 42, refAt (1344+i.val)<9507 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1386) : refAt i<9507 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9507, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1386) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9507, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1386
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50a817cc1d5405f30599017cc110c05f3043f017cc18ec05f3062d017cc108405f3029d017cc2b2c05f301f7017cc2adc05f301fb0564402ce151607528043c2b14010f0ac30043c2ae4010f0abb0043c0a8c010f07370043c2acc010f07550043c021c016705850059c102c016700b3017cc282405f3068f017cc1d6405f300b5017cc137405f304d9017cc1bfc05f30701017cc228405f304d5017cc1c2c05f303e5017cc134c05f304d1017cc0be40b3b059d0358c01bc0d630a2d0517401be00de06b183f381ac6017600b0817cc0fe405f30755017cc0b7405f30439017cc10dc05f30435017cc10cc05f30067017cc01e405f300a3017cc227405f307e7017cc1e3c05f3085d017cc00bc09f100b5855d802d60dd600b582b9802d60eaa00b58244802d609c200b58478802d609ca00b582a0802d60f0200b5836b802d60a2200b58277802d609ee00b58417802d6036a00b5831d802d601c200b5806c802d6098200b581fc80cea016700870059c102c016707550059c161401670ac50059c2b0c01670ab90059c2aec016702a30059c1cdc016706eb0059c15cc016704e70059c138c016704df0059c136c016706d90059c02cc016b034d005ac1c34016b051d005ac0d2c016b0359005ac0be4016b03f9005ac0f94016b04d9005ac134c016b04dd005ac1344016b04e1005ac2434016b0917005ac23c4016b04e5005ac20bc016b063b005ac01e4016b00a3005ac02dc016b0a05005ac2324016b08bf04a6402ce081600b383aa802ce0b0a00b38562802ce157600b38375802ce0ae600b38273802ce09c600b3826f802ce016600b58269802d609aa00b5826c802d60a3e00b58290802d609ba00b58034802d607ca00b58270802d611e200b58058802d609ca00b5805b802d60a8200b5831d802d6105e05108059c102c016707550059c161401670ac50059c2acc016704370059c10d4016704330059c10e4016705950059c13440167057b0059c1374016708dd0059c1bfc016707010059c0f94016700b10059c02d4016700b70059c02cc0d6300b90358c1fc40d6309810358c18b40d6306c50358c16740d6306b50358c142c0d63029d0358c14240d6304f90358c1a340d6302930427415ee09a2057b855d815ee1566057b8151815ee0dd6057b82b9815ee086e057b821a815ee0866057b821c815ee0b2a057b83aa815ee09c2057b8478815ee09ca057b82a0815ee0a22057b8417815ee0c76057b8026815ee0096057b8218815ee1432057b8005815ee13fa05088218c1bac086305730218c1d54086306b10218c18940863011b03ce40fa609ba03e9846e80fa60dfe03e9838080fa607ca03e982bd80fa6017600b08043c2b14010f0ac30043c2ae4010f0abb0043c0a8c010f07370043c2acc010f07550043c10e4010f04370043c10d4010f04330043c2b34010f00e10043c019c010f00790043c028c010f08190043c10c4010f05410043c1b4c010f04e50043c233c010f093d0043c1384010f04dd0043c1364010f06ff0043c1c04010f04d50043c021c07d303f901f4c134c07d304d101f4c0fa40e5300d90394c1cec0e53072b0394c1df40e530a090394c1c2c0e53070d0394c15ec0e53081d0394c01ac0e530003027c40fa609b203e9826a80fa609a603e9838080fa607f203e9856280fa613f203e9855980fa608ca03e9816b80fa60eaa03e9816f80fa6086e03e9821a80fa6086603e9821c80fa60b2a03e9824180fa607d20729820981ca608220729828581ca60e1a0729843181ca608d60729834781ca611420729805081ca6053a0729801581ca6103e05088347c115c14250431855d810c605460431839b810c6157204318562810c615860431840c810c6159a043180ca810c602de04318025810c601c2043184fc810c6156604318232810c60eaa0431816e810c60dd604318244810c60dae04318288810c60ebe0431809d810c6035e04318394810c609de0431821881a3e09ba068f826c81a3e0dfe068f838081a3e010e068f833681a3e0822068f838681a3e1412068f827b81a3e0fc6068f84a781a3e1162068f845181a3e052a068f831781a3e0592068e8218c1224086306eb0218c2aec086305110218c0a8c086307370218c2ae408630ac50218c2b0c086308190218c1b5c0863075f0218c06bc0863013b0218c2b34086301950218c1ca4086304ef0218c0524086300790218c012c086300e10218c2acc086305730218c1d54086304830218c245c086305030218c229408630a090218c25cc086309970218c0364086304110218c0d340863034b0218c2b04086306f90218c1f840863065b0218c10c41337006304a64229609c208a58272822960dd608a582b9822960eaa08a5848b82296091208a5855d822960a2208a5836b822960ebe08a580d782296158a08a5809d822960e5208a582778229605ba08a58456822960eb208a5827b822960fc608a584a782296114608a5825482296114a099b808181e7210330ac5040cc2b3410330185040cc01e41033004b040cc03841033004f040cc2aec10330ab3040cc0a8c103309f9040cc1bac10330573040cc139c103304e3040cc1d5410330489040cc121c10330485040cc120c10330285040cc2b1c10330703040cc14541033038f040cc0bf410330363040cc0dcc103304e1040cc245c103304d9040cc13bc10330087040cc0fe4103304e5040cc150410330503040cc2b4410330419040cc29ec1033081904cdc266c15a70ad3056ac036415ab0411056ac0d3c15ab0a09056ac0e3415ab0545050642b4e158e0ad3838182b4e09c20ad3827282b4e0a820ad383aa82b4e0dd60ad382b982b4e119a0ad381c582b4e13f20ad3814282b4e08ca0ad3816f82b4e09060ad3821982b4e154e0ad380da82b4e09160ad3822d82b4e04d60ad381c682b4e15260ad383d9811aa103302c1040cc1c0c103304e1040cc139410330541040cc1d54103306eb040cc15cc103308cd040cc0e2c103308e5040cc04bc10330aa7040cc206415a5) (ReplayFast.packedGroup 3 0x59d82458167614c6059d82268167608d6059d85508167604b6059d84f58167611ce059d8513816760592059d81b4816760672059d842980d2a0aeb075502bac16140aeb06eb02bac15cc0aeb04e702bac138c0aeb04df02bac136c0aeb03ff02bac15d40b3b033902cec01a40df904218227810860eaa042182cc8108613f204218232810860dd6042182b98108609ce042182718108609be0421826d8108605ba0421821b81086086a04218219810860872042182ca8108601660421806c810860806042182008108607fe0421824b810860a3604218385810860672042181a381086061604218245810860f72042182698108609b2042184a78108611620421836781086111a0421826e810861222))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59d851181676158a059d855d816760546059d839b816761572059d85618167605f2059d8070816760816059d805b816760096059d80b7816760842059d8504816760aea059d806c8167613f2059d8147816760eaa059d82c28167600ea059d82328167605be059d8246816760b32059d8241816760886059d821e816760872059d8219816760e76) (ReplayFast.packedGroup 0 0x16761566059d804381676089e))))
def a0 : List (Nat × Nat) := [(55,0x2e807c03c01d80c806002f013006802200b), (67,0x2d815c0a3048010403e011), (89,0xf007002f01700a304f0204082036), (90,0x65d07802d81500a302080f8078030010007c03400e), (380,0x23c0e005c02dc14603e010007c03400e), (500,0x32e02e816c0ae05600f807803b01800a403400e), (528,0x2e014008803c01c00c105b82b81500a304f010407c03c018008002200e), (536,0x65d088028c0c2030010004401c00c), (698,0x2740ae05602a014604101f00ec07201a), (701,0x65d2d402e814604101f00c005a02000f806802200e), (718,0xfe05702a014609002080ec03e011), (839,0x6082b41520a3)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb48059c2aec0167094f0059c2acc016701df0059c0ab40167040b0059c02f4016702ab0059c10e4016704370059c10d4016704330059c1364016707a10059c13540167070b0059c0bf4016704d30059c0ffc016703e30059c0b2c016704d10059c0364016707790059c036c016700e10059c0394016702970059c18a4016709810059c1f34016707850059c000c09f1001b810e8006e042609688005c0a8c00170ab30005c021c001701670005c2aec001707370005c27e4001704650005c1d54001702df0005c1224001704390005c12340017001b0005c0acc001700d10005c02fc001700c10005c28dc00170a910005c1c04001704970005c24e4001700b70005c2b1c001704710005c0e2c001707030005c0e34001701b90005c26240017094f0005c002c016701370059c048401670143032c4006e13f2001b85598006e08ca001b83aa8006e05be001b82468006e0546001b80438006e02ce001b81558006e1576001b839b8006e0912001b82218006e0882001b821c8006e0166001b814b8006e003603f3800c80fce0ef203f3816580fce037203f3856380fce040603f384cc80fce0e5603f383e380fce12b203f380ef80fce08e203f3816a80fce058203f3826e80fce09b203f383d080fce09aa03f3838580fce082203f3826980fce07fe03f3826880fce01b203f3851780fce033e03f3817e80fce078a03f3809d8190a05fb0411017ec0ffc05fb00d9017ec05dc05fb00e3017ec0f8c05fb0755017ec0b7405fb094f017ec22c405fb085f017ec230c05fb062f017ec18c405fb079b017ec058405fb0153049b40b060eaa02c1816e80b060dd602c182b980b06091202c1827080b0611e202c1827280b060a8202c183c080b060dbe02c1836b80b060a2202c1827780b06026a02c1827b80b060ebe02c1832180b06116602c1845481e72037306eb00dcc15cc037304e700dcc138c0373075500dcc1c0c0373051500dcc0bf40373090d00dcc13640373097100dcc1354037304d302684059e055a016784ae8059e012e016784cc8059e0d1e033c8059c021c01670abb0059c0a8c016707370059c1d54016702dd0059c1bac016705730059c02cc02cf038b00b3c1c0c02cf038d00b3c002c02cf04e100b3c23c402cf01b500b3c253c02cf004b00b3c050c02cf04e500b3c2b3402cf082f00b3c226c02cf04a900b3c18f402cf042500b3c107c0dc500b384fc802ce156600b38232802ce0eaa00b3816f802ce091a00b38155802ce157600b38151802ce0e6e00b38244802ce088600b38220802ce087200b38563802ce040600b384cc802ce152a00b383e3802ce12b200b380ef802ce03b600b38150802ce08e200b3816a802ce159a00b38070802ce00ce00b380ca802ce01660167805b8059e06fa0167819d8059e06f6016781a68059e082204c0805bc1d54016f0443005bc10fc016f06bb005bc11ec03f100b3855d802ce0e5600b38559802ce0dd600b382b9802ce09ce00b38271802ce09be00b3826d802ce07f200b3806c802ce07e600b38208802ce06b200b3837e802ce0f4200b381ad802ce06be00b38360802ce09ba00b3809d802ce0c8600b380b382532001700870005c0aac00170abb0005c0a8c001707370005c27e400170ab30005c1194001706eb0005c15cc001704e70005c138c001704410005c10f40017038b0005c1c0c001705150005c0e34001704310005c0a54001700b30005c002c016f034f005bc1e840ab1000b83758002e0ae6000b82738002e09c6000b828a8002e09b2000b826a8002e09a6000b82688002e1576000b81c58002e036a000b83818002e0862000b85598002e0546000b83eb8002e1432000b8005802de01ba00b784fe80c4a016704d90059c1354016704d30059c0aac016707550059c110c0167043f0059c1c04016709230059c1aec016709670059c07e40167047b0059c1e8401670a1902474021e1576008781518021e0e6e008784fc8021e1566008782328021e0dd6008782b98021e09ce008782718021e0eaa0087816f8021e0912008782438021e090a008782418021e08860087821f8021e08720087855c8021e158a008785618021e010e00b382cc802ce089e00b38246802ce144600b3817c802ce009600b3803c802ce016600b7855f802de156e00b780fc802de08f600b78238802de12d600b78381802de0a2a00b781c7802de05fa00b781b1802de09c200b7848b802de09b200b78277802de09ca00b7826a802de0a8200b78269802de0a0600b782bd802de069e00b78504802de071a00b782a28283201670abb0059c0a8c016707370059c2ae401670ac50059c2b0c016700870059c2acc0167044f0059c0be4016700b70059c012c016700e10059c288c016709f90059c1194016707550059c0b7c0167048d0059c1664016704830059c10cc016705850059c102c016702c10059c06e4016700b30210c0364084303e70210c100c084300ad0210c125c084302d50210c0a2c0843048b0210c2a3c084305870235406e613f201b98232806e60eaa01b9816f806e6091a01b98241806e6086601b98147806e60ece01b98414806e603e201b983be806e6052601b980dc81086092e042183148108608d604218201810860572042181308108601b2042182e2810860e760421855381086036604218131810860a82042184aa80ed20583040b0160c1d54058305850160c2aec058302a30160c1cdc05830ab90160c2b1405830ac30160c021c05830ab30160c113c058302f90160c05bc058300b70160c01e4058300670160c012c058300e10160c288c058309f90160c1194058302df0160c1234058305990160c0b5c058302a70160c1224058304430160c10e4058304210160c2824058305750160c03640583059d0160c0b64058302090160c1ee4058309e30160c125c05830aa70160c2414058301b30160c1504058304710160c0dac058303590160c0d14058307170160c0b040a8f006902a3c0f8c0a8f062b02a3c15f40a8f095f02a3c10b40a8d) (ReplayFast.packedGroup 3 0x755005ac0b7c016b02a3005ac006c016b048d005ac1bac016b0573005ac23c4016b04e1005ac1394016b04fd005ac25a4016b01df005ac0884016b02ad005ac102c016b00bd005ac2aec016b0737005ac1224016b0439005ac10dc016b0435005ac1de4016b04b9005ac12ec016b05b9005ac16ec016b0271005ac11c4016b0501005ac09bc016b0041005a40346091200d183758034609c200d18272803460f0200d18277803460ae600d183aa80346122e00d18241803460a8200d182818034611e200d1827e80346081600d1805e8034613f200d1824380346090a00d1821c80346059600d183db803460a1a00d1825d803460b7200d182dd8034604e200d18238803460a0200d18137803460082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb58417802d6129e00b580ed802d603be00b58110802d6055a00b58205802d6017a00b584fc802d608ca00b5816f802d6091a00b58273802d609c600b5826f802d609b600b5816e802d601a200b5805a8048604ce0121828680486118a012183ce80486110201218260804860f2a0121837e8048600260624805ac27e4016b0ab3005ac1194016b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb583aa802d6157600b58151802d60e6e00b58043802d6156600b5800d802d6001600b584b4802d6016600b5826e802d611e200b58270802d609ca00b582a0802d60a22) (ReplayFast.packedGroup 0 0xb58375802d60ae6))))))
def a1 : List (Nat × Nat) := [(5,0x7802e014609002080e803e011), (13,0x3041720af0518278120041), (67,0x15c0a3048010403e011), (89,0x18d01620af05182000e204101d808003e011), (90,0x3fc1e00be0518240100071020807c02200e), (91,0x6b830417c0b805b82bc146036), (104,0x32e84001fe0f006a02f81500a303881bc08203b018008003e00e), (220,0x1740a301d007c02200f), (352,0x65d07f03c01c00d705182000f406e01f00c004001f), (382,0x70028c100071037010407c03001680a4040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e7004ec138c013b04df004ec136c013b0755004ec0b74013b0435004ec10dc013b0433004ec1bbc013b0345004ec2034013b06fd004ec146c013b033b004ec04ec013b07c1004ec134c03b500198205800661566001984c7800661412001984fc800660eaa0019816f8006605ba00198241800660866001981648006604c20019823580066056a0019800c8027607a2009d804b80276001e009d8018802760026075c8018c10cc006304830018c1d54006302df0018c11ac006302b50018c0394006300e10018c036c00630ab30018c263c00630abb0018c00c4013b0629004ec001c013b0853004ec0ebc013b079b004ec0ecc013b0319004ec0cbc013b0541004ec04ec143d009780708025e01b60097855d8025e0dd6009782b98025e09ce009782718025e09be0097826d8025e0a3a009781ac8025e06be009781a68025e09a60097809d8076a00630ab30018c2824006302970018c0074006307790018c0994006303570018c214c11a1001984fc8006604c2001981648006601ca0019806d80066156600198504800660c32001983128006607a60019814b80066003a0019800c800c60ef200318515800c604ca0031845a80d5a001702a30005c2acc001700870005c006c00170abb0005c1cdc001709f90005c1194001704410005c10f40017000b0018c02f40063040b0018c00c4012f0217004bc082c012f0207004bc1cac012f0421004bc1a3c012f0559004bc16ac012f0295004bc0b24012f048f004bc12e4012f0097004ec253c013b009d02124025e0dd6009782b98025e09ce009782718025e09be0097826d8025e086e0097821a8025e08660097821c8025e0b2a009782678025e01660097804b820c2097306eb025cc15cc097304e7025cc138c097304df025cc136c09730437025cc10d409730433025cc10e409730595025cc133c097304c3025cc03640973009704184123e07f2048f81ff80cea084b00db0212c05dc084b06250212c18bc084b02970212c0b2c0ef10421855d81086010e0421855981086006204218105810860e56042181038108604360421810b8108605460421800d8108600160421805e8108605560421839b810860eaa0421816e810860dd6042182428108612ba0421805981086129e04218210810960a820425836b810960a22042583af810960276042582128123e057a048f83448123e091e04b980a7812e602ee04b980cf812e6113604b98458812e6083a04b984ad81912091f040b0247c02f4091f09f90247c2acc091f04650247c110c091f043f0247c10f4091f04c10247c130c091f05770247c19b4091f04010247c125c091f033b0247c0c44091f048b0247c17ac091f05b50247c07240899042583758109615760425815581096156604258105810960e560425810381096016604258210810960a8204258288810960dae042583af810960276042584a78109604360425810b8109608160425805e810960eaa042582c28109613f20425823281096090e042582128123e0aee048f83368123e092e048f84918123e0916048f826e8123e016a048f84c481a0a084b07550212c0b74084b06eb0212c053c084b01770212c067c084b08ad0212c22c4084b06e30212c256c084b018f032141086157604218559810860eaa0421827281086119e042182708108609ba0421826c8108612460421826a810860e1a042183eb8108609a60421806d8108601c2042180748108603b60421849880fce15960ac880edc134403b700bd00edc2acc03b7043700edc10d403b7043300edc10e403b7059500edc28c403b7097100edc20ec02cf0a0f0284402ce157600b38395802ce081600b383aa802ce0b0a00b3816e802ce054e00b38244802ce077200b381e0802ce060a00b381e2802ce06fa00b38277802ce027600b38336802ce09ee00b38074802ce029e00b3836b802ce115a00b382a0802ce119e00b383fe802ce008200b38522802ce006600b380c082112006302a30018c2acc006300870018c006c0063000b0018c102c006300bd0018c2aec006307370018c27e4006304650018c1bac006305730018c139c006304e30018c137c006304db0018c10dc006304350018c10cc006304390018c1654006304cf0018c1d54006304890018c25a4006302ad0018c0884006301df0018c076c006301210018c02cc006303b90018c0f040063035b0018c20c4006303050018c13bc006303e30018c0ffc006304f70018c0364006306d70018c0384006300e50018c1504006307cd0018c1394006308cf0018c2484006304e10018c2254006304dd0018c1364006304d50018c134c006304d10018c25c4006304f90018c1d240063063d0018c00c41489012183aa8048605be012182468048613f20121824480486087201218395804860ea60121824580486016a012181388048608e20121854e8048604d6012183d982762016b09f9005ac1d54016b02df005ac121c016b0483005ac161c016b05a702f1402ce156600b38043802ce054600b384b4802ce03b600b380ef802ce044200b38156802ce003600b38005802ce081600b3805e802ce0eaa00b382c2802ce157600b3839b802ce0dd600b382b9802ce09ce00b38271802ce09be00b3826d802ce086e00b3821a802ce086600b3821c802ce0b2a00b38059802d609ba00b58270802d6121a00b5848b802d611e200b58272802d60a8200b583c1802d60a2200b58417802d6016a012183bb804860242016782698059e09a2016784b88059e02860167837e8059e0af6016781508059e0072016780208059e007a016781918059e14360167855e814220287075500a1c0b74028706eb00a1c15cc028704c100a1c227c0287088103ce404860dd6012182b98048609ce012182718048609be0121826d804860a3a0121817e8146a016b0abb005ac0a8c016b0737005ac021c016b0ab3005ac006c016b000b005ac25a4016b00b3005ac1374016b04e1005ac1bac016b0573005ac02d4024302970090c0074024307790090c099c0a19) (ReplayFast.packedGroup 3 0x6d7004bc1444012f04f1004bc20bc012f04a9004bc0b0c012f0101004bc24bc012f08ff03ce4003e1566000f84c78003e131a000f800c8003e1412000f80188003e0816000f800780272006306eb0018c15cc006307550018c1c34006300970018c13640063090d026e4003e033e000f80728003e1566000f80f28003e131e000f84fc8003e051e000f855d8003e08ca000f83aa8003e05be000f82428003e0906000f845a8003e052a000f8007800c6006200b38258802ce14c600b382d6802ce096e00b382e9802ce11fa00b3811c802ce059600b382c1802ce0b4a00b38198802ce066e00b3816a802ce02760642804ec0394013b00e1004ec036c013b040b004ec2aec013b06eb004ec15cc013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7550007c0b74001f00190007c003c012f00970059c1374016704d90059c248c016704d50059c134c0167009d0059c076c016703d10059c0f3c0c31009d855d802760eaa009d849880fca012f0abb004bc2acc012f09f9004bc0b5c012f0755004bc0b74012f06eb004bc15cc012f0489004bc1384012f08f1004bc1394012f0541004bc1e04012f) (ReplayFast.packedGroup 1 0x7c053c001f00e90007c0384001f00db0007c2acc001f02190007c263c001f098d0007c0aac001f))))
def a2 : List (Nat × Nat) := [(5,0x1e00a3048010403e011), (7,0x141078835017e0ba05b02bc1500a3040014008203b018008003e011), (12,0xa083c41da0d405b02bc1500a3028010407c03b018008003e011), (24,0xa083f816c0ac0518104076030016008003e011), (78,0x9b03f814605f02080ec06e01f), (90,0x4001f40f407802f01580a3), (144,0x2000f007002f01700ac054028c102041), (161,0xcba0f005182000e206e030817808203e01e00c0052020), (179,0xb5057f08f044018205e01f00ec06002000f806002200e), (237,0x5a808f044014605e02080ec06e030010007c022004), (505,0x1fc0e0051817c0ac01f), (583,0xb6054028c082039), (604,0x5001e00a8051820008203e01e00e0040011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d851b802760912009d81788027609de009d8151802760e6e009d824380276090a009d817780276036a009d80a1802760596009d83bb802760a8a009d80688027605ce009d814b81de20123000b0048c0bac012302e90048c003c012307630048c120c012306f10048c1344012304d30048c1354012304d90048c1374012304e10048c1394012305410048c140c01230abb0048c0bb4012306eb0048c15cc012307550048c23c40123082f0048c243401230a370048c1224012302f10048c13bc012302a30048c1cdc01230ab30048c121c012304850048c0244013b01df004ec07c4013b0ab9004ec0b9c013b02ef004ec1514013b011d004ec06d4013b09ff004ec01e4013b014b004ec1d24013b063d004ec1964013b041f03714024615660091822b802461426009180058024605d60091817480246001e0091855d8024605da009183788024609a2009182698024609aa0091826c8024609ba009182708024609ca00918375802460ae6009183aa8024611e20091841780246146e00918151802460e6e009184fc8024608ca0091822180246087e0091821e80246086a00918219802460b6a009182df80246144a009180488027605de009d838c80276023a009d80da802760516009d824580276089a009d805a802760d9e009d814d80276038e009d80e48027605aa009d817080276044e009d82f5802760cee009d83ea8027605a2009d813d802760dc6009d817980276023e04a48048c2acc0123000b0048c10d4012304330048c10f40123043f0048c115c012305b50048c16fc01230a250048c0bac012304830048c1d54012306eb0048c15cc012306f10048c1344012304d30048c1354012304d90048c1374012308cd0048c0b7c0123046b0048c003c0123040b0048c1384012304e50048c150401230abb0048c0bb4012308f10048c20bc01230a370048c0a8c012307370048c27e40123028f0048c25dc012302610048c1df4012304970048c2a9c012301250048c0364012300e10048c053c0123063b0048c196401230a350048c2ae4012302b90048c1b240a19000f80058003e1566000f81518003e087e000f821e8003e055a000f80438003e08ae000f85098003e0b66000f80188003e1446000f84ae8003e04ba000f824b8003e12ce000f82c88003e131e000f800780bca010f02e30043c1ce4010f00990043c282405dd003183aa800c605be0031821f800c6087a0031822b82402001f017d0007c2acc001f00d50007c0ab4001f000b0007c1bc4001f04d10007c134c001f04d50007c1364001f04dd0007c1384001f04e50007c1bac001f05730007c1d54001f08f10007c2334001f0a370007c2aec001f02ed0007c0a8c001f07370007c27e4001f04650007c0b7c001f04830007c1104001f043f0007c10f4001f04330007c11ac001f02eb0007c1e7c001f01250007c1b64001f095d0007c1ce4001f001b0007c16cc001f08290007c0b1c001f0a250007c176c001f01850007c069c001f083f0007c168c0dc5000b855d8002e0546000b839b8002e13f2000b85598002e08ca000b83aa8002e05be000b82418002e087e000b821e8002e0866000b80438002e0036000b82468002e0016000f81478003e1412000f84c78003e03ca000f84cc8003e12ce000f84c68003e12e6000f800c8003e092e000f839d8003e001e00318480800c60b6600318235800c6058e003180188024608160091804e8024601b200918048802ce132600b381ac802ce06be00b381a6802ce024a00b380be802ce0fd200b380c58176a013b02b7004ec2aec013b09f9004ec2acc013b0465004ec1d54013b02df004ec03a4013b0189004ec067c013b00b3004ec0dec013b03bf004ec027401b7017d006dc1f2401b7049d006dc0b3c01b702d502c3402ce157600b3804b802ce026e03f2804bc067c012f0189004bc053c012f0755004bc0b74012f0435004bc10dc012f0433004bc1bbc012f06eb004bc0a9c012f0439004bc23fc012f08ad004bc0ddc012f084d004bc1e6c012f017d004bc208c012f05a30371400c60eaa0031816f800c6054600318559800c6010e0031800d800c6087e0031821e800c60016003180f2800c6001e00318480800c6131e0031855d800c613f200318232800c6051e003184cc800c612ce0031800c800c60e760031824b800c61412003184cb800c6069e003181c9800c60716003181b9800c6070e00318208800c6027600318336800c6029e08fe8007c021c001f0ab30007c002c001f098f0007c2aec001f09f90007c1194001f02a30007c006c001f028f0007c0794001f09990007c259c001f00190007c1cec001f04970007c25a4001f0a090007c1d54001f02df0007c1234001f07370007c1bac001f05730007c1ce4001f000f0018c0d3c006303930018c0e2c006307030018c06e4006303730018c10440063013b0018c19b4006300db0018c053c006300130018c23fc0f390013808d8004e002606248007c2acc001f09730007c263c001f098d0007c102c001f000f006c400660eaa0019816f80066091a001984fc80066090a001982418006608860019821e800660866001982458006614c6001982268006608d600198351800660c2e0019823a81a22001f0ab30007c263c001f098d0007c2824001f09f90007c0a3c001f0abb0007c1194001f04870007c036c001f00e10007c0394001f00e90007c00c4001f00970007c0064001f000f0059c1cec0167048b0059c178c016705f90059c11f40d05009785598025e03ca009784fc8025e051e0097855d8025e0dd6009782b98025e0eaa0097804b802ce09ba00b38270802ce122600b38272802ce0a1a00b382a0802ce04ca00b38288802ce0c4e00b3808d813ea012f02b9004bc102c012f0ab3004bc0794012f098f004bc27e4012f028f004bc0aac012f0755004bc0b7c012f02dd004bc1364012f0923004bc1354012f070b004bc0274012f04d3004bc23ec012f01db004bc03c4012f078b004bc1f04012f08d1004bc0b240d91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb3851b802ce054600b3839b802ce13f200b38559802ce08ca00b38110802ce043a00b3804e802ce141200b380f2802ce05ca00b3855c802ce05ce00b380598034601b200d182c480346154e00d183af80346091600d184e980346152600d1803382882016700690059c0f8c016704d50059c1364016704dd0059c1384016704e50059c038c016700e50059c039c016709650059c194c01670429050e402761566009d811080276042e009d80058027605c6009d8007802760816009d83b1802760906009d83788027609a2009d82698027609aa009d826c8027609ba009d82708027609ca009d82a0802760a06009d855d8027605da009d8375802760ae6009d83aa8027611e2009d841780276119a) (ReplayFast.packedGroup 2 0x2ce001600b38171802ce07fe00b38175802ce086600b38241802ce0eaa00b38375802ce0ae600b38378802ce09a200b38269802ce09aa00b3826c802ce09ba00b38466802ce05be00b38235802ce001e00b38205802ce09c200b38272802ce0a8200b3836b802ce157600b38176802ce11e200b38417802ce121a))))
def a3 : List (Nat × Nat) := [(5,0xa3048010403e011), (7,0x14609002080ec06201f), (9,0x88018409a030016808002200e), (12,0x10007f03e41e20bc05d02e016c0a3), (24,0xc906082c01520a3), (67,0x3041500a30480104062010), (72,0x3201740a9051824008201f), (75,0xa083f81900b605182000f2068030817809804101f00ec040011), (78,0x7802c41500a3048010407601f), (89,0x6402c41500a3048010407601f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b826c8046e09aa011b83858046e09a6011b81ff8046e013a011b80488046e033e011b82608046e11ca011b82088046e0a16011b83868046e03d6011b80dd81562013b0541004ec1b5c013b075f004ec0b34013b09af004ec1d54013b02cb004ec1ddc013b09a9004ec05ac013b0579004ec2344013b06ff004ec06fc0ef1009183aa802460b0a009184fc8024608ca0091822180246088200918321802460c8a0091816a8024605a2009180ff80246043600918109802460402009183808024602fa0091824b80246091606168007c1504001f06d70007c1d7c001f06eb0007c1e04001f04890007c13c4001f01b50007c0ad4001f09f90007c0b5c001f07550007c0b74001f05730007c245c001f079d0007c1ddc001f08b30007c28ec001f06450007c125c001f054f0007c0b44001f048b0007c116c0c2d000b855d8002e1566000b81518002e13f2000b816b8002e0eaa000b816e8002e0dd6000b82b98002e0912000b839b8002e0016000f83788003e05e2000f83b18003e05da000f82688003e09a6000f826a8003e09b2000f826e8003e146e000f82708003e11e2000f82728003e105e000f82a08003e0dae000f82788003e001e009182c280246158e0091817980246035e009180488027605de009d83bb80276013a011b815a8046e0f3a011b808d8047e1166011f851d8047e0c8a011f824b8047e0a9e011f81688047e0916011f822d8185a023702ad008dc00c4010d009d83b1802760eaa009d82c280276158e009d83788027609a2009d82698027609aa009d826c8027609ba009d82708027609ca009d83bb8027605e6009d80d78027605e2009d8244802760a82009d836b8027609e2009d8375802760ae6009d84668027613f2009d82328027605be009d816e802760906009d822080276087a009d82198027608d6009d817580276013a011b84548046e055a011b83cf8265a013b09f9004ec0b5c013b0a3b004ec190c013b0497004ec153c013b02d5034f4024605da009183aa802460b0a009185638024605e6009180d78024605e200918244802460de2009182688024609a60091826a8024609b20091826e8024609c200918272802460a820091836b8024609e200918375802460ae6009184668024609de0091839b8024613f20091816f8024605ba00918241802460866009185048024612ee0091817280246132e009182088024601b20091807280246029e009180c480246033e009180488027608d6009d8175802760aa6009d81618027601b6009d82c78027605c6009d816a8027603e2009d856080276133202e68048c2824012302e50048c1bc4012304d10048c134c012304d50048c1364012304dd0048c1d54012302dd0048c1bac012305730048c0ad4012300b30048c1e74012302e30048c23ec012304a90048c040401230103045a4003e0016000f83788003e09a2000f82698003e09aa000f826c8003e09ba000f82708003e09ca000f82a08003e0dae000f83aa8003e0dd6000f82b98003e119a000f855d8003e05da000f84fc8003e1566000f82328003e0912000f82218003e087a000f821c8003e0866000f80488003e001e009d816d80276154e009d80da80276035e009d82458027608b6009d830b8027605de009d83af80276089a009d8135802761542009d823880276152e067c8007c1d54001f06eb0007c15cc001f000b0007c1bc4001f04d10007c134c001f04d50007c1364001f04dd0007c0244001f02b50007c1e74001f02e90007c003c013b040b004ec2aec013b02ed004ec1384013b04e5004ec23c4013b082f004ec28dc013b02a3004ec1cdc013b0ab3004ec0b74013b009d008dc282402370977008dc0b94023700d9008dc03940237014f008dc02cc023702e3008dc23ec023704a9008dc040402370103045a402ce0eca0828804ec1d54013b06eb004ec15cc013b000b004ec1bc4013b04d1004ec134c013b04d5004ec1364013b04dd004ec0244013b02b5004ec1e74013b02e9004ec003c013b0763004ec120c013b04e1004ec1394013b0541004ec140c013b0a37004ec1224013b02f1004ec13bc013b0abb004ec0bb4013b02a3004ec1cdc013b0ab3004ec121c013b0485004ec0bbc013b0119004ec0274016704570059c284c016700310059c0b94016702210059c077c01670a8f0059c0b9c016704970059c1514016704030461402760016009d817780276001e009d8205802760ec6009d8241802760de2009d82688027609a6009d826a8027609b2009d826e8027609c2009d8272802760a82009d8281802761576009d8176802760dd6009d82b9802760eaa009d847880276105e009d851b802760912009d81788027609de009d8151802760e6e009d855980276090e009d82428027605c6009d804e802ce028600b384ad802ce0a8a02e68048c002c012302e90048c003c0123040b0048c0bc4012304890048c1bc4012304d10048c134c012304d50048c1364012304dd0048c1384012304e50048c1504012306d70048c13c401230abb0048c0bb4012306eb0048c15cc012307550048c23c40123082f0048c233401230a370048c1d8c012302a30048c1cdc012309f90048c2acc012304650048c0b7c012302dd0048c120c012304410048c10f4012304330048c11ac012302eb0048c0244016702e30059c0ffc016700b3008dc1e7c023702e5008dc0f8c023700d1008dc0364023700e3008dc03940237014f008dc05dc02370189008dc154c023702c3008dc036c023702ef008dc1ec4023707cb008dc22e4126900db82328036e05ae00db81478036e04c200db83308036e125e00db81678036e024a00db80ad8192a01a306f10068c134401a304d30068c135401a304d90068c137401a304e10068c139401a305410068c1b5c01a307550068c1bac01a305730068c233401a302ed0068c27e401a304650068c0b7c01a302db0068c2a9c01a301b50068c06bc01a3048b0068c116c01a302ef0068c1d7c01a30a930068c161c01a307570068c09c41539) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d30048c134401230ab30048c002c012300590048c046c012307550048c161401230ac70048c0b74012302df0048c08a4012304b10048c27e4012300e10048c038c012300e50048c053c0123019f0048c28c4012301850048c0a3c01230a090048c07d4012309790048c2aa40123070d0048c0f8c012301030048c0ecc0123009100dcc0b2c0373098700dcc170c037302c900dcc0b1c0373064f00dcc194c0373065100dcc1954037303d503b44040e07c60103847d8040e0952010380808040e0206064e80c2c1d54030b058500c2c2b1c030b09af00c2c1224030b03c100c2c0f14030b04ef00c2c0244030b04f700c2c22dc030b01e300c2c080c0de5011b83aa8046e0962011b84fc8046e05ba011b81668046e036a011b84d68046e023601858272806160e1e018582708061602320185826e8061609b20185838580616023e018580a78061602ee0185832c8061609520185815f8061602020185824d80616058e018580ab806160d260496808fc0ffc023f04d5008fc134c023f01b5008fc27e4023f0465008fc10dc023f0435008fc10cc023f0439008fc1654023f0441008fc10f4023f04c1008fc2394023f0411008fc142c023f070d008fc07ac023f01bb02ac4046e059a011b84d68046e036a011b83aa8046e0b0a011b85638046e056a011b84fc8046e08ca011b821b8046e086a011b82198046e0872011b82ca8046e0882011b821e8046e0a82011b836b8046e0ebe011b80078046e09ba) (ReplayFast.packedGroup 0 0x48c0ffc012304d90048c13540123))))
def a4 : List (Nat × Nat) := [(5,0x51824008201f), (7,0x6af32e83f81920c105181c40c205e02080f8060020), (72,0x6340a083241760a304001840bc04101f00c005201f), (78,0xd5e63407f030414609103881bc090041), (89,0x1e20c906082a4146090), (104,0x7003341820a30480204082010), (109,0x3b585e01fa0f106e03341820800308124070029), (129,0xb004b010006102f013408a03c01800b4052020), (141,0x6483041760a304881c40c205e02080f8060020), (143,0x2fc05001820a304881c40c204101f00c0052020), (194,0x6340bf03c01920c105d828c122080038017808203e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d00b6c136402db06ff00b6c1c2c02db070d00b6c104402db03e300b6c076c02db00d900b6c0e2402db03b100b6c038c02db00e500b6c039c02db07a300b6c199402db082100b6c05b40add025d8005809761566025d80f58097603ea025d802c809760122025d80f8809760546025d811c809760286025d821f809760906025d83aa8097605be025d816e809760452025d821e809760962025d80dc80976091e025d84fc80976050a025d815a809761576025d8232809760dd6025d82b98097609ce025d82718097609ba025d828a8097604ba02e1827080b8611e202e1820580b8607ca02e1805a80b8609ca02e1806c80b8605aa02e1813880b8609fa02e1807580b86015a02e180208140204f70ab3013dc002c04f70059013dc024404f701f1013dc0a8c04f70239013dc050c04f7043f013dc120c04f70755013dc0b7c04f702dd013dc08a404f7043d013dc12c404f701b9013dc123c04f709f9013dc0a1404f702b5013dc2aec04f70465013dc1bac04f70573013dc139c04f704e3013dc10dc04f70433013dc089c04f707bb013dc075404f70757013dc122c04f70497013dc099404f704dd013dc145404f7025d013dc138404f7090d013dc23c404f7040b013dc282404f70979013dc139404f700d9013dc16a404f700e1013dc053c04f70a21013dc29d404f70297013dc143404f709db013dc098c04f7023702e14099600b20265855980996086e0265821a8099608660265821c809960b2a0265826c8099609aa02658269809960a16026582848099611ca026581f08099602520265806e8277204bb06eb012ec15cc04bb04e7012ec138c04bb0755012ec122404bb04dd012ec145404bb04e1012ec23c404bb079d012ec102c04bb04e5012ec036404bb0541012ec1e0404bb014f012ec062404bb06d7012ec13bc04bb0acf012ec13dc04bb06e3012ec046404bb012d02544050e087e014382418050e0eaa0143816f8050e05ba014381148050e087a014382588050e0372014383758050e0ae6014382738050e09c60143826f8050e0912014383808050e06e60143819d8050e0a42014381bc8050e09ba014382058050e0af2014380ed8050e09c2014383868050e09ca014385048050e03d6014381be8050e0286025d84ad82302047309f9011cc0a1404730755011cc0b74047302df011cc08a4047304b1011cc119404730489011cc121c04730483011cc110c0473043f011cc10e404730599011cc113c047307b9011cc082404730497011cc2adc047301f9011cc278c04730403011cc0b440473047b011cc075404730471011cc237c04730891011cc09c4047301f5011cc169c047300b5011cc1694047302cf011cc23bc047302c3011cc0afc0aa101f18005807c6156601f18151807c613f201f18159807c6017a01f1805f807c6018201f1851b807c612da01f18380807c6072601f180f1807c6089e01f184f1807c603aa08de8048c002c01230abb0048c27e401230ab30048c1194012302a30048c1d54012305850048c2b1c012301c90048c024403e302b300f8c02fc03e300c100f8c28dc03e30a9100f8c1c0403e3044f049c407260eaa01c982c280726158e01c984fc80726090a01c9816d807260e5601c9839d8072603ea01c982458072608b601c983738072612de01c9830b807260d4601c9823a81a2201230ab30048c002c012300590048c046c012307550048c161401230ac70048c10fc012304830048c0b7c012302dd0048c08a40123043d0048c12c4012301b90048c0a8c012309f90048c1bac012305730048c139c012304e30048c137c012304db0048c10d4012304370048c10cc012306ef0048c071c012301c90048c0a3c01230a090048c024403e3070b00f8c203403e306fd00f8c136403e3041100f8c137403e301df00f8c079403e3019f00f8c036403e3040300f8c25cc03e3049700f8c122c12dd00918559802460392009185048024613f200918147802460eaa009182c280246158e0091802c8024605ba0091816f8024604520091815a80246001600918375802460ae6009182738024609c60091826f8024609b60091821b80246086a00918219802460872009182ca8024607fe00918048807c609ba01f18270807c611e201f183ce807c609ca01f182a0807c609fa01f1836b807c60ebe01f180ed807c60e1a01f1828e807c609a601f180ef807c603ca01f180cf807c6034601f18472807c60a1601f182ff807c60a0201f18096807c60cae01f1815f807c60da201f18284807c6025201f1824b807c6091601f1822d807c604b605c080f2c27e403cb0a3b00f2c191403cb049700f2c0b4403cb048b00f2c116c0c2d01df82448077e0dd601df82708077e09ca01df83c08077e09de01df82b98077e0eaa01df848b8077e090601df82a08077e0a0601df82738077e09c601df826f8077e147a01df837c8077e0a1a01df833d8147a03b703ff00edc104403b700d900edc039403b7014f008140726156601c980058072600b201c9808d80726087e01c98241807260eaa01c9816f8072605ba01c9811480726087a01c9825880726037201c98375807260ae601c982738072609c601c9826f8072609b601c9821b80726086a01c9821980726087201c982ca80726099e01c9824480726078201c984188072609de01c980488072609ee01c9826e807260dae01c98270807260a8204e480e3c1d54038f058500e3c2b1c038f09af00e3c1bac038f057300e3c139c038f04e300e3c137c038f04db00e3c10dc038f043500e3c10cc038f043900e3c1654038f04cf00e3c1224038f021700e3c078c038f01f500e3c07ac038f095900e3c0f04038f03c500e3c20c4038f035b00e3c0b54038f04ef00e3c0ffc038f041100e3c19e4038f04f7045b406e603de08d28048c136401230ab30048c002c012300590048c046c012309f90048c1194012304410048c10f4012303ff0048c0244037300d900dcc23940373041100dcc2aa40373033300dcc1c34037301eb00dcc06ec0ab1) (ReplayFast.packedGroup 3 0x1698258805a6037201698247805a609b20169837f805a611420169826a805a60e1601698269805a609a2016980b48097601b2025d808f809760816038c80b4c07c402d3005900b4c1d5402d302dd00b4c038402d300e300b4c03a402d3017700b4c227402d3003d00b4c1c0c02d3038900b4c0e3402d3011900b4c220402d3085b00b4c05a41299003d8518800f60872003d821b800f6086a003d8219800f610ba003d8017800f609f2003d800f800f6007a063a80b6c2acc02db000b00b6c016402db009100b6c07c402db02a300b6c08e402db014300b6c10fc02db048300b6c1d5402db02df00b6c0b7402db022900b6c10f402db04b100b6c06e402db048f00b6c078c02db01f500b6c07ac02db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x169012ec137404bb0515012ec138404bb079d012ec102c04bb03e5012ec139404bb00d9012ec150404bb0781012ec03a404bb00eb012ec1b5c04bb04ef012ec13dc04bb0881012ec22fc04bb08c904a6405a6156601698005805a600b201698048805a603e2016980a1805a6087e01698241805a60eaa0169816f805a605ba01698114805a6087a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43f00b4c120c02d3075500b4c0b7c02d302dd00b4c08a402d3043d00b4c12c402d301b900b4c123c02d302b500b4c1bac02d3057300b4c139c02d304e300b4c122402d3) (ReplayFast.packedGroup 0 0x2d30ab300b4c002c02d3005900b4c024402d301f100b4c050c02d3))))))
def a5 : List (Nat × Nat) := [(30,0x160026c11e05b028c0bc04101f00ec06e02f013008003e004), (72,0x6482ec14606102f010406001f), (161,0x1920c105d02d814609104001840bc04101f00d8060020), (180,0x3c01920b6057028c10006102f010406001f), (182,0x1fe0c9058828c10006102f010406001f), (220,0xe406a033018a0c10548298148091), (227,0xc105d82c41500a304882000e005e02080f8060020), (228,0xe006483041760a304f0244102041), (237,0x2000c205e026811408203e01800b4052020), (239,0x1974bf20f105182440fe06f), (242,0x32e85f82000c9060828c10007f037017808203e), (248,0xba051810407e01f), (284,0x7f83241820b705182781220800308178082020), (306,0x63407f828c13809804001e40c204101f00e006001f), (317,0x7f832417c0b8058028c10006102f010406001f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b0074c134c01d300e900b5c138402d704dd00b5c09ec02d7070d00b5c0f8c02d701db00b5c0ecc02d7070f00b5c0b8402d701d100b5c0b9402d7029700b5c0b8c02d7021700b5c078c02d701f500b5c07e402d706ff00b5c0ec402d702d100b5c05ac0c8902e583aa80b9605be02e5821b80b96086a02e5821980b96087202e582ca80b960dd602e5831e80b960e9202e5814e80b960dc602e5840f80b96005a05088171c110405c7043f0171c157405c702950171c219c05c706ff0171c248c0bad02e1826880b8601c202e1851880b8601be02e1815180b860eaa02e1816e80b86086e02e1821a80b86086602e1821c80b860b2a02e1828580b860ace02e1835e80b860e8202e183ee80b86098a02e181ec813e204f704d1013dc016404f700e1013dc28c404f700df013dc1d5404f704b1013dc002c04f709f9013dc2acc04f70465013dc10dc04f70435013dc10cc04f70439013dc165404f70441013dc10f404f701eb013dc156404f70295013dc06ec04f7050b013dc00e404f70849013dc1f7404f705a1013dc298404f70133013dc0a5c04f70509013dc0eb404f701d5030e405b60dd6016d82b9805b609ce016d8271805b60e06016d828a805b6067a016d8270805b609b200e88038c27e400e304650038c110400e3043d0038c104c00e3040b0038c104400e303290038c0d3c00e301bb0038c07ac0ab1003d8031800f60122003d80f8800f600b2003d821f800f60906003d8559800f60eaa003d816f800f605ba003d8114800f60016003d821e800f60962003d80dc800f607f2003d8038800f609b2003d8385800f6007a016d806c805b6023e016d8205805b61552038c801ec10fc007b0483001ec2acc007b0755001ec0b7c007b02dd001ec08a4007b000b001ec10f4007b04b1001ec06e4007b0059001ec0244007b01f1001ec018c007b0071001ec1364007b070b001ec1664007b003d00b6c03a402db027b00b6c138402db016d0381409ee029e027b8070809ee01ba027b821f809ee0906027b8559809ee0eaa027b816f809ee05ba027b8114809ee0016027b821e809ee0962027b80dc809ee00b2027b8048809ee03e2027b8031809ee00e2027b826c809ee0e16027b82cc809ee007a027b80f1809ee0546027b821a809ee1412027b84bc809ee0cf6027b8386809ee03b6027b81d6809ee14ee027b822c809ee03aa027b80db809ee12fe027b83d5809ee0d1a027b8127819fa02db005900b6c1d5402db02dd00b6c053c02db08ad00b6c038402db000b00b6c2acc02db09af00b6c1bac02db016900b6c0b2c02db09a900b6c1de402db029700b6c06fc02db063d00b6c1d2402db070900b6c00cc0dc5016980cf805a6135e016983aa805a605ba01698244805a6090e01698242805a602c601698387805a61102016981e0805a6078a01698277805a60f2601698322805a609ee016980bf8141a02c7019f00b1c05dc02c7075500b1c0b7402c706eb00b1c122402c7054100b1c1e0402c706d700b1c13bc02c7075f00b1c13dc02c7079300b1c1eb402c708af049b403a60eaa00e9816e803a60dd600e982b9803a6091200e98272803a609f600e982a0803a60f0200e982bc803a603b600e9836b803a609de00e98386803a6141200e9827b803a60eee08808038c0fe400e307550038c166400e309f90038c1bac00e305730038c139c00e304e30038c122400e304dd0038c145400e304e10038c102c00e304e50038c036400e305410038c1e0400e3000f0038c03a400e300eb0038c067c00e306d70038c13bc00e3025d0038c1d7c00e304f70038c0a3c03c9006380488018e03e20063802c8018e087e006382418018e1566006383aa8018e05be0063816e8018e0452006380058018e087a006382588018e0372006381518018e0dd6006382b98018e09ce006382718018e08820063811c8018e091e006380a18018e02da0063801e8018e1396006381058018e0bae0063813d8018e052e0063822d8018e00c60071826e801c60a2a00718270801c6081600718286801c601b2007180a7828d200c70ab30031c116c00c704970031c116400c700590031c002c00c704370031c10d400c704330031c10e400c705950031c110400c704d90031c099400c704d50031c155c00c704d30031c1c3400c705090031c104400c7083b0031c038401b1003d8559800f60016003d802c800f60122003d80f8800f60286003d821f800f60906003d83aa800f605be003d816e800f60452003d821e800f60962003d80dc800f6091e003d80b4800f61412003d8031800f609b2003d837f800f61142003d826a800f60e16003d8554800f612f6003d8386800f609a6003d8070800f601c6003d8074800f603b6003d8268800f6113a003d801e80e2200c70ab30031c05a400c70a090031c002c00c700590031c024400c701f10031c050c00c7043f0031c120c00c707550031c0b7c00c702dd0031c08a400c7043d0031c12c400c701b90031c123c00c702b50031c1bac00c705730031c139c00c704e30031c137400c705150031c138400c7090d0031c245c00c7079d0031c102c00c704e50031c036400c707810031c1e0c00c700e50031c039c00c700e90031c03ac00c7025d0031c018c00e301630038c076c00e3034b0038c01c40add016381f28058e0dd6016382b98058e09ce016382718058e09be0163826d8058e0a360163837e8058e0672016382698058e00d2016383fd8058e02c602e1826880b860ba202e1805880b860046080a8031c016400c7048f0031c102c00c700d90031c039c00c706eb0031c15cc00c707550031c243400c704e70031c138c00c704df0031c136c00c7094d0031c0b8400c706fd0031c0ce400c700690031c018c094d02e1802c80b86091e02e1820580b8601b202e1807480b8601c202e1837580b860ae602e1827380b8609c602e1826f80b8609b602e183aa80b8605ba02e180ed80b86139e02e1828e80b86069602e1801e80b8609a604d0812ec0f9404bb08bf012ec23241299) (ReplayFast.packedGroup 3 0x70b00b5c0c2c02d7048b00b5c136402d7044d00b5c137402d70aa100b5c138402d7083100b5c003c09c900e98031803a6156600e98005803a6012200e98038803a603e200e9802c803a613f200e98375803a6091200e9806c803a6033e00e98074805ae09b2016b826e805ae09c2016b8272805ae0a82016b83c0805ae001e016b836b805ae09de016b827b805ae0ebe016b8147805ae03be01e48074c2acc01d307550074c12c401d3043f0074c120c01d302df0074c0b7401d302290074c002c01d3043d0074c06e401d300590074c024401d301f10074c018c01d300710074c036401d3016d0074c053c01d308ad0074c067c01d300e10074c00f401d301430074c113c01d304430074c135401d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x755001ec0b7c007b02dd001ec08a4007b000b001ec10f4007b04b1001ec06e4007b09f9001ec1194007b06eb001ec15cc007b04e7001ec138c007b04df001ec136c007b0437001ec10d4007b0433001ec10e4007b0595001ec133c007b0443001ec018c007b003d0074c050c01d3044f0074c03a402d7040300b5c100402d703ff00b5c125c02d7) (ReplayFast.packedGroup 0 0x7b0091001ec07c4007b0059001ec10fc007b0483001ec2acc007b))))
def a6 : List (Nat × Nat) := [(30,0x64828c10006102f010406001f), (56,0x1820ba051824408203d), (177,0x35785041fc0f005182000dc05e01f00ec06e030), (180,0x2820fe078033014608003701840bc03e01d80dc060020), (182,0x5041fc0cc06082e81500a304001840bc04101f00e8060020), (302,0x32e84e826c0ba05b028c0de03e01e00ec070037), (317,0x2d405041920ad05181840bc04101f00f007601f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b806a805ae087e016b8241805ae0eaa016b816f805ae05ba016b8114805ae0016016b821e805ae0962016b80dc805ae0122016b802c805ae026a016b83a8805ae0882016b8156805ae13f2016b8232805ae0ab2016b80dd805ae14d6016b8254805ae052a016b806f805ae056a016b8375805ae0ae6016b8273805ae09c6016b80b58082609b20209826e808260a2a020983ce8082610920209808c80cca02d7043f00b5c120c02d70ab300b5c1d5402d702df00b5c0b7402d7022900b5c002c02d7043d00b5c12c402d701b900b5c00f402d7013500b5c1d4402d7009100b5c034c02d700cf00b5c135402d7070b00b5c134c02d7009900b5c09ec07190135821f804d6090601358559804d60eaa0135816f804d605ba01358114804d600160135821e804d60962013580dc804d6007a01358048804d601aa01358067804d600b201358504804d6105a0135833d804d6026a016b826e805ae09b2016b8385805ae0116070c809ac053c026b00e1009ac27e4026b0465009ac1bac026b0573009ac110c026b043d009ac1384026b050d009ac28d4026b0a75009ac122c026b045b009ac2a84089900dd821f80376090600dd83aa8037605be00dd816e80376045200dd821e80376096200dd80dc8037601ba01358504804d6131e082c806ec27e401bb0465006ec10fc01bb0483006ec1d5401bb02df006ec0b7401bb0229006ec10f401bb04b1006ec06e401bb0a29006ec035401bb02ad006ec0ad401bb06eb006ec15cc01bb04e7006ec138c01bb04df006ec10d401bb0437006ec10cc01bb06ef006ec110401bb0439006ec1d4401bb0559006ec06ec01bb0a6b006ec12a401bb0a67006ec0374026b04dd009ac1384026b079d009ac1434026b0119009ac272c10a100dd826c80376134e00dd838580376139600dd804c80eda0123000b0048c2aec01230ab30048c04dc012301390048c03a4012303f30048c1374012304d90048c269c0123070b0048c272c0123098f0048c0264076d003d802c800f60eaa003d816e800f605be003d8114800f60016003d855d800f613f2003d8559800f608ca003d8151800f60912003d8221800f6087e003d821c800f6007a0091809b80246026a009181f980246148a009181428024600c60091824b80246154e009182018024603be00918048803760b3200dd822780376041200dd80fc8037613c600dd84828037605a200dd80ea8037608e200dd811380376112200dd81388037612d600dd80fa80376016a00dd80f880376059e00dd84778037601b200dd815f803760312065e8048c2acc0123000b0048c2aec0123003d0048c04dc012303f30048c077c012300e90048c1374012304d90048c1354012304d30048c0a8c012300630048c125c012304030048c1d54012301350048c291401230aa70048c01640123043f0048c120c012302df0048c0b74012302290048c10f4012304b10048c06e4012304370048c10d4012304330048c10e4012305950048c024401bb0701006ec02fc01bb0509006ec04a401bb00d9006ec037402d501df82058077e158e007080b5c03a402d704dd00b5c1c0402d700bf00b5c2aec02d7013700b5c0fcc02d7013900b5c016402d7000b00b5c2acc02d706eb00b5c20ac02d709dd00b5c20bc02d703f500b5c0fac02d7070900b5c249402d709cb0450403a60dd600e982b9803a60eaa00e98270803a611e200e98417813920123000b0048c2acc012302a30048c1d54012302df0048c10d4012300910074c1b4401d3081f0074c093c0cfd00918005802461566009180ea8024605460091855d80246007a0091809b8024607e60091803180246092e00918201802460eaa0091809a80246148a009185538024613f20091814280246058a0091802c80246087e009182418024605be0091816e8024604520091821e802460962009180dc8024609120091821c80246012200e98117803a6049e00e98248803a612a600e98238803a614f600e9814b803a604e200e9826e803a6139a00e982db803a60bce00e98380803a6017a00e98205803a6041600e98165803a60f4a00e9806c803a60dfe00e980738196a0123000b0048c06dc01230ab30048c0754012302a30048c2aec0123003d0048c04dc012303f30048c018c012304970048c100c012307550048c04d401230a450048c2a9c012309f90048c0a14012300590048c10fc012304830048c0b7c012302dd0048c08a40123043d0048c12c4012301b90048c1194012304850048c10d4012308ef0048c1a9c0123067f0048c11bc012304790048c1764012305f90048c240c012301f10048c01c4012300d90048c053c012300910074c173c01d305b10074c09a401d30a0904bf402460272009183aa8024605ba009183758024605720091812480246114e0091841781c2200c709f90031c0a1400c707550031c0b7400c702df0031c08a400c704650031c122400c704390031c10d400c7048b0031c116c00c706170031c1ee400c7026b0031c11c400c7067f0031c2a5c00c707570031c075400c701b70031c094c0d4d003d83aa800f605ba003d816f800f60452003d8005800f61576003d84fc800f61566003d8232800f60546003d8244800f60872003d821a800f60122003d80f8800f6007a0063816d8018e0366006380d78018e092e006382458018e08b60063830b8018e00c600e983dc803a604d600e98238803a60cfe00e9854b803a60eae00e980ea803a6036e00e9812981a9a00c7043d0031c116c00c709f90031c119400c704430031c122c00c7044d0031c0b6c00c7043f0031c120c00c707550031c0b7c00c702dd0031c08a400c704b10031c06e400c704350031c10dc00c704330031c1bbc00c704390031c1cac00c703930031c203400c70a090031c07d400c709790031c006400c7025b0031c2a8400c706a30031c20d400c705990031c170c00c7067d0031c27ac00c702350031c0f8c00c702cb0031c074400c702070031c171c00c705cd0031c0dc400c702950031c0a5c10d9) (ReplayFast.packedGroup 3 0x435008cc10cc02330439008cc1654023304c1008cc1c2c0233051b008cc0d0c02330323008cc1364023304d3008cc0464041307910104c19cc041304dd0104c1344041303e10104c0524041304e10104c2a14041305090104c2a7c0413050d0104c0a5c041301d5030e405ae06da016b826080ce2026b043f009ac120c026b0ab3009ac1d54026b02df009ac0b74026b0229009ac002c026b043d009ac12c4026b01b9009ac00f4026b0091009ac27e4026b0465009ac28a4026b00d5009ac0ab4026b0059009ac0a8c026b0441009ac053c026b013500b5c1d4402d7055900b5c06ec02d70a6b00b5c12a402d7016b0104c27dc041302030104c0da40413011901b6405ae029e016b8559805ae007a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb008cc10f402330441008cc00f4023302ad008cc27e402330ab3008cc119402330559008cc06ec02330295008cc04d40233043f008cc120c02330755008cc0b7c023302dd008cc08a4023304b1008cc06e402330091008cc034c023300d5008cc033c02330059008cc1bac02330573008cc139c023304e3008cc137c023304db008cc10dc0233) (ReplayFast.packedGroup 0 0x233))))
def a7 : List (Nat × Nat) := [(30,0x1920a3030810406001f), (49,0x3fc1f20c9060828c13c091), (72,0x2a014606102f810406201f), (110,0x5801fe0c9060828c12206102f0104062020), (116,0x65d05181840be01f), (140,0x32415a0a3038818408201f), (154,0x2820c9051818408201f), (181,0x5001e00ae054028c0c204101f00f005c020), (239,0x1fe0c1051824408203d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd382438034e090a00d381ac8034e07c600d380b28034e019e00d3806c8034e01ca00d380bb8034e11f600d382cd8034e14da00d384618034e093600d382178034e0e4e00d382a28034e084e05488067c27e4019f04650067c0b6c019f07530067c116c02410091821f802460906009183aa8024605be0091816e8024604520091821e802460962009180dc80246068a0091804c8024607fe009181d78024613f20091823280246054a0091806b8024614b200918399802460e9a0091824b802460d9e009183688024602ae0091816780246057e0091852a802460c96009183da80246030e0091814a802460376009181ac8024602ca08b48035c1bac00d70abb0035c00f400d705110035c150400d704e50035c138400d704dd0035c136400d704830035c1d5400d704b10035c0ebc00d705790035c1bec00d7043f0035c2acc00d702df0035c0b7400d702290035c002c00d7043d0035c06e400d703450035c0ffc00d704890035c0eec00d704ef0035c0c0c00d702a30035c27e400d704350035c0a3c00d70a090035c07d400d709790035c2aa400d7008b0035c0d6400d700910035c01ac019f07330067c1d34019f081f0067c1634019f06d10067c093c019f067f0067c081c019f02010067c033c0e05006b8069801ae007a006b8048801ae087e006b8241801ae1566006b83aa801ae05be006b816e801ae0452006b8005801ae087a006b8258801ae0372006b8375801ae1576006b8288801ae0a82006b8272801ae09c2006b826e801ae09b2006b8504801ae0116006b8554801ae068a006b81ff801ae00d600d88069c00f401a700910069c2aec01a70ab30069c282401a703590069c10fc01a704830069c1d5401a702df0069c0b7401a702290069c002c01a7043d0069c12c401a701b90069c1bac01a705110069c150401a704e50069c138401a704dd0069c136401a7008b0069c2aa401a709790069c07d401a709f90069c0a3c01a703af0069c15e401a706fb0069c0d1401a703ff0069c122401a703bb0069c13bc01a703030069c119401a702a30069c110c01a704350069c072401a707030069c033c01a7098f0069c1cec01a7048b0069c116c01a706170069c006401a7044d0069c09b401a706bb0069c2a840ad100cf81f18033e09b200cf826a8033e09a600cf82688033e0eaa00cf816e8033e05be00cf807a8033e090e00cf82428033e087200cf821b8033e086a00cf82198033e0dfe00cf83d18033e0d8600cf803b8033e00fa00cf80678034e059600d3845c8034e130e00d382e18034e0a0a00d381648034e058e00d3827a8034e0caa00d382168034e00ba00d383d3813e2019f04390067c10dc019f04350067c10cc019f0a010067c18ac019f001f027c401ae007a006b8048801ae1576006b821f801ae0906006b8559801ae0eaa006b816f801ae05ba006b8114801ae0016006b821e801ae0962006b80dc801ae068a006b8504801ae06b2006b81f1801ae0dd6006b8288801ae0a82006b8272801ae09c2006b826e801ae09b2006b8045801ae1552006b826a801ae09a6006b8268801ae075e006b82bc801ae0df6006b807a801ae0912006b81dd801ae09de006b8181801ae0872006b821b801ae086a006b8219801ae01c2006b8072801ae01ce006b82cd801ae019e006b837f801ae0f46006b846e801ae00d600d385638034e09f200d381df8034e0df20a008067c00f4019f00910067c1bac019f0abb0067c1444019f05410067c1394019f04e10067c1374019f04d90067c1354019f04d30067c1344019f07550067c0b74019f02df0067c08a4019f04b10067c0ebc019f00f30067c1c1c019f00f50067c0c0c019f000b0067c2acc019f04390067c10dc019f04350067c10cc019f098f0067c19ec019f03bf0067c0ed4019f08970067c1b34019f076b0067c18f4019f09830067c0cc4019f029d0067c207c0a8500918005802461566009180fa802461576009181598024601820091856280246131603be801ec10fc007b0483001ec2acc007b0755001ec0b7c007b02dd001ec08a4007b000b001ec10f4007b04b1001ec06e4007b09f9001ec1bac007b0573001ec0164007b003d0048c033c012300d50048c024401a700d3008cc0a3c02330a09008cc20b40233098f008cc19ec0233008b008cc1364023304dd008cc1384023304e5008cc143402330541008cc1b5c0233075f008cc037402330a3d008cc068c03c900dd8375803760ae600dd83aa8037611ee00dd84fc80376146a00dd832c8037604b600dd815f81a4a0117070b0045c022c0e1900d3809a8034e087e00d382418034e156600d383aa8034e05be00d3816e8034e045200d380058034e087a00d382588034e037200d3801e8034e012200d384fc8034e08ca00d385148034e01a600dd806a80376019e00dd81568037600b200dd8375803760ae600dd82738037609c600dd826f8037609b600dd826b80376086e00dd821a80376086600dd821c803760b2a00dd837780376091200dd8220803760ea200dd82ac80376052a00dd80dd8037614d600dd80b580376023200dd81d880376078200dd842b8037609de00dd827b803760dae00dd82a08037609ca00dd82708037609ba00dd826c8037609aa00dd826980376028e00dd806e8061609660185837980616076e0185810c8061604060185849180616037e018581c6806160c3a018582ad81422028f043f00a3c120c028f0ab300a3c1d54028f02df00a3c0b74028f022900a3c002c028f043d00a3c12c4028f01b900a3c00f4028f075100a3c0464028f048900a3c0f04028f04ef00a3c13dc028f06d700a3c1504028f04e500a3c1384028f04dd00a3c1104028f02ad00a3c27e4028f046500a3c1564028f01bb00a3c10d4028f043700a3c10cc028f06ef00a3c10e4028f06eb00a3c15cc028f04e700a3c138c028f04df00a3c136c028f04d700a3c215c028f0a6b00a3c0a54028f009100a3c0354028f00cf00a3c0164028f014700c2c068c030b084900c2c06140e05) (ReplayFast.packedGroup 3 0x119821c8046609120119842a804660132011981ff80466075e011984fc8046608ca01198220804660122011980698046601ae011980f580466059205aa8079c1d4c01e7006303954035e090600d783aa8035e0af200d7837d8035e091200d781dd8035e09de00d782438035e090a00d7806c8035e02ee00d783348035e0a9600d781da8035e0e4e00d782a28035e077e00d784e580daa01ab09f9006ac119401ab02c7006ac055c01ab0497006ac122c01ab045b006ac1a4c01ab025303ab4034e068a00d3821a8034e086e00d382198034e0dde00d3821c8034e091200d3842a8034e013200d382418034e0eaa00d381d78034e0af200d3837d8034e07fe00d381dd8034e09de00d3816e8034e054e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6eb008cc144402330541008cc1394023304e1008cc1374023304d9008cc27e402330465008cc11040233043d008cc104c02330411008cc0cc40233070d008cc06ec023301eb02ac403ce01e60119821f804660906011983aa8046605be0119816e8046604520119821e804660962011980dc80466068a0119821a80466086e01198219804660dde) (ReplayFast.packedGroup 0 0x233))))
def a8 : List (Nat × Nat) := [(30,0xc9051818408201f), (53,0xf1064828c08201f), (69,0x5f805602a0082031), (72,0x3801920c105182781220710300104078021), (103,0x7803801820ac054028c102041), (105,0x7803801980c105602a014606002080f8078020), (106,0x64830414609c03881a4082029), (107,0x70030414609104001c40d8068030013408203e01e00e0060020), (110,0x19742c00f10648304146080030817809e020), (121,0x7803801920c10518278122068030010407c03c), (140,0x3801820a3048818008203d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb000fc15cc003f0483000fc10cc003f001f0044c11ac0113092d0044c1234011307030044c084c13ed001f80408007e1566001f80058007e0046001f80028007e00b2001f801e8007e1576001f81518007e13f2001f83758007e0ae6001f82738007e0eaa001f816e8007e086a001f821b8007e0866001f83778007e054e001f821c8007e056e001f837b8007e0ea2001f80678007e003e008981c380226074a008981a980226068200898279802260602008983cd80226158e008984fb802260822008981ff8022609820089826e80226013a00898426802260406008981008022601c60089807380226029e008980bb80226115e0089809d8022606ce008984508022614020089845680226113a00898333802260a5e04168040c27e401030ab30040c1194010302a30040c0acc01030a5d00f84007e0eaa001f816f8007e05ba001f80778007e1566001f80058007e0046001f80028007e00b2001f83758007e0ae6001f82738007e09c6001f82448007e090e001f82428007e0906001f800f8020600e20081828a80206071a0081838180206071e0081826c80206036a008182708020609de00818272802060a8200818281802060e160081844f802060f6e008183bb802060a8a0081828680206139606fe8011c27e4004704650011c115c004709b50011c25440047048b03ab4007e0eaa001f816f8007e05ba001f80768007e01e2001f84fc8007e0016001f837b8007e000a001f802c8007e007a001f855d8007e1566001f81518007e135e001f83758007e0ae6001f82738007e09c6001f826f8007e09b6001f826b8007e086a001f821b8007e0866001f83778007e0912001f821c8007e158e001f84fb8007e0e56001f810d8007e0426001f81018007e0402001f80448007e0782001f81828007e10a2001f842b8007e06b6001f81e28007e06fa001f82778007e0826001f80408007e0276001f81fc8007e09ee001f806c8007e0dae001f845b8007e01c2001f80a78007e033e001f83b58007e0cf2001f82a98007e0c8a001f80118007e003e00c1821180306030207968044c2aec0113072b0044c1d54011302df0044c0b74011300ef0044c27e40113000b0044c1bdc011300050044c00f401130ab30044c0474011300930044c0304011301350044c18d4011306310044c01cc0113008901a5404d613f2013583aa804d605be01358242804d6090601358163804d602aa0135849f804d6092e01358245804d61116013582f6804d608ea07c48060c0474018309f90060c002c018306f70060c016401830ab30060c05dc018301a50060c05e4018300c1009ac04ec026b0643009ac1964026b02d5009ac0494026b069f024b40306086a00c1821b80306086600c1837780306087200c1841a803060fae03828049c26bc012704350049c10dc012704330049c1bbc012708a30049c1d7c01270725040940016007a0005800580016157600058559800160546000584fc800160eaa0005816f8001605ba0005821a80016086e00058219800160dde000583758001609120005821c800160a22000581d1800160232000583bd8001610aa000582a08001601de00058076800160dee000582728001606b2000582708001601260005826e8001609b20005826a8001609a6000580358001601820005809a800160e56000581df80016112e0005839380016000a014781c58051e028e018583998061613ee0185810b806160436018581008061612fa018583808061601b20185833c80616033e0185816a806160fca0185834f8125a028f09f900a3c1194028f043700a3c10d4028f043300a3c10e4028f059500a3c0964028f01d100a3c06f4028f058300a3c1a74028f07c300a3c1d3c028f050900a3c1004028f00d900a3c19e4028f017700a3c0b54028f063300a3c0b240bc90005809a800160e5600058375800160a22000582a08001609ca000582708001609ba0005826c8001609aa0005826980016077600058244800160906000583aa8001605be0005816e8001601de0005837d80016092a0005827880016086a0005821b800160866000583778001608720005842a8001613f20005837b8001606b2000580498001608ca0005816b800160b2a000582c280016000a014784ab8051e01e6014783a68051e0a12014781108051e043e014781458051e0a9e0147838c8051e10ca03448002c10d4000b04370002c10cc000b06ef0002c10e4000b04890002c2154000b00c10002c0464000b09f90002c1194000b07330002c0cc4000b000500a3c115c028f09b500a3c2544028f048b03ab404d6086a0135821b804d6086601358377804d6087201358244804d610aa01358060804d613f20135837b804d6023201358232804d60eaa01358142804d60122013582c2804d601e601358399804d6066201358002804d608ae013584da804d612a20135824581d5a000b06eb0002c1444000b05410002c1394000b04e10002c1374000b04d90002c1354000b04d30002c1344000b04350002c10dc000b04330002c1bbc000b04390002c1224000b08550002c0d64000b00930002c1d54000b02dd0002c0b7c000b00f10002c0c0c000b03450002c033c000b03ff0002c0f8c000b00d90002c038c000b06bd0002c1944000b0005027c403ce13f200f38232803ce0eaa00f3816f803ce086e00f3812c803ce03a200f380de803ce0ac600f382c1803ce0a6600f382408161a018302c70060c05640183093f01a240246158e038a8035c2aec00d70ab30035c02f400d700c10035c07c400d70ac701df400f60016003d855d800f61566003d8151800f6007a006b803580246012200f3805e803ce018200f380f8803ce158e03be8048c10d4012304370048c10cc012306ef0048c10e4012304890048c2154012301190048c024401e7043f0079c120c01e707550079c0b7c01e702dd0079c08a401e7043d0079c12c401e701b90079c0d1401e709f90079c119401e704410079c03cc026b00d3009ac0354026b01eb009ac06ec0ab1) (ReplayFast.packedGroup 3 0xe783008039e088e00e7841b8039e054200e783e18039e0b0600e780028039e00b200e783758039e0ae600e782738039e09c600e7826f8039e0eaa00e7816f8039e086a00e782198039e0b0e00e782fc8039e05aa00e780fe8039e047600e783dd8039e112600e781568039e03de00e785628039e0afe00e780e38039e13b600e7814b8039e0c7600e780708039e032a00e7850a8039e09de00e780608039e09b200e7828f8039e158204dc8060c047c0e15008984fc8022608ca008983aa8022605be00898243802260906008982208022608660089823580226091a0089810f80226043a008982ab802260b4e08ea800fc00f4003f09f9000fc2acc003f0465000fc0a8c003f0755000fc0b7c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c30073c074401cf02a30073c10dc01cf04350073c10cc01cf0ac70073c039c026b0221009ac086c026b028b009ac1bcc026b0951009ac1554026b057f009ac091c026b05f502e44039e157600e780058039e156600e780e88039e091200e7801e8039e011200e7842c8039e057a00e781f98039e0e5600e784fc8039e04b200e782328039e037a) (ReplayFast.packedGroup 1 0x1cf09f90073c007c01cf0ab30073c002c01cf003d0073c022401cf02590073c06f401cf))))
def a9 : List (Nat × Nat) := [(2,0xf0051818008201f), (15,0x1e00a304e010407401f), (17,0x1e00c1054828c138091), (30,0x64828c08201f), (53,0xa3030010407e01f), (64,0xa304e010407e01f), (68,0x7803301900c10518274122041), (72,0x1fe0e0060828c0c003a), (73,0x1fc0ae05181c40de064), (96,0x2fc05001820a805182440e206102080f8060020), (115,0x1e00bb051810407401f), (121,0x8003341820ba051827813a091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8182e28020605960081814980206010200ad8321802b6066e00ad835c80c8201330125004cc271c062d005d84fc8017604b2005d813b81d5a003f0059000fc002c003f0ab3000fc0014003f01f5000fc2824003f09f9000fc0a3c003f003d000fc2aec003f0465000fc1d54003f02df000fc0b74003f0435000fc10dc003f0433000fc1bbc003f0487000fc1214003f0483000fc10e4003f001f002ec0adc00bb022b002ec236c00bb024d002ec098400bb02c7002ec16b400bb05c5002ec122c00bb045b002ec2a4400bb02cb002ec2a4c00bb0661002ec1d5c00bb0587002ec0b0c00bb0255002ec08f400bb01d5002ec2a7400bb02d5002ec1ba400bb05cb002ec171c00bb08d9002ec04dc00bb0683002ec17ac00bb0297002ec076400bb0293002ec080400bb02d1002ec20b400bb005d004cc06bc013303ab004cc0f1c01330813004cc0c2401330835004cc203401330383004cc03bc013300f104dc401760132005d826e8017609b2005d802e81c2a01330755004cc0b74013306eb004cc15cc013304e1004cc1e74013304e5004cc154c01330541004cc068c013306d7004cc19740ebd005d826c801761142005d8554822aa003f0059000fc2acc003f0005000fc2824003f003d000fc27e4003f0465000fc1d54003f02df000fc0b74003f06eb000fc15cc003f0437000fc10d4003f0433000fc10e4003f0595000fc120c003f046b000fc24b4003f076f000fc0aec003f093d000fc201c003f048d000fc1374003f082f000fc06cc003f044f000fc1164003f04d9000fc1c04003f04d5000fc022c003f070d000fc02fc003f04d3000fc076c003f03e3000fc1424003f086f04a340016007a000580058001613f2000585598001608ca00058151800160eaa0005816f800160dd6000582b9800160912000582438001609060005821980016000a001f800f801760b0a005d805e8017601ce005d80118017600ba00998235802660b0200998496802660ede009982368026608e60099849e80266100e009982468026609ba009981ff802660a82009983c08026603660099810f8026608b20099836b8026609de009982f08026609ee009983418026601320264802ec00f400bb0485002ec120c00bb0ab3002ec002c00bb02a3002ec1d5400bb001f002ec161400bb00e7002ec008c00bb05af002ec102c00bb00bd002ec001400bb0059002ec2aec00bb09f9002ec0b7400bb0437002ec10d400bb0433002ec10e400bb0595002ec1bac00bb06f7002ec1d4400bb00cf002ec038400bb00e5002ec03dc00bb00ad002ec226c00bb056d002ec196400bb0709002ec03a400bb0137002ec137400bb09cb002ec136400bb08dd002ec1bfc00bb04d5002ec1c3400bb070b002ec134c00bb03ff002ec0f8c00bb04d1002ec142c00bb00d9002ec219c00bb0039002ec037c00bb00e3002ec03ac00bb00b1002ec1acc00bb03df002ec017410e900ad809d802b6156600ad855d802b6001600ad8151802b6007a00ad83aa802b6003e00ad82c2802b601ce00ad8011802b613f200ad837b802b6019e00ad83a8802b6081600ad805e802b6000a00ad802c802b608ca00ad816f802b6029e00ad80a6802b601b200ad81f3802b6080600ad81ff802b6092e00ad8191802b6091600ad801c802b60b0e00ad816a802b201ef0751007bc1bac01ef0573007bc139c01ef04e3007bc137c01ef04db007bc10dc01ef0435007bc10cc01ef0439007bc165401ef04cf007bc1d5401ef02dd007bc047401ef00f9007bc03dc028f035b00a3c20c4028f03ff00a3c0f8c028f065100a3c038c01b100e584fc80396057e00e58092803960d2604968070c2acc01c3000b0070c0a8c01c3003d0070c1d5401c3001f0070c161401c300e70070c008c01c309f90070c1bdc01c307510070c0adc01c3040b0070c02f401c300050070c016401c306eb0070c15cc01c304e70070c0b7401c304890070c121c01c304390070c10dc01c304350070c10cc01c303a50070c0d4c01c303410070c13cc01c303a70070c0c0401c3032d0070c1e6c01c304c10070c0f8c01c304dd0070c13bc01c300390070c150401c300df0070c038401cb00e30072c0394028f06bd00a3c1f2c028f04d900a3c1314028f083900a3c13d4028f04d500a3c20bc028f0a1700a3c134c028f07dd00a3c1344028f06a5027c404ee1566013b855d804ee0016013b8151804ee007a013b83aa804ee003e013b82c2804ee01ce013b8011804ee13f2013b837b804ee019e013b83a8804ee056e013b8205804ee017a013b8002804ee00b2013b814c804ee0442013b810d804ee043e013b8142804ee0516013b8379804ee092e013b8201804ee01b2013b8070804ee01c6013b80a7804ee0312013b809b804ee0276014785378051e13920147814e8051e156e09d0809dc1bac02770573009dc139c027704e3009dc137c027704db009dc10dc02770435009dc10cc02770439009dc1654027704cf009dc1d54027702dd009dc049402770135009dc0fdc02770659009dc0474027700f9009dc1f3c10610137809b80fca026b0125009ac1bac026b0573009ac139c026b04e3009ac137c026b04db009ac10dc026b0435009ac10cc026b0439009ac1654026b04cf009ac20f4026b064b009ac056c106100e784fc8039e08ca00e783aa8039e05be00e7821b8039e086600e780e88039e011200e784ab8039e01e600e7812c8039e037a00e7841b8039e044200e781458039e0b0600e782998039e090200e784a88039e0bca00e7811d81552003f0005000fc0164003f003d000fc002c003f09f9000fc2acc003f0465000fc0a8c003f06eb000fc15cc003f0755000fc10dc003f001f0073c074401cf00890073c1bdc01cf02590073c06f401cf08370073c160c01cf07c30073c039c026b0533009ac1204026b0313009ac0e34026b0703009ac0e1c026b034f009ac03cc026b05e5009ac049c026b04e1009ac245c026b00e9009ac0474026b0285009ac0b24026b04b5009ac1ddc09c9) (ReplayFast.packedGroup 3 0xad816f802b60b0e00ad82c7802b6059e00ad8161802b60c9600ad80c58195a010309f90040c2acc010304650040c1d54010302df0040c007c010304570040c12340103000b0040c120c010300050040c1d9c0103056b0040c26d4010301f50040c0a3c010302a30040c0174010306610040c112c010300810056c23b401e50081855980206003e0081822b8020600160081837680206058e008184fc8020608ca0081800280206051e008183aa8020605be00818246802060906008183b3802060ad6008184da8020600ba0081833080206059e008184d080206092e008182018020603660081855d80206007a0081804c802060c96008180d38020603060081816a8020604c2008180fa8020612f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x755002cc0b7c00b30457002cc123400b30483002cc1d9c00b3056b002cc098400b3028f002cc07d400b30979002cc171400b301b3002cc100c00b306ed002cc0b1c00b300590040c121c010304370040c02b40103005d0040c0204016309b70058c09c40163027d0058c14d4016302270058c070c0bdd00ad84fc802b6051e00ad8232802b60eaa) (ReplayFast.packedGroup 1 0xb30abb002cc00f400b3000b002cc2acc00b3001f002cc26d400b30005002cc268400b30497002cc026400b309f9002cc119400b3))))
def a10 : List (Nat × Nat) := [(2,0x78028c08201f), (15,0xa8051818408201f), (44,0xa3030817808201f), (46,0x3ec1ba0cd05e02e0146098), (76,0x3801900a304c01e40c2059), (86,0xfa07883341820a304001e40d006102f0160070020), (114,0x3a01820a30308164092041), (115,0xf006403041740a304f0274122041), (123,0x7802b01500a304001840a204902080f8078020), (154,0x2f00f0054028c10007903a0184092038), (155,0x1fc0e005181840be01f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5981bd8016600fe0059802d8246a007b0005001ec26c4007b0755001ec002c007b04b1001ec27e4007b01f5001ec1194007b028f001ec088c007b01d5001ec14f4007b01d1001ec2714007b048b001ec075c007b02a5001ec0acc007b04eb001ec13b4007b067b001ec268c007b0a09001ec0a8c007b06eb001ec1824007b09e9001ec0af4007b0059001ec00f40103006b0040c04c4010301330040c14441489006b83aa801ae05ba006b820d801ae0dd6006b81d7801ae0e1e006b809781b7a00b30755002cc002c00b304b1002cc07d400b309f9002cc119400b3028f002cc001400b30223002cc074400b301d7002cc0a9400b3053d002cc0acc00b302df002cc123400b304eb002cc13b400b3067b002cc268c00b30a09002cc1bac00b30573002cc139c00b304e3002cc137c00b304db002cc10dc00b30435002cc10cc00b30439002cc165400b30483002cc10f400b3050b002cc1c4c00b30327002cc0c9400b30329002cc134c00b30a71002cc01a400b30079046a400f60eaa003d8002800f609d6003d8526800f607c2003d800f800f60716003d81a7800f60712003d81c9800f60722003d8087800f603560928800fc1f74003f004f03564002e13f2000b80fa8002e08ca000b81478002e000a000b81118002e03aa000b829e8002e03a2000b84e28002e0916000b81678002e03ae000b81528002e0566000b83aa8002e05be000b82468002e09d6000b82768002e0cf6000b84d18002e0496000b81518002e0912000b82428002e0906000b821c8002e086e000b82198002e08d6000b85558002e11b6000b81308002e04c6000b81208002e058e000b82d68002e149a000b83b38002e0526000b80e18002e0bde000b81618002e04aa000b813b8002e08e2000b83408002e057a000b84d28002e0c12000b80058007e070e001f81968007e062e001f82078007e0072001f81f08007e0fba001f80278186a001707550005c0014001704eb0005c268c001704ed0005c27e40017028f0005c1194001702df0005c123400170aab0005c098c00170a4d0005c002c003f0a09000fc044c003f001f001ec0fbc007b03f1001ec00f400b30409002cc0f2400b30391002cc0cd400b30a43002cc0dbc00b3035d002cc01a41111003d83aa800f6000a003d8275800f6149a003d8375800f60ae6003d8273800f609c6003d826f800f609b6003d826b800f60626003d8190800f6102a003d818f800f60072003d80d58297a003f0755000fc0014003f04eb000fc13b4003f09f9000fc0a3c003f0465000fc0b7c003f048d000fc2aac003f0263000fc2934003f000b000fc10cc003f0483000fc11ac003f001f001ec0c84007b031f001ec06ac007b009900564007e0eaa001f80028007e09d6001f80898007e0b32001f82218007e087e001f80938007e10d6001f82518007e053a001f80a28007e0316001f80fb8007e0c46001f81688007e07c2001f832680cd2001707550005c0b7c001702dd0005c1bac001703030005c1444001703a30005c0c6c001703310005c0ef4001700f10005c03b4001704090005c0f840017012b0005c1dac0017004d0311400160546000584fc800160eaa0005816f8001605ba0005837580016090a000582418001615660005855d8001600160005801e80016000a001f80fa8007e003e005982888016607460059808c801660ef600598035801660a82005981158016611b60059827280166058e005982708016609ba0059826c8016612ea0059805880166017e005983998016600b20081806c802060916008182d680206136a008183de80206010200df805e8037e0cf60ab0806cc0efc01b300b1006cc27e401b30261006cc0a3c01b301f5006cc093401b305c5006cc0b2c01b30755006cc0b7401b302df006cc03c401b300ef006cc282401b30359006cc0eec01b30303006cc119401b30487006cc198401b30757006cc161c01b30255006cc08f401b301d5006cc26d401b30683006cc089c01b305cb006cc0d1401b3096f006cc080c01b30297006cc0dec01b309bd01b5402fe08b6099c805ec27e4017b02cf005ec122c017b0497005ec1cec017b012b005ec0364017b01890325402c603ea00b184fc802c6051e00b18232802c6152600b18079802c604b200b18224802c6089600b184768163a010306eb0040c2aec0103001f0040c1444010307550040c0b7c010302dd0040c00f4010303a30040c03b4010302a30040c1d34010300590040c0efc010308970040c0c6c010305410040c1394010304e10040c1374010304d90040c1354010304d30040c13440103000b0040c001401030ab30040c25d4010309f90040c1dec010302610040c0a3c010301f50040c0934010305c50040c08ac010300f10040c01ac010303030040c1194010304870040c1214010304390040c10dc010304350040c10cc010305fb0040c0ed40103099f0040c1b340103063d0040c01340103066b0040c0f84010303310040c2a4c010301d10040c2644010304490040c0764044d005983758016615760059800f801660a22005982a08016609ca005982708016609ba0059826c8016609aa005982698016609a2005980028016613f20059801e801660ef60059813080166156600598147801660016005980fa80166049a005982e2801660596005983aa8016605be0059816e801660456005981d18016601da005983838016601e20059803580166060600598504801660546005984c7801660122005984db8016606d600598558801660b0a005983d180166076a005980798016613460059829f801661282005981988016600f207dc800fc0014003f000b000fc2aec003f09f9000fc2acc003f0465000fc0a8c003f0755000fc0b7c003f0483000fc10dc003f0435000fc007c00b30457002cc268400b309b5002cc1d9c00b3048d002cc125c00b3056b002cc100c00b301b3002cc098400b300590040c03a4010301370040c13740103098f0040c26dc01030ab10040c2b14010305f50040c264404c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x598100801660d1600598343801660bfa005980408016607c20059802c8036601b200df831e8037e009a00df803c8037e0c4200df80948037e060e00df83a28037e06de00df81a48037e06ba00df803f8250a01b30755006cc001401b304eb006cc293401b30a9b006cc00ac01b30379006cc0d3401b30381006cc043c01b301ab0494402b60c3e00ad8026818f2010307550040c0014010304eb0040c268c010306eb0040c15cc010304e70040c138c010304df0040c136c010304d70040c10dc010304350040c10cc010304390040c1654010303310040c0c8c010303270040c0cd4010306a10040c04a40103005b03fa401660eaa005980028016609d6005984d18016606b2005981b580166068a) (ReplayFast.packedGroup 2 0xf60eaa003d8002800f609d6003d8526800f61362003d80fa800f60016003d84c2800f60962003d84fc800f608ca003d8147800f60446003d80ea800f60a7a003d80e8800f6138a003d8245800f603ae003d8152800f60566003d8276800f60cf6003d84d1800f61412003d8151800f6090a003d821a800f6007a))))
def a11 : List (Nat × Nat) := [(2,0x28c08201f), (5,0x3c41900c105c028c12201f), (15,0x5e02e00f807602000f807402800e), (30,0x7f03c41820b8051824403e019), (53,0x3801ae0cc051817409801d), (64,0xf807002d815c0a805182700bc03e010007c038019), (86,0xbc03e01c008003e01900b005001c008), (88,0x3c419a0c1051827813a091), (94,0x1fc0f50700304146068024810407c03c01c00c0040019), (95,0x7883501900c105c828c122041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe385268038e086a00e3821b8038e086600e383778038e01c600e98064803a6006a00e981a2803a60e1600e981a4803a6101a00e9802a803a601be00e9826e81362006b00c9001ac1d54006b0005001ac13ac006b0a4d001ac01fc006b003500324038e0eaa00e380028038e09d600e385268038e070600e383808038e070200e381bd8038e019a00e3826e8038e00aa00de8070c1d5401c304eb0070c13b401c301d705524037e035600df851a8037e03460a3a8032c00ac00cb005b0441400d60eaa00358002800d609d600358276800d6054a0035801a8019600aa0065855280196077a006581df8019606f6006580be8019600b6006583ec80196014e091c802cc1d5400b30005002cc13ac00b30a4d002cc268c00b304ed002cc1bac00b30573002cc139c00b304e3002cc137c00b304db002cc0d7c00b306fd002cc0d3400b3034b002cc0d7400b300cb002cc00ac00b3017d002cc016c00b3091d002cc028c00b3019b002cc18f400b30645002cc0a9400b30aa5039e400de00160037822b800de08b20037822d800de089e003783aa800de000a00378275800de09da0037833d800de134600378125800de03ea00378504800de13f200378147800de0dd6003782b9800de09ce00378271800de09be0037826d800de05be0037816e800de091200378242800de09060037821c800de04c6003782e1800de058e003782d6800de04520037825d800de11d20037834d800de007a0037801b80166069e005981ac801660dfa005981a6801660696005981ae80166018a0059809c8016600aa0059802d80166025207f4801bc2824006f0755001bc0014006f04ed001bc19ec006f04eb001bc268c006f000b001bc1164006f045b001bc115c006f044f001bc092c006f01f5001bc27e4006f028f001bc098c006f05c3001bc0b1c006f0489001bc10e4006f02dd001bc0b7c006f0485001bc120c006f05ad001bc08a4006f04bb001bc1a6c006f003d001bc23a4006f09b7001bc0984006f0435001bc10dc006f0433001bc1bbc006f0037002cc0dac00b3080f002cc0ce400b30363002cc0dbc00b30361002cc04e400b30055002cc0f8c00b3040d002cc04a400b3002b002cc030c00b3086b002cc1fd400b307d3002cc019400b309cf002cc01d400b3006d02cd400de1412003783aa800de000a00378276800de0cf600378275800de134600378005800de08b20037822d800de08ae00378227800de0496003780fa800de13f200378147800de04c6003782e1800de058e00378244800de08720037816e800de05be00378242800de0906003782d6800de04520037825d800de0d360037801e800de11d2003784db800de04c20037806c800de006e005981a28016606920059819e8016606760059809c8016600aa0059809480166081a005981f2801660056005983fa801660fd600598030828aa006f000b001bc113c006f09f9001bc1d54006f0005001bc13b4006f0263001bc1224006f0439001bc0b74006f02df001bc1214006f0483001bc116c006f0457001bc092c006f01f5001bc0a3c006f05c3001bc16b4006f0229001bc12ec006f069b001bc0364006f0a09001bc19ec006f04eb001bc268c006f0459001bc0b1c006f003d001bc23a4006f09b7001bc0984006f02c9001bc0abc006f0037002cc1b1c00b302a5002cc074400b100d980628036601920372801bc2824006f0755001bc0014006f04ed001bc19ec006f04eb001bc268c006f000b001bc1164006f045b001bc115c006f044f001bc092c006f01f5001bc27e4006f028f001bc098c006f05c3001bc0b1c006f0489001bc10e4006f02dd001bc0b7c006f0485001bc120c006f05ad001bc08a4006f04bb001bc1a6c006f003d001bc23a4006f022d001bc08dc006f0493001bc26dc006f0261001bc10d4006f02a3001bc1a2c006f0449001bc1194006f0437001bc10cc006f02b3001bc0844006f0995001bc0a54006f05a9001bc2a5c006f0471001bc1814006f02d1001bc0364006f037b001bc0154006d00d9801580366104200d9802d80366014a091c801bc0dcc006f0a03001bc01d40d2d000b83aa8002e000a000b82758002e09da000b833d8002e1346000b81258002e03ea000b85048002e13f2000b81478002e08ca000b829e8002e0446000b81598002e054a000b80eb8002e03aa000b80e88002e138a000b82458002e001600378258800de130a0037801b80366136e00d9813180366108e00d9810280366059200d982e180366058e00d9801e8036600ee00d9806c8037e01be00e182028016201bf034f006fc0d6401bf0355006fc0d3401bf0325006fc103c01bf0039006fc04cc10d100d983aa80366000a00d982758036606d600d9837f80366064e00d981b080366027209e0803bc1d5400ef0005003bc13ac00ef0345003bc0d0c00ef0323003bc0cf400ef0139003bc04cc00ef03e1000f401660eaa005980028016609d6005984d1801660dd6005982b98016609ce0059827180166086e0059821a8016608660059821c801660b2a0059803f8016611c200598269801660a16005981f08016600b2007781bd801de06e6007781bc801de0272007780998007a00b30415002cc01fc00b3087f002cc208400b3007704d5400f6061a003d8185800f6061e003d818f800f60622003d8189800f600fe003d8203821fa006f01f5001bc002c006f0985001bc1d54006f04b1001bc27e4006f0465001bc0a3c006f0005001bc088c006f01d5001bc14f4006f01d1001bc2714006f048b001bc075c006f02a5001bc0acc006f04eb001bc13b4006f067b001bc268c006f0a09001bc1bac006f0573001bc139c006f04e3001bc137c006f04db001bc135c006f02df001bc0b74006f09b1001bc2934006f003d001bc0c6c006f02f5001bc0c64006f0321001bc0c34006f0711001bc2054006f030b001bc0c3c006f031f001bc03d4006f0133001bc043c006f0415001bc0054006f007f001bc06ac006f0885001bc12a4006f0037002cc052c12c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe384d98038e019200e380138038e10f600e383ec8038e077200e380cc8038e03560644801bc0aac006f031d001bc0c84006f031f001bc21ec0615000b83aa8002e000a000b82758002e09da000b84fc8002e051e000b85048002e0cf6000b84d18002e001600378227800de08b60037822c800de08ae0037801b8038e136200e385268038e01c200e3802c8038e063600e381908038e061a00e381858038e061e00e3818f8038e062200e380d58038e02fa00e3803f8038e0d9600e380cc81f6200b30755002cc001400b304eb002cc268c00b306eb002cc15cc00b300590071c038c01d3036b0074c1bfc01d303710074c0dbc01d303610074c167c01d308f7026e4038e0eaa00e380028038e09d6) (ReplayFast.packedGroup 2 0x74c1d5401d300050074c13ac01d302ab0074c26cc01d300c90074c1bac01d305730074c139c01d304e30074c137c01d304db0074c05f401d300e30074c0d1401d303470074c1c2c01d306fd0074c06ac01d307e50074c136401d3088f0074c065c01d301990074c137401d309c303ce4038e02fa00e383aa8038e000a00e382758038e0556))))
def a12 : List (Nat × Nat) := [(5,0xf1060828c12201f), (26,0x10007f03e016c0a303700dc05e02d014807c03200e), (27,0x3f81f00f0054028c13003e01b80bc03000e), (30,0x3e01740b605702b01500a304c01a003000e), (44,0x8003f81f00e005b02b81580a805181b803e019), (50,0x1b80bc03e01b80c005e029010007c03200e), (59,0x7003301740a8051827007c028010007c03200e), (108,0x1740b605180fc05e01f), (111,0x19741f00a303f81e40dc06102f013c07c020), (112,0x2000e1060828c122040), (113,0x7803801500a303f81e40bc03701800bc05201f), (116,0x7803801580a805181fc0f205e01b80c005e01f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7550052c18c4014b054d0052c05640f39006d8075801b603c6006d837f801b609ba006d8270801b609ca006d82a0801b60dae006d84fc801b608ca006d8002801b6061e006d822c801b60a7a006d8159801b60532006d8390801b603d6006d81a5801b607c6006d8005801b60226006d83aa801b609d6006d8070801b606d6006d808b801b61366006d80f7801b6055a006d81b1801b607ca006d8206801b6014a006d83e5801b600da00af80b0802be02e600af805c802be015e012b8317804ae05aa012b80d8804ae016a012b824581d12014b04e10052c1394014b05410052c1b5c014b09f90052c1194014b00050052c1164014b053d0052c0acc014b07550052c13ac014b01170052c0fec014b000b0052c26cc014b094d0052c273c014b06c10052c054c014b01710052c0294025704ab0095c1e64025707450095c262401e9011d81f18047600f6011d803e804760d82011d83e582532022709f90089c11940227031d0089c0db4022701e30093403ae001600eb84fc803ae08ca00eb83aa803ae000a00eb8275803ae0dd600eb82b9803ae09ce00eb8271803ae09be00eb826d803ae086e00eb821a803ae086600eb821c803ae0b2a00eb8267803ae091200eb8155803ae004e00eb8064803ae136600eb80758044e0226011d81e080476060a011d818e8047609de011d822c80476136a011d80938047609ee011d829e804761062011d81568047603d6011d836b804761286011d81028047606b6011d82a08047600fa011d81c68047607c6011d82068047600d2011d82cd8238a022700eb0089c002c022707550089c0014022704eb0089c0aac022709b30089c0324022700270089c0384022709f90089c1194022704ed0089c0a8c022702df0089c1224022704390089c10d40227011d0089c04ac022704590089c0754022709b50089c049c0227048d0089c14f4022702ad0089c07ac022704bb0089c0814022700b50089c112c022702cf0089c122c022701130097c04bc026301b70098c23bc026305dd0098c093c0cfd012f84da804be0daa012f84fc804be08ca012f83aa804be05be012f822c804be091a012f80ea804be0016012f8002804be09d6012f8155804be1366012f8064804be004e012f8276804be0546012f8244804be0906012f821c804be086e012f8219804be08d6012f846b804be0d0a012f8541804be08e2012f8097804c609b201318450804c60e1a01318385804c60cb601318087804c600f6013184e080ea2025f06eb0097c15cc025f04e70097c138c025f07550097c1374025f05150097c1384025f08f10097c1394025f05410097c1b7c025f06d70097c1444025f01910097c1d14025f094d0097c06c41275012b808e804ae0192012b83aa804ae000a012b8275804ae004e012b8070804ae0016012b84fc804ae08ca012b8151804ae05be012b8375804ae0ae6012b821b804ae086a012b8219804ae0872012b82ca804ae0906012b8284804ae09a6012b826a804ae09b2012b826e804ae119a012b8095804be0916012f8031804be0b0e046a8095c0aac025709b30095c254401f10127822c8049e03aa0222808ec002c023b0755008ec0014023b04eb008ec0aac023b09b3008ec0324023b0027008ec0384023b09f9008ec1194023b02d5008ec09cc023b0271008ec03c4023b0951008ec03e4023b01d5008ec044c023b045901114044e055a011380f58044e0176011383d48044e021e0113803d8044e00fa011383a28044e06ba011381c88044e1042011381f18044e0f960746805dc1bac01770573005dc139c017704e3005dc137c017704db005dc1bf40177033d005dc103401770069005dc0f940177062b005dc02ec015d010f83d48043e02ae010f80ba8043e00f6010f84108043e06b2010f808b812aa01f3031b007cc0c7c01f3030b007cc045c01f30157007cc1ea401f30085007cc05d4095500f18002803c601c200f18005803c613f200f18232803c6054600f18221803c6087a00f18219803c605a600f18245803c608b600f18031803c601ea00f18403803c6089a00f184ec803c613aa067c8075c0aac01d7000b0075c27e401d704650075c001401d702a30075c110c01d7043d0075c10cc01d700eb0078c0b4c01e3048b0078c116c01e308070078c113401e3053d0078c182401e300f30078c09d401e300f50078c0c7401e3067d0078c0c8401e309d50078403d6091200f5821c803d613f200f58232803d605a600f58403803d608e200f5822d803d6091600f580ea803d60dd200f582e0803d60bd600f5839a803d608f606a68078c0a8c01e3000b0078c27e401e300eb0078c122c01e302ab0078c119401e300050078c116c01e3053d0078c182401e300f30078c1d5401e304eb0078c293401e309b30078c038401e300f1007ac0ab401eb0085007ac088c01eb01d50185403ce13f200f38232803ce088200f3821e803ce086e00f3805a803ce0c2200f384d2803ce03d600f382ac803ce08fe00f380e581a0201e309f90078c122c01e300c90078c1d5401e300050078c13ac01e300270078c0b5401e302750078c03bc01e3031b0078c0d1401e306e90078c243c01e305eb0078c066401e302d10250403be055600ef80d6803be022e00ef83fb803be0c8600ef80cc803be034a00ef832d803be0c5600ef84a2803be114200ef8215803be129a04dc8076c1d5401db04830076c1b5c01db04950076c150401db07170076c1bec01db01ad0076c045c129100eb8005803ae0eaa00eb8002803ae09d600eb8155803ae136600eb8064803ae004e00eb8070803ae13f200eb8232803ae12a200eb801b803ae08b200eb80ea803ae044600eb8156803ae03d600eb8074803ae0e8a00eb81de803ae079200eb81e1803ae035a00eb808b8252201d307550074c001401d304eb0074c293401d300c90074c10d401d304370074c10cc01d306ef0074c10e401d300e90075c1d7c01d703c50075c0c2401d708350075c203401d709430075c055c01d703e30075c01ec1095) (ReplayFast.packedGroup 3 0x5570095c023c061900b9821b802e6086a00b98219802e6087200b982ca802e60a1200b98269802e609aa00b9826c802e609ba00b98220802e6087a00b98317802e6059200b982d5802e6014a030c8057c1eb4015f079304a6401b6000a006d8005801b601d6006d8089801b601c2006d84fc801b608ca006d814c801b60eaa006d8275801b6055a006d80f1801b603d6006d84d9801b60e42006d8187801b606d6006d837f801b60696006d822c801b60272006d808b801b609ba006d829e801b609c2006d8159801b609ca006d82a0801b60dae006d8036802be040a00af81b8802be035a00af8052802be034a00af83f2802be0c8600af83a2802be05aa00af8245802d2014b06eb0052c15cc014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1130036c01b4025701270095c0c6c025705090095c0c3c025701390095c045c025704d30095c232c025709d70095c1354025702b30095c080c025709b10095c0c84025704d90095c0c4c025701ad0095c1374025700af0095c0654025701a30095c069402570a750095c0a94025700510095c088c025708150095c24640257030b0095c02e40257) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4eb0036c13b400db06eb0036c15cc00db04e70036c138c00db04df0036c136c00db04d70036c10dc00db04350036c10cc00db04390036c165400db04410036c03ac00db) (ReplayFast.packedGroup 0 0xdb00050036c038400db000b0036c27e400db04650036c1d5400db))))))
def a13 : List (Nat × Nat) := [(54,0x80030416c0a304880dc03e018), (82,0x19742e00a304001c40dc05002780c005a029), (87,0x19742fc0a304001fc0e206e02f00f8076037), (92,0x17005e02c014609804001c40dc05002780c0052018), (93,0x5d02b01500a303d01b807c03701800bc05000e), (116,0x3f81e00e005602a014607901b80c005e01f), (118,0x1d001c00a303f81c40dc04f01f00c005e00e), (119,0x38016c0a805181fc0f407103701840bc04f01f00c005e00e), (120,0x8003fc1f20da060828c12201f), (121,0x10007d03d01e00c105d828c13c091), (122,0x8003e41e00da060828c132091), (124,0xf807002a014609803881b809e03e01b80bc03000e), (135,0xe0056028c0f2071037013c07c03701800bc05200e), (142,0x65d097828c0e203b01b80c005a029), (147,0x4001820bc0580264122040)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f84a88027e0e16009f84998027e1362009f84fc8027e08ca009f81128027e0566009f80368027e0dfe009f80428027e0f52009f84f28027e02ea009f80ab818c200db04590036c001400db09f90036c119400db01d50036c089400db04e50036c138400db04dd0036c136400db04d50036c134c00db07550036c13ac00db09330036c24f400db04ed0036c0b7c00db04370036c10d400db04330036c10e400db05950036c120c00db04410036c10fc00db01bf0036c080c00db05d50036c187400db07030036c08fc00db046b0036c010400db05cb0036c1bdc00db08d70036c0a5400db070d0036c142c00db040d043b401660016005984fc80166004e005981458016612a20059836a801660eaa005980028016609d60059814280166149a005984d88016605220059816d8016609da0059821b80166086a00598219801660872005982ca801660dde005983758016609120059842a80166077e0059828880166077a005981a2801660196005982a08016602ae005980be801660fca0059827280166123e005980cd80166033a005980d38016609c2005981f680166059e0059804f801660bb60059826e80166026e0059802d80166083e0059826c801660dfe0059801580166148a0059826a8016603c6005984658016604060059818d8016609a600598381801660d9e005983378142a004f07550013c0014004f04eb0013c1bac004f00e10013c009c00b3013f002cc04e400b3013d002cc14441489002780538009e00b2002780058009e0eaa002780028009e09d6002780958009e0556002784d98009e019200278013801b600da00a1801580286053e00a1807080286086a00a1821b80286086600a18377802860c7a00a1803c80286029200a180508028e078a00a381df8028e0f5200a38051804c6101a013180f7804ba014307550050c0014014304eb0050c04ac014300270050c03240143006d0050c00ac014300a70050c18f4014301490050c0a7c014300e10050c002c014300a10098c03c4026309510098c028c068900f184fc803c608ca00f18245803c608b600f18078804c6152e07568051c2544014703490051c0d1c014701290051c045c093d00a183aa80286000a00a1827580286025600a1801380286019200a1803680286005600a18053802860c7a00a180518028600f200a1800580286055600a184d98028607fa00a1814f8028601c200a1802d802860fb200a183d4802860fea00a18050804c6055a013181dc804c607ca01318097804c602520131856380f2a014f00590053c002c014f07550053c0014014f04eb0053c04ac014f02ab0053c26cc014f00c90053c009c014f006d0053c00ac014f03fd0053c0384014f09f90053c1194014f04350053c10dc014f04330053c1bbc014f04890053c10e4014f02a50053c0154014f09190053c2154014f03bf0053c0d14014f00910053c016c014f00850053c1f64014f03e50053c029c014100598005801660eaa005980028016609d600598095801660556005984d9801660192005980138016600da0059801580166053e005980708016613f2005982328016605460059816f80166090e005982418016608660059816c8016602820059802c804c609160131822d804c6025e0131829e804c60eae01318156804c603de013180e2804c603d601318304804c6016a0131816a804c603fa0131841b804c60b4e01318475804c60c2e01318168804c60942013180ca804c603320131831e804c60fb20131802a80d1200b30755002cc001400b304eb002cc050400b302d9002cc002c00b3012b002cc0aac00b309b3002cc032400b30027002cc01b400b3002b002cc038400b309f9002cc119400b302a3002cc110400b3043d002cc254400b300590098c07ac026305590098c06ec026309ef0098c02040263063d0098c0f840263004d0098c01e4026301950098c1afc02630131009dc0f0c027707a901a4404c60fca0131809480ee20257006d0095c0a7c025700050095c03840257000b0095c1d54025704eb0095c13b4025704890095c04ac026303b90098c0f040263036d0098c13bc026301e30098c275c026304f70098c04bc026303c50098c1b5c026303c30098c15040263093302cf404ae00da012b8015804ae07fa012b814f804ae000a012b8070804ae0eaa012b8275804ae09da012b84d7804ae090e012b8242804ae02560131826e804c609b20131837f804c609aa013180f1804c61196013184eb804c6040601318269804c60566013184d8804c6149a01318381804c609a2013181f2804c6025e01318098804ee026e013b83a2804ee077a013b836b804ee022e013b80d6804ee1216013b83fc804ee148a013b80bf804ee12120506809bc06a4026f017d03fc404c60eaa01318002804c609d601318526804c608720131821b804c6086a01318219804c6077e013183af804c606120131802a804c6022e0131836b804c60a8201318467804c612420131849e804c60d9a01318383804c61306013180a4804c60792013180948127a025f09f90097c1194025f048b0097c116c025f07570097c07440445012b8036804ae053e012b8002804ae01c2012b84fc804ae08ca012b8375804ae09c2012b8272804ae0a82012b836b804ae0a22012b8095804be035a012f80d8804be0ebe012f83a2804be0916012f822d804be01e2012f854b81d5a025700550095c1384025704e50095c1504025706d70095c1d54025700050095c13ac025706eb0095c15cc025709150095c29fc0257002b0095c13b4025700eb0095c1d7c025709cb0095c268c025701130095c1f4c025701490095c19c40257088703ce4044e158e03628075c1d5401d700050075c13ac01d704890075c1bac01d704e10075c139401d707810075c13bc01d705730075c245c01d704830075c150401d705030075c1d8401d700550075c245401d70a7f0075c23c401d703fd0075c0a7c01d700cb0075c242c01d706e30075c242401d7094d0075c1eb401d701950075c068c14e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d8232801b60882006d821e801b608b2006d80ea801b600da009f804f8028e044a00a3837f8028e114200a381e28028e078600a381598028e01c600a380be8028e125600a3803f8028e0d9600a380178028e06b600a380cc8028e034200a3827c8028e0a6e00a382d58028e0c7200a3807e8028e07b600a381d88028e059200a38096819220143000b0050c2544014307550050c0014014304eb0050c0ab4014301e30050c07ac014306ff0050c03a4014300c904f24027e03aa009f822c8027e086a009f821b8027e0872009f82198027e0da6009f83aa8027e0a82009f84678027e000a009f82758027e09ca009f82708027e09ba009f826c8027e09aa009f82698027e09a2009f83668027e0016) (ReplayFast.packedGroup 2 0x6d8013801b605b6006d84fc801b60522006d8142801b60516006d83aa801b600b2006d8002801b609d6006d82a0801b61266006d8272801b609c2006d826e801b6086a006d821b801b60872006d8219801b60da6006d8467801b609b2006d826a801b609a6006d8268801b60d9a006d8050801b60016006d84a8801b60e16006d8526801b61362))))
def a14 : List (Nat × Nat) := [(19,0x4001820b6051824406e01f), (44,0x30416c0a3048818006e01f), (54,0x6ec06082d8146099048816c06e01f), (80,0x63407f03e01c00c1058828c12208002800dc03e00e), (117,0xcba0b605182000fe07103080dc03e019), (120,0x8003fc1f20c1051826012201f), (137,0x1fe0c1057028c07402e), (151,0x8003e41820b00518260122040), (155,0x2d80fe07903881b80bc03e01c00dc064016)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2582b9800960e020025826e80096122e002582418009609c200258272800960a8200258281800960ec20025821a80096086e0025821c8009608660025817d80096121a002582738009609c60025826f800960a420025826a8009609a600258268800960d9a0025853f80096122a002582768009608820025821f8009612a2002581c0800960676002580d88009610e6002580ab80096146a002583ce800960292002580bc800960a96002584fd80096055a00258042800960ac203608010c002c004309f90010c1194004307550010c0014004304eb0010c11040043043d0010c009c004302db0010c0a140043028b0010c26c400430a4d0010c2544004300590010c01b4004306d70010c1d7c004307450010c032c0043017d0010c1914004301a50010c1f7c004300210012c0c2c004b031d0012c045c004b01570012c18c4004b06350012c0ab4004b008f0012c0b24004b05ab0186400860eaa002180028008609d6002184fc80086004e0021814280086149a002184d88008600da0021836b800860ebe002180658008605b600218145800860e8a002180be800860c8a002180d380086034600218242800860d0e0021828980086099a0021802c800860016002184a8800860daa002182328008609da002181518008605be002182418008608860021822080086087e0021821e80086086e002182198008608b2002180ea80086091a002180518008601420021814b800860042002584d18009602160025808480096020e002580128011603c600458465801160406004582ea801160c3a0045834280116048a004581208011604860045811f8011608d600458291801160dee00458265801160a5600458294801160992004580538011609ba004583818011609b2004581f2801160e1600458386801160ff2004582938011607c6004580228011e008e00c98263803260a4a05188053c1d54014f00050053c13ac014f06eb0053c15cc014f090d0053c28d4014f0051039140286004e00a1816d8028613f200a1814580286050a00a18036802860dae00a183af802860e8a00a183aa80286000a00a1827580286149a00a184d880286019600a180be802860c8a00a180d380286014600a180ea80286034600a1802c80286001600a184a88028609da00a18375802860ae600a182738028609c600a1826f8028609b600a1826b80286086a00a1821b80286086600a1837780286087200a180508029e09a600a7826a8029e0a3600a7826c8029e09ba00a7851a8029e00a200a7842b8029e156a00a780ab8029e03c600a780df8029e0bb600a7830e8029e024a032c8050c009c014302db0050c27e40143028b0050c0a140143006d0050c1b5c0143075f0050c1d14014307550050c0014014304eb0050c2934014309b10050c032c0143017d0050c1914014301a70050c028c014300590050c10dc014304350050c10cc014304390050c1654014300a10053c01440a1500a380ea8028e13f200a382328028e0eaa00a3816f8028e086600a383678028e11ae00a381678028e0b0200a384218028e057e08ee8050c1d54014300050050c13ac014309f90050c009c014302850050c2934014309b10050c01b4014306d70050c1d7c014300cb0050c0b6c0143028b0050c1d140143017d0050c1914014301a30050c066c014301950050c01640143000b0050c2544014306d50050c122401430a350050c13740143009f0050c078c014307550050c0014014304ed0050c06fc014309f90050c1194014302df0050c11640143048d0050c0754014304370050c10d4014304330050c10e4014305950050c120c014302250050c080c0143061d0050c1c0c0143046b0050c1f74014308d702854027e09b2009f83858027e0dfe009f843d8226200db00590036c002c00db09f90036c009c00db028b0036c254400db07550036c001400db04eb0036c0a1400db0a4d0036c26c400db02910036c0b6c00db04650036c0a8c00db04370036c10d400db04330036c10e400db05950036c150400db06d30036c139400db08cf0036c248400db093d0036c24cc00db04e10036c1c1c00db04dd0036c136400db04d50036c1c2c00db04d30036c134400db06cd0036c028400db006d004fc1064013f02bd004fc00cc013f04ff004fc19fc013f009f0051c1424014704590051c0754014702250051c0acc014700a30053c1824014f05850053c09d4014f05ff0053c2694014f050b0053c0a84014f00510053c1cc4014f08f30053c04cc0f3500a3822c8028e000a00a384fc8028e08ca00a380ea8028e044a00a381598028e09ba00a3826c8028e09aa00a382698028e0eaa00a382758028e09da00a3816f8028e086e00a3821a8028e086600a3821c8028e0b2a00a382418028e088200a3821f8028e037e00a381018028e0baa00a3830e8028e0e0600a3811f8028e08d600a382ef8028e0b9600a3846b8028e0b2600a3814a8028e0a1600a3814d8028e00a204ac804fc1374013f04d9004fc1354013f04d3004fc1344013f0755004fc0014013f04eb004fc13b4013f0055004fc016c013f0123004fc1bfc013f0659004fc232c013f0203004fc0524013f02b3004fc29c40e05006d8013801b605b6006d84fc801b60522006d8142801b60516006d83aa801b600b2006d8002801b609d6006d82a0801b61266006d8272801b609c2006d826e801b6086a006d821b801b60872006d8219801b60da6006d8467801b609b2006d826a801b609a6006d8268801b60d9a006d8050801b60016006d84a8801b60e16006d8490801b6127a006d8383801b6079a006d8242801b60d0e006d8526801b61362006d8276801b60546006d82ca801b60882006d821f801b6148a006d8287801b600da009f83458027e0a12009f802a8027e00b6009f837f8027e1196009f80df8027e0406009f81598027e0baa009f83818027e048a009f81218027e0082009f83028027e057e04bc802dc015400b700c9002dc016c013f0065004fc1fd4013f0085004fc04a40785) (ReplayFast.packedGroup 4 0x4784da8011e06760047822c8011e004e004781bd8011e0eaa004782758011e06fa004782448011e06fe004782778011e0dd6004782b98011e0e020047826e8011e122e004782418011e09c2004782728011e0a82004782818011e0ec20047836b8011e09ce004782718011e09be004782908011e09aa004782698011e09a20047817d8011e13f2004782328011e024e0047829e8011e055a004780f18011e03d6004781598011e0e2a004781a68011e008a004783a28011e09160047807a8011e016a0047816a8011e04e20047807780e0a008b07550022c1bac008b05730022c2454008b01b10022c27cc0149002783aa8009e09d6002782768009e13f2002781488009e03ae0aa48012c1bac004b05730012c139c004b04e30012c137c004b00210012c1484004b04d50012c134c004b04370012c10d4004b04330012c10e4004b05950012c1424004b07550012c1c04004b04dd0012c245c004b04830012c1384004b04e50012c1504004b05030012c0bec004b090d0012c0014004b04eb0012c1344004b06cd0012c29fc004b04890012c0dfc004b04ef0012c27e4004b04650012c0154004b00250013c0a2c004f045b0013c04bc004f00f10013c14f4004f02ad0013c078c004f01ef0013c0e0c004f02b30013c27ec004f07150013c0cec004f007903ba4009600aa002583aa80096000a00258275800960016002580108009606fa002582448009606fe00258277800960dd6))
def a15 : List (Nat × Nat) := [(16,0x1820b6051824406e01f), (18,0x30416c0a304c02440c201f), (19,0xe1060828c122040), (34,0xcba58005181e40e206e030813c07c03001780b4052012), (35,0x4001e00c105b028c13209102f010006c00e), (45,0xf807802d814606e030817806e02f014807c03200e), (79,0xe8263409b03c81e00b605702a00fe07901f00e006e00e), (81,0x5e01f00c1051827413209104001fc0f2037)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1570036c06a400db00590036c045c00db04ab0036c05bc00db01a50036c05d400db006d0042c28ec010b00850047c13741245003984d9800e60dd6003982b9800e609ce00398271800e609be0039826d800e60672003981a3800e6067a00398385800e6068a0039837e800e6035a0039826c800e600d20039826e800e60c56003980cc828fa004b00210012c113c004b07550012c1664004b00050012c009c004b000b0012c27e4004b04650012c13ac004b04ed0012c1bac004b05730012c139c004b04e30012c137c004b04db0012c10dc004b04350012c10cc004b04390012c1654004b06ef0012c1104004b043d0012c2094004b05970012c26c4004b0a4d0012c268c004b00470012c1aa4004b02010012c0acc004b0025001cc254400730339001cc203400730347001cc146c007302f7001cc0cf40073070b001cc0d2400730345001cc06b4007304d3001cc1364007304d1001cc1374007304e1001cc243400730917001cc037c00730a3f001cc1394007302a5001cc015400730051001cc066400730223001cc14240073050b001cc2814007306cf001cc1c6c0073027902d5400960042002580028009613f200258412800960eaa002582cc80096089e00258023800960d52002581598009609d600258276800960b2e002584d18009613620025801380096001600258012800e60072008f83a28023e06de008f81e48023e01da03c2801cc009400730021001cc0014007309f9001cc209400730755001cc16640073044f001cc011c007306a9001cc0acc00730201001cc13ac00730a4d001cc26c4007304ed001cc165c00730027001cc002c00730489001cc00e4011f03b90047c0f04011f03050047c0db4011f03c50047c0e34011f04ef0047c06ac011f04f70047c1b5c011f09430047c0664011f06450047c190c011f017b0047c063c148900398203800e6004a00398010800e6000a003984fc800e6104a003983aa800e60b3200398227800e6008e00398354800e6056600398100800e609d600398276800e60b2e003984d1800e6149a003984d8800e6004e003980ab800e60072008f816d8023e00b2008f808b8023e0956008f80b78023e034a008f80ba8023e00da008f80428023e1246008f81b88023e147604dc8042c1d54010b00050042c13ac010b0a4d0042c26bc010b04870042c1214010b065b0042c18ac010b005f0042c1f6c010b094d0042c141c010b04dd0042c1d7c010b04d90042c190c010b0a110042c02ac010b03dd0320401b60726006d851d81c0a00b30755002cc1bac00b302a7002cc0c0c00b303bb002cc144400b303bf002cc0e2c00b30541002cc1c5c00b30921002cc14ec00b30115002cc04440f3500398010800e6000a003984fc800e6104a003983aa800e60b3200398227800e6008e00398354800e6056600398100800e609d600398276800e60b2e003984d1800e6149a003984d8800e6004e00398232800e60dd600398093800e60446003984f4800e6054a003980e8800e6138a0039815e800e6059e0039801c801660a22005981df8016607160059819880166148a005980d4801660fba005980c780166032a0642801cc1d5400730005001cc13ac007306eb001cc15cc007304e7001cc138c007304df001cc136c007304d7001cc045c007301b1001cc12ac007307f3001cc05bc00730129001cc0be400730313001cc00e410290025801080096000a002584fc80096104a002583aa800960b320025822780096008e0025835480096056600258276800960b2e0025800580096004a005981b780166010a03c28023c27e4008f04650023c0a2c008f01270097400960eaa002580028009609d6002580108009609da002582cb800961346002584fc80096104a0025852680096089e002582cc80096004e002580058009608ca0025822080096087a00258169800960d520025810080096004a004781dc8011e06da004781c68011e00fe004781ad8011e0a6e004782ac8011e052a004780dd8011e0666004785348011e00a2004782078249a004b00210012c0014004b09f90012c2094004b07550012c1664004b044f0012c0b4c004b06a90012c0aa4004b04eb0012c2934004b09b10012c13b4004b05970012c009c004b04650012c1bac004b05730012c139c004b04e30012c137c004b04370012c10d4004b04330012c10e4004b05950012c1104004b043d0012c0214004b071b0012c248c004b036b0012c147c004b03710012c1564004b04dd0012c1354004b00df0012c06ec004b04d30012c01440a150021800280086004e002180058008613f200218232800860eaa002182758008605ae00218375800860ae6002182738008609c60021826f800860912002182418008608820021821e8008608720021821b80086086a0021821980086004200258380800960a420025817d8009606fe002581be8009609ba0025826a8009609de0025848a8009609c20025848680096122e0025853f8009609a6002582728009609a2002582a0800960d9a0025836b800960a0600258278800960ec2002581bd80096004a0047822c8011e03aa004784da8011e0676004780238016605b600598142801660516005982a7801660706005980ab8016600b2006d8112801b60566006d851f801b6034a006d84f3801b60c62006d8164801b6011e006d82d580d3200b3000b002cc008400b3037d002cc001400b30027002cc0dec00b30025002cc26d400b3033b002cc27e400b302d7002cc0dfc00b30489002cc1c0400b304dd002cc138400b304e5002cc150400b306d7002cc13c400b30755002cc13ac00b30a7f002cc10d400b30437002cc10e400b30433002cc0bec00b306eb002cc15cc00b3090d002cc139c00b304e3002cc137c00b30521002cc135400b304d3002cc134400b306cd002cc011c00b3054f002cc055c00b30285002cc0e0c00b302db002cc13bc00b30917002cc120c00b30503002cc1d8400b30915002cc0ab400b301e3002cc18c400b30715002cc033413e5) (ReplayFast.packedGroup 3 0x665003dc1a0c00f7047d003dc0b240bf1006d8232801b6050a09de801cc0b4c0073044f001cc1d5400730599001cc0014007304eb001cc10d400730437001cc10cc007306ef001cc1aa400730201001cc00e400db08130036c0f1400db03bf0036c1d7c00db03090036c203400db01570036c06c400db09430036c05d4095d003983aa800e6000a00398275800e6149a003984d1800e61366003984d7800e6091200398243800e6090a0039801c801b6080e006d8036801ee0772007b81e0801ee06da007b81c6801ee06b6007b80d5801ee09de007b81f1801ee00d2007b827b801ee0c56007b80cc801ee00f6008583218021612be008580c68141a00db07550036c001400db04eb0036c293400db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f82508017e0332005f80d28017e0cb6005f83158017e128a005f802f8021611ba008580d680216129a008583ed80e2a00f709f9003dc10d400f70437003dc10cc00f706ef003dc121c00f70439003dc204c00f703c5003dc1d7c00f70309003dc0f2400f7080d003dc20d400f70393003dc250c00f7048b003dc0f8c00f7007d003dc02d400f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f82428017e0906005f80768017e0e8a005f82458017e016a005f816a8017e0d06005f823e8017e0bf2005f81648017e0b4e005f82588017e0b5e005f82f68017e05a2) (ReplayFast.packedGroup 0 0x17e00f6005f84d98017e13f2005f83aa8017e090e))))))
def a16 : List (Nat × Nat) := [(16,0xc105b028c12201f), (18,0xc1058028c12201f), (28,0xfe07803801820b705702b01500a303c80f806001f), (35,0x1f20c1058028c122040), (44,0xfe07002e814607903881b80d006002f013c07c030), (47,0x8003f81e00e005e02e81700ae05602a0146078038817809e03e01800bc05200e), (54,0x1fe0fd06082dc140040), (61,0x2000fe07802f01740ae05602a014607e03c013c07c030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa98373802a606ca00a9850280e12014307550050c13ac014306eb0050c15cc014307050050c245c014304830050c1384014304e50050c1504014305030050c12240143039d0050c13bc014307610050c01e40143039f0050c0e6401430a8d0050c0cac014309f90050c09fc014304ed0050c233401430a890050c0c54014302ad0050c139c014304e30050c145c014304d90050c1354014304d30050c1344014302ff0050c0cfc014300a10054c0774015303650054c27d40c5500a1819f80286080a00a183aa8028609d600a18375802860ae600a1838280286122e00a182418028609c200a18272802860a8200a1828180286091200a181ce8028609de00a183b080286122a00a181668028602de00a1803a8028600ce00a180278028607c200a181cf8028613f200a1813f80286073200a184f680286054a00a1816c80286055a00a1847880286119a00a182768028605ae00a1821c8028606a200a182f88028607c600a1820a80286014a00a183df8028604ce00a1833a802860f3a00a1845e802860a5a00a1835b802860b3600a1805480e12002b02ad000ac1bac002b0573000ac139c002b04e3000ac0014002b000b000ac145c002b04d9000ac1354002b04d3000ac1344002b0755000ac1c14002b08cd000ac13ac002b04ed000ac27e4002b03a1000ac26c4002b00a1000ac0784002b067b000ac0774002b033f000ac0e6c002b0351000ac0f8c002b00ab000ac0e64002b0289000ac27b4002b0a89000ac2a34002b02a5000ac0c54002b032b000ac1014002b0a9f000ac1054002b0067000ac01d4002b07bf000ac1e74002b0165000ac00540c9d00ab83aa802ae000a00ab8275802ae0e0a00ab8375802ae0ae600ab848a802ae13f200ab8245802ae086a00ab821b802ae087200ab8219802ae05fe00ab8486802ae09ce00ab8271802ae0a2e00ab826c802ae09aa00ab8269802ae09a200ab8366802ae09c200ab8272802ae14fe00ab8478802ae035a00ab8052802ae02de00ab80bc802ae011e00ab8195802ae014e00ab802a802ae062a00ab82308296a014f06590053c29cc095100a1800280286136200a1800580286074200a184fc80286091600a1815680286086a00a1821b80286087200a182198028605fe00a18375802860ae600a183aa802860e0a00a184868028609d600a182738028609c600a1828b8028609b200a1826a8028609a600a18268802860d9a00a1848b80286090600a182708028609ca00a182a0802860a0600a1824480286073a00a1827780286054600a1822180286087a00a181b28028600d200a181438028603e600a180f680286067e00a181a8802860eea00a1803c80286004200a181cc80286010a00a181ba8028608aa00a1804780286065600a1823480286152600a1852d80286089a00a1840080286062a00a184f58028604b600a1802a8028614e200a182fb802860bfe08408047c1bac011f05730047c139c011f04e30047c0014011f05170047c1364011f04d50047c134c011f04d10047c1c14011f07550047c13ac011f0051054f40216000a008581b28021613f20085824580216086a0085821b802160872008582198021605fe00858375802160ae6008583aa802160e0a008584868021609d6008582738021609c60085828b8021609b20085826a8021609a600858268802160d9a0085853f80216122e008581ce80216137a008584dc80216072a008581638021600fa0085818a8021608c2008581298170200fb005500324008613f20021803480086050e0021800580086000a002181b28008613620021821a80086086e0021821c8008608660021817f800860dd6002182b9800860eaa0021838280086121a002182758008609ce00218271800860a2e0021826c8008609aa002182698008609a2002183668008614fe002184668008609da002184f680086151200218010801f6054a007d818a801f600ca03748034c002c00d300050034c0d9400d309b10034c0e8400d304350034c10dc00d304390034c10cc00d302ff0034c1bac00d305730034c1d5400d307050034c243400d304eb0034c139c00d304e30034c145c00d304d90034c135400d304d30034c134400d306cd0034c29fc00d308cd0034c13b400d3039b0034c245400d300250034c0b6c00d3071f0034c0e6400d309ed0034c2a2400d30a8d0034c008400d302a50034c0c5400d3032b0034c0dd400d303fd0034c00ac00d3091b0034c2a7c00d303e10034c228400d3004d0034c19ac00d30a8f01ca400960fee002584a6800961296002583f7800960c86002580cc818aa004307550010c1bac004305730010c00140043000b0010c1c14004308cd0010c13b4004302a30010c27e400430a8d0010c0084004b028905444008608aa002183aa800860b32002184fc800860916002184f5800860eae00218231817da001707550005c0014001704eb0005c27e4001704650005c002c004300270010c0084004b044f0012c009400d302ad0034c078c00d301ef0034c071400d301eb0034c268c00d3006d0034c293400d3007b0034c14f400d302b30034c00e400d1007b8227801ee0eaa007b82cc801ee13f2007b8145801ee042a06a88034c1d5400d304eb0034c26cc00d3044f0034c166400d300270034c27e400d304650034c1bac00d305730034c139c00d304e30034c137c00d304db0034c14f400d302010034c01ec00d3007d0034c0ce400d303470034c0cf400d303490034c0d1400d306fd0034c122c00d301ad0034c01a4010b00b50042c18ac010b02d50042c06640c85007d84d9801f613f2007d8232801f6090e007d8042801f606da007d81e1801f6071a007d81ad801f60916007d81f1801f600d2007d8206801f6016a007d8315801f60d06007d823e801f600fa008f82fc8023e059206528042c27e4010b04650042c01ec010b09b30042c017c010b09230042c0dac010b036f0042c0d2c010b04dd0042c045c010b01ad0042c122c010b00a50042c02d4010b01a50042c0b540c85) (ReplayFast.packedGroup 3 0x90d0050c13ac014304e70050c138c014305170050c1364014304d50050c134c014304d10050c1b34014303990050c27b401430a8d0050c0a940143032b0050c2a7c014300790050c0284015304990054c079c015301f30054c0d940153033f0054c2584015309f503154028600f200a181cf8028613f200a1813f802860eaa00a18276802860dd600a182b9802860e0a00a1846680286073200a1854480286086600a18546802860cfa00a1815680286122e00a182418028609c200a18272802860a8200a182818028609ce00a18271802860a2e00a1826c8028609aa00a182698028609a200a1824480286073a00a1827780286121a00a1817f8028609d600a183b080286014200a9822f802a613e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9828b802a609b200a9826a802a609a600a98268802a605fe00a98382802a60eaa00a98275802a603ce00a980f9802a606ca00a9819f802a612c200a984fa818aa014300050050c002c0143039f0050c27e4014300150050c09fc014302ad0050c10d4014304370050c10e4014304330050c0bfc014306eb0050c15cc014307550050c1c140143) (ReplayFast.packedGroup 0 0x2a6055a00a98375802a60ae600a98273802a609c6))))
def a17 : List (Nat × Nat) := [(5,0x60828c12201f), (10,0x3f81f20b1051824407c01f), (16,0x1fc0f907082b814609101f00c005201f), (18,0x32e828c10007f03881b80bc05001f00c005e00e), (52,0xfe07c83c015c0a304880f806001f), (61,0x2020fe06082dc1620a3), (62,0x1b80c205e01f00dc06002f014807c03200e), (66,0x2000f906002b814607f037018407c03701800b405201f), (71,0x4781800a303080f803e01d), (80,0x2c414609103c018007c01f), (83,0xe046af0b0047810006102f01500a004f01f008003e00e), (84,0x12e07883001620a3048810007c00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x290076c00b401db03750076c1b7401db09890076c21c401db040f01c2403a607c200e9821a803a6086e00e9821c803a6086600e98002803a605fe00e98375803a60ae600e983aa803a60e0a00e98486803a609d600e98273803a609c600e9828b803a609b200e9826a803a609a600e98268803a60d9a00e9853f803a605ba00e98335803a60f3a00e98082803a6020208f4801dc0f8400770409001dc1bac00770573001dc139c007704e3001dc001400770517001dc1364007704d5001dc134c007704d1001dc1c14007704e1001dc139400770a41001dc00ec01d3074303104038e03520a3e8064c0054019302d30064c10d4019304370064c10e4019304330064c00140193000b0064c0bfc019306eb0064c15cc019307550064c1c140193090d0064c13ac019304e70064c138c019305170064c1364019304d50064c134c019304d10064c1b34019304e10064c139401930a7f0064c23c4019308cd0064c13b4019300410064c0e84019309b10064c032401c700df0071c18ec01c7063d0071c2a7c01c703990071c29e401c7032b0071c293c062900c9800a8032605a600c9802080326086a00c9821b80326087200c9821980326000a00c980058032605fe00c98375803260ae600c983aa803260e0a00c984868032609d600c982738032609c600c9828b8032609b200c9826a8032609a600c98268803260d9a00c9853f80326054a00c9807080326073200c98047803260192032a8070c26c401c303a10070c0ab401c307050070c1d5401c304eb0070c13b401c309f90070c1bac01c305730070c10d401c304370070c10cc01c306ef0070c10e401c30aa50070c0b6c01c3028d0070c28fc01c3039b0070c069401c309150070c009401c306310070c20cc01c301570070c0784067d00c9815280326000a00c984d880326001600c981d080326002a00c9815680326086a00c9821b80326087200c982198032605fe00c98375803260ae600c983aa803260e0a00c984868032609d600c982738032609c600c9828b8032609b200c9826a8032609a600c98268803260d9a00c9853f8032613f200c9837780326035600c9847b8032600aa00c9851f80326062a00c980cc80326034a00c9821d80326015200c9805080326073600c981cb80326004a00c982a680326106600c980ee81c32008304350020c10dc008304390020c10cc008300050020c002c008302ff0020c1bac008305730020c1d54008307050020c2434008304eb0020c139c008304e30020c145c008304d90020c1354008304d30020c1344008306cd0020c29fc008308cd0020c13b4008302a30020c27e4008304890020c12ec008300c90020c0a0c008303990020c023c008300670020c0cac008302a50020c0154008303150020c10ec008300410070c028401c306410070c200401c3029d0070c06dc01c300750070c185401c30a7b0070c00cc06e900c98375803260ae600c982738032609c600c9800280326001600c9828b8032609b200c9826a8032609a600c98268803260e0a00c983aa8032609d600c9827680326019200e181cc80386154a00e181528038603a600e1854f80caa019304890064c10e4019307550064c0014019304ed0064c1bac019305730064c002c019307050064c2334019304bb0064c10d4019304370064c10cc019302ff0064c2434019304eb0064c139c019304e30064c145c019304d90064c1354019304d30064c1344019306cd0064c29fc019302a30064c27e40193008f0064c0cac019304690064c019c019302a50064c0154019303150064c10ec019300410064c19040193029d0064c0284019308010064c06dc019300750064c184c019304710064c1124152d00a1823480286037a00a1812c8180200eb024f052b4010613f200418234801060eaa00418375801060ae600418002801060e0a004184668010611e2004182708010609ca0041827e8010605420041854c801060c1e004181c28010604ae004180208140200cf09f90033c002c00cf00050033c023c00cf032b0033c11a400cf04350033c10dc00cf04390033c10cc00cf02ff0033c1bac00cf05730033c1d5400cf07050033c243400cf04eb0033c139c00cf04e30033c145c00cf04d90033c135400cf04d30033c134400cf06cd0033c233400cf08f10033c138400cf04e50033c13f400cf0a7f0033c18ec00cf063d0033c0a8400cf0a790033c2a6400cf03150033c0e1400cf01cd0033c10ec00cf07490033c183c00cf0257028040056086a0015821b8005608720015821980056000a001580058005605fe00158375800560ae6001583aa800560e0a001584868005609d6001582738005609c60015828b8005609b20015826a8005609a600158268800560d9a001582708005609ca0015853f8005611e2001584668005613f2001581cf8005609160015800a8019e04fe006780508019e00ce00758047801d6065600758234801d6152e0075854e801d6062a0075802a801d60c760075853c818f200cf02ad0033c1bac00cf05730033c1d5400cf07050033c245c00cf04830033c138400cf04e50033c150400cf05030033c122400cf039d0033c13bc00cf090d0033c0bfc00cf04eb0033c13b400cf00790033c02a400cf039b0033c1d8400cf0067003ac0cfc00eb09f1003ac07a400eb0365003ac0d4400eb09bf003ac1fec06e9006783aa8019e09d6006783758019e0ae6006783828019e122e006782418019e09c2006782728019e0a82006782818019e0912006781ce8019e09de0067803c8019e0152006781cd8019e0ec20067803a8019e00ce00c984fc8032604fe00c981568032609ce00c98271803260a2e00c9826c8032609aa00c982698032609a200c984668032605fe00c9827680326086a00c9821b80326086600c9837780326088200c9821f80326087200c9805580326106600c980e08032604ce00c980ee80326117a00c982b28032606a200c981c280326041e00c981f1803260f9600c981ba803260d82094c8055c27d40c55) (ReplayFast.packedGroup 3 0xc90076c013c01db004d0076c01e401db016f0076c065401db00a90076c0e6c01db09150076c1d8401db00e30076c0e8401db00e90076c06c401db003b0076c0e6401db02a50529403a60dd600e982b9803a60eaa00e98318803a60c5e00e980aa803a602a200e983ce803a602be094c801dc00140077000b001dc0e8400770755001dc13ac007706eb001dc15cc00770705001dc245c00770483001dc1384007704e5001dc150400770503001dc12240077039d001dc13bc00770761001dc2454007708cd001dc13b4007709f9001dc0b6c007701b1001dc057400770399001dc18dc00770a53001dc2a24007701d3001dc0c540077032b001dc1024007703e1001dc00ec01d300e90076c00ac01db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x435000ac10dc002b0439000ac10cc002b0005000ac002c002b02ff000ac1bac002b0573000ac1d54002b0705000ac2434002b04eb000ac139c002b04e3000ac145c002b04d9000ac1354002b04d3000ac1344002b06cd000ac245c002b0483000ac1384002b04e5000ac1504002b0503000ac1224002b039d000ac13bc002b0a7f000ac00540193) (ReplayFast.packedGroup 0 0xac0ab4002b))))
def a18 : List (Nat × Nat) := [(10,0xb1051824407c01f), (29,0xb804702300a304882040fc07903880c004001f), (32,0x4781fe0f8051824407c01f), (51,0x8f03fc14609103080f804001f), (58,0x7f83e01bc0d706483001460a004f0274132091), (80,0x1fa0cd0500274128091), (85,0x32e960025c0a3037013c07c03001780a402400e), (112,0x7f03841800b1051828012207902f010007c00e), (113,0x65d0bf028c0fe079038817809e03e), (116,0x65d0b8028c10007903881b80a0030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4390085c10cc021700050085c002c021702ff0085c1bac021705730085c1d54021707050085c2434021704eb0085c139c021704e30085c145c021704d90085c1354021704d30085c1344021706cd0085c1384021704e50085c29fc021708f10085c019c02170a210085c2a340731010984fc80426070a010982318291a00770755001dc0014007704eb001dc002c00770705001dc1bac00770573001dc2454007703a1001dc03340077039f001dc01040077004f001dc01340077016f001dc0324007700e9001dc0a940075010782448041e0872010783aa8041e000a010782768041e0dd6010782b98041e0016010783828041e119a0107825d8041e09d6010784b08041e019a0107800a8041e086a0107821b8041e08660107817f8041e121a010782738041e09c60107828b8041e09b20107826a8041e09a6010782688041e0d9a010782708041e09ca0107848b8041e13f2010781258041e0502010781318041e0c4e010782dc8041e1002010781398041e0ee6010781c28041e00820107803c828120043000b0010c0014004303650010c0334004300150010c10d4004304370010c10e4004304330010c0bfc004306eb0010c15cc004307550010c1c140043090d0010c13ac004304e70010c138c004305170010c1364004304d50010c134c004304d10010c1b34004309170010c120c004304e10010c1394004305410010c140c004304890010c0e74004304ef0010c29fc004308cd0010c13b4004300210083c0e7c020f00430083c0414020f04990083c0404020f03150083c2024020f033f0083c1dd4020f01990083c28fc020f02db0083c06ac020f0a8901cc4041612c201058375804160ae6010583aa80416122a010580d480092020300050080c002c0203039f0080c0b64020307050080c1d54020304eb0080c2584020300cd0080c0054020304350080c10dc020304390080c10cc020302ff0080c1bac020305730080c2434020304e70080c138c020305170080c1364020304d50080c134c020304d10080c1b34020309170080c120c020304e10080c1394020305410080c140c020304890080c0e74020304ef0080c29fc020308cd0080c13b4020302a30080c27e4020300f10080c037c020303990080c0a3402030aad0080c2a94020309850080c074c0203033f0080c0cac020307750080c01e4153d004380028010e0016004381cf8010e05b2004383828010e0eaa004382758010e06ca004384b08010e019a0043800a8010e14fe004383758010e0ae6004384668010e0546004384fc8010e0086010184028040606a20101803f80406067e010184c28040613760101818a8040601e20101806f8040607320101814682ab201e307550078c001401e304eb0078c13b401e309f90078c0a9401e300550078c0e6401e3028d0552403b6019a00ed83aa803b6000a00ed8275803b6001600ed8382803b614fe00ed8151803b60dd600ed82b9803b6065600ed852e803b6120e03848021c00140087000b0021c0e7c008703650021c0334008700150021c10d4008704370021c10e4008704330021c0bfc008706eb0021c15cc008707550021c1c140087090d0021c13ac008704e70021c138c008705170021c1364008704d50021c134c008704d10021c1b3400870a7f0021c11040087039b0021c1c7400870a390021c038c008700830021c2024008707190021c0dd4008701950021c1c34008703150021c00ac008705570021c19040087063d0021c010c06550021800580086000a002181b280086002a002183aa800860dd6002182b9800860e0a002184668008609ce00218271800860a2e0021826c8008613f20021816f8008609060021821f80086087a00218010803b6010a00ed81cd803b60e3a00ed8041803b608be00ed82da803b60e1a00ed837b815aa010b09f90042c2014010b076d0042c0d44010b007f019f4008613f2002182458008605b20021800280086001600218382800860eaa002182758008606ca002184b080086019a0021800a80086086a0021821b800860872002182198008605fe00218375800860ae6002184868008609ce00218271800860a2e0021826c8008609aa002182698008609a20021836680086122e002182418008609c200218272800860a8200218281800860912002181ce8008609de002181518008600d20021814380086100a002183b68008606a20021819f800860eea002180108021600f2008581cc80216011e00858042803b6065600ed81ba803b608d200ed822a803b60dca09ea8066c0054019b000b0066c1d54019b00050066c13b4019b04350066c10dc019b04330066c1bbc019b04410066c10fc019b04390066c0acc019b00c50066c1584106500158005800560eaa001580028005609d600158276800560546001584fc80056086a0015821b800560866001583778005608820015821f8005608720015815680056002a00cd815980336018a00cd84198033603c200cd833d80336038200cd80ee803360aca00cd81a880336048600cd811f8033604ce00cd81d080336019600cd80638033606ea00cd81c28033608c600cd852e80336019a00ed81cf803b6091600ed822a803b60dca09ea8066c0014019b03750066c0e84019b033f0066c0f8c019b07550066c13ac019b06eb0066c15cc019b07050066c245c019b04830066c1384019b04e50066c1504019b05030066c1224019b039d0066c13bc019b039b0066c1d84019b09150066c0a8c019b04850066c0b4c019b05b10066c101c019b01570066c06a4019b06310066c05c4019b06a90066c1944019b04530066c0a4c019b03150066c2924019b07bf0066c173c072900c5815980316000a00c584fc80316019a00c58062803b6074200ed81c2803b608c60a468064c1bac019305730064c1d54019307050064c245c019304830064c1384019304e50064c1504019305030064c12240193039d0064c13bc019304eb0064c13b4019309150064c1d84019300e90064c0b6c019301b10064c2a940731) (ReplayFast.packedGroup 3 0x9f90085c1d54021702df0085c10fc0217043d0085c02140217039b0085c2994021700830085c117c021709010085c1c34021706f704004041e000a010780058041e0742010780848041e0e0a010783aa8041e09d6010784b08041e019a0107821a8041e086e0107821c8041e08660107817f8041e0dd6010782b98041e121a010782738041e09c60107828b8041e09b20107826a8041e09a6010782688041e0d9a010782708041e09ca0107848b8041e119a010784fc8041e020e010b81cd8042e0076010b82458042e04fe010b85028042e00f2010b808580446054a01118540804460732011180478044600aa0111819580446062a0111854e8044608d20a968085c0334021704350085c10dc0217))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed8005803b6002a00ed81b2803b6004200ed81d0803b6020e00ed8085803b60dd600ed82b9803b609ce00ed8271803b60a2e00ed826c803b6088200ed81cd803b614ca00ed851c803b6010600ed8404803b60e3200ed81ba803b60e1a00ed818a803b6088a00ed82ab803b2021706eb0085c15cc021704e70085c138c021705170085c13640217) (ReplayFast.packedGroup 0 0x3b6000a))))
def a19 : List (Nat × Nat) := [(10,0x58828c12201f), (16,0x17c0ae05182440fe01f), (29,0x7c028c12207e03881b806001f), (33,0x3e015c0a304881fc06201f), (66,0x7c83c41800b0051810006202f), (98,0xc005180fc05e01f), (100,0xb803001460a003c81c4080030), (102,0x51824407e01f), (118,0x1e00be057028c12201f), (120,0x1e20c0051808403e019), (128,0xf8078828c12207f01800bc03e019), (130,0x197414607f03c81c40bc04f01f00c005e00e), (131,0x2f814609103f00c005e01f), (132,0x1fe0c005f028c08003a), (133,0xff07c83001600a3048810006202f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x210021c06fc008705d50021c08fc008702a50021c0154008705cd0021c172c008703150021c06f4008701b70400400ee000a003b8005800ee0eaa003b8276800ee0042003b8220800ee087e003b800a800ee037e003b82ea800ee04ce003b81d0800ee09d6003b811f800ee048a003b8375800ee0ae6003b8382800ee122e003b8241800ee09c2003b8272800ee0a82003b8281800ee0912003b81ce800ee09de003b833d800ee0736003b83b0800ee122a003b8066800ee14fe003b84fc800ee05be003b801d8010e054a004385408010e0e5a004385528010e073e0043845d8010e05b6004380718010e072a004384008010e034a004380aa8010e0dee004380648010e0c6a0043803980d4200770755001dc0014007704ed001dc13ac00770441001dc10fc00770015001dc0084007701bf001dc175400770245001dc033400770435001dc10dc00770439001dc10cc0077000b001dc0bfc007706eb001dc15cc00770705001dc2434007704e7001dc138c00770517001dc1364007704d5001dc134c007704d1001dc1b34007704e1001dc139400770a7f001dc23c40077063d001dc2a7c0077063b001dc0cac00770a79001dc292c06290021806680086086a0021821b8008608720021821980086000a002180058008605fe00218375800860ae6002183aa800860e0a002184868008609d6002182738008609c60021828b8008609b20021826a8008609a600218268800860d9a002184fc8008606ca002184b0800860086002180348008600760021813f800860042006785478019e067e006780558019e00f200678033801fe0732007f84f6801fe151a007f8152801fe153e032a8033c002c00cf00050033c01fc00cf03150033c1d5400cf04eb0033c1c1400cf02ff0033c1bac00cf05730033c139c00cf04e30033c145c00cf04d90033c135400cf04d30033c134400cf04350033c10dc00cf04390033c10cc00cf090d0033c1b3400cf03650033c033400cf00430033c258400cf00690033c27e400cf003b0033c09fc00cf00210033c2a3c00cf033f0033c02ac00cf00790033c015400cd007f83aa801fe000a007f8275801fe0016007f8382801fe05fe007f8375801fe0ae6007f8273801fe09c6007f828b801fe09b2007f826a801fe09a6007f8268801fe086a007f821b801fe0872007f8219801fe121a007f8366801fe06ca007f8066801fe0086007f84b0801fe00d2007f84fc801fe0076007f813f801fe0042007f8547801fe067e007f8055801fe00f2007f8245801fe119a007f8276801fe08c2007f8544801fe14b6007f81cc801fe011e032a8010c00140043000b0010c0054004300690010c00ec004300410010c008400ff02a3003fc27e400ff0755003fc121400ff0483003fc200400ff0691003fc182c00ff0599003fc29f400ff0695003fc1d2c00ff05af003fc20240dc1004184fc8010604fe004183aa8010609da004181258010604c600418313801060ee60800801dc01a4007702d9001dc010c00770005001dc002c00770705001dc1d54007704eb001dc0d9400770961001dc033400770015001dc10d400770437001dc10e400770433001dc0bfc007706eb001dc15cc0077090d001dc139c007704e3001dc145c007704d9001dc1354007704d3001dc1344007706cd001dc1384007704e5001dc245c007709f9001dc01040077003b003fc01e400ff0499003fc250400ff065b003fc201400ff0a0b01a8401a6008600698005801a6000a006981b2801a6019a0069800a801a6086a0069821b801a6087200698219801a605fe00698375801a60ae6006983aa801a60e0a00698486801a609d600698273801a609c60069828b801a609b20069826a801a609a600698268801a60d9a0069848b801a6090600698270801a609ca006982a0801a60a0600698244801a6073a00698277801a614fe00698466801a609da006981d0801a600d2007f81cf801fe020a007f824c801fe0202007f818a801fe1012007f819f801fe0eea007f80cc801fe147e007f816d801fe0356007f854480e6200d309f90034c008400d3000b0034c0a8c00d305f70034c118c00d300050034c0e8400d300430034c0d9400d300cd0034c005400d304350034c10dc00d304390034c10cc00d302ff0034c1bac00d305730034c1d5400d307050034c243400d304eb0034c139c00d304e30034c145c00d304d90034c135400d304d30034c134400d306cd0034c245c00d304830034c138400d304e50034c150400d305030034c122400d3039d0034c13bc00d30a7f0034c23c400d30069003fc1db400ff0287003fc2a8c00ff033f003fc0c5400ff0775003fc03c400ff0079003fc18f400ff0a79031d4010e0042004380058010e000a004381b28010e002a004383758010e0ae6004382738010e09c60043828b8010e09b2004381518010e13f2004383aa8010e05be0043821f8010e087a0043803f8010e0742004383068010e00860083822a8020e010a008381cd8020e0e3a00838041803b6120200ed8386803b60dee0800803fc008400ff000b003fc001400ff0365003fc033400ff0015003fc1d5400ff04eb003fc1c1400ff0a7f003fc1bac00ff0573003fc139c00ff04e3003fc145c00ff04d9003fc0a8c00ff09f9003fc110400ff0437003fc042c00ff039f003fc01fc01db039b0076c299401db0a390076c020c01db08090076c1c6401db03750076c182c01db070d0076c0c5401db04450076c112401db0a990076c155c01db02a10076c0cac01db06810076c21f401db069901cc401fe0216007f83aa801fe0dd6007f82b9801fe0e0a007f8466801fe09da007f84fc801fe100a007f8140801fe04c6007f81a8801fe1556007f803f803b6130a033e8010c002c004300050010c0d94004300150010c1d54004306eb0010c15cc004307050010c2334004304ed0010c27e4004300210076c0e8401db01070076c042c01db00ed0088c2014022302810088c098c022303510088c2aac0223007f0088c2614067d) (ReplayFast.packedGroup 3 0xa5a8021c1964008704a90021c1074008704230371400ee0eaa003b8002800ee09da003b8010800ee037e003b8066800ee002a003b821a800ee086e003b821c800ee0866003b8005800ee05fe003b8375800ee0ae6003b8382800ee121a003b8275800ee09ce003b8271800ee0a2e003b826c800ee09aa003b8269800ee09a2003b8366800ee09c2003b8272800ee14fe003b8478800ee13f2003b801d8010e0732004380478010e0656004382348010e00860067831e8019e0c76006781508019e14f20067818a8019e0abe006780e68019e0c3a08008021c002c008700050021c03340087003b0021c0e640087008f0021c0cac008707550021c13b4008704eb0021c11040087043f0021c00540087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5182ea8014604ce005181d0801460076005180ca8014601c6005181cf801460916005180a4801460dd6005182b980146122e005182418014609c200518272801460a8200518281801460912005181ce8014609de005183b080146122a00518478801460e3e00518355801460c86005180218014600aa005180288019e062a006781958019e08c2) (ReplayFast.packedGroup 1 0x5184fc80146000a00518005801460eaa00518275801460e0a0051853f80146019a005182768014600420051833d8014607360051822080146087e0051800a80146037e))))
def a20 : List (Nat × Nat) := [(16,0x57028c12201f), (29,0x8f028c12201f), (32,0x7f83e41e20c0058028c122040), (33,0x1c08d5e16004001ec0ee06102f01500a0020), (40,0x5182440c201f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f82458013e0dd6004f82b98013e09ce004f82718013e000a004f828b8013e09b2004f826a8013e09a6004f82688013e0e0a004f82708013e09ca004f83aa8013e09d6004f80058013e102e004f800e8013e14fe004f84788013e121a004f817f8013e153e004f831d8013e0efe004f81958013e14f2004f852d80c52009b000b0026c0014009b02a30026c10d4009b04370026c10cc009b06ef0026c10e4009b02b30026c0314009b09690419400ae000a002b8003800ae06ea002b800a800ae13f2002b8245800ae0e0a002b8270800ae09ca002b82a0800ae0dae002b83aa800ae09d6002b8375800ae0ae6002b8273800ae09c6002b8005800ae102e002b800e800ae0912002b81ce800ae09de002b853f800ae11e2002b8486800ae0a2e002b826c800ae0546002b821a800ae086e002b8219800ae0dde002b821c800ae140e002b8419800ae12d2002b8159800ae041a002b81c2800ae0076002b819f800ae104e002b80158013614b6004d802582882007706eb001dc15cc007704e7001dc138c00770517001dc1364007709f9001dc10dc00770435001dc10cc0077008d001dc026c0077070d001dc201409310007800a8001e13f2000782458001e0dd6000782b98001e09ce000782718001e000a0007828b8001e09b20007826a8001e09a6000782688001e0eaa000782758001e00160007840b8001e003a000783828001e05460007821b8001e086a000782198001e004200078003800ee062a003b852d800ee0656003b8397800ee153e003b8025800ee0022003b8156800ee0056003b819f800ee011a003b804d800ee0e1a003b840281262005702ad0015c1bac005705730015c1d54005704eb0015c1c14005709130015c139c005704e30015c145c005704d90015c27e4005704410015c10fc0057043d0015c1db4005705b50015c0e6c005702930015c0254005706470015c1c34005702950015c119c0ab100118375800460ae6001183aa8004609d600118382800461226001182738004609c60011828b8004609b2001184fc80046086a0011821b80046086600118377800460c4a0011854380046052a00118008800ae0e1a002b829c82042000f00210003c1bac000f05730003c139c000f04e30003c0014000f05170003c1364000f04d50003c134c000f04d10003c1d54000f04eb0003c1c14000f000b0003c205c000f09130003c0074000f0a7f0003c0a7c000f00530003c00ac000f077f0003c0134000f004b0003c001c0077033f001dc209c007702ad001dc2184007709fd001dc18940077000d03ce4001e0dd6000782b98001e09ce000782718001e0016000780028001e102e000780298001e0eaa000782758001e0042000783828001e14fe000780158001e0efe000780258001e12260007800e8001e0a2e0007826c8001e13f20007821b8001e086a000782198001e000e003b847c800ee0c52003b83e8800ee0932003b8156800ee100a070c800ac1bac002b0573000ac1d54002b0005000ac13ac002b0705000ac139c002b04e3000ac002c002b0817000ac244c002b001d000ac29fc002b0517000ac1364002b09f9000ac10dc002b0435000ac10cc002b0461000ac117c002b0455000ac0c54002b033f000ac0dd4002b0053000ac1bd4002b002b000ac005400770399001dc0084007708f9001dc21e400770499001dc0ab40077008d001dc20140e1900218002800860566002180658008601860021808480e82002b0461000ac111c002b09f9000ac122c002b0755000ac1bac002b0573000ac0014002b0705000ac2334002b000b000ac13b4002b02a3000ac0b7c002b0489000ac10e4002b058b000ac1ffc002b0289000ac27b4002b073f000ac16f4002b0251000ac12fc002b08c704004002e0eaa000b80028002e09d6000b82768002e0546000b84fc8002e0dd6000b82b98002e0912000b82418002e0882000b821f8002e0872000b821a8002e00160015838280056073a0015827080056119a0015848b8005614fe001582778005609ca001582a0800560a060015800a80086019a00218010800ee0cf6003b8465800ee037e003b81cd800ee0baa003b83b0800ee048a003b8121800ee04ce003b81d0800ee0076004f80ca8013e01c6004f81cf8013e00a2004f81cc8013e0512004f85448013e009e005582508015605a2005580338015608aa0055802a801a60c0e00698345801a604ea00698238801a6097e06048033c1d5400cf00050033c13ac00cf06eb0033c15cc00cf000b0033c1c1400cf09170033c120c00cf04e10033c139400cf05410033c140c00cf04890033c0e7400cf04ef0033c13b400cf00210033c19ec00cf039b0033c1d8400cf04410033c10fc00cf00150033c06fc00cf05d50033c099c00cf03a10033c00ec00cf01950033c033400cf0a7f0033c013c00cf04a10033c0b4400cf00510033c0e6400cf08cd0033c27e400cf00e30033c0e7c00cf02890033c2a2400cf048b0033c23c400cf02a30033c13a400cf04430033c1ebc00cf05eb0033c0dd400cf06e100fb4013e0016004f80028013e00a2004f81cc8013e0eaa004f82768013e0dd6004f82b98013e0e0a004f84668013e13f2004f82758013e14fe004f80668013e0042004f833d8013e0736004f82208013e087e004f800a8013e037e004f82ea8013e04ce004f81d08013e0076004f80ca8013e01c6004f81cf8013e0512004f85448013e062a004f85468013e0656004f81f08013e0866004f833e8013e13da004f81528013e0916004f80278019e0482006781228019e11960067821a8019e086e0067821c8019e05fe006784868019e09ce006782718019e0a2e0067826c8019e09aa006782698019e09a2006783668019e11e2006782708019e09ca0067827e8019e05460067816a8019e00aa006783ab8019e0dce006781588019e070a006783428019e0cc60067800f8019e0a0200678161817a200ab09f9002ac0a2400ab048b002ac111400ab0455002ac178400ab0607002ac2abc1349) (ReplayFast.packedGroup 3 0x4eb0029c1c1400a704e70029c138c00a7000b0029c205c00a709130029c007400a705170029c136400a7043f0029c10f400a700110029c18a400a7032b0029c0a4c00a70a5b0029c0c5400a706f50029c1e3400a7081b01ca401460dd6005182b98014609ce005182718014600160051800280146102e005181528014600ae0051854080e620057004d0015c0054005709f90015c122c005706eb0015c15cc005707550015c0014005704eb0015c1c14005704e70015c138c0057000b0015c205c005709130015c0074005705170015c13640057043f0015c10f40057002b0028c013c00a3004b0028c004400a306290028c0cac00a302930028c296c00a305b50028c1bd40629004f800a8013e13f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7821f8001e08720007800a8001e000e002b81ba800ae00a2002b80158013e0096004f80278014e0566005383ad8014e156e005380fc8014e07420053814e8014e08f6005380638014e0c7e005382388014e070a0053815081b6a005700510015c00ac00a702ad0029c005400a709f90029c122c00a706eb0029c15cc00a707550029c001400a7) (ReplayFast.packedGroup 1 0x783aa8001e000a000782758001e0dd6000782b98001e09ce000782718001e00160007840b8001e003a000783828001e14fe000784668001e13f2000782448001e0886))))
def a21 : List (Nat × Nat) := [(3,0x7c830014601f), (5,0x28c12201f), (8,0x110060028c080030010007402200e), (16,0xc005180fc06e01f), (29,0x3001600a302000c4052011), (38,0xc0058028c07e01f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5000ac13ac002b0705000ac139c002b04e3000ac002c002b0817000ac244c002b001d000ac29fc002b0517000ac1364002b00150014c11140053002b0014c0acc005300210014c0134005303750014c0ab4005304530014c1144005303150014c1bd4005306290014c00a4005b07d30016c18fc005b03850016c0a841529002980c9800a6000a00298010800a606ea00298159800a6000e002981cf800a60dd6002982b9800a609ce00298271800a60a2e0029826c800a609aa00298269800a609a200298382800a609c200298272800a60eaa00298275800a614fe00298478800a6121a00298466800a605fe00298276800a605be00298241800a6088600298220800a608720029821b800a6086a00298219800a6053a00298024800a60052002d8016800be1006002f827c800be14f6002f8371800be05a2002f823a800be04de002f823b800be01fa002f81d0800be147a002f8063800be070a002f80ff800be05aa002f832e800be0d5e002f816d800be0352002f80d5800be0586002f824c800be0732002f82b88180a005700150015c1124005704450015c1bac005705730015c139c005704e30015c0014005705170015c1364005704d50015c134c005704d10015c1c14005704e10015c1394005707550015c13ac0057000b0015c205c0057001d0015c29fc005708f10015c2434005702ff0015c2a7c0057063b0015c1dfc0057032b0015c29e40057002f0015c0c54005706e501ba40056000a0015800380056073e00158375800560ae6001582738005609c60015828b8005609b20015826a8005609a600158268800560e0a001582708005609ca001583aa8005609d60015800580056102e0015800e8005614fe0015847880056121a0015817f80056090a0015822180056087e0015800a800ae153e002b831d800ae0efe002b8195800ae053a002b853c800ae062a002b821d800ae005600338017800ce06ea003380fb800ce03f600338298800ce074200338528800ce147a003380e7800ce01be03988017c1bac005f05730017c139c005f04e30017c0014005f05170017c1364005f04d50017c134c005f04d10017c1c14005f04e10017c1394005f07550017c23c4005f090d0017c0bfc005f04390017c10dc005f04350017c10cc005f00330017c00bc007f06e3001fc00fc09f1002b84fc800ae000a002b8375800ae0ae6002b8273800ae09c6002b828b800ae09b2002b826a800ae09a6002b8268800ae0e0a002b83aa800ae09d6002b800a800ae153e002b8195800ae08d2002b8005800ae102e002b853f800ae0efe002b814e800ae003a002b831d800ae0542002b8270800ae09ca002b8478800ae152a002b855b800ae070a002b81ba800ae0ee2002b801981b8a002b0007000ac1d54002b0005000ac13ac002b06eb000ac15cc002b04e7000ac138c002b000b000ac205c002b001d000ac1c14002b0a7f000ac0acc002b0021000ac0dd4002b06a9000ac2adc002b0109000ac0a740fa5) (ReplayFast.packedGroup 4 0x3821a8000e0866000383148000e0c4a000381498000e001a0003827c8000e0006002b83c3800ae07ae002b8000800ae067e002b83ce800ae0ece002b807f800ae0736002b83b080432001b02950006c1bac001b05730006c1d54001b04eb0006c1c14001b09130006c139c001b04e30006c145c001b04d90006c27e4001b04350006c10dc001b04330006c1bbc001b07890006c00340057070d0015c14e4102100018001800060002002b819f800ae08ba03148014c25840053062b0014c196c0053006103b44008609120021821c800860eaa00218276800860dd6002182b9800860e0a002184668008609760021827580086086e0021821a800860866002185198008605b6002180d8800860b720021813181262003b0015000ec0524003b004b000ec001c003b06eb000ec15cc003b0755000ec0014003b04eb000ec1c14003b04e7000ec138c003b000b000ec205c003b0913000ec007400430a7f0010c2334004304ed0010c27e4004304350010c10dc004304330010c1bbc004304890010c110c0043043f0010c10e4004302b30010c0314004300210014c0134005308330014c0dd4005302ad0014c18a4005300290015c1aa4005701f90015c099c0057026f0015c11c4005702710015c1fb4005702db0015c0a0c00570a3501cc400a60dd6002982b9800a609ce00298271800a6000a0029828b800a609b200298005800a608a600298228800a60dea0314800ac1bac002b0573000ac1d54002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x982228002600020009822e80026058e0009827c80026062a00098004800ae072a002b83ce800ae0462002b812f800ae0466002b807d800ae0736002b804a800ae0ec2002b8071800ae0e1a002b81d0800ae0b56002b825d800ae0592002b8324800ae0c6a002b8161800ae05b6002b80d8800ae0c060398800bc0ab4002f09f9000bc1104002f043d000bc0a54002f00170015c1c340057046702ac4000e0dd6000382b98000e0eaa000383828000e122e000382418000e09c2000382728000e0a82000382818000e09ce000382718000e0a2e0003826c8000e09aa000382698000e09a2000382758000e1226000382448000e073a000382778000e121a0003817f8000e05ba0003821c8000e086e) (ReplayFast.packedGroup 0 0x9819f80026002e00098323800260526000982da800260be6))))
def a22 : List (Nat × Nat) := [(0,0x3001720a30200044012007), (1,0x29c110060028c0bc040018008002200e), (4,0xeac7173581974bf05800e285f82e014c08803c81a80cf06283001600aa0530290146092045021810807902f014009e04001f00c4050020009004401c004), (6,0x110060028c080030010004401a00b), (10,0x11e060028c04001f), (11,0x5f805180c402200d), (14,0xc005180fc04001f), (16,0xb003fc1f40c005f028c0f206102f0168080020), (20,0x32e960025c0a302780f806e030017804801c00d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1387 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1387 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1387 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1387 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1387 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1387 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1387 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1387 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1387 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1387 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1387 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1387 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1387 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1387 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1387 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1387 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1387 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1387 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1387 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1387 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1387 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1387 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1387 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1387 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1387 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1387 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1387 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1387 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1387 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1387 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1387 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1387 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1387 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1387 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1387 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1387 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1387 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1387 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1387 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1387 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1387 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1387 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1387 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1387 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1387 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1387 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1387 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1387 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1387 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1387 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1387 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1387 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1387 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1387 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1387 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1387 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1387 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1387 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1387 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1387 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1387 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1387 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1387 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1387 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1387 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1387 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1387 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1387 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1387 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1387 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1387 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1387 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1387 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1387 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1387 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1387 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1387 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1387 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1387 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1387 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1387 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1387 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1387 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1387 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1387 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1387 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1387 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1387 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1387 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1387 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1387 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1387 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1387 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1387 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1387 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1387 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1387 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1387 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1387 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1387 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1387 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1387 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1387 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1387 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1387 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1387 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1387 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1387 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1387 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1387 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1387 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1387 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1387 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1387 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1387 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1387 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1387 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1387 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1387 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1387 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1387 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1387 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1387 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1387 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1387 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1387 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1387 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1387 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1387 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1387 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1387 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1387 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1387 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1387 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1387 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1387 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1387 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1387 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1387 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1387 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1387 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1387 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1387 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1387 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1387 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1387 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1387 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1387 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1387 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 11, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1387 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9547) : outRef i%2≠0 → outRef i/2<1387 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
  · by_cases he0_37 : i<2368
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
        · by_cases he27_32 : i<2048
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
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
    · by_cases he37_56 : i<3584
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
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
        · by_cases he46_51 : i<3264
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
      · by_cases he56_65 : i<4160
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
        · by_cases he65_70 : i<4480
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
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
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
  · by_cases he75_112 : i<7168
    · by_cases he75_93 : i<5952
      · by_cases he75_84 : i<5376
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
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
        · by_cases he84_88 : i<5632
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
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
              · by_cases he91_92 : i<5888
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
      · by_cases he93_102 : i<6528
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
        · by_cases he102_107 : i<6848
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
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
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
    · by_cases he112_131 : i<8384
      · by_cases he112_121 : i<7744
        · by_cases he112_116 : i<7424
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
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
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
        · by_cases he121_126 : i<8064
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
      · by_cases he131_140 : i<8960
        · by_cases he131_135 : i<8640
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
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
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
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9547 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9547 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9547 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9547 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9547 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9547 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9547 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9547 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9547 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9547 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9547 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9547 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9547 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9547 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9547 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9547 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9547 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9547 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9547 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9547 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9547 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 43, newAt (1344+i.val)<9547 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1387) : newAt i<9547 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
