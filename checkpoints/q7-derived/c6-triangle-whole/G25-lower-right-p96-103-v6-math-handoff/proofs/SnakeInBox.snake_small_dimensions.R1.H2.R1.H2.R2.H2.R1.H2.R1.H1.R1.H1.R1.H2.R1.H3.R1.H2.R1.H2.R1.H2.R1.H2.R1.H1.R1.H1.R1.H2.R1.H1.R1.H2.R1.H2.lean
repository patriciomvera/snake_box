import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x50c10f543e90f2440d29f43d138c43e528b8e3a3848c4899c3d7a3838da63111e04e1218345f13c985f017f85fd17810e8179901b17e231010c842d10a230f3df0f750aacf748c3818638b630c270029d8c2c414057c15e09f827d0d243390ccc33209d427109c022a088c1560548151 else 0x609e3a48e2237e8dba3175d956bf5d496bb5df16bd2bf8afd2c1d6445d9c97d25c49795d3d5d9189c61e57546211881640188800158f23a38c5840911044405aa83570d5955e556955809115530450113044555d0439554554a3978e3e3858dea36b8d0e32e8c4cc603184c634bb1434) else (if page < 3 then 0x7831ee36ea1ba66eb5b396cf9daa79d1a626985a65777ddd46ebdbb069a14eb53b14f05f814ee53c97e253d97e58fce3a88e3231b4ea13b38fc63a68dc23194aad2b24ad23e68e963898dfe36f8d1e3328c61111444912f44a982a44b16d2610d045411105060d8f413d295e33d215e2 else (if page < 4 then 0x5b9d6f75b8d6f46d3db4e6d361b986e21b769e21b469da1b286b21aa871d57155bd56e7c754c753654ce532152c54d552754dd52854ca0c154a953483115367bf1ef47bd5f058259ef683b1efb84d5efe824d371497d275805e08c803200b817205b8229bbc78ddead7861ee578b1e9c else 0x5e457825dc575a5c41652579145c4c0d1d244dd05536b8b0a27587d41d984430d6c24c867219f8a621a18b261a38b2e2c6858e2858a1e2d58a020f283c60fa899e2468336248828a0a182a223c8b0607481f222687ddf107c55ec47b3221b7b2a21a89e5e5b79661ed879db985a61687))) else (if page < 8 then (if page < 6 then 0x2a28a8029dca6828d0a2328389eb23908db23448c822ec8b122a088121c885e213883c204c6f21ba86e41b546d01afc6b81a906961a1c67819a05521530548150053514a852114604f4138c4d4130c49f121846d11594df86a154563b98e163658c763118a8628d85e614983a5fa57a6 else (if page < 7 then 0x586560857115bf56ed5b756bd5a54d1d3424ced3294c6924348d922b48310d643390ca430d0b942a509b4249076419500f401d0033ff4ff33fa0fdf3f50fbb3ec0f9f3b80edb3b60ed13b28ebe3ad8ead3a48e8439d4bd92f38bca2f10bb72ea4b9e2dd4b682d58b452cc4aab2a84a97 else 0x274c7d35d4d7501d8556155806ec5e017575cf0af22bdd03b2bd50374df496b3ccc95d4ba896a3cc8f2f4a1c76537e475b37d0df34b8d1e71d78df24788dea1d4065a0a0c27709b8189059415705400e6036e43162cd89661c986c619d7cf5f0d7bf5ee567959a965c58d562e58a9624)) else (if page < 9 then 0x32ed2d832f517245914f47e4ddc37745f837bbdf7f573e2d47e35f8c7e2df8a7a2627877be1d589821d376de1c187021bf73a2261650debd81ae16184ca01e791211e794601d839e0e67671dbb848ddb37dedf727d9df667699d286b259f1660d88d3e20f8a3e24e4360995665595564 else (if page < 10 then 0x5dd97755cc163800b044561fd83f572188b62314de86094785a5d3784a0242b90aa429909e4269096424908e4229086420907e41e907641c906e4159052412904640e903640890023f88fdc32c638c1a3313d9ba6a61cea7321ce72682229667e0a331b876f04f50e5879516f32fdcc6 else 0x76d99486e2d9001585b005a29b1062b902e181d13290b54cd617c00a0035dbd6c359b96a64011349000f004d5ea55e53eb4fa91d847811df3d75184460d18236ecde73798de560c182f49ed0da4054ee63334ccc332d3752fa8be91d3074b62757de5d3569e2ad88eb0b3981e609580a)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x6f85a316f81b2289aa1158a2a15f857175d6e25b8a7f0623e0c79f387cc5a1a68920bc63c1a1e85be17085c9b776e018f168bdf958779ff16c49fa063fd9018149a288662281637817237292c363d502f13a218b7881ce9316a1565a553c6731db086515ef081dd3f00f76028593242f else (if page < 13 then 0x84e94b88651dec8509b0c688e0e1838e0e06a3612a66c593b0678c5f0b6d17e2b809444e046032bba1575e5d4270f7004732f8cbc0c401ef07b12d54b7141c50783d645c517445d43e706c819982d42c4071c1c41c642ea068610968add9366820807739f3588f5af86bcddf9820615b else 0x7db51cc60717192adc8ec58e90173ba16a05cc937749f50dc572800839857ae582d13508e5f7815658f614418977e45e3c7669eb85c5deee5c791a968b4bbc8511f901be1e1a0bc106b42ad0f68842089532607537102a477201d17950e0a03c92cf0b09e2f49d1a2576e12db78741d0)) else (if page < 15 then 0x38340ea1bd989905b85bd172d7187ba44180f39f6f0b0d7db545580601696b83b95ee87a856b07dad2e504b5a2e21c1b0978e45382eecb8b5b60b62637438f3a841b901b81c81845eea0681f7d77c9f8f2abcbdb54218b925ed50a7cc95090cd17ac44c021200c02106f6185853bcf12 else (if page < 16 then 0x2e5481527b87fa436109d3b8812e7da98b87dd10d97e21caf31383cb0f6c2bd012cc5d31493890e2c37d3ce456606c01f07c9c2904acd7d5455dafe5ae456c7df96d96481afc45705837bcc0ec77ee1084a61cb938fcfa37e7860b5c8959c5675796070c3cf0b9c55f0b440f00a3416f else 0x31e4ca5326144e5ac8e49329972450cd5300dbdcc915fdcbb7fb19410da83752520c7a0c4c1ab01009330c382da782837e17d1daf5f654f8175017f2f088cf2a557b716ac58f178d0c10a3c19459dcd180a29dae4b3500d2e4cf9d7bf4ed349adbd96f5c76a88d9dbf07e5a3223bc470))) else (if page < 20 then (if page < 18 then 0x24118ad86ba1da6484e137c99744053d81a1894117092d3632f8144351114463851f94320c61b160a12b8554f040dadbe25a9c3015d0d9420b55ce42bcc44205d40eb073de027c7cf8e102090e78b943731ada1d50f9591046225a7dddf1e01b43cd3278c550dfd80437218560c75158 else (if page < 19 then 0x7de44165f6898032d03ef5b7d6dc7e494b978e96e00b4003f18600795101f7a68a944246a0ad84e3d74b5489b814511f1b4bed4354be552e6f783cc78c0dc00154115016d1177bacdbf46a9f6c4db062654511ea2ddd43118ad81d78c959b49b063e025a25c50bc08416345df49117f2 else 0x7db85c50e01f7c170d2f87dcd51916e92730b15f694db437a771c9a91d65f29548df187b3950c7e11bdd0d0550b78ede6b7aede6a7dc5df37a383775d297897e01f16184936b5d217455b7541d7c64cb8049c1260fd833d1705f75017df8e7a3094653156c677dc3825ab43881580371)) else (if page < 21 then 0x2219eed073079b4045423453db783421e0b52fd6db3bd5152507d41a7bb145a4a81ea86d09e9f7c5d3fc7c69de17e254c10e41dbc310d1186308f221d911161891e8d7e19f7676b5d9b0cb51770e383f853310773c1576a77e14e14b398054cccf3c541d2813128c4931b1bdf14204e7 else (if page < 22 then 0x61f4ea022615c54b9d146794117d458dea07e1dec66c8c50a6c3917c03cd2eb4be9e9e0d711557dc055d17b9441533c5ef4545c6744e5f6850354c450110df45146986dec6ff7e0914d4b19f8550e805d44fd2f382d83261c740614fed9a66c1d4c04cf54564bc8f0b452d6ba4bdc323 else 0x90f05ad)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f77f462f78bde2f78bde2f78bde2f78bdc4e050562f7179d3f38bdc50e8bde2f75dfe2f74cf62f70bf22f78bde2f78bdc5f545262f75e6ddea78fa2f739962f717c22f776d9e4a8bdc2c90a71cf079262f744c62f78bdc5ef76f1e405bd0600 else 0x4fc62f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f70b222f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7) else (if page < 3 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bdd9f88bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bdc3d98bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else (if page < 4 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f777022f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7))) else (if page < 8 then (if page < 6 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else (if page < 7 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7)) else (if page < 9 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else (if page < 10 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bdc35d8bde2f78bde2f7 else (if page < 13 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7)) else (if page < 15 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else (if page < 16 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7))) else (if page < 20 then (if page < 18 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else (if page < 19 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7)) else (if page < 21 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else (if page < 22 then 0x8bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f78bde2f7 else 0x8bde2f7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x10207f02080fff80fc06e02ffe03f01d80bff01d80dc05ffc08203f017ff02080fc06f0407e037017ff02080fc0770407e03b017c101f80ec06f3b09bcec25f3b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154dc25f37094cdc2233605b00f8070037019009802d3605b01d807c03801b80c804dc4082031008f101880a4023c4082031014c101880a4023c406202d008c101880b4023880b4052011e204101880bf101780a4023c406202f016e202f01680465e111de03f017803ff01780ac01f780ac04e00f968447f01d80bc057ac05e02d015de02d015802fb01780b405729088ee02f013801f701780a404f1d088db01d80740376c03a01b005c642233c05e011007cf008803c00f7804401e0079e011007802ef008803c0173405a01d006cd016804401b3403a011006da01d0088036d00e80340173402200d005da011006802e480a4022009a4032011004c900c802400f48044012007c8044012007,0xb3d0b0e0ae00ab20a850a570a2909fb09cd099f0971095b0945092f08cb08670851083b082507c1075d072f070106d306a506770649061c05ee05c1059305660550052204f504c804b204850457042a03fd03e703ba038d03770349031b030502d702a9027c024e022101f301c50197016a013d010f00e200b400870059002c0000) else (0x3c81c40d2067b08506c212fb084b6c2129b08446040c205d02cff030817c09ffc0c205f02be102f815c09ffc0c205f02de102f816c09f840ba04d00edd02d813403b840ba05b00ee102e816c09b020790308167c81840b2019c20590248067081640ae019f206102c815f081640ae049e2061028804708144092011e206102881278814409a011c20510268047881840a204dc205102780468813c09a011e205102781369e141a784469c0ce03701780a004f025003b3c0de04f007e7817c09e00fcf037814409fb409a045006dd026811401bb40ba04d022dd028813408bb409a04b022d90248114013a40b2049022e2819408a005c502a811400b8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407803801800830410204101ce0820408203f,0xafe0ad00aba0aa40a8e0a780a620a330a0509d709a9097b094d091f08f108c3089508660838080a07dc07ae07800752072406f606c8069a066c063e061005e205cc05b60552052304f404c504970469043b040d03df03b103830354032502f602c702980269023a0224020e01f801e201cc01b601a0018a012600c2005e002f0000)) else (if page < 3 then (0x50827c13a099c105f828413f7e09f04b823e7c136097047df828413e08fdd04e825411bba0a104e82377413a09b04aed827c13a09bd904c82541134209904a822764132097044eb82dc13e097d704f826412f7e0af04f823f3c15e09f047e482a4132089810388184083020790308106040f2071020c081e40e20618103f81840830207f0388106040fe071030c081fc0f20418103f81e40c37f0b8dfc2837f097dfc223fc0f605b01dff03d81ac077790b8de428379094de4223fc0ee05701bff03b819c06ffc0f207701bdc42c3710a0dc425f71096dc42537108edc423371088ef033813c05fbc0d604f017ff03881bc05fc40de067017ff03881bc0cfc40de06b017f103781ac09ffc0e206f035f1036813405bb40d604d016f103681ac05b0207903881a7881a4092029f207103480a7c81c40d2049f206903380a7c81a40ce049,0xa1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555053f0529051304fd04cf04a1048b0475045f0449041b03ed03bf03a90393037d03670351033b0325030f02e102b302850257022901fb01cd019f01710143011500e600b8008a005c002e0000) else (if page < 4 then (0x1de0cf047813fbc1be0cf027e7831c11e04fef067832c09fda0cd06282377419a0c5046e8833418a08ded068833418bba0d10668317b419a0cb062f4832418a089e906c832418ba20c90628227a41a20c9062f4832418e0c5d1064831c18bae0cf064831f5419a0c5022ea832418a045cd064831408b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105e02e01600a00204041820a1020c041820b1020e082c4142041808304172041c105c8284083820b90588106020c105c82c70417e0a1020e082fc16204180830417e0b1c105f82e4083fe0bf05b827efc16e0af04fdf82ec15e09fff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760affa05f02f01760b205500eaf81700b7059029812c036f605f02e016e0b205300dbc41820b1054f883041620aff105882bc153820b105782a7c41620af056e082c415e0adc105f82c415fde0b1057823f841820a104cf0830414209dc10508274133c20c1050827f0414209f04ce0828413e09d,0xd010cd20ca30c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b30984095508fe08a8085107fa07a307730743071406e406b506860656062705f805c80599056a053b050c04dd04ae047f0450042103f203c30394033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3740bbb605bd902ceb815f440a39a04dc9024df80fee407362031af017d680b68c0473a01d9b00dcb805e5402b1e00f8d006c48026020fd0708306020fd0788306020fd0788386020fd07c8306020fd07c83c6020ff07e8306020ff07e83c7fc1f60f7077fe83ec1ba0bdfd07d83b41bbfa0fb07a8376020fd07d83d7fc1fa0fb06dff83dc1ae0b7f907b835c16ffe0f907b82dffc1f20f706bf883bc1d20d1f107783b4163e20ef0768347fc1de0cf057f883bc19e0afff07883bc15ffe0f1077833e020fd07883b7f41da0cd056fe83c41da0adfd07883b419bf20f10748327fc1be0cf04fff83841be09ffd06e833413bfa0e106e8277f41c20dd066fe83741b609dfd06e836c19bfa0e106e836fe41b20c904cec835c192099e106c835c193e20d10678327b81bc0d0067832818c08eee06f034019e0ca063013b781a00cf065031811c04e,0xa360a210a0c09f709e209cd09b809a3098e09790964094f093a0925091008fb08e608d108bc08a7089208620832080207d207a207720742071306e406b506860656062705f805c9059a056b053c050d04de04af04800451042203f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000)))) else (if page < 8 then (if page < 6 then (0xe005182700c001cce051827009c01ccc051827009801cc8051827009001cae051827005c01cac051827005801ca8051827005001ca304f027003c01cfe05182600fc018f805182600f0018f005182600e0018e005182600c0018ce051826009c018cc0518260098018c80518260090018ba0518260074018b6051826006c018ae051826005c018ac0518260058018a80518260050018a304f026003c018fe05181f8027e00a3038004f80146060009e6028c098013c80518120027740a301d004ed8146036009d6028c058013a805180a00274609e00f004e8c13801c009d18260030013fe05182400fc010f805182400f0010a304801cc021e00a304801c0021c00a304801800219c0a30480138021980a30480130021900a30480120021740a304800e80215c0a304800b8021580a304800b0021500a304800a00214609e04800780214609c04800700214609804800600214609000980433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebde06fed036f481a7840c3be05f,0xc380bfc0bc00b840b480b0c0ad00a940a580a1c09e009a40968092c08f008b40878083c080007c40788074c071d06ee06bf069006610632060305d405a505760547051804dc04a00471043503f903bd03810345030902cd02910255021901dd01a101720129011300fd00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0x70033014606002667033014604e0267f032014607e0247c032014607802464028c0e6048f0064028c0e0048e0064028c0c0048ce064028c09c048fe05d028c0fc03af805d028c0f003af005d028c0e003ace05d028c09c03ac805d028c09003afe05b028c0fc036f005b028c0e0036e005b028c0c0036c805b028c090036fe057028c0fc02ef8057028c0f002eae05181cc05de00ae05181c005dc00ae051818005d9c0ae051813805d980ae051813005d900ae051812005d740ae05180e805d6c0ae05180d805dfc0ac05181f8059f00ac05181e0059580a303980b3c01580a303800b3801580a303000b3381580a302700b3301580a302600b3201580a302400b2e81580a301d00b2d81580a301b00b2b81580a301700b3f81500a303f00a3e01500a303c00a2a01460730147802a01460700147002a01460600146702a014604e0146602a014604c0146402a01460480145d02a014603a0145b02a01460360145702a014602e0147f028c13c07e00f7c028c13c07800f5182780e601ef005182780e001ee005182780c001ece051827809c01ecc051827809801eba051827807401eb6051827806c01eae051827805c01eac051827805801ea8051827805001efe05182700fc01cf805182700f001cf005182700e001c,0xebf0e830e470e0b0dcf0da00d640d280cec0cb00c740c380bfc0bc00b840b480b0c0ad00a940a580a2909ed09b10975093908fd08c108850849080d07de07a20766072a06ee06b20676063a05fe05c205860557051b04df04a30467042b03ef03b30377033b02ff02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x2e816c037dc0ae017ee05f02bf702c815ea811402b740aa045b2055022f3009f302df302bf302afa02d00ec101e8076080f405be80ec03be80ec05b0407a03bf203900cf901c80a790148067c81040730407201982039014f2037014c101c80dfa8057a8096500afa025e404be80e7a80cf300ae6025ec06e033b4052025e806402b5009d600f005d600d005f80340171c04e0079c01e0079c012007f004801e2803400b14012005dd86d9fe07c028c0fc078fe05181f80e7fc0f005181f80e1f00f005181e00e1e00a303981c3f81c00a303f0183e01c00a303c0183801460730307803801460700307f033814607e0277803381460700277003381460600277f033014607e0267c033014607802666028c0e604cf0066028c0e004c,0x8e208c108a0087f085e083d081c07fb07e707d307bf07ab078b076a07490729070906e806c706a60686066506440623060305e205ce05ba05a705940581056e055a05470534051404f404d504c304a30483046504440424040403e603c503a4038c0350032102e502a9027a023e020201d30197015b011f00e300a7006b003c0000))) else (if page < 9 then (0x5800c205e02e01600a0020bc01e40ec07403881600716003c81c40c205e02c01400417004001c40d806802800c2e008003881b80d804f02680c3e01820a303c0107a01c5c147bc0be050027c134096d605b028c130097f107083501a20c5051f0837c1a80a304fea83141780b8051f1409a049fd07c83d7cc147d60a3e7051f2828f741b609bdf06e836fdc1ae097f706b831fdc1b20d7d906b831f5418a095f506a8317741aa0c5d906a8317c81b40d606a024b6c1afc80d4066032018a084fd05e8277f417a0adfd06082f7f417a0bbf905c82a6e4152099f906082e704172099c105c82a7e41720b7c105c82dfd01780b80590290129ea095f505cdc8256cc147560a3a7051d2828e74132095a3049d1822e8c10f46085ea073d604b015ef03580af681ac0579c08e027de069033f503281176819408ba40ca045,0x9df0988093108cd0876081207d607b10768072c06e306a7066b06480626061105fc05e705d205b0058e056c054a0528050604e404c204a0047e0442042d03e403c203a0037e035c033a031802f602d402b20290026e0225021001fb01e601d101bc01a701920170015b01460131011c010800e700c600a500840063004200210000) else (if page < 10 then (0x70236c83680b5bb0d860da02d6d835783500a9ac0d0e0cc026580049022810c084009002800c004b005550490240024010eac74107801c3ab1cb41d406ad1065d0640123b51d041e4072eae0f203971419c040e28338181c502701038a0c0027710075c401b6b0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bfcea261cc224dcc024cc5c21ac5a219c341fcc321fbff03d1fd879fd20df750194df82d5be85a76902300193ac200080b50118088006002280071030810407c03c0148083981ac0c8063821ba819c0cc065822bf41e40e106e8358125fe0f206f835013e092ff079037c1a80cf0494e80f403e01e00ec05401afe07803bc1d40e606767027812008f045021a000f107603a01a00afa0030010004101f00c00416104001e40ec058010006402d4603301580900470035c0100071036018409e030017f1419a0c9b801e40e206e03401840a0030b002000c205e02e0140041e40df06a033c13e092,0xb970b650b330b010acf0a5c0a1009de09ac097a09480923090008dd08ba08970881086b0853083b0823080b07f307db07c307ab0793077b0763074b0733071b070306eb06d306bb06a3068b0674065d0646062f0618060105dd05b8057a051604da049e0455040c03c3036c032302da0290023901d5018b0127010400a000490000) else (0xe4066032018a095f107203501a20cf0628213b817c0af055029811d9809c04802341140848c018409203800c8050023b80bc050027413408cee06f033c19a0c6047013af01600ad0550290119dac2020c103e01e2e008003881b809e04d01800b6e008003881b80d604d0180047ab1c5c1d40e603881bc05fbb0d5fe20c105f02f01700a002074108083c818207e03901c3901c40d4069014808802400a0030013901c40da066016808802400a00300136017009f04e826412dfa0cd056828c119cc0ce064031c10dd40da066032c115c80d4066032008802400a00300128e07203501980c8022e405a02b015004401200500180090d01100480140060024341fb8328095fc0f3c18c046f4074e0bc01e79c3a505e00f3a41bc82e016403801974c37d05900cba41bd82c8065be0d441600aa01800ab7c1a982c0061bd0d44160030de069e0b00186a4327053029004c024d486520a40126a032705200934e19282900492688ba0e803449822d83a00d18d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051940bfc140020c985fa0a00106482fb05000832f18d417403aba45a904f007ae8169c13c01ebf85aa09400a5f82d304a00527513041e8074e046ed07001836c1b0c1ac056d60687067013ad415fc13801cb5057f04c0062d4047023001c00ce8071507503980d4066e58717073019b8b1bb41c8064,0xff00fb40f5e0f150ecc0e750e2c0dd60d8d0d4e0cea0c860c2d0c150bbf0b660aea0a6e0a2509e909ad0971090208b8084907ff07cd079c076b073a06ef06be068d0642061105e005af05640533050204d1049f046d043b040903d703a503740343031202e002ae027c024b021a01e801b601840152012000ee00b0006400320000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0xf005882b81580a80487402e01520a60520223001620ae05602a0121d80dc068033419408c8003e41ec0f40740362000f907b03d01b00b88003fc1f40f6077037a000fd07d03d01d80bc8003f41f40f406e02f2f008003c81d80d0058be05802bc1540a60477702c015e0aa053023bb817c0b005782a814d0007883b81d80e80684b00d803001680a80190007083781b80d80504001c20dc06c0340141b00a004c8258128088d805c02801320960444001e20ee076034016190098048022410c084d805c02801320940444001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ede05f028013e09a0476402a01200890430212e01600a90530290111d00b805802a414c0a4f807803a41cc0e40647803a41cc0e406402a3b01780ad0550290119d80bc05802b41540a4ac04e024011a08a0426602b012008d0450213c01da0ea0720330159b00c104e8264111fa0fa07c83701830007e83e81d80dced610007d03d81dc0de03f4b807c03701800bc054011003cb009a03c01800b4054024e282dc06f5f812408a0430212e007103581a00a004f01800b6d81200360087e83e81e20dc0668306000c105f02c013a099ff07903841be0d40495000fe06102080f00700300178082000fd07d03d019a0c505e7141620a102771417603bf2070837c1a809f0497a837014009d0467e83d41980c80628213c419e0be05782a814c09f8003f41e80f106e02b7801740ac030010407b2e01f00dc06002f01500a401d0007883b81d80d0054f140ca04de046b1,0x11f011a7115e111510cc108210380fee0fa40f5a0f100ec70e7e0e350deb0da10d570d0d0cc40c7b0c310be80b9f0b550b0b0ac10a780a2f09e6099d0954090b08c20879083007e7079e0755071906dd06a0064705e3058c0569052a04c60497044e040403bb034a02f302c302a00257021b01d2017c013200e90085003b00180000) else (if page < 13 then (0x1fe0fd07703781820bb80030417609f04c8103f41f20e806c0307c81be0dd06a025ffc1fa0f906682efb01780ad05182330413a09904b0223f81ee0e606b02dbf81f00f707302dbe01ee0e606b02db6817409c04d822bf81f60ea06d02eb5816c09e04b821b5013809804a8213000a004101f00f007003001000440180088003f81e80dc05e02080f80780380180083081780b805802480c00520200088032000f107703a01a00c005702a0120030b002000e206102f013404001db002000c205e0278124040019bf01fc0ec06e02d813c07c03ba001fc0c204101e00dc06001196013407602f01680a403b0007e83d01e20dc06682f2fc08003f81e80ec06e02f5f810007f03d01d80dc03e9701b807c030017809801d0c02600b003800d0050012c008003081780b005001058010006102e01600a00209600f006002d01500900192803400e006002901200225003801800a404c0240045e010007903a01a00b0038bc02000f207603a01a00717e04001fc0ec06e02f00fafc08003f81e80dc05e01f4b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e880140060020008803801110018008002200e0060022000fd07883b819e0cd0584400a0030010004401c00c8c016007002000c80500111801c008003201600a00223805c01e008003a01a00a4700b803c010007402800c88014006002000880300110007c83d81e80c905c6c030416e09f04c8223701780a004e82681299c0ae048023c114086f007783a81cc0ce0577b03781b00d7063025a000e106f03701a00a08003841bc0dc06c0343701780a004e8250119780a004e826812808cf806002e416c0a804c7f03bc1d40e606702ba000fd07a03b01b80bc,0x1495144c140213c6138a134e131212d6129a125e122211e611aa116e113210a8101e0fa20f240ec00e5c0df80d940d3d0ce60c8f0c380be10b8a0b330adc0a850a2e09d70980092908d2087b082407cd0776071f06c80671061a05c3056c051504be0467041003b9036f032602dd0294024b020201b8016e012500dc0093004a0000) else (0x7c03c01700b0054828eb81500a304801c4063ab838a065dd805a02b0152c08270039604130018d5c0cc0265f805600b2fc02a0051ab819c04ed840d402a65c05d00eb1a02d806d8d015c02ed0c0c8024490240114086042004802000a0030012fd02b015002c01471607203800c8060d600ce0660138099d58e2e0a303f81bc05f7e01500a30480064013fc0f005f02c015e0a3b000a30480042aa022810c084f906c828c120060024004357828c0e7c0c147f20da06c828c133fa0f905d82e01460948003f41e80db05d8277811abc0b405602a7e836c17c0bb051827f811abc1ae05a02a5702b014609002080c7e01900b8054828c111e00a805182780f206900f4001fa0f4070836c177d00dda0a3dd8013f4060828c13a0998e00f004001d00d00640195c0a302080fc07202ed600ce057013805d7e04001fc0ec05e02780dc05f0007e83841bc0d80678336000f1076034019e0b0057c001820be0580280081fe0fd07883b81d00d0056ca00e206701b80c0052024a080ec06002d0100074017c506082dc1640af053025a30079030810403a0190044001c20de068032418209997013c07c03001780a804d2c01e00c005a02a0088016f008003c81d80e804901c440092030010004401c00c8003841a00c5051827c133fc0f805f02e016e0a301b6c030414009904b0223f41f20f106c032412b7804001e40e606801c6c03241820a904e8266300580208074032008,0x108f10460ffd0fd80fa60f810f5c0f370f120eed0ec80ea30e7e0e590e340e0f0d920d530d140cd50c890c3d0bf40bc20b900b3a0b150afd0ac10a780a2e09ef09a60967091e08d5087f0835081007f807bc0765071c06dd0679062205cb0581052b04d4047d042603cf0378032102ca0273021c01c5016f012600dd0093004a0000))) else (if page < 15 then (0x4b809e03e01d80c005e02d0134400a0030010004401c005e046af009f0235781ce2005002780c0052020008801e5011007702f815e0aa034014009203001480800236004001fc0c20570248080023ac40b405602a78833c1820af051827eb814604f008803f76058029c08003701840b8054028013c09a045010003be41e20c1054828e000c205e02e01400600200088038019c00cc064028c0c1dc0c1057828c11c041d5e0fe05181c40de064eac7172c004b814607f02780f806002f014804801c004e046af03f817c0a804fcc06402a0146028f106782c015e0a304fff83c41c20cf051827c13bc08d5e06102f815009fe20cf05f02bc1520a3a8051827808203f01cd8005180ac02400d0037882e01520a30447f02f81700a304f81f806c018f1056828c13a08cf106482a4146099a304801940214609e032807a8c13c04c024007bab1c5c146071037813ffc17c0a304f01e006c01ee820fe05181fbab1bb4b0012e057028c0e206e01d80dc06002f009003aa014604c02400a2c0044014605002780c00400120088022c0028c09e012008803c009abc2300a302d00e004001900a0023c015c0a302080c4023fe0cf057828c13f1002780c00400110060023d817c0b805b828fd01780b80518270131c4051fc03c01c00a304e0204039f00f0070028c13c08100f7c03c01c00a30408107a083e0146078e046af03c81680b2019fe07c0380146081020fe83841bc0d80680283f81e00e00518204083ab81fa0a300e804401bc00a303f81c40de06403074038a828c0e206f017fc828c03201100500268c13801c00500180096001460190090044014009f806402e01520a304c0243ab1c5c14607f03881bff81e00a30408184083580a304800c405e029,0x13ff139b1344131f12fa129611f1118d115b111210d610220fe60f690f2d0ee40e980de40d980d5c0d130cbd0c710c280bdf0b930b570af40ab80a7c0a4d0a1e09e209960940090e085a081e079e074506d20689064d05f605ba0571055b050504af0466043403e8039f0356030d02c1026b021f01d6018d013400de009200490000) else (if page < 16 then (0x169c19009e024007aaa827813001e00c5d204f027003c01cba409c04c00700315541fc0ae03f00baaa833015c04c01755507f02a00fc028b000a300d803400dfa0f105682a4147aa0c105e028c0f1fa0f105802b4147aa0ae05180bb841a80d1067828fc81c80d606a032018a0bc050027c13a0940497903881b00c205002080f80780290106002000dc04101f00c005e026010003a000e206e036014007c030017809801d4007803001000740340140088038019c80d406401b80bc04e0120050013c81c409e04902080f807802f0105d02000f404101d80dc06002a0105f810007f03b01b80d603e01dcb80dc04101f00bc05401100744009e04901800a40400110075c01000710370140092041014c001840b004d01e007402801188014005a02000880380112803c81240600290120022000e106f036019a0c50504b0076030016809002200bbc02000fe07903a01a006ff20f207083501a00cd060827c124060b802000e206e036012408a030dc060827413208cdd807f02f815009f3c09204501c00c005a0290100074032011ff07c830416e0a3eac71707503980e206f027ee03301780ac05002741280900426e02f014009d04c8232e007103701b00d004f02480c22004f02480c005e02000c8046000e106082f01700b0057827e30038010006402c011002c001f20f607a03801be0d405c0263f41f20e807083241717e03f81e80dc05702780f806f0007c83c81c20d006682e01400990496362e882b8150037013e3406082c405c02ccd05e02c015a0aa0525c010007f03881b009e030008f0235781fc0c205f02a6b032e8714098048d5c1c50260122fc08003f81cc0dc05e8c00e00400190098023811abc22208003701840bc054028013c09a045010003a3806102680f004001d00a00323005802480e004001900a0046c013c060029010006402801100644009e04501800b4040011002c400a004f01800b4040011005c4009e0490180080022007,0x1679163a15fb15bc157d153e14ff14c014811445140913cd139e136212cb124f11d2115510d9106a0ffb0f8b0f270ec30e5f0dfb0d980d410cea0c930c3c0be50b680b040ac80a890a0009c4096b08fb08b2084e07ea0786072f06be0675061105930547050804bf045b040f03d0039e0354030a025601f2018e011f00bb00570000) else (0x2fe08003881b80c205e0248114060020b002000c20550280114041c08d5e17e0b002000fe06e03081500a004902280f80418d016c0ae02080ff7601840be054027e3405b02b8150027e046af0b002000fe06102c014008a020dd807f030817c0a98d816c0ae03f810407fb60c105f02f01760b205501062007102480c0040019008803a000f207083601a80cf0648280125c409a03c01680a4040019008c001e40e106a033c1920c104c824a000f907a03c01b00c806282e01510007c83c01c80cc06403141700a80424801b80a003e01b80bc05202000c804401d2006e02800f807602f016808003a011007702357858010006102f014009a02000cd0410007103701840bc04d02280c00410007103701b00a003c01800b404800c9001c00b4052026010007402200e004580049022810c08400d803c012004a804001e409203001480900400198002080ec07002f016809004000ce204901b80b40520200088033e419a0bc051828013e09d04cc4009e04902080a40400110075c010007903881b00c2029008c001fa0f407603581760a304afc83841bc0cd0628304132060fd06683041780ad04e81f008328038812407002901200465003701800a4048019003d5507903c013c092038007ae915541e009804901c0031748aaa0f004e02480e001caaa0f207803801240700304b00d8030016809003a0119400dc05e02d01480640232c036013407802d01480471b15541e00ae04901c005d2c01e00bc05a024008802e2002f016808002200b0046b02aa83f819c09203f013aaa83f819009203f01200451c01d808003a019008802e000f9074036816e0a304ade00f20740388184092038aaa0fe05602480fc02caaa0c804f024809001eaaa0ae056024805c02cf906b833c1920b704fdfa2d383c01500700145f02dc14609f04c80dbc41820a90518260121f20b0054828c1300908c016008201d00c805bfc1e20ec074038419f920c506082741320969400dc05e02d0148023e41920a905302901111c02e010403a01a00cdd204c0240030010,0x1782170416ad15f915ba157b153c14bc147d143113ce136a12f91297122611b5113710ad10230fa30f250ea80e2b0db80d480cd80c760c130baf0b4b0ae70a840a2109ca0973091a08c10868080f07b80761070a06b1065a060305aa055104fa04a3044c040003b40368031f02d3028a024101f801ae0165011c00d20089003f0000)))) else (if page < 20 then (if page < 18 then (0x4600c2049014808003a019ed60ec06e03040f80788003e41ec0f407403801ac0c8062eb032e87141980c8e283541780ac05002741280900424d816c07601f00ec0700370134001c20de06e032418a0a0d5c1c502aeae0e285380dc05e028013c02200e006802400fac0cba1c5032eb032e87140a204f008eb032e871400b7e01920c505c02c01460980490240108009fa05f02ec15409a01d5d007f83c81be0d4049007ae816c0ae02080ff781740b6057010407f9781740b6057010407f3605b01fc0f203e01d80e006e026c906282e01600a905302930010007f03b01b80bc04101f00f0070020b002000f206102f012408201180030817809e04901800bc040019008ff03ec1de0da05d4001fa0f4078834419a0c505e4b00a204d02280f006002d014c400e2050014808003201100778030417e0b105602a0121ac0cba1c5030814409f1c02e008003a01a0066b032e87140ab0007e83b01c80cc0640314178084880140082030014806402200c8003f41f20ec07403501920c104950010006102080f807003000ef14180051007c600b00380100064028007f007003001680a804001900b004400b8005802080f806001d00c8023e01c00d90640263fc1fa0c105f02e01600a0cb80ba05702b0057c5cd5e14e067028c0dc05e028013c09200ef204902080c005202400e80670416e0a304f82671a02b814609f04c810407f7104001e40d005802080f8060020f807003501900c1050027c13209404463408003041780b0057028008203fce0518138098048d5c1c5002eb032e87141ab9e0be05802bc1470007083741ae0cc06082f81700b0050580049022810c084017804802200f00258029c0ce04001b80c205e027812408a020007702357858029c0ce04001b80c2054027812408a0208003881b80a004d02080f807003001680822007102680bc05a020008803bc81c80ce057028c0e206f0324a00de06701c00c0052024e8071507802b814607f03801be5806c01e00c005a0290065c0100071032814008a030,0x173316dc1690161f15e0156f150b14b4148f13f513c31377134512b8126f121611da1191114510d4107e0ff40f900f130ed70e730e0f0dab0d550d090cbf0c8d0c1c0bb80b470ae30ab30a5c09e1097e094208ec08ad082007be0782072906b8063b05c8058c0567053504f9047b03fb036302bc023201ce016b011400ae00570000) else (if page < 19 then (0x1fe0cf06082c015e0a3ff060828c080011007ff83c419e0cc064028c0c1c00c805181e40b2019b002000c205c02c013c041978ba20ba05b02b81580a803400dc06002f0077802b814606f027d7028c0fe06f027f14051c001c20c8060828c13204080038419e0cd060828c133c541fc0f005181bc09f6002200a3028013c06002d010004802200c8802b01500a304e014008002d0100044010004ae05602a0146031008d7028c12004f017804801e004fe05d02b814604101fff83c41820af051eb83241700a004f8264111fc0ba05b028c08203ff106082f01580a3050027c120041018df807003381900ac054028c13009004001e406002000eff02d814604101f80ef2e836c146056f406082f01460a104f8270083bc0d606082f816c0a304f826811d9702820ba05702b014607a037010407c03c0184001fe0f907083501a00a30505d1078830414604101cdb02c014609e048010407fe20c105b028c082039db06082f81760a3020df02c015e0a304f0242d815c0ac051820008203c01800b00520200074001e20e106a028c13e099d5c1c509402d809803001780a40496002200a3028012406002d010004802200e0025181a80cc005c005702000e406e032010407c03701800bc05a01200700132e828c0de04f017ff835c17c0b7051827e5007903380e006002f0148093c01580a30480104063f00f006082bc1520a3fa06082f81760a301d6ae0e2814409e011c1057828c14208e020ff03781460a0047013009004101f80e806dfc0f006f028c14008e038010407e01ec680a304f82640fe04101ff0028c0e2051008e5d05181a80cdfe0e106803341820a305002675414604c02463405f028c13e09901b740097028c09e03e01800bc052012b0012e05181b809e03e01800bc0540120026ae0e28357c01820ae05181c008203fb0014105180f007003001780b405201200880120008203c01b80bc05a02900c8046000e206c034013407803001680a4023fc0f805f02e014607e01b6af05181a80cc064,0x171516cc1683162d15e4158d14f314b7147b1463140c13b5136912dc124411fb1198114f111310bd10740ff70f430efa0ec80e650df50d5b0cf70cab0c550c0c0bc30b7a0ae30a8c0a19097f095008920853080a07a6075d071406cb068c064305b9053c04e304a70475041203e30397032402970272021c018201120095003f0000) else (0x3241820b0054828e820fe06402d814608003c81a00c205e026010407c03b01000462006102680c005a020008803a000fe07c83c41780ba05c02d81474007802a014608002080f80780380100046d81500a302080e6000fa07a03c01780ac051e082e415e0a304f0240083c00a304001c40dc04101f00c005a02901000475c1820be05c02dc15e0a301b65d088028c0c2030010004401c00cc105682a4147fe0c105d828c07510030813406002000e804401d7c0b805b828c12d3a05b02b81580a303d00f807803b00d5a82bf83601820a004b007402b0007083781aa0c50507083041760a305082780830007083781a00c90518282000ff07c03b81c20de06802ec14609efe07c03c0146081020c001f00f1077035019e0c8051c001fe0f1067832415a0a304f02435703c414604d00880377683e01c00a30408106000ff07c83681a80a304cff82f01760a304d4001fe0fd07a036c17809dbe05e02ec14609a8003e41920a9051c001f20f106782f015a0a805182741310007a03c41780ad05182722005002080b404001d008803b2e8358146056f0066028c1380700308177f81f20f106682f01740a3ff07083001460a0f006782f81460410188047fc17c0bc05d828c075bb038a05a02b7c028c0f005a02b65d05181fc0de04fcba17e05182000fe079037017807d0007083781b20c905182832e85801f00a304001840bc04f010580070028c0c000a0036602a0146028005001b2e974425c0c105c028c0dc03e01d80c005e00eb500c105d028c13c099016804401b4003f81c408203e01e00e0040011f106082b4147abcb0012e05181b80c803e01d80c005e0120070013f0147820be05d828c13c09cdd816004001840bc0540280134040019f907083041460a00207f038014605f027fc03c01b20c1054828c131e00ba056028c13809003801b80a003e017808002200ef005182400a204ff005d02d815c0ac051827012006e02780f806c020008803a000c205e02480e0032014008c401900a805181c40a0030010006402200e,0x17521716164a15e6157514ea14ae14571401136a130712941265122911c51189110b10a5105b10050fae0f300ee70e830e120dc60d7a0d230ce70c900c540c170b990b420ade0aac0a560a0009c4096e092508f308b70878080507ae073b06ef06a6060c0599052804f90452043d03f40374032b02ef029901e801ac00ee008b0000))) else (if page < 21 then (0x5d02b814609802080fc031fe0bc05d828c13f1803c818404001900b00226c0cc05d02d815c0a80518130082016fe07c03801580a304080b3801980ba05b02b81580a805181b80c003e9703e015c0a805181e009e03e0186f03581a80a3050027c13a098047518087f41b60a004f8274133ba0c105c02bc1460a004f8103f819e0c1051827c0fe06f027ee026811407c03b01b80bc05a029ba212e06f037419e0c105f02e81700a3050027c12a06e01f00c2fc10007c83501780b805182000fe06e02f00fb2e85f814607f03c81b80c205e01f7f03e01820b7051827f1a02d815c07f01fe350bf02f014608003f81b80bc03f01bc001fe0fa06e030417c0a30500277b41820b10518237041760a304f8277841b80d406783041460a0ba051827008203de106c035019e0a30506d0364146097e106f833c147fe0fd06082e014009f0206ae09703041700b6057028c0e406e01f00c002400e8003f81b40d705c028c14009f04e826412d4601feac71705181bc09e02ffe078038014608103cdc010007903881b80a0030014f0028c1380980300057f815c0a3037813c05fc00cc051814409e0118003d01e00e006a03301780ac0518272000ff07c03c41a80cf064028e000f406682b41470007f03e41e20c905c02d8146095f9060828c129974b0012e051813c07c03701800bc02400e006e5d0b8028c10007903881b80a0030cba580097028c0dc04f01f00c005e029009003b2e828c10007f03881b80bc05001f00c005e00eff07e830416e0a00207f830415c0a301d00bb2e85c014608003881b80a004f01800b4053c00c805182600f206102cfd837419a0bc05c028c131d00c105181840b2049020de01e00a805182000f20740308124071fc0ae05181c40de064ff070030414606001d64830414609c03881a4082029f007003041580a8051820408397427413605d02d814606f01f00f007603801bc001840bc04d022810407c03001680a40416009602000c205e026811407803001680a4041abccba0fe0648304146071030817808203e0180083c41920c1054828c121c00cd060828c1200810208043041500a30480104062010,0x188b183517f917a2172416ce164415d31563154e150514a2143f13d01302126a11f711ae116f10ef107e104210060fb00f740f2b0efc0ecd0e770dd00d450d300ce40c9b0c370bee0ba50b5c0ade0a7a0a3d09cc099d0903089007f6075c071306ca063d05e70591053b04bd0474042b03c8036502cb024101a9010200b900560000) else (if page < 22 then (0x10007f03e41e20e106482d8146070fe07c83c416c0a805182040e004802080a3f81c00a304c0204082018fe07c83c41800a304f8264102048fe07c83c414608102401040734007f030014608101f00f00610007c83d01e20c905c0267c01800a304080c30014608102480c2000e1060028c13e09d8003fc1ea0f106783201470007e83d01e20cd04efe83b01b60d00678334119fc0f805182040820108003e41e20e1067833414608cc005181c4061100518140060011002ff02f814609f03f0104073fc0f805f028c082039be05e02ec14609f04edd12c004401900a302800c002401100765d0b803e01460710370140082030ff07c83241520a3d5c110060028c0a003001480480234609e04001c40dc04f01800a40238d01f20bc057028c08203fc00518103ab19742e00a304001c40dc05001800a40239742fc17005182000fe07103701780a003e0185182472e02e815c0ac054028c0dc03e01b80c3fc1f20f0070035019a0c806082a01479741f00a303f81b80c205e02780fbf81820be05b82c41460a00206af0bf05e014608003f81e40dc067027810407d9702820ba056028c0dc04f01f00f006002fc6814007f830014609f02080f80780309d02e807c03c01d80a8027bc0da06a028c14009f04e026411d1807c03801900a301c006402c014ff07c83c41bc0d406782f81479741800a303f81e408203e01865d060028c0fe07902080f8078038ff07c03c41a80cf064028eb814609e02080ff57960025c0a3037019007c03001780b402400e0025001f20f107403801a80c005702b014609f02080f0070030f80518260082039ff07e83c41d00d006782c3e01e00cc0518270130070030814008200cb804d01d80bc05a02901000740292e05b02b81580a304c01b80c803e018006001c004ac051827008203dfb06d82f816c0a004f826011c0868003f41d80dc05e028013a08cf806082dc1460a004f8103e01c00ba05182040e203af005d02d815c0a303800fea014609802080e68c0fe06102f013408203e01680a72e83f81920c105181fc0e206102a010407c030cba16007c028c10006102a013f041500a304f81040739c0ba05702b01500a3040013807000c,0x19091898180e17b8174816e51681162a15ee15b21568151114c71471142813c41395134b12f512ac126311e31170113410c110510ff80fd60f490eaf0e9a0e1a0d9d0d2a0cc70c2d0ba00b200ac90a5909e80985091f08ac0856081a077306b406780622059805290484044803d80374031e02c80272023601c6012c00c6007d0000) else (0x1c08d5e65c2bf847022010007f03f41e20cf051827c13808103801800a204f024010406002000e804401dfc0c0051827c10205001f00c003a011,0x1cd007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1410 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9276 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000100000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100100016002000000008000000000089000000200010001000281020001000120024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9277 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9277 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9277 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9277 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9277 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9277 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9277 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9277 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9277 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9277 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9277 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9277 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9277 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9277 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9277 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9277 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9277 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9277 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9277 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9277 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9277 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9277 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 2, refAt (1408+i.val)<9277 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1410) : refAt i<9277 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9277, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1410) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9277, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1410
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f7811f8111a0bcb042f02f2c26540bcb06cb02f2c16040bcb04dd02f2c13640bcb046302f2c10640bcb027102f2c23740bcb05d102f2c24bc0bcb023f02234021e14de008783658021e0b020087826e8021e09b20087826a8021e09a2008782668021e0b12008783128021e0c560087837b8021e0ff20087800681c22004f0acb0013c0dec004f0af10013c1c94004f04e70013c081c004f023d0013c0a6c004f02970013c1244004f068d0013c2a84004f007f0013c10bc004f07570013c2944004f04870013c0874004f072d0013c2bbc004f04e30013c2b14004f0a6f0013c105c004f04150013c104c004f04190013c169c004f04d30013c1ba4004f04cf0013c1b94004f006f0013c132c004f00870013c1324004f008f0013c022c004f008d0013c131c004f050b0013c1424004f06d30013c208c004f03b70013c1db4004f05890013c1e4c004f02cf0013c1c24004f08b30013c1cc4004f027b0013c009c0bcb060b02f2c09fc0c3d0589800981626018a06248248c0dec092307250248c121c0923007f0248c08f40923042f0248c139c0923072d0248c2bc409230aef0248c2b2c092304e30248c2b1409230a6f0248c2734092305670248c1acc092304db0248c226c092307930248c135c092304d30248c133c092306e50248c132c092309610248c1324092304c70248c1b4c09230a370248c273c092306250248c022c092306e90248c0f7c0923006f055b410be132a042f821d829f206f70af101bdc1c9406f704e701bdc081c06f7007f01bdc08f406f7072d01bdc08a406f7029701bdc2b1406f70ad301bdc087c0cb9023d8578808f60e4a023d8273808f600fe023d8114808f615de023d814b808f61596023d8271808f6158a023d8537808f61486023d8365808f60b02023d826e808f609b2023d826a808f609a2023d8266808f6082e023d820a808f60826023d820c808f60b4e023d8262808f60da2023d828c808f60586023d828d808f6054a023d840d808f613a2023d83a0808f60996023d8263808f6040e023d8184808f6018a023d8267808f607ca023d800a808f612ce023d8269808f60072023d826b808f609b6023d82b3808f6047a037b84e680dee15a6037b810f80dee060e037b82f280dee050e082e811ec290c047b02c3011ec2b14047b02a5011ec29bc047b0aef011ec1d04047b0af1011ec1c94047b04e7011ec01fc047b0297011ec1054047b0417011ec104c047b06d1011ec1064047b081b011ec2744047b0309011ec0054047b04e3011ec0314047b06cb011ec1604047b04dd011ec1364047b04d5011ec1344047b04cd011ec146c047b04c7011ec259c047b0039011ec022c047b0acb011ec0f94047b0463011ec0a64047b029b011ec076c047b0499011ec081c047b0229011ec2654047b037b011ec0c6c047b09d7011ec0f5c047b030f011ec021c047b006d011ec09c4047b030d011ec174c047b05d1011ec08f4085f023f022340dee1486037b856280dee054a037b856980dee043e037b818380dee1016037b8143820ba00ff0af1003fc2bbc00ff0297003fc2b8400ff0acb003fc290c00ff0995003fc105400ff0417003fc104c00ff06d1003fc106400ff007f01bdc206c06f7031d01bdc053c06f7015501bdc0c6c06f7031501bdc087c06f70aff01bdc10bc0f49007f8578801fe15de007f814b801fe15c2007f8565801fe0e4a007f8273801fe09c6007f84ca801fe0536007f814c801fe0bee007f83ee801fe00fe037b81bd81246060a0491839d81246090e049180ed81246040e049182208124615da0491835a81246070e0491838c81246146e049182b38124615ee0491857c81246043e049184e181246139e049181778124613820491819981246117e049181a48124601160491801c8124607ca04918441812461546049181438124200ff0ae1003fc2bbc00ff0af1003fc17dc00ff07dd003fc0a5c00ff0acb003fc055400ff007f02c4c0dcc0b130aed017c401fe15de007f8578801fe15c2007f82fb801fe0fba007f8565801fe029e007f8367801fe15f2007f857b801fe02aa007f803f81626052e058983928162609ce058982718162614de058984ca816260d9605898243816261386058982c48198e15fe0663857e8198e05fe0663851b8198e15f6066381bf8198e0a22066380038198e0882066384e08198e0ace066381a08198e139e066381f28198a0d9f02970367c2b2c0d9f07190367c2bb40605058983928162605320589814d8162603b605898243816261596058980aa8162600fe058985708162615de05898578816260bee058983ee81626052e058982738162609c60589853781626132a058983658162608c60589820c8162608ca0589857b8162615f20589810f8162613860589821781626102e058983d281626088e0589817f81626146e0589857d816260656058981bf816260a2205898362816260882058984e081626000e058982b3816260b1206cf84e78198a0bef029702fbc2b2c0bef072502fbc139c0bef0ac502fbc26540bef029b02fbc0a640bef046302fbc10640bef02af02fbc0af40bef0ae502fbc076c0bef020702fbc05540bef046502fbc1b3c0bef021f02fbc12040bef02b502fbc182c0bef05f7045cc2bfc1173023b024e41f76159607dd81f381f7615e207dd857781f760e4a07dd827381f7609c607dd853781f76132a07dd820a81f76082e07dd820981f760da207dd821081f76083e07dd845c81f7604e207dd803f81f760b1a07dd81bd81f760fee07dd83b681f7612be07dd824381f7600e607dd821d81f76138a07dd81c381f7606ca07dd813181f76002607dd806281f76102607dd83ee82bd6076e02ee845cc2b2c117303e7045cc099411730af1045cc2bbc11730297045cc2b8411730725045cc139c117304e3045cc29bc11730995045cc1b2c11730581045cc105c11730415045cc104c11730419045cc169c11730af5045cc023c1173008b045cc2c04117308b90581c031c160708eb0581c2c0c1249) (ReplayFast.packedGroup 3 0x22100bbc28c402ef062700bbc16140bf5002783928009e09ce0027803f8009e047a0027810e8009e15e2002781148009e052e002784ca8009e05360027814c8009e0d96002782318009e08c20027820b8009e090e002780ed8009e040e002781bd8009e0922002783ab8009e136a002783468009e004e0177826b805de09b6017782b3805de0ef20177835a805de09da017780db805de0b5e01778222805de03be01778104805de0aae01778102805de0c16017780bb809160ba20245812180916048e02458122817de0e4e05f782c2818120b5f029502d7c26540b5f046302d7c117c0b5f041902d7c111c0b5f066d02d7c08fc0b5d01b784ca806de08c601b7820c806de036e05f78497817de0ba2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27811e8009e0e5a002782178009e004e020981b380826055e020982778082615d6020981a78082607be020983b68082609a60209803780826156e020980458082602ee020980ee8082608960209848a8082612f6020982c58082613f6033a80bbc1c9402ef04e700bbc2b1402ef099500bbc0a6c02ef045d00bbc104c02ef057d00bbc110c02ef) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2783928009e09ce002782718009e158a002785378009e132a002783658009e0b020027826e8009e05360027814c8009e052e002785778009e15e20027803f8009e0452) (ReplayFast.packedGroup 0 0x9e1596))))))
def a0 : List (Nat × Nat) := [(19,0x60028c102030), (67,0x44014609c04c014009e04d018004802200e), (187,0x10007a03c41dc0d4064030015c0a3), (219,0x8003fc1dc0de06a02dc14609f), (535,0x7f82ec14609f), (708,0x88013c09a030010007402200e), (727,0xed610007f83e01dc0de06b035016c0a3), (754,0x2000ff07703781a80ae051827c08203f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f80a48047e0116011f80168047e00fe011f80138047e1596011f83928047e09c6011f85628047e132a011f83658047e0b02011f821f8047e0fde011f81118047e0fd6011f833a8047e0326011f812d8047e016e011f83698047e057a011f81558047e098e011f84b88047e00ee011f82648047e0996011f82678047e09a6011f826b8047e1186011f85568047e09b6011f815d8047e0eba011f82328047e0c6e011f8148817c2016f0a6f005bc1c94016f029b005bc1b2c016f0581005bc105c016f0415005bc104c016f0419005bc169c016f076d005bc18a4016f068f005bc1894016f0277005bc031c016f08eb005bc2494016f00c5005bc134c016f0567005bc1cdc016f04cf005bc1444016f0007005bc132c016f068d005bc13240a11007f8570801fe0e4a007f8271801fe158a007f8537801fe1486007f8365801fe0b02007f826e801fe09b2007f826a801fe09a2007f8266801fe082e007f820a801fe0826007f820c801fe0b4e007f8262801fe0da2007f8231801fe0a32007f8161801fe0a36007f8152801fe1076007f8265801fe098e007f8267801fe09a6007f8474801fe11d6007f8399801fe00fe00b78045802de0c4a00b7856b802de04b600b78139802de0e8200b782c4802de002a00b783fd802de0e920308803fc01fc016f0419005bc2b84016f0a43005bc1054016f0417005bc104c016f06d1005bc118c016f083b005bc009c016f0acb005bc1c94016f04e7005bc2b14016f0a6f005bc123c016f0271005bc24fc016f0753005bc064c016f0751005bc0c24016f03e50042400b6004e002d8570800b61596002d8392800b609ce002d8271800b6158a002d8537800b61486002d8365800b60b02002d826e800b609b2002d826a800b609a2002d8266800b6082e002d820a800b60826002d820c800b60b4e002d8262800b60da2002d8231800b6005a00b7828c802de058600b7828d802de054a00b7841d802de099600b78263802de099e00b78269802de11d200b78475802de0e6600b7803f802de016e011f80458047e091e011f81388047e127e011f83a98047e0326011f83a88047e0612011f81f280212016f0a43005bc1b2c016f0581005bc1374016f04d9005bc1354016f04d1005bc1334016f051b005bc131c016f0ac5005bc0a94016f02c3005bc105c016f0415005bc104c016f0419005bc169c016f04c5005bc1464016f0a6f005bc1894016f0ad7005bc09cc016f09d1005bc1d04016f00150184401fe1486007f8365801fe0b02007f826e801fe09b2007f826a801fe09a2007f8266801fe0a36007f8263801fe158a007f8152801fe0586007f8392801fe09c6007f820b801fe082a007f8209801fe0832007f82d3801fe098a007f828c801fe0996007f8267801fe09a6007f8474801fe0e66007f8475801fe004e007f8565801fe14de007f8185801fe154e007f8498801fe091e007f83f0801fe0116007f804a801fe0c56007f8312801fe0c5a007f81d481d3a005b00270016c2b84005b0acb0016c1c94005b04e70016c138c005b0ac50016c29bc005b09950016c1b2c005b05810016c1374005b04d90016c1354005b02990016c1054005b04170016c104c005b06d10016c099c005b04630016c1064005b072d0016c10bc005b002d003fc0adc00ff0987003fc0e5c00ff02d3003fc25cc00ff082d003fc0dac00ff076d003fc13ac00ff006f003fc13cc00ff048f003fc1f8400ff06b5003fc022c00ff0095003fc030400ff00fd003fc159c00ff0adf003fc18ac00ff0625003fc18b400ff08f1003fc0ea400ff0713003fc00c400ff03b1003fc1c2c00ff054f003fc2bb400ff0649003fc20d400ff00b303b5400b6085e002d8392800b609ce002d810e800b60e5a002d8013800b61596002d8271800b614de002d84ca800b60536002d814c800b608c6002d8230800b60832002d820b800b60452002d803f800b604e6002d8243800b603b6002d8103800b60bca002d80db800b6091e002d804a800b6027a002d8016802de0fde00b78350802de13ea00b78142802de03d600b780f4802de03c600b7810f802de14e600b7805b8047e0516011f831d8047e051a011f82e98047e0be6011f811f8047e088e011f82ab8047e0c1e011f80bd80812016f0995005bc10fc016f0223005bc19d4016f07ef005bc1c94016f04e7005bc08a4016f021d005bc06dc016f0463005bc108c016f041d005bc1064016f09bf005bc162c016f09c7005bc05d4016f0447005bc05cc016f042b005bc1814016f016502ee400b6004e002d8537800b61596002d8247800b6012a002d8045800b60e4a002d8271800b6158a002d8365800b60b02002d8016802de09ae00b78474802de11da00b783ca802de09b600b783bc802de0ef600b7805b8047e0556011f82d18047e0552011f84988047e12c20932805bc1b2c016f04d7005bc136c016f077b005bc29bc016f0581005bc1374016f04d9005bc1354016f04d1005bc1054016f0417005bc104c016f06d1005bc1c94016f0419005bc1db4016f08eb005bc1894016f0015005bc149c016f0819005bc0cdc016f04c9005bc131c1455002d8013800b614de002d8565800b6091e002d804c800b6012a002d8045800b60e4a002d8273800b609c6002d8562800b609a6002d8374800b6115a002d8267800b60dca002d8373800b607be002d834a800b60996002d81dd800b6005a00b7855c802de099200b78032802de017600b7805b8047e098e011f83f88047e0c4a06d2803fc1c9400ff04e7003fc08a400ff042f003fc1cb400ff0027003fc2b2c00ff04e3003fc2b1400ff0a6f003fc265400ff029b003fc1b2c00ff0581003fc2bac00ff0177003fc112c00ff0899003fc243400ff07e9003fc162c00ff04d3003fc1ba400ff077b003fc01bc00ff04cf003fc0f7c00ff048f003fc132c00ff06f1003fc2ae400ff008b003fc132400ff00bb003fc02dc00ff0121003fc047c00ff04c7003fc24d400ff0901003fc1b4c00ff0937003fc160c1229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x78500b9c1ccc02e7096700b9c24dc02e7001503ca4048602920121804a8048601160121803f80486004e012183928048609ce0121827180486158a01218537804860d96012182c08048609ba0121826c8048609aa012182688048608420121820f80486069201218293804860de2012181638048605520121826480486099e012182638048609a60121826b8048611d201218461804861356012184758048609b601218399804860e6a012183ae804860c4a01218090805ce0a52017382c6805ce04e2017380da805ce03660173831c805ce0c6e01738295805ce0a3a017380a1805ce026e06c28090c009c02430acb0090c1c94024304e30090c29bc024300770090c243c024307e10090c0ea40e9d) (ReplayFast.packedGroup 2 0x5d609ae0175826d805d60ace01758365805d60b0201758392805d611860175803f805d6004e01758271805d6132a0175800a805d600220175827c805d60dee01758576805d615d201758288805d608ca0a8480b9c1b2c02e704d700b9c136c02e7077b00b9c160402e7072500b9c23ac02e70a6f00b9c0a6402e7))))
def a1 : List (Nat × Nat) := [(22,0x10007f8300146030), (63,0x60028c13c030), (91,0x22010005702a014609f02780c002200c), (143,0x5042000f106002b4146030), (144,0xa083f81e20c0056028c06002c), (185,0x32e96002200a302780c005a011), (186,0x1974b0216008003c41800a301800b402200d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bd0002c131c000b04c90002c132c000b04cf0002c134c000b04d70002c2264000b08c30002c136c000b075d0002c0014001f02a30007c2bb4001f02b50007c2a14001f04650007c2ba4001f04430007c13e4001f09c30007c28240a49000580028003e0e4a000f82718003e005a000f85628003e004a000f815e8003e0d96000f82c08003e0da6000f82638003e0992000f82658003e099e000f82698003e1186000f826b8003e09b6000f83ae8003e00fe000f820c8003e08c6000f82738003e1132000f82408003e08ba000f82098003e0536000f82be8003e1356000f808f8003e0242000f807e8003e004e000f85658003e14de000f80078005e056a001784638005e0906001783238005e01c6001780738005e0d860017806a81e52001f0ac50007c1b4c001f04c70007c1324001f04cb0007c133c001f04d30007c135c001f04db0007c1b2c001f05810007c1c94001f08c30007c23a4001f029f0007c0f94001f01490007c0234001f008f0007c29bc001f04dd0007c1364001f04d50007c1344001f04cd0007c0a6c001f04210007c1064001f04170007c1054001f04130007c1a34001f08010007c0f54001f03b70007c1abc001f061d0007c098c001f027f0007c0ffc001f060b0007c1b0c001f027b0007c2034001f08b70007c0ff4001f06e10007c18e4001f064f0007c1a74001f02710007c0a44001f08e5028e400160e4a0005827180016005a0005856280016004a0005815e800160d96000582c0800160da6000582638001609920005826580016099e000582698001611860005826b8001609b6000583ae8001611320005827d8001600fe0005820c8001608c6000582738001609020005822e8001608260005814d800160afa0005847480016053e0005808f8001602420005807e80016011a00058013800161596000584ca8001609ba0005826c8001609aa0005826880016099a0005820b80016082a0005812d80016026e0005837b80016002e00058007800160f2a00058158800160dc2000581108001615ce0005827f8001601c60005815a800160d1a000583538001610020005813d80016000a06808071c29bc01c706cb0071c160401c707250071c231c01c700e30241404de0e4a01378271804de005a01378562804de057a01378365804de0b0201378369804de098e01378264804de099601378267804de09a601378461804de09ae0137826d804de0eba0137803f804de004e01378537804de132a0137814c804de15da0137815a804de150a01378463804de090601378232804de01660137857480ac2004b002d0012c047c004b01210012c022c004b007f0012c009c004b07250012c138c004b0a6f0012c0a64004b04170012c1054004b04130012c1064004b05a70012c1e14004b01370012c134c004b04cf0012c132c004b04c90012c131c004b002500bac096c02eb001500bac004402eb000b00bac142c02eb0aed00bac263402eb014300bac159c02eb06b300bac249402eb079300bac1ccc126d014384ca8050e0882014382638050e01fa014380458050e14de0143820b8050e082a014382098050e0832014382d38050e0e4a014383658050e0d6a014382888050e018e014382418050e0c8e0143813f8050e026a014382848050e0cb20143806e8050e0f260143838e8050e0ef60143838681cd2026b017f03d840096026e0025826980096099e00258265800960992002582638009615960025801680096023e002580908009607ca0025807e800960116002580478009600fe00258013800960e4a002582718009614de0025814c80096082e0025820a8009608260025820c800960b4e0025836580096018a00258012804d607ea013581fb804d607e60135830e804d612ee01358285804d615da05108062c29bc018b07250062c159c018b06b30062c249412cd0025809b8009609a6002582678009609960025826480096098e002585378009601160025801680096023e00258090800960e4a0025814c8009609c6002583c28009602920025803f80096004e00258273800960d96002582318009608c20025822f8009608ba0025821080096083e0025835a800960e7600258012803160eda00c5805c80316017600c58399803160b1a00c583c8803160ef600c5813880316036a00c580d98031609d600c5837d803160c7200c5831b803160dce00c58374803160a0200c580a080316026a00c582788140a004b008b0012c047c004b002d0012c0484004b01370012c134c004b04cf0012c132c004b04c90012c131c004b01430012c1c94004b04e30012c29bc004b072b0012c0964004b0acb0012c0f94004b008f0012c01fc004b0ac50012c2654004b029b0012c105c004b04150012c104c004b04190012c169c004b06cb0012c1894004b068f0012c09dc004b00c70012c2494004b00c50012c1b8c004b05110012c1dec004b09150012c121c004b0aed0012c1a34004b04fb0012c0b94004b050b0012c1c24004b06d70012c1abc004b069d0012c009402eb074d00bac1ba402eb04ff00bac109c0d6d014385378050e0e4a0143814c8050e09c6014383c28050e00fe014382738050e158a014384ca8050e0d96014382c08050e082e014382098050e09b6014382b38050e0ef6014383998050e12ce014383478050e04ee014380638050e018a014382888050e122a0143827c8050e15da014382438050e04420143810a8050e0b76014382fc8050e15c6014380fc8274a026f002d009bc047c026f0121009bc0524026f00fd009bc022c026f007f009bc009c026f0725009bc139c026f04e3009bc29bc026f06cb009bc1604026f04dd009bc1364026f04d5009bc1084026f041f009bc135c026f08c3009bc23ac026f04db009bc159c026f06b5009bc1cec026f09ab009bc1d74026f0173009bc131c026f04c9009bc132c026f04cf009bc05d4026f0625009bc1db4026f058d009bc09c4026f01b5009bc06cc026f0639009bc18dc026f052b009bc1474026f0143009bc04dc0d85) (ReplayFast.packedGroup 3 0x5820c80016082e0005820a80016082600058045800160182000580028003e056e000f84c38003e072e000f81698003e0736000f84b48003e15be000f82758003e09e6000f835a8003e0ace000f826d8003e11e2000f826b8003e0f76000f82698003e099e000f82658003e0992000f82638003e0e6a000f83998003e0c4a000f84778003e04b6000f827b8003e0f06000f80068003e0686000f82ad80e02000b00fd0002c024c000b002d0002c01fc000b00270002c2b2c000b07250002c138c000b0ac50002c29bc000b09950002c1b2c000b05810002c1374000b04d90002c1354000b04d10002c0a6c000b02990002c1174000b04130002c047c000b01210002c0f94000b00250002c1b4c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9950007c1b2c001f05810007c1374001f04d90007c1354001f04d10007c1334001f04150007c105c001f04130007c1b44001f04190007c0e6c001f091d0007c01c4001f08390007c0dac001f03d50007c10ec001f0ad90007c0214001f03e7041b40016005a00058570800160e4a0005827180016158a0005853780016132a000584b78001608c6) (ReplayFast.packedGroup 1 0x7c009c001f0a6f0007c2b2c001f00050007c123c001f02710007c00b4001f007f0007c2b84001f))))
def a2 : List (Nat × Nat) := [(2,0x1410800300146030), (7,0xc681000780300146030), (98,0x6ec2c0044014604f01800b402200c), (154,0x1b80bc04f827413208c), (161,0x1bb4b50141070028c13e09d04602000bc04f02600c002200a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581b18009606d60025835a8009608ce0025805080096079e002581ef8009606ea002583dd8009611b20025821c8009613aa002581cc80096026608d68007c0014001f026d0007c2b2c001f07250007c139c001f0ac50007c290c001f09950007c1fac001f06bd0007c1d640611000583928001609c60005856280016132a0005801380016000a000f80078009601fa00258012800b6049e002d8129800b600fe002d8269800b6099e002d8265800b60992002d8263800b60da6002d8042800b200ff06cb003fc160400ff0725003fc135c00ff08c3003fc2a1400ff04db003fc14440acd002d8392800b609c6002d8002800b6132a002d8012800b604a6002d806a800b6049e002d8125800b6001e002d80a4800b6027a002d807e800b60126002d8045800b600fe002d8013800b61596002d8273800b614de002d8365800b60b02002d826e800b609b2002d826a800b609a2002d8210800b6083e002d8312800b60eda002d805d800b60b1a002d83ac800b604e2002d80cb800b60326002d8090800b607ca002d80168038e098e00e382648038e099600e382928038e099e00e381dc8038e110600e382698038e0c8600e382058038e09ae00e384618038e150a00e3848c8038e09b600e381ca8038e15760392806ac1c9401ab06cb006ac031c01ab0925006ac14440acd002d8392800b609c6002d8007800b60116002d8537800b6010a002d8395800b604b2002d8002800b6132a002d8012800b60496002d8129800b6131a002d8127800b601fa002d803f800b6004e002d8565800b60d96002d8062800b602e6002d835a800b60a22002d8269800b60e76002d838e800b6018e002d8323800b611aa002d8267800b612ce002d806e800b60ef6002d815f800b6005a00d583c980356123a0a888042c1c94010b04e30042c0014010b09950042c0094010b024b0042c094c010b098d0042c089c010b024f0042c003c010b008b0042c01fc010b00270042c0a64010b04170042c1054010b04130042c1064010b05a70042c096c010b03a50042c0354010b01210042c0054010b00110042c05cc010b04d30042c133c010b04cb0042c1324010b050b0042c021401c7000b0071c050c01c705670492402160116008580b98021609a600858267802160996008582648021601fa00858537802160f06008580a1802160d660085804281cd201ab0995006ac108401ab041d006ac10fc0b7d0085812c8021614de00858365802160b020085826e802160e4a0085820c80216082e0085820a8021608260085827b802160e12008583c08021600060085801680216099e00858269802161186008585428021609de00858195802160e8e02e88016c105c005b04150016c104c005b04190016c169c005b04cb0016c1bbc005b04c90016c1d34005b0437028440096001e002580458009600fe00258570800960e4a0025827180096158a0025853780096132a00258365800960b020025826e8009609b20025826a8009609a20025826680096082e0025820a8009608260025820c800960b4e00258262800960da20025823180096056e002584c380096072e002581698009615be002582758009609e60025835a800960ace0025826d80096121a002585688009609ae0025840a8009609a6002582678009609960025826480096098e0025839a800960e660025812c800960c4a002583898009606020025800b8009609ee00258384800960f020025841c8009606ea002580bf8009614da0025821b8009612b60446800bc2b14002f0987000bc0adc002f0a6f000bc2b7c002f02d3000bc118c002f0397000bc13ac002f04f3000bc1ad4002f0567000bc136c002f04d7000bc134c002f04cf000bc132c002f04c9000bc131c002f0733000bc1894002f025b000bc2654002f0783000bc0034002f0343000bc156c0701000f803f8003e004e000f85708003e1596000f85378003e132a000f83658003e0b02000f826e8003e09b2000f826a8003e09a2000f82668003e082a000f820b8003e0826000f83688003e0832000f82478003e04e2000f80078005e09b60017826b8005e09a60017800b80096004a002d81cd800b600e2002d848e800b606d6002d841c800b60876002d856c800b607aa002d841b800b607ce00848012c005c004b000f0012c136c004b04d70012c009c004b0a6f0012c2b2c004b048f0012c01fc004b0ae10012c1c94004b04e70012c1b2c004b05810012c1374004b04d90012c1354004b04150012c105c004b04130012c1b44004b04190012c1cb4004b042f0012c20b4004b006f03744005e001e0017826d8005e09ae001782698005e004e001785378005e1596001782478005e04e2001780028005e00fe001783928005e09ce001784ca8005e08420017820f8005e0496001781278005e0b1a0017856d8005e12be001783728005e010a0017821d8005e15b20017803b8005e07ce03048007c009c001f0a6f0007c2b2c001f048f0007c09c4001f00050007c01fc001f0ae10007c1c94001f04e70007c2654001f06cb0007c118c001f04210007c107c001f05670007c1de4001f06b50007c13ac001f04f30007c092c001f024f0007c1634001f073b0007c2b6c001f095f0007c01dc001f00850007c10ec001f0ad90007c0f9c05ed0005803f80016004e00058570800161596000583928001609ce0005853780016132a00058365800160b020005826e8001609b2000582318001608420005820f80016005a000580028003e091e000f81388003e001e001782698005e09ae0017826d8005e0ace001783bc8005e0d6a001782758005e0e76001782798005e00ee001780388005e0b1a001783568005e0a3a001780428005e08760017856c8005e07ce02f68007c009c001f0a6f0007c2b2c001f00050007c123c001f02710007c00b4001f007f0007c1c94001f04e70007c2654001f04210007c107c001f000f000bc1634002f06e5000bc257c002f0077000bc10ec002f0ad9000bc2b74002f0305000bc0f9c0109) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2a70012c23e4004b072d0012c225c004b08d90012c0af4004b02710012c06cc004b026f0012c10e4004b02ad0012c0aec004b03df05554003e000a000f81368003e1596000f83928003e09ce000f82718003e158a000f85378003e1486000f84ca8003e12de000f83658003e0b02000f826e8003e09b2000f826a8003e09a2000f820b8003e082a000f82098003e0832000f82d38003e098a000f814d8003e0532000f83688003e08c6000f82108003e083e000f820e8003e00ae000f80288003e009a000f800780096072e0025841d800960e5e002584958009613660025840a8009609d60025839680096087e002583cd8009604e2002580da80096036600258279800960736002584b4800960702) (ReplayFast.packedGroup 2 0x12c2b14004b000f0012c1b4c004b04c70012c1324004b04cb0012c133c004b04d30012c290c004b02a50012c0014004b026d0012c2b2c004b07250012c139c004b09950012c0a6c004b06cb0012c1604004b04210012c107c004b041d0012c0adc004b092b0012c0124004b00530012c10fc004b079b0012c0aac004b))))
def a3 : List (Nat × Nat) := [(2,0x300146030), (7,0x300146011), (11,0x4401e00a3038013c06000b), (18,0x3c01800a3), (63,0x19742c00f8070028c10004f), (106,0xe0051814409e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d0016c1714005b04430016c0964005b02850016c09d4005b002d0021c01140087093b0021c060c008708a70021c250c008704750021c075c008702710021c06b4008701b10021c0694008707190021c010c009309d30024c0a24008f00470024c0f7c009303e5019c4011e001e004785378011e0e4a0047820c8011e082e0047820a8011e0826004780448011e012a0047804c8011e008e0049826d8012611360049826b8012609a600498456801260dd200498267801260dca004983e980126156a00498265801261126004982648131a008f000f0023c29bc008f00890023c04f4008f06850023c025c008f00930023c022c008f07250023c0a64008f06cb0023c1604008f05670023c1dec008f06b50023c1444008f073b0023c011c009300d10024c0cec0093034f0024c1e540093035f0024c0d9c009308290024c22b40093094b0024c1f0c009308db0024c1a4c009301410024c10140fb5004782b38011e0d6a0047839d8011e02920047807e8011e14de004783928011e0532004783658011e10fa0047843d8011e0f2e004784fe80d9a008709950021c0884008700050021c09540087000f0021c10f400870a6f0021c1c940087029b0021c0a64008706cb0021c11840087045f0021c180c008705d90021c09dc008701f30021c233c008701ef0021c1ef40087028b0021c168400870a970021c19a4008700890021c09f40087008b0021c04f40087062b0021c18f40087063b0021c1db4008703f30021c0fe4008706c30376400b60826002d822e800b6132a002d8002800b6087a002d8392800b60536002d8234800b60886002d8007800b6158a002d8537800b61486002d8365800b60b02002d826e800b609b2002d826a800b609a2002d8266800b6082e002d820a800b60832002d82d3800b6098a002d814c800b60a32002d8161800b60e86002d828d800b60612002d83ff800b60996002d8263800b6013e002d8267800b609a6002d826b800b609b6002d80168010e07ca004380218011e0626004782498011e11d6004783998011e0e6a004780208011e017e00478023801260ec60049818580126154e0049849882a92008f0a430023c0c4c008f07430023c1174008f04170023c1054008f04130023c1064008f05a70023c1314008f05190023c132c008f04cf0023c134c008f04d70023c136c008f05670023c1404008f07250023c0a6c008f02990023c026c008f00050023c1b2c008f02890023c08d4008f08ab0023c1d74008f07550023c0c74008f03150023c062c122d004385218010e082e0043820a8010e08260043820c8010e0b4e004382628010e0a32004380028010e128e004382658010e099e004382698010e09ae0043826d8010e0e4a0043814d8010e0532004383ff8010e01360043818d8010e132a0043822e8010e0886004381108010e04aa004380078010e14de004383658010e0afa004385198010e13a6004384b58010e0d4a0043818e8010e05120043818a8010e0e32004385538010e0f2e004380448010e02920a608016c290c005b04170016c1054005b04130016c1064005b05a70016c1314005b05190016c132c005b04cf0016c134c005b06cb0016c1604005b04dd0016c1364005b04d50016c1344005b04cd0016c146c005b04c70016c0c6c005b02c30016c0014005b09950016c0954005b043d0016c1c94005b029b0016c11a4005b000f0016c29bc005b04e90016c1394005b01d30016c25b4005b0a330016c274c005b08eb0016c1cd4005b02710016c2634005b03150016c0c74005b02890016c051414c1000f80028003e1486000f84ca8003e0d96000f82c08003e09ba000f826c8003e09aa000f82688003e082e000f820a8003e0826000f820c8003e0b4e000f82628003e0da2000f83928003e08c6000f81368003e001e002d80168010e0a32004382658010e099e004382698010e1132004380238010e0612004380268010e009e004380258010e00860049827480126107600498292801260a520049812a80126045a004983b48012613fe09d28023c00b4008f000f0023c0014008f0a430023c1054008f04170023c104c008f06d10023c118c008f04190023c27a4008f09990023c0c1c008f0055041d400b6001e002d8136800b6000a002d8562800b60e4a002d80168011e09d2004780128011e008a004784b18011e0dfa004784cc8011e004e0047802380d5a008b09950022c0014008b043d0022c2b14008b041f0022c1074008b04150022c104c008b04310022c27fc008b05c70022c175c008b01830022c073c008b02550022c09440dfd002d8007800b6132a002d8002800b6087a002d8562800b60d96002d82c0800b609ba002d826c800b609aa002d8268800b600ae002d8028800b6009a002d8013800b61256002d836f800b612ae002d80c182042004f00050013c1b2c004f05810013c1374004f04d90013c1354004f04d10013c105c004f04150013c104c004f04190013c169c004f04c50013c27a4004f0999040a4003e04da000f80028003e158a000f85218003e0e4a000f81528003e001e00278013800b6004a002d8274800b61402002d84f4824aa004f0ac50013c003c004f02b70013c1b4c004f04c70013c1324004f04cb0013c0014004f06cb0013c1604004f04dd0013c1364004f04d50013c14a4004f06fd0013c0114004f09e9015440096000a002580d68225a001f0ac50007c1b4c001f04c70007c1324001f04cb0007c290c001f02a50007c09b4001f09950007c0014001f043d0007c1b2c001f05810007c1374001f04d90007c1354001f07250007c2664001f02550007c003c004b04e90012c1dbc004b05290012c1c04004b02a70012c2044004b04310012c060c039d000f80028003e1332000f85218003e158a000f81528003e132a000f821e8003e1402000f84ab8003e030608108002c2b14000b0a430002c2654000b07250002c139c000b0acb0002c0014001f026d0007c003c004b02a50012c0094004f07eb0013c1d640d79) (ReplayFast.packedGroup 3 0x4b81698012e0686004b81ab8012e06ea004b81cd8012e06d6004b81b18012e1052004b804f8012e0202004b80998012e0062004b82d68012e0faa05548024c25bc009304630024c0124009703970025c0e6c009704eb0025c13cc1109004780078011e07ae0047838a8011e14de004780218011e01120047809e8011e025e004784b78011e08c6004780238012e0d0a004b82758012e0092004b82798012e110a039a8024c003c009307250024c0a640093091b0024c22041429004381ef8010e07ca03388016c2654005b00050016c10f4005b07250016c0a6c005b04310016c11a4005b0ac50016c1174005b041f0016c1074005b04130016c0954005b08110016c1da4005b019b0016c2814005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa6f0023c010c008f00890023c04bc008f00490023c0524008f00950023c022c008f02670023c011c0097004b0026c246c009b01050026c03fc009b0adf0026c18ac009b061b0026c18bc009b033b0026c0d3c009b03770026c0b34009b03af0026c00740abd004b83928012e0532004b82008012e001e004b85378012e0536004b81338012e072e) (ReplayFast.packedGroup 0 0x23c1c54008f000f0023c0f5c008f))))
def a4 : List (Nat × Nat) := [(2,0x1800a3), (7,0x146031), (18,0xcf05802bc14609f), (19,0x56828c0e0028), (22,0xf105602a4146011), (33,0xba056028c08203d), (34,0xb0054828c13e040), (35,0x3f81e00e006402e816c0ae056028c0f204c02080f8022008), (36,0x17007f03c01c00ae05182000de011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69024b40156001e00558002801560d96005582888015605a2005581c8801561426005582b38015613c2005580348291a009b09950026c0014009b024d0026c104c009b045d0026c10f4009b07250026c0a6c009b04310026c11a4009b04430026c2b14009b04630026c1064009b02830026c1674009b02150026c0154009b08430026c1194009b080f0026c1804009b01c90026c07c41291004780218011e08260047822e8011e132a004780028011e087a004783928011e0536004782188011e08d2004782218011e005a004785378011e14860047820a8011e082e004783688011e08c60047820c8011e008e004d81418013604ae004d810a8013600a2004d802a8013608ca004d83008013603e2004d83e0801361076004d818e8013602a6004d84cd80136025e004c802ac104c00ab045d002ac265400ab0005002ac10f400ab0725002ac0a6c00ab0431002ac11a400ab0443002ac085400ab0257002ac2b1400ab0463002ac106400ab0417002ac105400ab0929002ac1bfc00ab06bb002ac1c1c00ab0475002ac072400ab01bd002ac25ac00ab0613002ac015400af0593002bc178400af016902e64015614de0055852180156082e0055820a8015608260055820c801560b4e00558262801560da200558231801560ffe0055841d801560616005583ec80c4a009b04130026c1174009b09950026c0014009b043d0026c1c94009b029b0026c10c4009b04690026c110c009b02150026c095c009b02830026c003c009b0a430026c105c009b04150026c1064009b05a70026c1314009b02990026c1b44009b04630026c1194009b004d002ac180400ab0287002ac07c400ab07c1002ac1ffc00ab07bf041d40146132a0051810a80146000a0051812b8014605060051821e801460e4a0051814d8014608d2005185218014608c60051820c8014607ae005181ea8014608ea00518232801460c02005180f8801460f820051816b80146031607a08021c01440085004d84b78013612d2004d84ca80136042a004d80028013604ae004d814180136087a004d8392801360536004d82188013608d2004d8562801361486004d820a80136082e004d8209801360da2004d8231801360832004d8232801360c02004d80f8801360f82004d83a1801361076004d818980136142a004d84b580136032a080e8023c104c008f045d0023c2654008f00050023c10f4008f07250023c0a6c008f04310023c11a4008f04430023c00b4008f0a430023c105c008f04150023c1064008f05a70023c1314008f04210023c107c008f07150023c011c009b04750026c013400ab0055002bc021400af00570071c0a2401c7011d0071c046401c701130071c246401c704d30071c133c01c706e50071c132c01c701950071c17a401c705190071c058c0da90057848d8015e0e4a0057814d8015e132a005780028015e087a005781288015e08ca005782cc8015e0522005780298015e0296005780988015a010b000f0042c0014010b0a6f0042c290c010b031d0042c0d24010b03e50042c0224010b03cf0042c2b74010b01a901b24015e132a005782328015e000a005781288015e001e005785378015e0e4a005783658015e0c6e005783268015e051a005781fd8015e0bea0057802b802160a22008581a080216135e008581f28021604fa00858044802160d92008581ea80ba200af000f002bc001400af0a6f002bc290c00af0417002bc105400af0413002bc106400af05a7002bc131400af0725002bc0a6400af06cb002bc21f400af0797002bc136c00af04d7002bc134c00af04cf002bc132c00af06f1002bc132400af0519002bc0f9400af0089002bc195400af03d5002bc1b9c00af08a70284401560e2a0055800780156000a0055853780156148600558365801560b020055826e8015609b20055826a8015609a20055826680156082a0055820b801560826005583688015608c60055820c8015606860055841d8015607360055841a8015607ca0055832a801560112005581b18015607aa00558453820e2009b04130026c1174009b09950026c0014009b043d0026c1c94009b029b0026c10c4009b04690026c110c009b02510026c1194009b05990026c0a44009b002d0026c0a64009b04150026c105c009b06d10026c118c009b04190026c04bc009b01490026c013400ab0053002ac0e5c00ab0375002ac0e6c00ab0835002ac13ac00ab009b002ac18dc00ab04f3002ac1ad410e1005383928014e0536005384ca8014e000a0053821e8014e04a2005382328014e0b32005380078014e1236005383178014e0c62005381438014e050a005383008014e0cf6005381088014e0d920a1a8026c04bc009b008b0026c00b4009b00050026c10c4009b000f0026c2b14009b0a6f0026c290c009b06cb0026c1604009b04dd0026c1364009b04d50026c1344009b04cd0026c1084009b041f0026c1074009b02890026c0124009b01950026c17a4009b05c70026c1b54009b080f0026c0974009b02590026c06b4009b01a30026c18a4009b051b0026c26740611004780168011e0e2a004782098011e08ba004784ca8011e000a0047821e8011e0e4a0047814d8011e0862004782348011e08860047813a8011e001e004785378011e0846004782108011e051e004781eb8011e12520047837f8011e0d76004780de8011e04b2004780258011e008e004d82ca801360342004d814880136009a005380288014e0112005380978014e0292005380248014e009e005381cd8014e0266064c8027c246c009d00518002801461486005181f280146152e0051852a80c22009f000f0027c1c94009f02990027c2204009f062f0027c18c4009f01050027c03fc009f033b0027c1e4c009f010d04804013608ba004d822f80136051e004d82e1801360e2a004d800780136000a004d85378013606c6004d81b2801360696004d81b0801360dce004d81af801361236004d808e801361432004d826980136020a004d8451828a2009707250025c16a40d15) (ReplayFast.packedGroup 3 0x447002ac203c00ab0727002ac175c00ab0a1b002ac09e400ab0237002ac072400ab01bd002ac065400ab05fd002ac180400ab07a7002ac174c00ab05f5002ac0a1400ab0287002ac07b400ab01f7002ac07c400ab0289002ac184400ab0451002ac15d400ab029d002ac080400ab0263002ac097400ab00550034c015c00d306b50034c01a401c704d70071c23a401c708ed0071c13bc01c704db0071c034401c707790071c13ac01c704f30071c18cc01c701230071c04b401c7086b054c401a609a600698456801a60dd200698372801a60fa6006980348125a00af000f002bc001400af0725002bc159c00af06b3002bc26bc00af04db002bc0fbc00af04d7002bc291c00af08ad002bc1ba400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x995002ac001400ab024d002ac104c00ab045d002ac10f400ab0725002ac0a6c00ab0431002ac11a400ab0443002ac003c00ab0ac5002ac29bc00ab06cb002ac160400ab04dd002ac0a6400ab0463002ac118400ab045f002ac107c00ab041d002ac106400ab0415002ac119400ab0677002ac1edc00ab0599002ac0a4400ab023f002ac272c00ab) (ReplayFast.packedGroup 0 0xab002d002ac010c00ab0047002ac013400ab))))
def a5 : List (Nat × Nat) := [(33,0x56028c08203d), (35,0x7f03201580a9051810407c011), (37,0x1fc0f805f02e016e0a3), (38,0xff07803841900a9051810407c03c), (39,0x5c01c00c8056028c10007903881b8098011), (40,0x1c20cd05c028c082039), (41,0x2e00f907003341700a304001c40dc011), (42,0x7c83201580a9051810407c011), (43,0xdd80ba05c02d815c0ac05181e80dc05601f00f003400e), (66,0xa003f81580a304001f808203e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4582748011609ca00458432801160eda004584b980116146a00458214801160baa004580c1801160612004583a08011610760045839080116062a004580888011613f600458091811da006f002d001bc0014006f0431001bc2654006f043d001bc107c006f041d001bc011c006f004d001bc00dc008b09290022c0654008b02510022c28b4008b05c70022c05ac039d00378016800de008e00378026800de158a00378392800de09ca003784c3800de000a00378218800de001e00378521800de132a00378365800de0b020037826e800de09b20037826a800de09a200378266800de082e0037820a800de08260037820c800de0b4e00378262800de05360037814c800de0da200378231800de0eda003784b9800de008a0037828c800de0586003783a1800de0a3600378184800de0ffe0037841d800de061600378265800de098e0037804f800de099e0037856b800de09a60037801c800de00820037807a800de02720037826b800de09b600378552800de006e0055814b8015604ae00558128801fa006f0271001bc290c006f0417001bc1054006f0413001bc1064006f05a7001bc1314006f07ff001bc1b2c006f0581001bc1374006f04d9001bc1354006f04d1001bc1334006f051b001bc003c006f0995001bc0014006f043d001bc25b4006f01d1001bc0c54006f0187001bc264c006f07fb001bc0c3c006f099d001bc0fa4006f0037002ac01e400ab007b002ac190c00ab031d002ac0f1400ab03cb002ac207c0e790045839280116008e0045827280116005a004584b9801160eda0045802680116158a004584c38011608260045822e80116132a0045800280116087a0045814d80116086200458234801160886004580078011614de004582308011608be00458453801160306004585248011600aa004580228044e04a2011382328044e131e0113833e8044e03a2011382cc8044e04e2011381488044e0cd2011384c28044e088a011381088044e0ce20113847d8044e0c02011381428044e050e01138089804760c66011d80a580476025a011d808c8047609ae011d84a88047609b6011d83d1804760ace011d839d81ad202270ac50089c29bc0227098901ab401160e4a004580238011609ca004580168011612e60045802a80116132a00458002801160862004580268011603060045852480116114e004580228044e0eda011385628044e130e011382748044e001e0113821e8044e14de0113822f8044e0d76011383378044e04b2011383158044e00820113807a8044e0226011d84b6804760cfa011d80e88047604e2011d808c8047600fe011d853b80476147e011d8391804760732011d81ad8047610ba0a8e808cc134c023308ad008cc18b40dc9011380028044e114e011380078044e132a0113814b8044e04ae011380dd8044e00fe011382698044e0dca011383738044e02260119836080466115a011983748046600f2062c8089c1064022704630089c2654022700050089c10f4022707250089c0a6c022704690089c1204022701830089c108c022704210089c1074022704170089c111c02270ab30089c0594022701fb0089c11c40227060f0089c19ac0227016d0089c1654022701a10089c09040855005584ca80156000a0055821880156008e0055801680156009a005580c180156149200558562801560e4a0055827280156130e005582748015608260055822e80156087a0055814d8015608d2005582218015604ea005580078015614de005582318015608320055810c80156083600558536801560f62005583f2801561096005585298015611420055812d8015602ca005584c68015604b200558395801560aba005585228015601ea005580918015604f60055814b801560c8e005581c780156009e03928026c1c94009b04e50026c104c009b045d0026c2654009b00050026c10f4009b029b0026c10c4009b04690026c110c009b0ac50026c1184009b041f0026c1074009b04150026c1c1c009b05d70026c0944009b04650026c203c009b05fd0026c1664009b07270026c0654009b02850026c286c009b06010026c0a1c009b01f70026c013400ab0a55002ac060400ab0a49002ac15d400ab016f03344013612e6004d80078013614de004d852180136082e004d820a801360826004d820c801360b4e004d8262801360da2004d8231801360ffe004d841d801360ffa004d8185801360f5e004d809181eb2008f002d0023c0014008f04310023c2654008f043d0023c2b14008f06cb0023c1604008f04dd0023c1364008f00470026c013400ab0707002ac119400ab080f002ac1c9c00ab0195002ac2a9c00ab0a55002ac257c00ab07b7046e4013604e2004d84ca80136000a004d821e801360d96004d82c08013609ba004d826c8013609aa004d802680156154e0055845280156114e005582698015611ba005584378015609ae0055853e801560e760055826d801560d6a05668026c0014009b04310026c2654009b043d0026c2b14009b09290026c0654009b093f0026c0944009b018300eb4011e0086004782098011e08ba004784ca8011e000a0047821e8011e0e4a0047814d8011e0862004782348011e08860047813a8011e005a004780078011e158a004785378011e0532004782318011e08be0047820c8011e082a0047802380136049a004d80268015600aa011384948044e0dfe0113835d8044e0e0e0113823a8044e0e3e011380de8044e04b2011381eb8044e0112011380458044e025e011380348044e0c560113830d8044e04ba011383b68044e04b6011380718044e0202011380278044e1102011381448044e11120113824c8044e0ba6011382b98044e08aa04a08080c1b2c020305810080c1374020304d90080c1354020304d10080c1334020304150080c105c020304130080c1b44020304190080c0d0c02030011041b4038e000a00e384ca8038e043207bc8034c105400d304170034c104c00d306d10034c118c00d304190034c246c00d303750034c03441069) (ReplayFast.packedGroup 3 0x47820c8011e106a004780808011e137207668022c0014008b00370022c1c94008b029b0022c107c008b04310022c1074008b015f0022c17f4008b01e90022c1a0c008b01e50022c1184008b045d0022c00b4008b04870022c16dc008b09ff0022c2654008b043d0022c11a4008b04630022c0114008f01c90023c1a24008f05d50023c10a4008f0a350023c1804008f0679034b40116000a0045801b801160e4a0045814d80116083e0045821880116083a004580af801160bfa004580f4801160d06004584028011613fe004580ca80116090e0045813980116005a004584ca80116087a0045823480116001e004585378011614860045820a80116082e00458209801160da200458231801160832))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4780028011e008a004781268011e04ae004783928011e006e004784ff8011e0396004782728011e131a004780ca8011e0eda004785628011e005a004784c38011e052e0047814d8011e083e004782188011e083a004780af8011e0bfa004780f48011e0d06004782438011e001e004785378011e082a0047820b8011e0826004783688011e08c6) (ReplayFast.packedGroup 0 0x11e132a))))
def a6 : List (Nat × Nat) := [(27,0xc805602a4146011), (34,0x2000ac054828c132011), (35,0x1580a905182640e0011), (52,0x1e00e0064028c0a2011), (113,0xcd051827413208c), (128,0x3c01580a304e01c002200d), (140,0x65c09702e815c0ac03700f806000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f821e800fe0536003f8218800fe08d2003f8007800fe14de003f814c800fe082a003f8368800fe0832003f8051800fe016a003f8085800fe01ba003f8322800fe01fa003f8098800fe01f2003f8044800fe154e003f801f801361032004d800a801360222004c801fc003c007f0995001fc0014007f043d001fc29bc007f059b001fc00fc021b006f0086c01cc021b0ad50086c1ba4021b0a7d04814042e0832010b820b8042e082a010b82098042e057e010b816e8042e0dea0892805ac1c94016b0299005ac0a6c016b00a3005ac2654016b0005005ac10f4016b0419005ac105c016b0415005ac104c016b027f005ac039c016b0a93005ac1bdc016b02c1005ac224c05ed0055839280156000a0055801b8015613fe005580ca80156008e005583b68015609ca00558022801560396005584e18015615420055823a80156005a0055838f801560086005582cb80156158a0055820b80156082600558243801560b72005582308015608ba005582db80156001e005584ca80156087a00558537801560d96005582c08015609ba0055826c8015609aa0055826880156099a0055820a801560da200558231801560832005581a180156106a0055841c8015607020055848580156002a0055806e8015601960055804480156153a0055807e8015615260055813f81912008f00450023c0014008f00370023c27fc008f01950023c1c94008f04870023c00b4008f000f0023c29bc008f06cb0023c1604008f04dd0023c1364008f04d50023c1344008f04cd0023c0a6c008f02990023c1054008f04170023c104c008f06d10023c118c008f04190023c011c00ab0397002ac0d0c00ab0835002ac20e400ab0381002ac13ac00ab09fb002ac028400ab00cb002ac13cc00ab008b002ac03d400ab06b5002ac0154016b0991005ac21dc016b04e5005ac010c016b03d5005ac242c01110055823180156072e005582758015609e60055835a801560e4a0055814c801560536005582438015607020055805080156082a0055820b801560826005583688015608320055841a8015614860055841d80156000a005582188015614de005584ca80156052e005584e1801560e3e005581cc8015609ca0055806e80156147e0055843b8015614920055823f80156030209b88023c0014008f00370023c27fc008f01950023c1c94008f04870023c00b4008f0047002ac0a5c00ab09c3002ac1c7c00ab04e5002ac25cc00ab0055005ac02d40217037f0085c055c070900b5848d802d6001e00b58002802d614de00b5800a802d6022200b58312802d6007200b58091802d60bc600b58319802d6021600b581c9802d606b600b580a8802d6006200b581cf802d613ce0a8e802ac0d0400ab015701a34011e1236004780028011e006e004784ff8011e032a004783928011e090e004780078011e14de004785218011e05360047814c8011e08c6004782308011e08be0047822e8011e008e0055802a802d6066a00b58378802d6068a00b58184802d6067a00b58267802d609d600b580c0802d614aa00b582c1802d6014600b58269802d6067200b5826b802d609b600b582b3802d60a0200b582b4802d6021a00b58020802d6025a00b58312802d6016a062e8086c118c021b03450086c13ac021b04610086c117c021b03350086c1174021b06f10086c133c021b04d30086c135c021b04db0086c159c021b05010086c15a4021b06cb0086c1604021b04dd0086c1364021b04d50086c1344021b05270086c1324021b04c70086c0b1c021b000f0086c0014021b09950086c1ce4021b09970086c0cdc021b02710086c01bc021b0a23055e40156008e0055848d80156008a0055800280156006e005584ff80156032a0055856280156082e00558209801560e4a00558243801560b72005582308015608ba00558016801560b6e005584ca80156087a0055814d8015608620055823480156001e005585378015600aa010d800a804360222010d8312804360072010d80918013200ab0725002ac121c00ab0273002ac001400ab0a43002ac265400ab0293002ac1b2c00ab0581002ac118c00ab0311002ac1e4c00ab0795002ac0dfc00ab02cf002ac0e0c00ab02e5002ac060400ab0567002ac134c00ab06b5002ac133c00ab04ed002ac132c00ab04c9002ac131c00ab010d002ac03d400ab00550089c03740227071d0089c15bc1385010d80078043614de010d8315804360c4a010d800581c2200ab0567002ac1ad400ab0995002ac001400ab043d002ac29bc00ab0725002ac0a6400ab06cb002ac191400ab0873002ac09fc00ab073b002ac093415250047848d8011e008a004780028011e006e004784ff8011e032a004783928011e090e004781398011e132a0047821e8011e0536004782188011e08d2004780078011e14de0047814c8011e0826004783328011e0e4e004785168011e0516004780098011e0c4a0047801c8011e01ea004780918011e0272004784408011e008e0055802680156022200558086801560f26005581bf80156070a00558172801561202005581ee8015601ba0055807f818f2009b07250026c0a64009b000f0026c2204009b00050026c2654009b04630026c1174009b04190026c18bc009b04790026c178c009b02890026c2224009b0a150026c101c009b040d0026c1264009b067f0026c24641159004785378011e068e004781a08011e05ea0047816d8011e067a004780738011e01ba06448009c011c002700150009c004c05e90047819e8011e002202fa8022c0014008b00370022c27fc008b01950022c1c94008b04870022c00b4008b04310022c003c008b0ac50022c29bc008b09950022c0a6c008b041f0022c1074008b015f0022c2014008b05fd0022c0a14008b01e90022c1a0c008b00450023c0a5c008f02570023c072c008f04e50023c261c008f076d0023c25cc008f00470026c18c4009b01230026c04c4009b06250026c01fc009b04d30026c133c009b06e50026c1bc4009b088b0026c004405f5) (ReplayFast.packedGroup 3 0x3d8446800f60256003d801e8178a009b076d0026c0974009b000f0026c29bc009b0a430026c1b2c009b05810026c1054009b04170026c104c009b06d10026c1c94009b04630026c1064009b03110026c1fd4009b07950026c0b3c009b02e50026c1b6c009b04d30026c1204009b04cf0026c1734009b04cb0026c0984009b04c90026c131c009b08930026c2b7c009b002303d4400fe00aa003f848d800fe0e4a003f8002800fe006e003f84ff800fe032a003f8023800fe0eda003f8272800fe008a003f80e5800fe1386003f8550800fe08ea003f8016800fe0e3e003f80de800fe0086003f82cb800fe158a003f820b800fe0826003f8243800fe0b72003f8230800fe08ba003f82db800fe132a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d814d800f60862003d8234800f6001e003d8537800f608c6003d8230800f608be003d822e800f6008e003d83b6800f609ca003d82cb800f6037a003d80e5800f61386003d838f800f61542003d802a800f61236003d8026800f60b06003d801f800f60722003d81a0800f606aa003d836e800f609d6003d800a800f60222003d82b4800f60c5e) (ReplayFast.packedGroup 1 0xf6008a003d8002800f6006e003d84ff800f6032a003d8392800f6090e003d8139800f6005a003d84ca800f6087a))))
def a7 : List (Nat × Nat) := [(9,0x1980ac051827002200d), (30,0xe005602a4146011), (34,0xac054828c132011), (38,0xd406602f815c0a305002600a004c02400e002200f), (133,0x2b814609800c004401e004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc30066c0f24019b03bd0066c145c019b05410066c148c019b053b02574030e14de00c382568030e0a4200c380078030e096200c3829e8030e084600c3820e8030e0a6a00c382918030e0a2e00c381df8030e0a6600c382a0814ea009b0ac50026c105c009b04150026c184c009b04130026c16e4009b07250026c13a4009b00430026c0074009b0a6f0026c0a64009b04a50026c141c009b03a30026c1db4009b004d0061c042c018703290061c219c067d005184ca80146000a0051821e8014609720051825a801460a920051813c8014604e6005180078014614de00518392801460532005181338014608460051821080146083e0051820e80146079a005181e5801460822005181e080146051600518202801460a860051804380146084a005180e1801460a2a0051829e8014600a200c382908030e0a8e00c382998030e0a6e00c382598030e0a9600c3829f8030e0a9a00c382048030e075a00c382458030e081e0552805ac003c016b0005005ac29bc016b0421005ac107c016b01ad005ac17ac016b05e7005ac0974016b0289005ac1894016b012303184021e132a008780028021e087a008784ad81c9a00ab001d002ac003c00ab0a43002ac0c2400ab0741002ac0c1c00ab01110482401460846005182a080146083a005185378014609560051828f801460a6200518007801460a720051829d801460a8a0051829980146084a0051829081452008f07250023c13a4008f01590023c09cc008f001d0023c0014008f06cb0023c1604008f04dd0023c1364008f04d50023c1344008f0a110023c03fc008f05250023c1cdc008f06df0023c0ca4008f04c90023c131c008f00470028c1bbc00a304d302674011e001e0047848c8011e02e60047808a8011e0246056a8022c0564008b03d70022c003c008b00050022c29bc008b063d0022c04e4008b013f0022c1894008b06310022c0974008b028903b1400de0e4a0037814d800de000a003784ca800de04ae003784ee800de005a003783f3800de09d200378021800de08da0037813b800de003a00378007800de087a00378537800de053200378231800de08ba00378209800de08860037810a800de0f8e003780f8800de03e600378549800de0c020037813d800de084e00378145800de08ca00378028800de08ea0037801f800de02b20037801b80116013a00458082801160c7a0045809e80116027e004584fb801160c620045813880116007a0888801fc0074007f000f001fc29bc007f06cb001fc1604007f04dd001fc1364007f04d5001fc1344007f0417001fc1054007f0413001fc1064007f05a7001fc1314007f0343001fc0dd4007f0815001fc0404007f03b9001fc0024007f07c9001fc00bc0c35003d8392800f609d2003d800e800f6001e003d8002800f614de003d8365800f60b02003d826e800f609b2003d826a800f609a2003d8210800f602b2003d801b800f6020a003d831e800f60272003d809f800f60276003d8318800f60512003d83b1800f60eea003d812e800f605e6003d84de81b7a006f0725001bc13a4006f0159001bc0074006f000f001bc29bc006f06cb001bc1604006f04dd001bc0cec006f04ef001bc0b34006f0325001bc0dc4006f02f9001bc134c006f0107001bc0044006f04cf001bc18f4006f04cb001bc04e4006f04c9001bc131c12cd002d8392800b60536002d8002800b6132a002d812b800b613ba002d822e800b60826002d84ec800b60c1a002d810a8110a003b0995000ec0014003b043d000ec290c003b0725000ec0a6c003b0463000ec1064003b0431000ec11a4003b0037000ec27fc003b0195000ec00f4003b0257000ec011c003b001d0016c0c2c005b05930016c061413b1001d801b80076008e001d800e800b6005a003f8002800fe008a003f84ca800fe007a003f812b800fe1386003f84c5800fe0e4a003f8243800fe04e6003f821e800fe0536003f8218800fe08d2003f8537800fe1486003f8365800fe0b02003f826e800fe09b2003f826a800fe09a2003f8266800fe082a003f820b800fe0826003f8368800fe08c6003f820c800fe007e0055827480156149e0055852580156030a005580c4801560c1600558184801560e820055841d801560ffa005583fd8015600260055813f801561116005581f480156076e0055801481872007f0037001fc011c007f002d001fc0014007f0045001fc2654007f003d001fc095c007f09c3001fc262c007f09ff001fc09cc007f043d001fc1c94007f029b001fc10c4007f0469001fc290c007f0415001fc105c007f0413001fc1b44007f0463001fc1064007f01c9001fc21a4007f0717001fc11ac007f0741001fc20ec007f0313001fc030c007d004780028011e0862004783928011e05360047820f8011e083a004780f28011e03ce05fc801fc00dc007f0005001fc2654007f003d001fc095c007f09c3001fc11d4007f0159001fc00b4007f0045001fc262c007f0419001fc118c007f043d001fc1c94007f029b001fc10c4007f0469001fc27fc007f01c9001fc21a4007f001d001fc0654007f000f001fc290c007f045d001fc160c007f0889001fc00fc008f06f10023c0b1c008f03090023c0cfc008f04cf0023c164c008f04d30023c23cc008f0a290023c085c008f01230043400fe001e003f8537800fe0222003f8445800fe0246062e800ec00b4003b0005000ec0114003b0037000ec2654003b003d000ec095c003b09c3000ec262c003b09ff000ec0654003b0725000ec121c003b043d000ec0a6c003b0431000ec11a4003b000f000ec290c003b0299000ec1b2c003b0581000ec118c003b045d000ec1064003b025d000ec1db4003b04e5000ec165c003b01bd000ec11d4003b0869000ec0b9c003b037d000ec0c4c003b06ab000ec0cfc003b038b000ec160c003b00a3000ec0334003b0593000ec0074007f0019001fc0444007f0159001fc2224007f08f3001fc172c007f062f001fc09fc007f0217001fc098c007f0127001fc200c0e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc380098030e09d200c384d38030e0cf600c3823a8030e07ae00c380ac8030e094e00c380238030e008600c380f08030e08c200c3820b8030e093e00c382318030e083200c3824e8030e158a00c382098030e0b7200c382548030e098600c382608030e0a5e00c3825e8030e00aa00c380288030e009a00c3800e8030e001e00c3821e8030e14de00c3844a8030e0f5600c381388030e034a00c380448030e150200c38045802da009b07250026c13a4009b00430026c0154009b000f0026c2654009b00050026c10f4009b0a6f0026c108c009b04250026c109c009b04330026c070c009b01b90026c144c009b00b50026c12fc009b052d0026c12ec009b04b70026c12cc009b05470026c01340187) (ReplayFast.packedGroup 2 0x19b07250066c13a4019b00050066c1184019b045f0066c105c019b07630066c172c019b04950066c10bc0cd500c383928030e053600c380028030e132a00c3812b8030e13ba00c380168030e04ee00c383f38030e006e00c381398030e090e00c380f28030e03ce00c384798030e042e))))
def a8 : List (Nat × Nat) := [(14,0x5602a4146011), (22,0xe106f03401460a0), (27,0x3841bc0c8056028c140011), (30,0x19c0c805f02bc1580a304e01e40e807102c0140070011), (31,0xf006402b014609c03c81c00a0011), (34,0x2bc14607903a01c40d0058028010402200c), (35,0xce06482b014609c03c81c40d2011), (38,0x13a81d00d406703301720ac051828011008003a01c40d005002400e002200c), (40,0x10d05a60d7065032418c0a3050027c13808803a8104078038), (42,0xac05182781000710340120078011), (67,0xf406b83241700a3050027c138088), (90,0x1600af051827c100071034014002200c), (97,0x7083781600ac05182800e2011), (102,0x3c01bc0da06702f815e0a3050027c13808e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4783928011e0d96004782c08011e11320047814d8011e04e6004782218011e14de0047826e8011e09b20047826a8011e09a2004782668011e05320047832f8011e04f6004780548011e10c6004783208011e15d2004781e18011e0c3a07fa801bc290c006f0319001bc118c006f0417001bc1054006f0413001bc1064006f05a7001bc1314006f0519001bc132c006f04cf001bc134c006f04d7001bc136c006f0567001bc1ad4006f04ed001bc1d0c006f045d001bc1404006f0315001bc1c94006f04e5001bc1b2c006f0581001bc230c006f0755001bc003c006f04dd001bc1364006f04d5001bc1344006f04cd001bc146c006f04c7001bc05cc006f0123001bc03d4006f0039001bc13ac006f00d5001bc13a4006f0005001bc29bc006f0995001bc0a4c006f06d1001bc1184006f045f001bc206c006f0741001bc0054006f00370023c0c6c008f056f0023c1194008f0a2d0023c011c0097047f0025c09ec0097067b0025c1a1c009702850025c20ec009707b50025c04440c65004783928011e0d96004782c08011e14860047820b8011e082a004782098011e0832004782d38011e098a0047828c8011e0996004782678011e09a60047844c8011e11860047826b8011e09b60047827d8011e001e004784ca8011e09ba0047826c8011e09aa004782688011e099a0047814c8011e0162004780738011e01c2004784418011e0ff60047827f8011e07c20047836280c3a006f0a43001bc0c54006f06cb001bc1604006f0725001bc105c006f0415001bc104c006f0419001bc169c006f04c5001bc1464006f04cb001bc133c006f04d3001bc230c006f04d7001bc136c006f0755001bc2264006f000f001bc0014006f0a6f001bc2654006f0299001bc118c006f028f001bc2a14006f0721001bc037c006f014d001bc11fc006f031d001bc02c4006f0499001bc08a4006f0883001bc19fc006f03e101874004e003a001380078004e000a001385378004e1486001383658004e0b020013826e8004e09b20013826a8004e09a2001382668004e082e0013820a8004e08260013820c8004e0b4e001382628004e0e4a0013814c8004e0da200138009800de030a003780c4800de03160037828c800de061200378183800de0ff6003783fe800de0996003781f4800de0022003781ec800de000e003781db800de099e00378269800de09ae0037844c800de09b600378332800de145a0037818d800de006e004782728011e0f72004783c38011e0e56004783a08011e0e36004780148011e01ca061c801bc0014006f0185001bc290c006f0189001bc104c006f018b001bc1c94006f06cb001bc1604006f0417001bc1054006f0419001bc169c006f04c5001bc1464006f04cb001bc133c006f04d3001bc2264006f0665001bc28b4006f031b001bc23a4006f04dd001bc1364006f04d5001bc1344006f04cd001bc1fec006f06d1001bc1ff4006f03b7001bc0044006f03b9001bc146c006f04c7001bc0b0c006f000f001bc2b14006f0a6f001bc0a64006f01c9001bc06fc006f09db001bc22a4006f093f001bc0c3c006f0741001bc0c2c006f0a9b001bc194c006f0893001bc02bc006f003903124004e003a001380078004e1486001383658004e0b020013826e8004e09b20013826a8004e09a2001382668004e082e0013820a8004e08260013820c8004e0b4e001382628004e0e4a0013814c8004e08c60013822e8004e006e001381408004e1496001382748004e0086001380098011e0a32004781618011e0e860047828d8011e0612004781898011e060e004782658011e098e004782678011e09a60047826b8011e1132004784748011e11d6004780b98011e09b6004782ce8011e0e660047801c8011e017e004782b38011e063a004782808011e1356004784558011e017a004783a08011e015a082e8009c1c94002700370009c292c002704e90009c010c002700050009c2654002702570009c00740027000f0009c10f400270ac50009c29bc0027029b0009c0a64002706cb0009c1604002704630009c11840027045d0009c10840027041f0009c1064002704130009c164c00270a830009c086c002701db0009c07740027044b0009c11240027044f0009c22640027090d0009c1fb4002704690009c23dc0027075b0009c2304002705df0009c134c002705670009c070c002701b90009c004c008f02870023c16dc008f02310023c133c008f06b50023c179c008f06f10023c1cec008f089f0023c220c008f014f0023c024c011100378002800de132a0037812b800de001e00378537800de148600378365800de0b020037826e800de09b20037826a800de09a200378266800de0e4a0037814d800de082e0037820a800de08260037820c800de0b4e00378368800de08c6003784ee800de005a0037813b800de08da003783f3800de09d200378021800de006e004782438011e11e6004784d38011e04fe0047810b8011e093a004780098011e008e004b81cb8012e05a6004b81a18012e1076004b81c58012e106e004b82758012e09e6004b835a8012e0ace004b826d8012e09ae004b82698012e099e004b82658012e0992004b82638012e12ce004b80148012e0c3a004b84ef8012e076e004b80b2820e2008f07250023c0a6c008f00050023c2654008f02570023c2774008f002d0023c1f9c008f04e90023c00dc008f09a70023c0794008f067b0023c11d4008f03d70023c2b14008f04170023c104c008f04870023c16e4008f08f30023c085c008f00130023c12a4008f04630023c1064008f049d0023c083c008f04610023c127c008f01e70023c0784008f02730023c010c008f046d0023c09dc008f001d0023c003c008f0a6f0023c0564008f04a70023c130c008f04c10023c011c0097052f0025c12f4009700550025c01440097004d0025c021c009702430025c030c009705ff0025c2324009700cd0025c09740097018d0025c1894009705d10025c022c0097004b007cc27dc01f30953007cc249c12b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x37806a800de003a00378007800de1486003784ca800de0d96003782c0800de09ba0037826c800de09aa00378268800de099a0037820b800de082a00378209800de0832003782d3800de098a0037814d800de08ba0037828c800de0a3600378184800de062a00378183800de099600378263800de077200378267800de09a60037826b800de113200378461800de02e60037826d800de005200378017800de0246003783aa800de006e004781398011e0012004782218011e0f92004780258011e04fe0047810c8011e008e004d800881fea009709950025c290c0097031b0025c1194009702930025c0c64009704630025c105c009704150025c104c009704190025c169c009704c50025c1464009704cb0025c133c009704d30025c135c009704db0025c159c009706b50025c13b4009700050025c15bc0097045d0025c1c94009706cb0025c1604009708990025c0a6c009702730025c110c009707430025c1404009704eb0025c003c0097043d0025c1b44009704610025c117c009708fd0025c1944009702870025c20ec009701090025c1ed40c65004780028011e1486004780078011e060e004780048011e0f920047818d8011e145a0047812f8011e086a004784ca8011e08ca004781498011e0632004782318011e082e0047820a8011e08260047820c8011e0b4e004782628011e0a32004782658011e099e004782698011e09ae0047826d8011e0ace0047835a8011e09da004782b78011e08ba) (ReplayFast.packedGroup 0 0xde002600378392800de09ca))))
def a9 : List (Nat × Nat) := [(9,0x7082b0146011), (27,0xac0518278080011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7250028c139400a300d50028c007400a3000f0028c29bc00a306cb0028c160400a304dd0028c136400a304d50028c134400a304190028c105c00a304150028c104c00a306f10028c149c00a302c70028c1b7c00a303410028c133c00a304c90028c134c00a304c70028c23a400a307330028c0144015f07d10057c1ddc015f09eb0057c1e54015f000d027b401460de2005182678014609a60051826b8014609b6005182b3801460d6a00518009801460682005183928014609ca00518365801460b0200518461801460eaa0051826e8014609b20051826a8014609a2005182938014609920051826380146058e00518474801460e660051823180146068a0051827580146003a0051836f80146008e0051801b8014601aa005184ca80146000a0051821e80146158a0051853780146082e0051820a8014608260051820c801460b4e005180118014600820051807a8014600a200af816d802be009600af81ec802be000e00af8285802be015e00c3806e8030e009a00c383118030e08f600c3823f8030e0ac600c3839d8030e04be00c382798030e04fe00c385248030e0f6600c3821381942015f03450057c118c015f06f10057c133c015f04d30057c135c015f04db0057c159c015f06b50057c13b4015f06cb0057c1604015f07250057c23b4015f045d0057c1404015f08e90057c1374015f04d90057c1354015f04d10057c149c015f04c90057c131c015f04eb0057c0b1c015f04e50057c003c015f09950057c0014015f043d0057c0a4c015f03470057c15bc015f04350057c0744015f0a490057c09c4015f01ad0057c1cec015f075f029440146068a00518231801460de2005182678014609a60051826b8014609b6005182b3801460d6a00518276801460e4a0051827280146132a0051800280146087a005185628014605260051821980146114e00518524801460e760051802680146068e005182b7801460cfa005180e78014603a2005184fc82322009b06cb0026c1604009b07250026c230c009b028f0026c05341509004b81328012e01ea004b80118012e0d96004b82c08012e0e4a004b83788012e099e004b82698012e1186004b844c8012e0026004b81a08012e09ba004b826c8012e09aa004b82688012e003a004b836f8012e000a004b85378012e0826004b816d8012e0cca004b81ec8012e000e004b81db8012e145a004b83118012e150a004b806f80d1a008f00370023c004c008f07250023c1394008f00d50023c0074008f000f0023c0014008f0a6f0023c1b2c008f05810023c1374008f04d90023c1354008f04d10023c104c008f01830023c0604008f00470025c1bc4009705270025c0b1c009706df0025c0d04009702db0025c0bd4009704cf0025c1324009703d90025c001c009703b70025c134c009704c70025c135c009708990025c230c009707350025c136c009706650025c008c009700f50025c1d5400970a2d0025c188c009709a50025c037c068d004780028011e006e004780c08011e0306004780098011e0e4a004782728011e01aa0047800e8011e001e004785378011e0d96004782c08011e09ba0047826c8011e09aa004782688011e0826004780238012e0a4a004b81958012e0dde004b81628012e05e6004b816c8012e0992004b82678012e07d2004b80088012e076e004b82638012e09a6004b84b38012e1132004b80148012e0046004b83328012e0f16004b85168012e0e6e004b81988012e07ba05768023c0014008f00370023c0604008f01830023c004c008f07250023c1394008f00d50023c0074008f000f0023c29bc008f00470025c2b7c009709650025c1e0c009707770025c001c0097070b0025c0afc009706f50025c004412cd004780238012e0772004b80028012e006e004b80c08012e0306004b80098012e0e4a004b82728012e01aa004b82748012e003a004b80078012e0d96004b82c08012e09ba004b826c8012e09aa004b82688012e099a004b80148012e005e004b80918012e0096004d81ed80136010e004d805780136009a0051817c801460ff20051824380146000e0051817d801460c820051831f801460b060051808380142009b00390026c003c009b07250026c0a64009b08330026c100c009900af81ed802be000a00af80be802be030600af8007802be0d9600af82c0802be09ba00af826c802be09aa00af8268802be099a00af820a802be082e00af8209802be0da200af8210802be083e00af820c802be110e00af8081802be125a00af8242802be0c8200af8003802be107200af82c680b72010f00390043c00a4010f000f0043c29bc010f07250043c0a64010f06cb0043c1444010f02ff0043c28ec010f05670043c0fa4010f00110043c20cc010f061d0043c02c40f250051801180146000a005180c08014602fa005180c18014614de00518365801460b020051826e8014609b20051826a8014609a20051826680146082e0051820a8014608260051820c801460b4e005183688014608420051820f80146009a0051828580146106e005183fc801460992005182c68014614f600518265801460f3e00518130801460a56005182168278a009b00390026c00a4009b000f0026c29bc009b04170026c1054009b04130026c1064009b05a70026c1c94009b03e90026c0044009b08330026c190c009b040b0026c2404009b09190026c1e4c009b04d30026c1e2c009b04cf0026c0edc009b04cb0026c13240a11004b84ca8012e000a004b821e8012e14de004b83928012e0826004b83f68012e0cca004b85168012e0726004b81bc8012e05da004b81818012e090e004b81db8012e07d2004b80088012e0f1603848023c0ee4008f00050023c00dc008f01810023c060c008f00130023c1c94008f04e50023c0354008f001d0023c003c008f09950023c10f4008f0a6f0023c0a6c008f02990023c104c008f009f0023c0024008f09650023c008c008f002f0023c1f24008f07ed0023c1994008f0a2d0023c0e4c008f02ed0023c23fc0605) (ReplayFast.packedGroup 3 0xc382648030e098e00c384d18030e0e6600c381da8030e0ef600c3816a8030e05a600c380a88030e018600cd839580336109a00cd800380336059a00cd83c9803360a1200cd824380336022200cd8219803360b7200cd842b8033614d600cd81f4803360f62070a8061c105c018704150061c104c018704190061c169c018707250061c096c018700150061c0044018707930061c1bcc0187070b0061c260c018700e30284402be001e00af8537802be0eee00af83c1802be15be00af8365802be0b0200af8392802be083200af820b802be082a00af8209802be0fa200af8312802be002a00af83c9802be0f2a00af83bd802be09a600af827b802be099e00af8263802be099604c88028c004c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc380578030e0eda00c380d68030e084200c3820f8030e04ba00c382f58030e12fa00c3855e8030e09d200c383b78030e017200c3805d8030e001e00c385378030e0eee00c381dc8030e0f0600c3856f8030e132a00c3821e8030e158a00c3820b8030e082a00c382098030e083200c382d38030e0d9600c382678030e0dce00c382658030e07a2) (ReplayFast.packedGroup 0 0xc380028030e008e00c3801b8030e0e4a00c382728030e002600c3806a8030e00a2))))
def a10 : List (Nat × Nat) := [(35,0xac0518284080011), (37,0x8882b014609802780b003a011), (38,0x19742c00a303f81e40c204f), (40,0xac0518100058011), (67,0x2220e0051827013006002400b4048011), (87,0x88028c0a004f01680a402200e), (97,0x18d02200ac0518100052011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7250080c13a4020304190080c118c020300370080c2654020300050080c10f40203029b0080c11a4020304810080c1394020300c30080c0394020300470080c03fc020300f90080c29a4020300bb0080c134c020306e70080c0f44020300130080c2634020304cf0080c132c020304c90080c02e4020301230080c03d40203002f0080c0514020300510080c03540203001d0080c003c02030ac50080c0744020305650080c0754020302970080c0944020305ff0080c1e44020301610080c13ac020305cd0080c04040207071d0081c28f409e50101806a8040614de0101820b80406082a01018209804060832010182d3804060e4a0101822e804060d6a01018239804060742010182b3804060df601018478804060dba01018375804060c8e010180808040e07320103806e8040e01ae010382848040e02ca050e8080c0ee40203000f0080c1c940203083f0080c15b40f2500ff84ca803fe000a00ff821e803fe085a00ff80d4803fe157a01d4807cc1c9401f300c3007cc039401f3073b007cc1ad401f30567007cc243401f304d3007cc014401f300bb007cc0ee401f300b9007cc048c01f30041007cc00bc01f30037007cc004c01f304e5007cc035401f304e9007cc007401f3000f007cc001401f30995007cc25bc01f30415007cc105c01f30413007cc1b4401f30267007cc118401f3045f007cc117401f30419007cc1b9c01f303d1007cc00cc01f3076f007cc25a401f3039b007cc20fc01f3069f007cc209401f30793007cc141401f30487007cc15b401f305a5007cc16dc01f30297007cc28fc01f30285007cc22f4073d00338373800ce05aa00338392800ce0e760033835a800ce0ace0033844d800ce0e6600338007800ce082a0033820b800ce082600338368800ce0832003383fb800ce10ea0033851c800ce100e0033831a800ce000600338019813da01cb04d30072c02ec01cb00b90072c010401cb00470072c00dc01cb07250072c13a401cb000f0072c001401cb09950072c25f401cb072d0072c288c01cb042f0072c22b401cb06e50072c1b9c01cb06e90072c01e40b0d00c380288030e017600c381dc8030e017200c3807a8030e008200c380178030e008e00c3801b8030e002600c383928030e09ca00c3806a8030e09d200c3800e8030e001e00c380028030e158a00c385378030e132a00c383658030e0b0200c3820b8030e082a00c382098030e083200c382d38030e08c600c3826b8030e113200c384748030e118600c3826d8030e090200c382b38030e0ef200c383bd8030e0d6a00c382888030e0e6600c382768030e0eaa00c3806180396099600e5826480396019a00e5839d80396049a00e58524803960e5a00e5851180396036200e5821980396086a00e58351803960a1200e58542803960e3a00e582ff80396000e00e5806f803960f9200e581148039608fe00e583ca803960b5e00e5807081afa019b06cb0066c135c019b04db0066c1de4019b04630066c159c019b06b50066c13b4019b07250066c1394019b09950066c0014019b043d0066c2b14019b02930066c0a54019b004d0066c1c74019b056f0066c10d4019b01cf0066c0744019b08c90066c06a4019b01a504fc4030e0d9600c3826b8030e09b600c383bc8030e08c600c382b38030e0d6a00c382768030e09d600c382c08030e0e4a00c384768030e08ba00c382808030e0ef600c384748030e09ca00c380078030e132a00c380028030e087a00c381498030e09ba00c3826c8030e09aa00c38061803360e7600cd8026803360e3a00cd82b780336086a00cd80e88033604e200cd80d6803360ebe05288061c133c018704630061c1b2c018704d70061c136c018707790061c13ac018705810061c1c94018708ed0061c1174018705670061c14040187077b0061c1394018704e90061c003c018700050061c2654018704dd0061c1364018704d50061c1cb401870a230061c10bc018705290061c14ac0187051d0061c2904018700790513402ee017200bb807a802ee008200bb8028802ee008e00bb801b802ee0e4a00bb8272802ee09d200bb8009802ee003a00bb8007802ee000a00bb84ca802ee0d9600bb82c0802ee09ba00bb826c802ee09aa00bb8268802ee082a00bb820b802ee082600bb8368802ee08c600bb822e802ee0a4a00bb8195802ee0dde00bb8162802ee065e00bb8264802ee099e00bb8275802ee098e00bb8269802ee09ae00bb8474802ee11da00bb826d802ee0e6600bb82b3802ee0a0200bb805d8030e0fe600c383968030e144600c382178030e0a5200c381908030e0a3a00c385208030e00f20aa4805dc0cbc01770463005dc1bbc017704cf005dc134c017704d7005dc136c01770567005dc1ad4017704ed005dc1b2c01770581005dc1c94017708ed005dc23a4017704dd005dc1364017704d5005dc134401770525005dc1324017704c7005dc0b14017704e5005dc13a40177000f005dc265401770005005dc10f401770293005dc0a5401770a69005dc013401770331005dc15bc01770435005dc074401770271005dc06b401770aa50294402e600a200b98392802e609ca00b9800e802e6001e00b98365802e60b0200b9826e802e609b200b9826a802e609a200b9805c802ee0a4a00bb8377802ee099200bb8267802ee098e00bb80b98134a01730051005cc011c01730037005cc004c01730725005cc1394017300d5005cc13a40173000f005cc265401730005005cc10f401730293005cc1b2c01730581005cc1374017304d9005cc135401730463005cc10840173041f005cc02bc0173025d005cc1db4017300bb005cc02e40187097d0061c1dbc018701ad0061c17ac01870abd0061c030c019b04d30066c135c019b08990066c05cc019b04db0066c131c019b05670066c1de4019b04c90066c1ad4019b05110066c13ac019b04cb0066c13b4019b073b0066c13cc019b052b0066c0544019b0a1f0066c052c019b01310066c296c019b004d0066c01fc019b056f0066c10d414c5) (ReplayFast.packedGroup 3 0xe5829580396106206f48061c02ec018700b90061c00bc018700230061c0144018700470061c00dc018707250061c1394018704e90061c0074018709950061c00140187043d0061c29bc018704170061c1054018704130061c1064018705a70061c10840187041f0061c030c01cb04d30072c133c01cb04cb0072c132401cb00e5007cc03fc01f306e7007cc03e4020303d10080c29a4020301030080c0404021304270084c10cc021305090084c001c021308310084c1b940213076f0084c0584021305eb0084c15ec021301c10084c07f4021309f30084c173402130a950084c2344021302610084c2954021306210084c0edc0a15010380078040e000a010381388040e035a010380d282b0a0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378365800de0b020037826e800de09b20037826a800de0e4a00378274800de006e004780238014600a200b9805c802ee005e00bb807a802ee017600c3806180396098e00e5826480396099600e582678039609a600e5826b8039609b600e582b3803960d6a00e5828880396019a00e5839d80396149200e5839680396144600e58219803960a52) (ReplayFast.packedGroup 0 0x378009800de003a00378002800de132a))))
def a11 : List (Nat × Nat) := [(25,0xc6858009704a01fc0b605702a014607e02780b4052011), (27,0x56028c080011), (102,0xcba16005602a01460a004f81fc0c2040), (127,0x1fc0b7051828013e040)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5180728014611ba005180c18014600a2005982698016615860059837480166115a0059843a801660512005981dd801660ba2005982e9801660522005981468016600c60059803580162006b0037001ac0014006b0475001ac010c006b0013001ac0074006b000f001ac1054006b0417001ac104c006b06d1001ac1c94006b0267001ac1064006b0333001ac2074006b073b001ac0b54006b039d001ac1fdc006b0719001ac0ee4006b06b5001ac01cc006b0085001ac159c006b0091001ac024c006b06fb001ac226c006b0807001ac24b4006b0939001ac20ac006b0003001ac1554006b003502d540396083200e5823180396132a00e5800280396087a00e5839280396053600e5823480396090200e585628039608c200e5822f8039608ba00e5820b80396082600e5812680396036200e580eb803960bfe00e58114803960afa00e58519803960ba200e582e980396090e00e5811f803960cda00e582ab8039603be02028015c02ec005700b90015c1064005704630015c2654005700050015c10f4005707250015c0a6c0057005f0015c11a4005704810015c00dc0057001d0015c2b14005702510015c11940057002b0072c06c401cb0aaf0072c17fc01cb01d70061c0604129d002b8002800ae145a002b84ca800ae04a2002b800e800ae006e002b8541800ae0086002b8009800ae001e002b821e800ae158a002b8537800ae082e002b820a800ae0826002b820c800ae0b4e002b8368800ae0e4a002b8199800ae103a002b839d800ae05aa002b83fb800ae0d6a002b80158030e00e600c382b38030e09b600c3844d8030e09ae00c382698030e099e00c382658030e099200c382638030e121200c384498030e011200c385078030e13f200c385178030e14aa00c383718030e0a1600c380048215201770995005dc00140177043d005dc1c940177029b005dc017c01770469005dc007401770037005dc2a0c01770043005dc004c0177000f005dc2b1401770a6f005dc105c01770415005dc104c01770419005dc169c01770463005dc229c017701a9005dc1ca4017709e3005dc115c01770261005dc111c01770941005dc02ec018704d30061c1ba4018708ad0061c133c018706e50061c01bc018704cb0061c1bbc018706f10061c1324018704c70061c1424018708b50061c030c01cb02d50072c297c01cb09090072c094401cb04650072c022401cb07270072c283c01cb01810072c05bc01cb0ae90072c084c01cb05b902ba4030e083200c382318030e090200c3800e8030e006e00c380028030e150600c380218030e002600c380078030e14de00c384ca8030e049a00c380db8030e051200c381148030e141e00c384fb8030e13de00c381698242201770463005dc106401770995005dc00140177043d005dc1c940177029b005dc017c01770469005dc06a4017709e3005dc1ca401770457005dc111c0177028d005dc12040177001d005dc00dc01770a83005dc004c0177000f005dc1b2c017704d7005dc26ec017704db005dc0fb401770567005dc13ac017706b5005dc14440177073b005dc093401770239005dc08fc017701b7005dc11d401770289005dc08a4017700d7005dc13cc017709f3005dc246c0177028b005dc2b540177013f023e402e6083200b98231802e6132a00b98002802e6087a00b98392802e6053600b9802f802e608d200b98240802e6003a00b9801b802e6150600b98021802e6002600b98007802e614de00b98365802e60b0200b9826e802e609b200b9826a802e6064200b981a5802e6059200b98373802e6066e00b98295802e606ca00b98269802e6099600b98217802e6036200b9826b802e611d200b98264802e611ba00b9826d802e6098e00b982b3802e6121200b98044802e6141e00b985578273200bf001d002fc00dc00bf0005002fc2a0c00bf0043002fc004c00bf000f002fc29bc00bf06cb002fc160400bf04dd002fc136400bf0725002fc10cc00bf042d002fc070c00bf0435002fc009400bf0475002fc011c00bf005f005cc0d8401730321005cc0d2c017302c9005cc1b9c01730337005cc0d940173015b005cc134c0173042f005cc23a4017308dd005cc24240111005f801b8017e000a005f821a8017e08ea005f80e18017e004a005f80dc8017e038e005f82168017e0866005f80e28017e003a005f85418017e0086005f80098017e132a005f821e8017e082e005f820a8017e0826005f820c8017e0b4e005f80288017e09a6005f82678017e0dca005f844f8017e10ea005f82658017e0dde005f83788017e0992005f82848017e120e005f84188017e141e005f838c8017e02b6005f802f802e6045200b9810e802e6142600b982e9802e6051a08f48028c011c00a3001d0028c00dc00a300050028c2a0c00a300430028c004c00a3000f0028c29bc00a306cb0028c160400a304dd0028c136400a307250028c135c00a308e90028c136c00a305670028c1dec00a306b50028c273400a3073b0028c10bc00a308dd0028c022400a30051005cc0d3401730323005cc242406710051800780146006e005180218014614de00518365801460b020051826e8014609b20051846e8014601120051804c80146012e0051804a8014609ae0051826d801460ef6005183928014611da0051847480146003a0051826a8014609a20051820c80146082e0051820a801460826005185068014600a200b9836f802e6063e00b9844982a9200a300370028c010c00a3000f0028c29bc00a304190028c105c00a304150028c104c00a30051005cc0cd401730893049e4014601260051804880146001e0051820c80146082e0051820a801460826005184848014607720051816e80146107a005183e2813da008f00370023c010c008f00130023c0074008f06cb0023c1604008f04dd0023c1364008f04d50023c1344008f04c70023c1bd4008f04c90023c132c008f05270023c1494008f04cf0023c14ac008f05290023c134c008f09070023c135c008f09cd0023c159c09b5) (ReplayFast.packedGroup 3 0xf001ac0074006b0333001ac004c006b0a0f001ac1054006b0417001ac104c006b06d1001ac1064006b081d001ac0584006b0763001ac0a24006b09ef001ac248c006b01ad001ac118c006b0995001ac10f4006b0725001ac0a6c006b005f001ac11a4006b0481001ac010c006b0365001ac2564006b0941001ac2954006b0ab3001ac0c14006b02ef001ac0044006b0867001ac21340f25002b820c800ae08c6002b84ca800ae000a002b821e800ae0e4a002b814d800ae00be002b8234800ae0902002b814c800ae006e002b814e800ae003a002b8541800ae0086002b8007800ae0d96002b82c0800ae09ba002b826c800ae0176002b805c800ae00560035801a80146049a00518217801460362))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8002800ae087a002b8392800ae0536002b8231800ae0832002b802f800ae08d2002b8240800ae005600358396800d602c2003580d6800d612460035801a801460b52005184538014613da0051852f8014614e20051823281c9a006b002b001ac1cb4006b073b001ac1ad4006b0567001ac00dc006b0a6f001ac0014006b076f001ac0e6c006b) (ReplayFast.packedGroup 0 0x2b801b800ae132a))))
def a12 : List (Nat × Nat) := [(21,0x19e0ac051827c0fc011), (35,0x2c083e016c0ae056028c130011), (97,0x3d01820bc051828413e041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d90000c1354000304d10000c1c94000304210000c107c000304170000c1054000304130000c0974000306130000c179c0003022b0000c0a2400030a0f0000c27cc0003005f0000c08fc000302490000c111c0003003f0000c011c000301790000c013c000304870000c1ecc0003027f0000c0214000300630000c18ac00030001005cc001c017309a1005cc1b7c01730783019440216158a0085848d80216130e038a8031c048c00c700f50031c001400c704750031c29bc00c704150031c105c00c704130031c1b4400c704630031c106400c700570031c20d400c700dd03224015e000a0057823a8015e001e0057856a8015e147a005782698015e099e06ee8027c117c009f04150027c1564009f08b10307400fe000a003f801b800fe0026003f800e800fe141e003f84ca800fe087a003f8392800fe146a003f813a800fe090e003f8034800fe007e004f802b8013e0246004e8023c2654008f00050023c10f4008f0ac50023c1c94008f029b0023c105c008f04130023c181c008f06150023c07d40b71004582318011608320045824d80116000a004580d880116132a0045812680116115e004580228011e08e2004782e58011e00b2004782e88011e0ba60047811f8011e08ae04468022c0014008b01b10022c2654008b08af0022c118c008b04190022c126c008b042f0022c0934008b001d0022c00dc008b0a830022c004c008b043d0022c2b14008b07250022c1184008b045d0022c105c008b04150022c00f4008b04470022c19ac008b00470022c1734008b025d0022c184c008b00590022c0664008b05d10022c174c008b00850022c0a34008b02370022c114c008b04750022c1574008b00630022c02e4008b0045005dc1804017705b7005dc121c01770069002b402e6002600b9800e802e605b600b98173802e605b200b9806a802ba00c700050031c00dc00c700130031c007400c70a0f0031c010c00c7000f0031c29bc00c7008b0031c022400c70063005cc0b7c0173006d01704018e0272006380118018e000a0063801b8018e00260063800e8018e141e006384ca8018e087a006385378018e0e4a006382308018e08ba006382118018e083a006380228018e0856006383008018e04be006382db8018e090e006384bc8018e0f12006382f68018e064a0063808380dd200af000f002bc29bc00af06cb002bc160400af04dd002bc136400af04d5002bc134400af0417002bc105400af0413002bc106400af05a7002bc131400af062b002bc260400af0007040a4011e04f2004782178011e082e004780028011e03620047801e8011e0cd6004781318011e132a004784578011e049a0047800e8011e006e004785418011e0086004780098011e087a004783658011e0b020047826e8011e09b2004783928011e08c20047822f8011e04c2004785268011e08ae004780b28011e0ba6004782e78011e0512004781488011e00d60047823a8011e010a004780318011e0c22004780238015e11ba005781198015e15260057812d8015e0172005784e68015e02b6005782b38015e0d660057802b802ee071200bb844d81cca0173042f005cc265401730005005cc09340173001d005cc00dc01730a83005cc010c0173000f005cc29bc01730a81005cc02240173008b005b4018e000a006380cc8018e00c6005e8042c2654010b00050042c10f4010b04230042c1074010b01710042c090c0855006b8232817d200c700050031c00dc00c700130031c007400c70a0f0031c010c00c7000f0031c265400c7043d0031c29bc00c707250031c118400c7045d0031c108c00c7041d0031c11d400c700450031c10ac00c706010031c097c00c702870031c16dc00c704870031c01a400c70ab10031c023400c701250031c022400c7062f0031c0d8c00c7006d01b540116000a0045801b8011600260045800e80116141e0045800780116132a0045821e80116158a00458537801160d96004582c08011609ba0045826c8011609aa0045826880116082e0045820a8011608260045820c801160b4e00458262801160e4a00458214801160516004582c8801160f660045812d8011604ea004582438011600d2004584bc80116008a0063840a8018e0686006381ba8018e077208508022c00dc008b001d0022c011400c701070031c04140e6d005f80028017e006e005f80098017e003a005f85078017e001e005f85378017e0d96005f82c08017e09ba005f826c8017e09aa005f82688017e099a005f820a8017e082e005f82098017e0da2005f820c8017e05b6005f816c8017e05be005f841c8017e05c2005f8036827ba007b0995001ec0014007b024d001ec117c007b0445001ec08fc007b045b001ec173c007b05b30336400d600560035800e800d6006e00358002800d6150600358009800d6001e003584ca800d6087a00358562800d60e4a0035814d800d608c600358230800d608ba0035820c800d6114e00358216800d6035200358394800d613c6003580b3800d608d200358146800d6088e0035801a800f6049a003d811c800f6115e003d824d800f6047e003d823a800f6036e003d8144800f600a2003d8393800f60516003d802c800f60b96003d822d800f60b62003d8143800f60466003d8507800f60bfe003d82db800f6090e003d8034800f6007e003d8317800f6007a005f809f8017e12f2005f834880b8a00b30ac5002cc105c00b30415002cc06340c25005184ca80146047e0051800280146049a0051810982962006b0463001ac1064006b0995001ac0014006b043d001ac1c94006b029b001ac10b4006b0469001ac06a4006b09e3001ac059c006b0447001ac09f4006b08a7001ac16a4006b002b001ac004c006b001d001ac003c006b0a6f001ac1b2c006b0581001ac1054006b0417001ac104c006b06d1001ac0ccc006b073b001ac209c006b0395001ac297c006b074b001ac1ad4006b0465001ac28b4006b09af001ac1c9c006b025f001ac0364006b016f001ac084c006b0787001ac096c0ae9) (ReplayFast.packedGroup 3 0x182318000608c20001822f8000608420001820f8000608320001820b8000609360001802280006084e000182198000603860001821a8000608ea00018000800fe0b96003f82e6800fe0bd6003f8131800fe007a003f8335800fe08de003f846e800fe08ae003f82e9800fe0b9e003f8144800fe0c22003f8148800fe15d2003f853a800fe02b6003f8044800fe0132003f807e800fe1296003f84f0800fe00fe03688000c00dc000300050000c0114000304350000c11d4000301c30000c10cc000304270000c1094000304630000c10640003049b0000c06c40003042f0000c26540003024d0000c004c0003001d0000c003c0003043d0000c2b1400030a6f0000c1b2c000305810000c13740003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1dd001fc112c007f044d001fc2264007f07ed001fc1d94007f08c1001fc17bc007f04d3001fc1ba4007f015b001fc16dc007f0291001fc1b9c007f07d7001fc25741159000180028000603620001821780006132a0001812680006003a0001801b80006150600018021800060026000180078000614de00018365800060b020001826e8000609b2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9950000c00140003043d0000c29bc000307250000c0a6c000302990000c1b2c000305810000c11840003045d0000c104c0003024d0000c10bc00030001001fc076c007f) (ReplayFast.packedGroup 0 0xc00dc000300130000c003c0003))))))
def a13 : List (Nat × Nat) := [(0,0x7f833816c0ac051828013e011), (26,0x2dc1580a3050027c0fc011), (30,0x3fc1bc0db05f02d814609b), (40,0x1fe0db05f028c14009d), (43,0x17007c02a014608003881b80a0041), (44,0xef06702c414608f), (53,0x2000fd07c83d81b00b8), (66,0x1e00e0067028c0a2011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7630019c283c0067083b0019c0a24143d002b8521800ae0e86002b822e800ae082e002b820a800ae0826002b820c800ae0b4e002b8262800ae0a32002b8265800ae099e002b8269800ae09ae002b826d800ae0ace002b8280800ae0d96002b82c0800ae0e4a002b8474800ae09ba002b826c800ae09aa002b8268800ae099a002b828d800ae098e002b8231800ae0632002b8275800ae0586002b8007800ae0616002b8553800ae14820aa48011c1b2c004705810011c1c9400470a430011c105c004704150011c104c004704190011c169c004704c50011c0004004705190011c132c004704cf0011c134c004708e90011c00dc0047001d0011c0c1c004703d30011c1374004704d90011c1354004704d10011c13340047051b0011c131c004703090011c0b0c004700430011c003c00470a6f0011c008c0057002b0019c0c2c00670aa70019c24240111002b8000800ae1486002b8015800ce063600338011800ce0d96003382c0800ce0e4a0033820b800ce082a00338209800ce0832003382d3800ce098a0033828c800ce099600338267800ce09a600338474800ce06120033800e800ce060e003381dc800ce006e003381e9800ce09ba0033826c800ce09aa00338268800ce099a0033828d800ce098e0033818e800ce058600338021800ce002600338007800ce000a00338537800ce0da200338231800ce045e003384ae800ce0ec60033841d800ce0d720033812e800ce12360033802a800ce107e00338017824da005704630015c106400570a430015c00040057031d0015c1c94005706cb0015c1604005704170015c1054005704130015c169c005704c50015c1464005704cb0015c133c005704d30015c2264005704990015c2654005700050015c0934005700370015c00740057043d0015c2b14005704650015c1edc0057002b0019c06f400670aaf0019c17fc006709f30019c08bc0067023f0019c174c006702370223400ae0046002b8365800ae0b02002b8392800ae1486002b820b800ae082a002b8209800ae0832002b82d3800ae098a002b8000800ae0a32002b8265800ae099e002b8269800ae11d2002b801b800ae003a002b8183800ae07a6002b826e800ae09b2002b826a800ae09a2002b8266800ae0a36002b8263800ae063a002b8184800ae0586002b8021800ae001e002b8002800ae158a002b8537800ae12fe002b84a2800ae0616002b848480222004704630011c106400470a430011c00040047031d0011c1c94004706cb0011c1604004704170011c1054004704130011c169c004704c50011c1464004704cb0011c133c004704d30011c2264004704990011c135c004704db0011c159c004708e90011c1374004704d90011c1354004704d10011c13340047051b0011c131c004702c30011c00dc004700130011c00740047000f0011c0014004709950011c0a6c0047045d0011c283c004709cd0011c2574004702290011c15f4004707b70011c2abc0047030b0011c19fc0047030d0011c06f4004708930011c25d400470285054f40006006e0001802180006003a0001800780006132a0001800280006087a00018015800060002002380618008e0306002380c08008e08ca0023823a8008e00660023801a8008e0046003f8194800fe067e003f8173800fe05fa003f81dc800fe01ba003f81db800fe1152003f83e682272004700050011c0604004709950011c00dc0047043d0011c030c004704650011c00cc004701830011c004c0047001d0011c003c00470a6f0011c1b2c004705810011c1374004704d90011c1354004704d10011c03540047003f0011c008c008b05270022c0b1c008b06df0022c0b6c008b004b0022c1324008b00070022c131c0e69003f8009800fe01aa003f800e800fe001e003f8537800fe0d96003f82c0800fe09ba003f826c800fe09aa003f8268800fe099a003f820b800fe082a003f8209800fe0832003f82d3800fe05e6003f8285800fe0582003f837b800fe0ff2003f8264800fe000e003f8265800fe0e6a003f8267800fe01ea003f803f8134a004700050011c060c004701810011c00dc004709950011c10f4004700c30011c1194004704750011c00cc004700350011c0714004701c90011c004c0047001d0011c003c00470ac50011c29bc004707250011c0a6c004704170011c1054004704130011c1064004705a70011c00440047003f0011c008c008b00f50022c01fc008b04d30022c133c008b04cb0022c2554008b04c90022c239c008b06990284400fe0026003f806a800fe000a003f801b800fe039a003f800e800fe001e003f8537800fe016e003f8312800fe04ba0922801ac004c006b001d001ac003c006b0a6f001ac0cac006b0341001ac0ba4006b02ff001ac0e24006b03b9001ac001c006b0851001ac0044006b00d5001ac021c0c350033801b800ce000a0033823a800ce00260033800e800ce158a00338537800ce0e4a00338231800ce08ba00338507800ce01020033838c800ce139a003380ad800ce12ba003382b3800ce0722003381a0800ce1426003381aa800ce05fe003381c4800ce0eda0033837d800ce124a00338275800ce10ba0033852081b720003002b0000c0074000300370000c001400030a830000c010c000300130000c26540003043d0000c1b2c000305810000c1054000304170000c104c000306d10000c1c94000304190000c00d4000300010019c0ccc0067081d0019c1cec006708270019c0b54006703950019c1ad4006700d50019c2634006705670019c136c0067089b0019c135c006704d30019c133c006704cb0019c1324006704c70019c1ccc006700af0019c00bc006700390019c0104006700f50019c00cc007f01ad001fc00fc008b00450023c0a5c008f0a0f0023c066403ad004581dc80116001e00458537801160e4a0045814c80116141200458323801160f26004580048011601520640801fc0e54007f0005001fc29bc007f0433001fc10d4007f02ef001fc11d4007f0719001fc03740c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23828d8008e098e002381848008e0586002380078008e000a002385378008e05360023814c8008e01aa0023814e8008e02e6002383998008e13560023805f8008e01ea002384488008e0f1a07408000c00dc000300130000c00740003000f0000c001400030ac50000c290c000306cb0000c1604000304dd0000c1364000304d50000c1344000304cd0000c105c000304150000c104c000304190000c169c000304c50000c1b44000307250000c118c000300010011c1464004702c30011c146c004703090011c0c1c0047031d0011c132c004704c70011c133c004704d30011c23a4004700230015c0c4c005704930015c0354005701730015c1ccc005700410015c048c0057002b0019c25740067) (ReplayFast.packedGroup 2 0x8e0d96002382c08008e0e4a002385218008e082e0023820a8008e08260023820c8008e0b4e002382628008e0a32002382658008e099e002382698008e1186002380008008e00260023818a8008e09ae0023826d8008e0f2e002384748008e006e002380aa8008e09ba0023826c8008e09aa002382688008e099a))))
def a14 : List (Nat × Nat) := [(0,0x56028c0fc011), (17,0xac051827809e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338288800ce0ace0033826d800ce09ae00338269800ce003a00338195800ce077200338011800ce006e00338002800ce006a00338372800ce02c2003383b1800ce0ede00338144800ce0066038e801ac1b2c006b0013001ac1444006b0567001ac136c006b04d7001ac134c006b04cf001ac132c006b04c9001ac131c006b0725001ac226c006b001d001ac0cac006b02d1001ac00dc006b0005001ac008c006b0a83001ac0004006b0043001ac003c006b0a6f001ac01dc006b09090044400ce002a0033801b800ce008600338009800ce001e0033848d800ce022208568015c008c005700010015c00dc0057001d0015c003c005700050015c29bc005706cb0015c1604005704dd0015c1364005704d50015c1344005704170015c1054005704130015c1064005705a70015c1314005701550015c00ac006702750019c032c006700150019c27ec0067061b0019c0974006703a70019c00cc006b09a1001ac1e0c006b0019001ac0ecc006b0329001ac0c7c006b076f001ac1d8c006b0815001ac0a24006b0111001ac178c006b012b0317400ce001e00338537800ce13f600338065800ce002a0033830d800ce074e0033812c800ce04ba00338000800ce006e003380aa800ce00460033814a800ce0086003384ca800ce000a0033821e800ce148600338392800ce053600338231800ce08c20033822f800ce08420033820f800ce0832003381dc800ce117e00338019800d6035a00358491800d60ec600358144800d6007e003582f5800d60386003580cc800d608d20035824a800d6006a004582408247a007f0111042b400d607720035800a800d60e4a0035814c800d6053600358050800d6014600358000800d6006e003580aa800d6003a00358002800d6004600358541800d6008600358009800d6001e00358537800d604ce00358044800d61416003584f7800d6012600358075800d601de003581cb800d605a600358321800d6076605508019c0ee4006700150019c1c94006702990019c0a6c006700a30019c09d4006700010019c00dc006701550019c0074006700050019c008c00670a830019c010c0067000f0019c26540067043d0019c29bc006706cb0019c1604006704dd0019c1364006704d50019c118c0067045d0019c1064006704130019c042c006704330019c229c006701830019c11a40067086f0019c110c006700890019c282c0067095b0019c024c006700ef0019c111c006706430019c26ec006708ad0019c06941281002b8000800ae006e002b80aa800ae003a002b8002800ae0046002b8541800ae0086002b8009800ae001e002b84ca800ae087a002b8537800ae0e4a002b814d800ae0532002b8365800ae0b02002b8231800ae08ba002b8211800ae0842002b83c9800ae0e6e002b83ca800ae0ace002b83bc800ae0772002b8269800ae0d6a002b8275800ae005600338053800ce074a00338052800ce0f0a0033856f800ce0a02003383cb800ce113a0033848d800ce09e6003383b7800ce0dca0033803b800ce0db200338427800ce0cc200338374800ce0522003380d280682005707250015c1b2c005705810015c1e54005704d30015c133c005704cb0015c1324005704c70015c118c005707930015c1de4005704eb0015c159c005706b50015c1dec0057001d0015c1cdc005700010015c00dc005701550015c0014005700230015c2a0c005700430015c004c0057000f0015c29bc0057002b0019c00d40067089d0019c00cc007f06e5001fc24240b350035806a802ba006704cf0019c132c006704c90019c008c006700010019c00dc006700130019c003c006700050019c29bc006704170019c1054006704130019c1064006705a70019c1dbc006701610019c13cc006707630019c246c006708cb0019c0a24006705090019c247413dd002b8392800ae0d96002b82c0800ae0f2a002b8269800ae099e002b8265800ae0992002b8263800ae08c6002b83c9800ae0ef2002b8275800ae0ace002b835a800ae0ef6002b800e800ae0e6e002b848a800ae0046002b8000800ae052a002b801b800ae0026002b8007800ae000a002b8537800ae0832002b820b800ae082a002b8209800ae04ba002b8449800ae0e66002b8372800ae113a002b83b7800ae1246002b83b1800ae0902002b8279800ae0512002b84f7800ae00ea002b803882482004700010011c00dc004700430011c004c0047001d0011c003c004700050011c29bc00470a430011c1b2c004705810011c1374004704d90011c1354004704d10011c1334004704170011c1054004704130011c1064004705a70011c1314004707250011c0a64004706d10011c118c004705190011c0b0c004703190011c146c004703090011c0c54004703070011c132c004704eb0011c131c004701550011c0f4c004703b90011c133c004704d30011c135c004708e90011c230c004704db0011c1e5c004700230015c0c4c0057002b0019c00cc006b025d001ac224c006b030b001ac1d8c006b0289001ac08b4006b083b001ac246c006b0ac9001ac04a4006b012b001ac04c4006b083f001ac28240e8100338365800ce0b0200338392800ce14860033820b800ce082a00338209800ce0832003382d3800ce098a0033828c800ce099600338267800ce09a600338474800ce09ba0033826c800ce09aa00338268800ce099a0033828d800ce098e00338161800ce001e00338537800ce13f6003383a0800ce01a209368015c1b2c005705810015c1c9400570a430015c105c005704150015c104c005704190015c169c005704c50015c1464005704cb0015c133c005704d30015c230c005700010015c004c005703150015c135c005704db0015c1e5c005700370015c0074005703070015c0f4c005701550015c0c24005700430015c003c005700050015c2b1400570a6f0015c0a640057008b0015c00e4005700f50015c166c005706550015c022400570a090015c0c2c0057030d0015c09c4005707410015c27c4005709ed0015c1dcc1375) (ReplayFast.packedGroup 3 0x2b8232800ae086a002b8516800ae0eca002b8061800ae15d2002b8328800ae0442002b84db800ae0e4e002b8108800ae108a002b8364800ae02ca0688800ac008c002b0001000ac0a54002b0037000ac004c002b001d000ac003c002b0995000ac0014002b043d000ac2b14002b0725000ac1b2c002b0417000ac104c002b002b000ac1444002b0373000ac159c002b0487000ac136c002b0793000ac16e4002b04d7000ac0054008b04d30022c133c008b04cb0022c1324008b04c70022c0314008b03890022c00cc008b02970022c283c008b07190022c1194008b04350022c28b4008b021f0022c030c008b0af30022c28bc008b08210022c1c9c008b016f0022c084c0ae900338365800ce0026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4581dc8011606aa0045826d8011609ae0045826980116099e004582658011609920045826380116008a004781c48011e0ede004781c78011e00d2004783888011e107e0047809481f3a008b00d50022c1ccc015d002b8562800ae082a002b8209800ae0b92002b814a800ae132a002b8002800ae087a002b814b800ae141e002b838c800ae02aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35800a800d604e600358015800d60e4a0035814c800d605360035804f800d6013a00358002800d6150600358365800d60a2200358168800d606560035801a801160ace) (ReplayFast.packedGroup 0 0xd6003a00358009800d6006e00358000800d60046))))))
def a15 : List (Nat × Nat) := [(10,0x2200ac051812005a011), (17,0x56028c13c011), (21,0xe006402b01500a304f82040fe041), (25,0x6782b0146080030013405a011), (26,0x2200ac051818005a011), (31,0x100071037014009a03c01800b404800c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f10008c0d04002304cf0008c0554002304d30008c135c002308c30008c136c002307970008c0074002300fd0008c0044002b0795000ac032c0029001d8392800760d96001d82c0800760016001d837880076099e001d8269800761132001d800080076006e001d8009800760682001d80aa80076003a002b8002800ae0046002b8541800ae0086002b8007800ae14de002b820a800ae082e002b8209800ae0da2002b8231800ae0832002b82cd800ae0caa002b8044800ae1032002b819b800ae04e2002b8038800ae085a002b84f6800ae0672002b84a08111a002b06f1000ac133c002b04d3000ac135c002b04db000ac1b2c002b0581000ac1c94002b08c3000ac2264002b04fb000ac0014002b0a6f000ac2654002b0483000ac216c002b00e7000ac0384002b02db000ac0bd4002b04ff000ac060c14d9000b800e8002e006e000b80028002e0046000b85418002e0002000b80218002e001e000b85378002e0016001580458005600720015807a800560056001580178005602aa001582cd800560caa001580448005604e20015803880056002a00338019800d6019600358007800d6000a00358537800d60e4a0035814c800d60d960035843e800d60f2e00358504800d610b600358190800d6114e02d88019c0014006706cb0019c1604006707250019c118c006704190019c2454006707950019c134c006706e90019c1b94006706e70019c25040067042d0019c27b4088d002f8005800be0056002f805f800be0072002f8017800ce003a0033801b800ce000a00338011800ce150600338000800ce052a00338021800ce002600338007800ce132a00338392800ce05360033814c800ce082a0033820b800ce082600338368800ce0d9600338231800ce08c20033822f800ce08ba0033820c800ce0a2200338168800ce072200338195800ce06e6003382b3800ce09d6003381dc800ce03b60033837d800ce0f260033836e800ce105e00338466800ce050e00338088800ce015a00338087800ce106a00338278800ce04aa00338281800ce110e0033801a800ce00660045838c80116043e08bc801ac136c006b04d7001ac134c006b04cf001ac132c006b04c9001ac131c006b0725001ac226c006b0001001ac0a54006b0013001ac1bb4006b098d001ac1ccc0179002b807a800ae0116002b800e800ae006e002b8002800ae0046002b8541800ae0002002b8021800ae0026002b8007800ae14de002b8365800ae04e6002b8015800d6011200358138800d600ea0035803b800d600e20035800a800d60ace0035800881442002b0005000ac1c94002b0463000ac1064002b04db000ac2434002b04d7000ac134c002b06e9000ac1b94002b06e7000ac2504002b042d000ac27b4088d0011806880046003a0011800980046006e0011800080046004600118139800460056001183928004605360011814c800460136001184ca80046000a0011821e8004614de00118149800460d96001182318004608be0011822e800460826001182b3800460ef2001183cb8004610e60011835a8004609060011846a800461432001182768004604fe001183f68004608ea001182b7800460b82001182218004608ca06508005c008c001700010005c00dc001700130005c0074001709950005c00140017043d0005c29bc001702930005c1b2c001705810005c1374001704d90005c1354001704d10005c1c940017029b0005c0a64001704630005c117c0017045d0005c0054001702730005c026c0017002b0005c00d4001700d10005c0114001705670005c1de4001707970005c1ad4001704eb0005c13b40017000b0008c1324002304cb0008c1494002304cf0008c0ee4002300090008c134c002307cb0008c23e40023025d0008c0044008f08730023c120c008f08d50023c2864008f027f0023c11d4008f056f0023c1704008f0465032840046003a0011800980046006e0011800080046004600118139800460056001180028004615060011802180046001e00118537800460d96001182c08004609ba0011826c8004609aa0011821080046083e0011807e8004601ee001182cd8004601120011841f800460a52001181388004609e6001180cc817aa001706cb0005c01140017077b0005c0054001700350005c03440017001d0005c004c001700370005c0004001700230005c09cc0017002b0005c1c94001702990005c0a6c0017009f0005c119c0017000f0005c001400170a6f0005c1604001704dd0005c1364001704d50005c1344001704170005c1054001704130005c1064001705a70005c13140017045f0005c1174001704c70005c24dc0017025d0005c224c001707330005c002c002303270008c0c7c002303290008c1d8c0023076f0008c0094002302890008c2054002305c10008c070c00230a190008c21cc002301310008c014c00ad000b80078002e0d96000b80228002e0ef6000b800a8002e006a000b80688002e14de000b83928002e0532000b814d8002e013e000b82638002e126e000b800e8002e0026000b801b8002e0002000b80118002e04e6000b80158002e000a000b85418002e052a000b80218002e082e000b820a8002e0826000b820c8002e0b4e000b81dc8002e0012000b830d8002e0022000b80058011e0a160047827b8011e14aa004781d58011e0c7e004780488011e01ee004780448011e10e6004780388011e12b20047806d8011e114e02e08022c0054008b00350022c0344008b001d0022c004c008b00370022c0004008b00230022c09cc008b002b0022c1c94008b04670022c0014008b0a830022c010c008b000f0022c2654008b043d0022c29bc008b04170022c1054008b04130022c1064008b05a70022c136c008b06f30022c135c008b04d30022c133c008b04cb0022c1bbc008b04c90022c0024008b061b0022c096c008b00110022c142c008b01810022c2954008b02190022c038c008b06e90022c1824008b05090022c01c4008b025f0022c036c008b06230022c02340111) (ReplayFast.packedGroup 3 0x1383928004e05360013814c8004e082e0013820a8004e08260013820c8004e0b4e001380598004e01ce0013830d8004e0a160013812c8004e1012001382da8004e14da0a4c8008c032c0023000f0008c001400230a6f0008c1c94002302990008c105c002304150008c104c002304190008c169c002306470008c120c0023027b0008c02cc002300e70008c186c002308bf0008c142c002302590008c16d40a11000b83928002e0532000b814d8002e0142000b82c18002e052a000b80078002e14de000b83658002e08c6000b82b38002e0ef2000b83cb8002e0d6a000b82758002e09e6000b83b082162000306cb0000c1604000307250000c004c000300370000c0004001700230005c002c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13814c8004e0536001380518004e0116001380478004e001e001385378004e132a0013800980076002a001d82858007613ca001d838980076118a001d84298186a002b0005000ac060c002b0995000ac1c94002b029b000ac118c002b0419000ac2024002b0a6d000ac0594088d001380028004e0306001380658004e001e001385378004e132a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1382658004e0992001382638004e14860013820b8004e082a001382098004e0832001382d38004e098a0013828c8004e0e4a001382338004e0dc6001384868004e0196) (ReplayFast.packedGroup 0 0x13826d8004e09ae001382698004e099e))))))
def a16 : List (Nat × Nat) := [(0,0x2b0146011), (5,0x35785041e00a304001fc0c204d), (8,0x16a02c011005182000c205e0268104052011), (9,0x1ab82820a304c818409a011), (10,0x1a80c9051827c13a099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782848011e11a60378800fc09ec003f0ac5000fc1054003f0413000fc1724003f0283000fc003c003f0005000fc192c003f0a73000fc21d4003f0617050e40046000a00118000800461332001184f48004604d2001183928004605360011814c800460056001180078004614de001184ca8004612de0011822f8004608ba0011821080046083a0011814a800460022001f82728007e09d2001f80638007e01e2001f84b48007e003e004782418011e0c8e0047813d8011e006a004780128011e0eda004780228011e03b2004783cd8011e0046004782e08011e00820047833d8011e14be004784d28011e09a6004783ce8011e14ba0047843a8192a008b076d0022c0014008b00010022c2664008b096f0022c0a54008b09690022c00d4008b027b0022c03c4008b00c70022c27a4008b000f0022c118c008b00370022c0514008b00410022c048c008b07910022c13ac008b00390022c0d5c008b032d0022c0b4c008b04f30022c26e4008b09110022c2954008b007b01b5400e60e4a0039814c800e6001e00398002800e6132a00398317800e60c6200398058800e6050a00398193800e60cf60039851e80e12006f027b001bc0014006f0001001bc2664006f09e9001bc1c94006f0299001bc1b2c006f0581001bc00ac006f000f001bc29bc006f0421001bc1074006f0625001bc18ac006f025b001bc02cc006f0259001bc02ac006f05bf001bc0e04006f0327001bc0d44006f0795001bc0a1c006f08cb001bc134c006f02e5001bc185c006f0875001bc29740fbd002580028009603220024801ac0014006b0001001ac2664006b09e9001ac003c006b0a43001ac0c1c006b0acf018b4007e000a001f80008007e1332001f84b78007e052a001f84b48007e13d2001f80078007e1486001f807a8007e0046001f801a8007e003e0037800d800de0eda003784d0800de032200378012800de159e0316801ac03d4006b0023001ac003c006b0adf001ac04c4006b0005001ac0004006b0999001ac27a4006b0725001ac0a6c006b0299001ac00ac006b0a6f001ac290c006b0421001ac1074006b0625001ac18ac006b025b001ac16fc006b0287001ac1e64006b032d001ac0c5c006b0017001ac0e04006b0003001ac1f44006b0007001ac1624006b070b001ac0dd4006b02eb001ac076c0029002380008008e0056002380078008e000a002385378008e132a002382108008e083a002383cd8008e0ab6002380c88008e04b6002383b681892002302950008c0014002300010008c2664002309e90008c2654002302930008c1c940023029b0008c1b2c002305810008c00ac0023000f0008c118c0023045d0008c1064002304130008c008c002304d70008c2264002308ed0008c136c002305670008c1b34002306b50008c13b4002304eb0008c13cc002307610008c034c00230011001ac04c4006b062f001ac18c4006b0a29001ac015c006b0287001ac0a14006b056f001ac1194006b08bd001ac28c4118100118002800460002001184cc8004609ae0011826d800460ace0011835a8004608c6001183668004609d6001182798004601a600118365800460b0200118392800461186001183cb8004611320011827d80046052a0011826e8004609b20011814d8004605320011801580046001e001185378004608ba001182118004608420011820980046002200358439800d609060035801a800de04ea00378070800de08860037827f800de140e00378138800de00e20037843681472006b04d7001ac0014006b0999001ac27a4006b0725001ac0a6c006b0299001ac1b2c006b0581001ac117c006b045d001ac13e4006b0795001ac0764006b05c1050c400ce09c2003381dd8137a005f03eb0017c0fb4005f03ef03b8400ae000a002b821e82652003b0419000ec104c003b0415000ec105c0b4d001382098004e082e0013820a81b42002300010008c002c002300230008c135c002304db0008c004c002301230008c1b2c002305810008c1c94002308c30008c1e5c002300050008c27a4002304cf0008c0074002304cb0008c1bbc002304f90008c132400210023814a8008e000a002384cc8008e13d2002381348008e14860023820b8008e082a002382098008e0832002382d38008e098a002382698008e099e002382658008e0dde0023828c8008e07a600238011800ae0f3a002b8372800ae035a06d48011c290c004704170011c1054004704130011c1064004705a70011c1314004704d30011c133c004704cb0011c1464004704c90011c003c004700050011c29bc004700770011c166c004708bb0011c0f7c0047050b0011c29540dd1001d80028007613d2001d8267800760dde001d81e9800760996001d82648007604d2001d800780076132a001d821e800760526001d820b80076082a001d8209800760832001d82d3800760842001d820e800761082001d83cd800760a16001d83ce8007600ee08ba8005c0014001700010005c27a40017000f0005c29bc001709950005c1c940017008b0005c04bc0017000b000ec004c003b04db000ec1e4c003b06f3000ec135c003b00d1000ec156c003b04d3000ec096c003b04cf000ec186c003b000903774004e052a001381418004e000a001380008004e1332001384f48004e001e001385378004e132a001383928004e0532001383658004e08c6001382b38004e0ef20013835a8004e09d6001382798004e1236001384408004e10e6001383b08004e04f6001383188004e00ae00138142819ea0017008d0005c022c001700050005c0004001709990005c27a4001702690005c003c001709950005c10f400170a6f0005c1c940017029b0005c0a64001704170005c1054001704130005c1064001705a70005c10840017041d0005c028c001700cb0005c002c002704db0009c135c002704d30009c133c002704cb0009c1bbc002704c90009c0f4c002704c70009c004c003b0509000ec001c003b08bf000ec18ac003b078f000ec096c003b0893000ec1e740ae1) (ReplayFast.packedGroup 3 0x28b0023c133c008f0a170023c0f6c0ddd001f80028007e0002001f820e8007e0842001f80158007e0f36001f80c88007e0eda001f80638007e0046001f80918007e0082001f84cc8007e13d2001f822f8007e08ba001f83928007e0532001f814d8007e03b2001f82e08007e006a001f81348007e14de001f84ca8007e0c8e001f813d8007e0cf6001f84d28007e09a6001f82678007e0f3a001f82658007e0dde001f82648007e003e004780238012e0866004b80c18012e0096004f8452829220097000f0025c0e6c00970a3d01cf4011e132a004780028011e0002004784cc8011e13d20047822f8011e08ba004782e08011e04f60047833d8011e05060047800e8011e001e004785378011e143a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7000fc29bc003f087d000fc0014003f0001000fc2664003f09e9000fc0a0c003f029b000fc00ac003f0995000fc1b2c003f0275000fc0764003f01dd000fc0894003f055b000fc07d4003f0023000fc04e4003f001f0023c2634008f07550023c03a4008f00ed0023c2b04008f024d0023c1e4c008f09ad0023c2a14008f06010023c134c008f) (ReplayFast.packedGroup 0 0x3f0725000fc0a64003f))))
def a17 : List (Nat × Nat) := [(5,0xb0050414608003f8184082011), (8,0x2800a304001fc0c2011), (9,0xaa80a3), (14,0xafc0a3), (15,0x160066828c10007e037018409e011), (17,0x2200cd051814009e011), (18,0xcf05782b414609f), (21,0x17a0a3), (23,0xd62073), (25,0x388033), (26,0x14609e04001b809e011), (27,0x11006602b814609f04001fc0dc05d02c814002200e), (28,0x2e00d806602a014608003881b80ba050), (34,0x1980ae05182000fe06102e816409e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51802880156009e0055826980156099e00558265801560a32005584718015614fa005582f2801560dd2005581ef827da00a309950028c001400a3024d0028c000400a309990028c27a400a30a6f0028c290c00a304630028c106400a3030b0028c288400a3049b0028c179400a303df04fb400e6132a00398002800e6049a00398144800e60e4a0039800f800e609ca00398000800e6133200398015800e6158a00398521800e608420039820e800e6082e00398209800e60f36003982b8800e60af20039801c80146007a0051802a8014607a6005182cf8014600a2005980d880166009e030a802ac000400ab0289002ac00e400ab003d002ac107400ab0421002ac00ac00ab0571002ac096c00ab079b002ac265400ab0005002ac093400ab0725002ac007c00ab04e5002ac266400ab09e9002ac1b2c00ab0581002ac003c00ab0a43002ac118c00ab0419002ac2a2c00ab0051002ac135c00ab0899002ac013c00ab04f9002ac143400ab030b002ac0b7400ab0a21002ac126400ab0a7d002ac06dc00ab05e5002ac0f7c00ab034b002ac015400b300cb045f4015600ba005580338283200a30ac50028c104c00a304170028c107400a304210028c00ac00a300010028c1e6c00a305710028c15e400a309950028c001400a3024d0028c266400a309e90028c007400a304c50028c29bc00a30a430028c134c00a304cf0028c132c00a305190028c29f400a301810028c1ba400a3089f0028c0f7c13ed004f83658013e0b02004f83928013e08c6004f82308013e08be004f822e8013e09ae004f84768013e09b6004f82b38013e0d9a004f835a8013e0a02004f82758013e0ad20046801ec0014007b09e9001ec1bbc007b0027001ec0c7c007b04cf001ec046c007b0117001ec246409a500198002800660002001984f4800660d96001982c08006609ba0019826c8006609aa0019800780066158a001985378006615be00198312800660c360019808580066074e0019836b80066000e0019829480066003209a0801cc001400730421001cc107c007301af02f34007e000a001f80008007e1332001f84b78007e0842001f820f8007e003e00398144800e612e6003984b4800e60322003980d78179a003f00c7000fc0044003f0005000fc0004003f0999000fc27a4003f0725000fc0a6c003f0299000fc00ac003f000f000fc007c007300f5001cc04c4007300fb001cc008c0073001b001cc2434007307ed001cc076c00730567001cc1d6c007306b5001cc28f4008d001b801c8006e0046001b80078006e15be001b801a8006e000a001b80008006e1332001b84f48006e0e4a001b814d8006e14de001b81338006e08ba001b82098006e0886001b800a8006e007a001b81778006e0666001b816a8006e073a001b81cd8006e070e001b84658006e0eee001b83188006e0ad6001b800d81582007b0035001ec0014007b0039001ec0604007b0001001ec27a4007b002b001ec003c007b0a6f001ec2654007b0463001ec1084007b041f001ec1064007b0a7d001ec06c4007b024d001ec0144007b0447001ec24bc007b003d0027c096c009f06250027c02dc009f025d0027c06440bd5003d8002800f61332003d84f4800f60056003d8007800f60842003d820e800f60b7e003d82b8800f6050e003d80c8800f60c5e003d81ab800f6065a003d8169800f6008e003d85468244200730023001cc001400730001001cc26640073002b001cc003c00730ac5001cc29bc00730421001cc107400730417001cc104c00730579001cc16fc00730571001cc0a1c00730191001cc18bc0073076d001cc0e040073058901804007e006a001f80638007e0022001f80028007e0002001f84cc8007e0e4a001f814d8007e0056001f85628007e132a001f82318007e08ba001f82108007e083a001f820c8007e082e001f82098007e003e0039801c800f6051e003d8232800f6145a003d821a800f604a2003d83f6800f60afe003d830c800f60096003d80d8800f60472003d824d800f6046e003d8223800f6047e003d801e8013e138e004f82e88013e129a004f82bc8013e03fe004f802c815c2009707250025c0a6400970a6f0025c21f4009702830025c1cec0097039b0025c2634009703870025c1ad40097065b0025c2644009703050025c005405dd00398008800e6003e00398392800e6053200398063800e614de0039843e800e6000a00398000800e6133200398141800e60072004b839d8012e0736004b84c68012e073e004b81c38012e0d6a004b823d8012e0906004b806b8012e01c206f8801cc001400730001001cc27a400730725001cc0a64007300c7001cc29bc0073087d001cc2a14007304d3001cc133c007306ef001cc00440073001f001cc00d400730999001cc00ac0073000f001cc265400730a7d001cc0934007306e9001cc012c00730483001cc191c0073027b001cc013c00730475001cc0e1400730399001cc25f4007300b3001cc00e400ab012303124013e000a004f80d88013e099e004f82658013e0992004f83928013e0536004f80158013e003a004f80078013e132a004f822e8013e0826004f81ed8013e01ba004f82848013e0866004f80c18013e1226004f82348013e1492004f82218013e002a004f80368013e1176050a8025c1c94009702990025c031c00970a6f0025c21f400970a850025c134c009704cf0025c132c009704c90025c131c009700050025c0004009709e90025c1bbc009700350025c26640097029b0025c00740097000f0025c2654009706cb0025c1174009704190025c105c009704150025c104c009707550025c03a4009700ed0025c21dc0097090d0025c226c009706f30025c26b4009706b50025c110c009700470025c28f4009701070025c048c009707770025c012c009f00b30027c1c4c009f000d0027c1914009f050b0027c13dc009f00dd0027c0054057d004b80028012e0002004b84f48012e001e004b805b8012e032200b48023c118c008f03970023c13ac09e5) (ReplayFast.packedGroup 3 0x10028c266400a3002b0028c003c00a30a6f0028c108400a3041f0028c107400a301910028c06bc00a3097f0028c16f400a305710028c17ac00a3038b0028c021400a302870028c096c00a3025d0028c18bc00a301230312400f61486003d818e800f6071a003d801280d720073001f001cc004400730005001cc000400730999001cc290c0073096f001cc00e4007b031d001ec1cec007b039b001ec0e34007b070f001ec009406b900398144800e60e4a0039800f800e609ca00398002800e60002003984cc800e613d20039800e800e6098a0039814d800e6005600398537800e61486003984ca800e608c60039820c800e6049a0039801c800f60322003d80e1800f6007a005182348014607a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x518028801560616005583728015606b2005583f480156063e005581ab8015614420055853e801560362005585418015609a600558275801560936005580698015607be00558564801560112005580928015600da0055846f80156085a0055840980156033a0055811c80156033e0055816e8015608ea0055813080156000e0a7a8028c001400a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51827280146002200518002801460002005184cc8014613d200518141801460056005180078014614de005185218014608c60051821180146083e0051820c80146007a) (ReplayFast.packedGroup 0 0x14600720051839280146003e))))))
def a18 : List (Nat × Nat) := [(12,0x88033015c0a304c014002200c), (13,0x5c025c11006a028c10007e037014009e011), (15,0x2800a3040018409e011), (28,0x2800a304001bc0c2011), (30,0x1fc0ad05181f809c02e), (35,0x3a083c0146070), (37,0x16007f03c01a80cc064828c13e08003f01840a004f), (39,0x65d078028c0de02f), (40,0x2800a3040018405c011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5002ac000400ab0999002ac0d5c00ab0047002ac1ad400ab0567002ac136c00ab04d7002ac134c00ab04cf002ac132c00ab04c9002ac27a400ab032d002ac007400ab0ac5002ac29bc00ab042d002ac10cc00ab0a8d002ac0d8c00ab085f0284400a6007200298015800a600820029853e800a6000a00298000800a61332002984f4800a6003a00298562800a614de002984ca800a60e4a002980ae800a601a6002980ab800a609ca00298274800a612fa00298396800a612e600298028800a60662002981b6800a60e3a002981ad800a60d6a002982b3800a609b60029826b800a609a600298267800a6099600298264800a6005200558548801561492005583738015608660055803c8015610be05088014c055c005300390014c01040053015d0014c01440053071d0014c1ad4005305670014c136c005304d70014c134c005304cf0014c132c005304c90014c00ac00530a7d0014c0db4005300050014c0004005309e90014c0cc40053097d0014c1c94005304e50014c034c0053001d0014c003c00530a6f0014c2654005301830014c0604005305090014c142c005308cb0014c1c4c005303b70014c0f8c00530029002ac1e1c00ab00f3030e40146000a005184ca80146086a0051800f82922008300390020c0a5c008300050020c0004008309990020c0a0c008306cb0020c1604008304dd0020c1364008304d50020c1344008304cd0020c0074008304c50020c1c940083029b0020c00ac0083000f0020c2b1400830a6f0020c290c008309950020c118c0083045d0020c10840083041d0020c1064008304170020c104c008302c30020c0c640083051b0020c1464008307430020c1c84008303170020c13ac008304c70020c132c0083028f0020c119400830a2d0020c10d4008307b70020c0574008304cf0020c14ac008307ed0020c28c40083057f0020c13940083097d0020c134c008303110020c1864008304d70020c08dc008304db0020c111c008305670020c08fc008309c70020c1404008305b30020c15e4008302f10020c1cfc0083045b0020c15c4008309e50020c2724008301910020c010400a3030f0028c1ce4061500398002800e60002003984cc800e614860039801c80146062e005180a880c7200730005001cc000400730999001cc25bc00730725001cc1c0c007304e5001cc25a40073002b001cc0a0c00730a3f001cc1fb4007304e9001cc0a5c0073029b001cc003c00730995001cc117c0073045d001cc00940073076d001cc00e400a301510028c0b4c00a303970028c011c00a303990028c1ad400a304650028c28b400a304350028c007c00a305670028c28c400a3057f0028c074400a300ff0028c23c400a306190028c09c400a301a50028c19c400a30a470028c1bac00a3028d0028c0dac00a304450028c051c00a30657027e400e60e4a00398274800e6004a00398002800e61332003984b7800e609ca003984b4800e613d20039814d800e6005600398007800e6132a0039822e800e606660039816a800e6073a0039839d800e6073e0039835a800e608ca00398516800e6086a003982b3800e61462003982bf800e609b60039830c800e609ae00398146800e609a60039800f800e603a20039807f800e604e2003980d2800e606ca0039843a800e6148e003981b7800e607a200398030823d2003f0005000fc10d4003f0995000fc1194003f002b000fc060c003f0181039340046000a00118000800461332001184f480046005600118521800460e4a001180088007e003e00398272800e600a200398135800e600720055819980156063a0055839d8015607360055835a801560ace0055826d8015609ae005582698015600aa005985668016614be0878802ac1cec00ab06b5002ac159c00ab04db002ac135c00ab03d3002ac290c00ab031d002ac003c00ab0005002ac29bc00ab04a3002ac22ec00ab03df002ac0c1400ab0a550374400e600a200398135800e60e4a0039800f800e609ca00398002800e60002003984cc800e613d200398015800e614de00398521800e600720055819680156062e005584858015607a60055853e8015613ee005581ef80daa00730725001cc007c007304e5001cc001400730001001cc27a400730a6f001cc290c00730039002ac09c400ab01b1002ac069c00ab0307002ac0c3c00ab03df0251400e6050600398392800e6003e00398272800e60072005584ca80156000a005581268015601a6005580298015600a200558135801560002005584f48015600aa00588029c001400a700010029c266400a709e90029c1c9400a7029b0029c00ac00a7000f0029c265400a7045d0029c106400a704130029c18bc00a706310029c015c00a702870029c0a1400a7028f0029c10d400a70053002fc218400bf07ed045e401660d96005982c08016609ba0059826c80166003a00598262801660056005985378016614860059828c80166154e005981838016609960059825180166099e005981ef801661362051c802ac014400ab0725002ac007c00ab04e5002ac001400ab0001002ac266400ab09e9002ac00ac00ab0a6f002ac29f400ab0a83002ac015400b30323002cc01bc00b303df04fb40156000a005580008015613d20055839280156003e00558272801561506005580158015614fa005580078015601a6005580918015615be0055809480156024a0055802880156133200558365801560b020055826e8015609b2005585378015608320055820b80156082a005582098015600aa005984fb80166078e005981ef8016614a20059841f801660a3a005983748016605960059827780166099e0059844c80166002a005982658016605c200598264801661196005982638224a00ab002b002ac29f400ab026b002ac1b2c00ab0581002ac137400ab04d9002ac001400ab0a6f002ac108c00ab041f002ac01bc00ab0073002ac238400ab051d002ac244c00ab042d002ac067400ab0239002ac067c00ab0a7f002ac11d400ab0261002ac001c14f5) (ReplayFast.packedGroup 3 0x465002cc28b400b30435002cc1edc00b3001f002cc28c400b3057f002cc0d8c00b308af002cc0e0400b30619002cc064400b3079d002cc0a3400b30237002cc21d400b30893002cc23d400b30447002cc017400b309c7002cc27940a1500558002801560002005584cc80156005200558023801560d6a005582b38015609b60055826b8015609a600558267801560996005582648015613d200558196801560072005580158015600820055853e80156003a005580078015614de005584ca801560e4a005582728015609d2005584be8015600a200558063801560e5a005581cc8015612e60055806f8015600aa00598524801660306005980c0801660a1200598285801660e26005981db81e1a00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4170008c1054002304130008c0004002302690008c27a4002309990008c0044005302970014c00e4005300410014c29f4005301b10014c00a400b302d3002cc011c00b3036b002cc1ad400b30567002cc136c00b3090d002cc226c00b304d7002cc134c00b304cf002cc132c00b304c9002cc131c00b30055002cc020c00b30081002cc1c7c00b3) (ReplayFast.packedGroup 1 0x2302830008c1c940023029b0008c00ac0023001d0008c003c002300050008c29bc002309950008c118c0023045d0008c10640023))))
def a19 : List (Nat × Nat) := [(8,0xa0028c0c2011), (15,0x7c828c14209f), (28,0xfe05182040c2011), (40,0xff07c828c13e040), (41,0x2e0100070028c1000710370140082011), (42,0xa30408184080011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f0033c0aac00cf096105124018e0d96006382c08018e0e4a006385628018e053e0063820c8018e00260063827a8018e098e006382648018e0996006382678018e09a6006384638018e1186006380078018e0576006385428018e02620a288030c004400c30ac50030c010400c302bd0030c118c00c302b90030c13ac00c307450030c117400c3029f0030c106400c300130030c13d400c304c70030c132400c304cb0030c133c00c304d30030c135c00c304db0030c159c00c305010030c017400c302b70030c1c1400c306cb0030c160400c307250030c230c00c307970030c290c00c302a50030c0a6400c3000f0030c001400c30a6f0030c018400c702bb0031c297c00c705a30031c01d400c70a870031c26a400c7087f0157401860022006185628018600820061815e8018608c60061815c8018609d6006183a28018608ba0061814f801860832006180098018609ea006182638018609920061826580186099e006182698018609ae0061826d801860ace006182808018600ba0061815b801860e0a00618365801860b0200618392801861186006183cb8018611320061814c8018600560061800780186000a0061853780186132a0061821a8018604a20061802f801860b460061803a80186150e006185318018610fe02ae802fc290c00bf0ac5002fc0a9400bf001f002fc001400bf0995002fc094400bf0435002fc28b400bf0465002fc1c9400bf06cb002fc160400bf029f002fc106400bf0013002fc13d400bf04c7002fc132400bf04cb002fc133c00bf04d3002fc226400bf002b002fc118c00bf0423002fc107c00bf0413002fc16a400bf08a7002fc06a400bf019d002fc08ec00bf0665002fc075c00bf0447002fc084c00bf016f002fc180400bf0a5702ba401760022005d8562801760082005d815e801760e4a005d8365801760b02005d814f801760832005d80098017609ea005d8263801760992005d826580176099e005d8269801761132005d852180176054a005d826e8017609b2005d826a80176001e005d80028017614de005d84ca801760826005d84cc8017600b2005d84a3801760086005d80448017604e2005d803a8017600e2005d8295801760a3a005d8216801761026005d852f8017614aa005d833281b1a00b30005002cc265400b30255002cc010400b30a43002cc2b1400b30011002cc0a9400b3002b002cc1c9400b304e5002cc13a400b3076f002cc0aac00b30059002ec10d400bb001f002ec159400bb00ff002ec069413f1005985628016600220059814f801660832005980098016609ea005982638016609920059826580166099e005982698016600820059815e80166135600598365801660b02005983928016611860059826b8016609b6005983cb8016614860059815280166000a0059855f8016614be0059803e8168a00830ac50020c0044008307450020c11740083029f0020c1064008300130020c13d4008304c70020c1324008304cb0020c133c008304d30020c135c008304db0020c159c008305010020c1b2c008305810020c1c94008308e90020c230c008308990020c118c008302b90020c13ac00830a430020c0a940083002b0020c003c008300050020c26540083024d0020c29f40083049b0020c0ab4008300290020c0164008304e50020c13a4008300510020c010400bb0a85002ec1cb400bb02b7002ec03ec00bb02ab002ec266400bb0229002ec258400bb0a41002ec0aa400bb01b7002ec00c400bb05a3002ec01e40c590059800880166005200598562801661486005981528016600560059853e80166055a0059800780166000a005985378016607be0059802c801760f6e005d82d180176079e005d80368022200b30011002cc2b1400b30a43002cc0a9400b3002b002cc29f400b302ad002cc0f7c00b30029002cc001400b301b1002cc1b2c00b30581002cc1c9400b3029f002cc106400b30013002cc13d400b304c7002cc132400b304cb002cc133c00b304d3002cc230c00b304dd002cc136400b304d5002cc003c00b30a6f002cc108c00b3041f002cc0aec00b303d7002cc022400b3006f002cc01b400b302ab002cc14ac00b3072d002cc10b400b30813002cc1a6c00b309ed002cc067400b302b3002cc0a8400b30261002cc26ec00b3028d002cc2a1400b300d9024640106005200418562801060e8a0041822e80106053e0041820c8010600260041827a80106098e00418264801060996004182678010609a60041826b8010609b6004182b3801060a0200418365801060b020041839280106118600418231801060572004182758010614860041815280106001e004182728010600a200418463801060e7e0041815d80106150a00418098828a200530a430014c2b14005302a50014c0a0c005300290020c0adc0083015d0020c055c00830051015d400a6158a00298521800a6054a00298015800a614fa00298156800a60e4a00298365800a60b020029814f800a6083200298009800a609ea00298263800a6099200298265800a6099e00298269800a6113200298231800a60936002984ca800a6000a00298126800a60e8a0029822e800a609ae0029826d800a60ace00298280800a6057200298275800a60532002984ae800a6133200298155800a60552002980148010609ca004182748010600a2004185208010604520041855480106036e0041813980106140a004182d1801060f2a004181538010600f20a668014c2b14005300050014c2664005302a90014c2574005302ab0014c290c005302a50014c00ac00530a7d0014c0ab4005307250014c1b2c005305810014c0a7c005304190014c004c005304f50014c131c005304c90014c132c005304cf0014c134c005308990014c118c0053049b0014c06c4005307450014c1174005304d70014c136c005305670014c1404005302b90014c13ac005302990014c020400530a030014c2734005302b10014c1da4005307b70014c2abc005302a70014c168c005302b30014c290414cd) (ReplayFast.packedGroup 3 0xa430020c0a94008300110020c03f40083004d0020c0aec0083001f0020c1da40199001185628004600220041802080166057a0059802e8016602a2005980aa8016600b202b6802ec1b2c00bb0581002ec1c9400bb0ac5002ec004400bb029f002ec106400bb0013002ec13d400bb04c7002ec132400bb04cb002ec133c00bb04d3002ec230c00bb04d7002ec136c00bb0041002ec0af400bb0797002ec1d1400bb045d002ec159c00bb0501002ec23a400bb0463002ec0ae400bb04eb002ec290c00bb02a5002ec00ac00bb000f002ec001400bb0995002ec017400c302b70030c1c1400c300610031c139400c708c70031c018c00cf04350033c094400cf001f0033c073c00cf01d10033c09c400cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5982678016609a60059826b8016609b600598365801660b020059839280166118600598272801660eaa0059852180166054a005980088016601fa005985378016600520059802882692008300050020c2664008307250020c139400830ac50020c0a7c008304190020c004c008304f50020c131c008304c90020c132c008304cf0020c134c0083) (ReplayFast.packedGroup 0 0x59856280166053e0059820c8016600260059827a80166098e00598264801660996))))
def a20 : List (Nat × Nat) := [(8,0x500146061), (20,0xff05182040c2010), (32,0x1e20a303f8184080010), (44,0xff0518184080010), (47,0x7c82dc146010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf001dc29bc00770461001dc117c00770415001dc2384007701c9001dc06f4007705db001dc174400770261001dc199c00770289001dc184400770a79001dc172c00770a65001dc0974007704c9001dc27940a1500378018800de04d600378002800de132a00378128800de005200378000800de133200378008800de025e0037807e800de050600378392800de007200378024800de006e003b8272800ee0016003b81cd800ee01a60052801bc00a4006f0031001bc09ac006f0283001bc00e4006f0005001bc0004006f0999001bc0044006f012f001bc0124006f0995001bc0944006f0465001bc28c4006f002b001bc0a3c006f07ed001bc03f4006f0095001bc022c006f0a6f001bc031c006f0021001bc2634006f001b001bc00d4006f0483001bc00dc0c8d00318002800c6132a00318128800c6005200318000800c608ca00318518800c6133200318008800c601fa00318537800c612de00318392800c60062003b801c800ee0076003d8005800f609ca003d8274800f6018e003d8078800f612d2003d8241800f60c8e003d801a800f6004a0044801dc00a400770031001dc00e400770413001dc11740077002b001dc00140077028f001dc1fb400770725001dc0a6c00770995001dc094400770001001dc119400770a31001dc110c00770999001dc0044007700fd001dc290c0077031d001dc0e6c0077003d001dc034c0095003184ca800c608ca00318002800c604a20031821a800c608260031822e800c6005600318147800c60fda00318392800c6053600318014800c6000200318518800c608860031830c800c6145a003184cc800c6002200318097800c6001e00318562800c6148600318231800c608420031820e800c608320031820b800c6046e00318223800c6047e003184e3800c60be200318332800c60af200318143800c6041a003182b8800c60cf6003180c8800c6050a00318185800c606ae00318028800c602ba00318069811e2005300110014c03f4005300c10014c0264005300970014c0254005307250014c0a64005306cb0014c16040053002b0014c004c0053000f0014c001400530ac50014c29bc00530a430014c2654005304630014c10640053029f0014c0a94005304f50014c131c005304c90014c132c005304cf0014c134c005304d70014c2264005308c30014c136c005300410014c0174005302bd0014c29f4005301b10014c126c005300290018c0ab4006303df0018c00c400770435001dc1edc0077001f001dc168c007708af001dc0f3c0077006d001dc28340077005f001dc0adc0077003b002dc0aac00b7072d002dc064400b702b3002dc223c00b702a9002dc231c00b7088d03ca400ee0132003b804b800ee0996003b8267800ee09a6003b8506800ee0776003b804a800ee001e003b8002800ee133e003b812e800ee0b9a003b82e5800ee04c2003b8131800ee00b6003b801d8019200bf0ac5002fc001400bf07b7002fc168c00bf0a43002fc0a9400bf002b002fc29f400bf02ad002fc1c9400bf06cb002fc160400bf029f002fc106400bf0013002fc13d400bf04c7002fc132400bf04cb002fc133c00bf04d3002fc226400bf0463002fc126c00bf01b1002fc137400bf04d9002fc135400bf000f002fc266400bf0769002fc257400bf0aaf002fc0aa400bf079f002fc0aac00bf077f0159400c6158a00318521800c6054a00318015800c600ba0031815e800c614fa00318156800c6005200318392800c60d96003182c0800c6053e0031820c800c600260031827a800c6098e00318264800c6099600318267800c609a60031844c800c608c60031824d800c6000a003180d8800c6132a00318126800c6008200318461800c600220031807e800c6001e00318537800c6150a00318159800c60e5a00318155800c600be0031815b800c6133200318114800c60552003180db800c60ba200318018801860b460061814881f5a00bf0ac5002fc017400bf02bd002fc290c00bf02a5002fc004400bf00fd002fc1b2c00bf0581002fc1c9400bf029f002fc106400bf0013002fc13d400bf04c7002fc132400bf04cb002fc133c00bf04d3002fc230c00bf0029002fc2a1400bf02b3002fc1cb400bf02ab002fc0aec00bf0745002fc117400bf04d7002fc136c00bf0567002fc140400bf0463002fc0ae400bf04eb002fc04bc00bf000f002fc118400bf045f002fc15a400bf0a29002fc032400bf00cf03ca401760082005d856280176053e005d820c801760026005d827a80176098e005d8264801760996005d82678017609a6005d826b8017609b6005d8365801760b02005d8392801761186005d852180176054a005d8008801760292005d800280176052a005d83cb8017602aa005d80268017600b2005d815d8017614be005d85308017600ea05a2802cc013400b30725002cc1b2c00b30581002cc2b1400b3029f002cc106400b30013002cc13d400b304c7002cc132400b304cb002cc133c00b304d3002cc226400b3002b002cc001400b30995002cc10d400b30251002cc017c00b30a63002cc01d40b45004d814a80136158a004d83a28013608ba004d814f801360832004d80098013609ea004d8263801360992004d826580136099e004d82698013609ae004d826d801360ace004d82808013608c6004d815c8013609d6004d852180136054a004d8002801361356004d83b0801360db2004d815980136056e004d83b780aaa00830ac50020c0ae4008304630020c0a7c008304190020c004c008304f50020c131c008304c90020c132c008304cf0020c134c008304d70020c136c008305670020c1ad4008304ed0020c1b2c008305810020c1c94008308c30020c290c008302a50020c0044008301490020c04bc008300fd0020c2654008302930020c00ac0083000f0020c0014008304e50020c231c008307550020c0164008302bd0020c26ac0083004d0020c010400bb02bb002ec15bc00bb02b7002ec10d400bb001f002ec054400bb01d1002ec09c4158d) (ReplayFast.packedGroup 3 0x318045800c6005600318392800c6051e003183f6800c6006200378135800de006e003b814a800ee0076003d8272800f600aa003d8063800f612e6001a801dc104c0077045d001dc00ac00770005001dc0a3c007707ed001dc1c940077029b001dc265400770251001dc00a400770001001dc119400770a31001dc110c00770a2d001dc00dc00770463001dc106400770435001dc186400770237001dc111c007709c7001dc19940077020d001dc19ec007701eb001dc08fc007705b3001dc116c007709c9001dc107400770421001dc2b1400770417001dc15e400770571001dc1164007707b7001dc00c40077026b001dc2664007709e9001dc004400770097001dc02540077008b001dc00740077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x417001bc1054006f0413001bc1394006f097d001bc0154006f00c7001bc1894006f077d001bc01fc006f025b001bc134c006f05bf001bc15c4006f04cf001bc0a1c006f079d001bc132c006f06ef001bc1224006f04c9001bc1ddc006f02d3001bc005c006f04c7027b400c6000a00318014800c60002003184cc800c6002200318097800c6012a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1001bc2664006f09e9001bc09a4006f0011001bc04bc006f00fd001bc022c006f0283001bc00ac006f000f001bc29bc006f0725001bc1084006f041d001bc1064006f) (ReplayFast.packedGroup 0 0x1bc00c4006f0005001bc00a4006f))))))
def a21 : List (Nat × Nat) := [(20,0x28c0c2010), (24,0x3e4146061), (27,0x7f828c0c2040), (38,0x5181fc0de010), (44,0xbf03e414608003f8178082010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf0003c0044000f008b0003c00a4000f0adf0003c0014000f00010003c27a4000f06cb0003c1604000f04dd0003c1364000f04d50003c1344000f0ac50003c29bc000f07250003c1064000f04170003c1054000f04130003c096c000f06250003c186c000f003d0003c224c000f04c70003c1324000f04cb0003c1494000f04cf0003c0024000f00070024c134c009304ef0024c042c009304870024c00540af10041801080106000a00418014801060002004184cc8010600620041814180106006e0041838f80106132a0041812680106002200418097801060e4a004183658010608c6004182308010608be0041822e8010607e200418359801060ef6004181698010609d60041837d8010600a6004182b481402007b06cb001ec1604007b04dd001ec1364007b04d5001ec1344007b04cd001ec290c007b0419001ec105c007b0415001ec104c007b02c3001ec146c007b04c70449400ee0042003b8135800ee132a003b8002800ee049a003b8014800ee0002003b8008800ee0116003b8392800ee0536003b8015800ee001e003b8562800ee14de003b8210800ee083a003b820b800ee082a003b8209800ee0f36003b82b8800ee0af2003b812d800ee0c36003b800c800ee04b2003b82cf800ee0d62003b82da800ee0ce6003b80d8800ee0356003b82c7800ee041606668010c00dc004300290010c0004004300110010c022c0043000f0010c001400430a6f0010c10840043041f0010c00ec0043025b0010c18940043025d0010c0084007b01af001ec06440bd500218010800f6006e003d8018800f6000a003d823a800f607ae003d8014800f60002003d84cc800f60506003d838f800f6132a003d8126800f60022003d8097800f60132003d804b800f60056003d8521800f60616003d83f4800f606ae003d8372800f61442003d81a9800f614fa003d810e800f600a6003d8269800f607be003d8144800f60bca003d80db800f6141a034a801dc00c400770005001dc11d400770029001dc000400770999001dc0a0c0077071f001dc27a400770011001dc04bc0077002b001dc10840077041d001dc16fc00770571001dc0a1c00770191001dc0d5c00770847018f40086000a00218014800860002002184cc8008600620021814180086006e0021838f8008604d2002180088008601fa0021804580086003a00218262800860056002180078008614de002185218008608420021820f80086083a0021803f8008609a6002182678008609960021828c80086036200218010800ee0dca003b83ce800ee0ae2003b82f5800ee04b6003b812e81892004300050010c00a4004300010010c27a4004302830010c0044004300fd0010c00c4004309990010c00dc0043071f0010c01fc004304d30010c133c004306ef0010c26540043024d0010c0a540043012f0010c02540043008b0010c1c940043029b0010c0a6400430a6f0010c09ac00430021001dc25cc00770849001dc006c00770053001dc076c06e9) (ReplayFast.packedGroup 4 0x9801880026000a00098000800261332000980a48002614860009818b80026008e000981cd8002607320009852f800260d6a000980058002606c6000984388002609ca000982748002602660009835480026004a03568003c0014000f00290003c0004000f09990003c0a0c000f07250003c032c000f00690003c034c000f048701c04000e0062000380028000e006e0003823a8000e0052000380008000e1332000384f48000e0022000380458000e003a000382628000e0e4a0003814d8000e0056000380078000e14de000385218000e132a000382108000e083a0003820c8000e082e0003820a8000e08260003856f8000e00420003801d8000e0386000382348000e0082000380038000e0b7e000382ad8000e050e000380048000e09920003828c8000e098e0003853e8000e1126000383128000e0c560003801e8000e09a6000383748000e099e000381ef8000e00de000383778000e0fc600038001800360702000d8006813da007b0031001ec0014007b0029001ec0004007b0999001ec0044007b012f001ec003c007b04d7001ec013c007b04db001ec2b54007b0567001ec011c0d690009801880026000a0009823a8002600520009800080026133200098141800260e3e000984f480026002200098097800260d96000982c08002609ba0009826c8002609aa000982688002609960009829280026099e000984238002609a6000980238002609ae0009835a800260ace04da8003c09ac000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x383928000e0532000380078000e000a000385218000e00220003807e8000e025e000380148000e0002000384f48000e1332000380188000e000e00038001800260072000980048002e1102000b80068002e00160021802b80086063a0021850a80086035a002180c881b52001b00090006c00a4001b00070006c000c001b00390006c0014001b00010006c2664001b00110006c03f4001b008b0006c0a0c001b07250006c0a64001b000f0006c29bc001b096f0006c1394001b04e90006c25a4001b098d0006c008c001b00350006c2164001b04830006c191c001b00250006c0114070d00098392800260532000980088002601fa000980038002614de000980148002600060009801c8002610fa) (ReplayFast.packedGroup 0 0x2601160009804a80026025e001a8003c0014000f01ad0003c06440da9))))
def a22 : List (Nat × Nat) := [(1,0x146061), (3,0x1fc0f005782b414609f), (4,0x14106a028c10007e037014009e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1410 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1410 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1410 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1410 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1410 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1410 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1410 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1410 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1410 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1410 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1410 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1410 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1410 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1410 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1410 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1410 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1410 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1410 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1410 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1410 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1410 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1410 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1410 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1410 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1410 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1410 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1410 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1410 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1410 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1410 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1410 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1410 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1410 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1410 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1410 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1410 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1410 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1410 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1410 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1410 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1410 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1410 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1410 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1410 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1410 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1410 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1410 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1410 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1410 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1410 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1410 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1410 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1410 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1410 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1410 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1410 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1410 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1410 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1410 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1410 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1410 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1410 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1410 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1410 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1410 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1410 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1410 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1410 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1410 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1410 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1410 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1410 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1410 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1410 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1410 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1410 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1410 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1410 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1410 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1410 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1410 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1410 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1410 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1410 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1410 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1410 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1410 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1410 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1410 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1410 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1410 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1410 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1410 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1410 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1410 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1410 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1410 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1410 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1410 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1410 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1410 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1410 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1410 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1410 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1410 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1410 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1410 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1410 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1410 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1410 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1410 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1410 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1410 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1410 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1410 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1410 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1410 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1410 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1410 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1410 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1410 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1410 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1410 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1410 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1410 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1410 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1410 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1410 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1410 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1410 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1410 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1410 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1410 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1410 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1410 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1410 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1410 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1410 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1410 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 55, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1410 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8951) : outRef i%2≠0 → outRef i/2<1410 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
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
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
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
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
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
              · by_cases he59_60 : i<3840
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
        · by_cases he61_65 : i<4160
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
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
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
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
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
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
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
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
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
        · by_cases he96_100 : i<6400
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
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
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
    · by_cases he105_122 : i<7808
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
        · by_cases he113_117 : i<7488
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
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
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
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
      · by_cases he122_131 : i<8384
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8951 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8951 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8951 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8951 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8951 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8951 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8951 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8951 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8951 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8951 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8951 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8951 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8951 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8951 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8951 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8951 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8951 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8951 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8951 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8951 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8951 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8951 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 2, newAt (1408+i.val)<8951 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1410) : newAt i<8951 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
