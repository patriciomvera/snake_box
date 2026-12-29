import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1838b942e4d23548d0777276877227807742761233487862a24292324874502147c8e3257c8ce48ad2244871216483c91624701c924601c6245c18921ec874046087c045c8760450875168c5c21a9458c485120c18f41b918f01b818ec63a06dc5ee144851d0428109144c10706200f9 else (if page < 2 then 0x3168c5b32d0c6232d5254494924f491123a48892514938b1930792504934ac02b24c082b28c09322924c492924248f123748c122948812184844c8c26209912f1cbc62640c9123f09032e6cb992e61249492124548ed23648a121f485d210304cbd130846e41b68bbf1b8cbbc183c61b else 0x33b4ceb334cc953250c8e308cc1f3054c0a2fd8bc82ea0b9d2da8b612990a5528049922490904220c81d1e5c6e6191c62014944a7084c18d03791d047cd14b47bd1c944850bc4675095424d09a3fbd0a243e8a902a5106b3a2909f3a24e2f38a4eb6395ceb53acce7439cce593868c59)) else (if page < 5 then (if page < 4 then 0x1bd46f41bcc6f21bc46f01bb46ea1a246821a0467d19f067b19d467419cc67119c066f19b066b19a866919a066719586551950652194464f193464a192456b15a45671598565159055715545541548551154054f1538544150c54114f053b14a852913084bb12e84b912dcd113428d03 else 0x250493e24f493c24e893824d493324c88c122fc8bc22ec8ba22e48b822dc8b622d48b122b88ad22b08a822908a322888a1223088b222888922208871cd87331cc87281c947241c8471f1c7471c1c6c71a1c607151c507121c447061c147041c0c7021c047001bfc6fe1be86f91be06f7) else (if page < 6 then 0x2204b6832206451910c1a2e8c5241488c0413206d8260c6d61b5c980182c8f717d4aa1181c8f22980a5f297885820b082720984f113044b612c84b1072c1bc043128049f4cd6327cc9c30f4bb22ec4baf2eb8bad2ea4b892e1cb862e14b842dd4b732b84a7b29aca68299c9472514942 else 0x321cc7731d8c18305cbee2ed8c90323c0312e2cce133a4d08340527c49c927149c126d49b126b49a926949a1267499125e497125a496525833dc0162c2ce160a107e6218c7e247e10a346391bd46bd1ad3d6cf653d9105643ed0f74150f6039e0e7538a8e1e387cdce33389212e98882))) else (if page < 10 then (if page < 8 then 0x3ac516247451533e08e3c05acc0d38d4e5238e4e40458d1653b28ed5391519234741ed49e85c8344862c49d51051a6858214d40143a749053a4096149cc81f0008006413001c39a44ad0024821208000712b800c2f40b332968914303cc282a6c95523186383260afb13c0c571604300 else (if page < 9 then 0x2a748932250c392f844fb18408410560b1e235883618dc19703c898425948aa39fce4944e88fa06501fb03bc5683f40e114278e6844c8e0d35d51ab07a86b713384d806c084c05cc5700b087e321241f70594ad2080cb482d2c266099426d0aeca1e2f34a200b501503ff51d539c109d else 0x1ae07c32ad029407bc2ea00044e709ac8502340fcd06ccab232b4a1331b82d005e527620cc4cb3cd84d613d104b3a488cc21fc87e388cc5541344c9309000e20d1279278804a07a01e731b4b6e133c6c101308321328cca49ecbdf31a8be230402a325588c72a70afc2ee09572320afd)) else (if page < 12 then (if page < 11 then 0x2870ccc0be84bf2d688ed3bcc1381378112235c16a185025d318c86a14101f207e81043e189252c10a9922100ab1788a2430302690b6890713f004904e40e828208e4172c11020f0a1f06d04e537448d4163cf3733d8ca4152454a197c536131cca0230ca8024e483501482c10bc0021 else 0xf02830398f3d041812d4658e552308c481cdc027254481115c872215e85532528e0812c0d133db08800b1825f1ad86de39844e6240485e0af44f330e098c3d6880f1610caf31ac90e18a4277252419e18446941c20738254072a22f465e160cbe015f4c4a1cf069b20908251b9ce48) else (if page < 13 then 0x426d27e41447bf38aca4929211c11480a9332b8cac17782c000144cc06bcf142b3d27400ec28900c828e02807e909d82720b8c2f207647d5057027327845fa07601db16587271b2c4e13ac062f06d41fe186059226148d326345b23100ce83274c9e1cd47301a44c3f1becb8a3104050 else 0x204081520708122b1072639ecc451dcd0b02bf8b881cd0c533150cc115fc6971b645051430b592d6cb5f04e8ccb0be49e532c025e04788e620c4c4b13b07871aed0ac098c19328d486621f4e3f448c90c49892610044d1a21b004f0b9d1223cf001043d8fb241a50b93318cc546a11dc)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1d2cab90a205301e5477a202416325d02ef1d504d0314868c223c04838905b42a8c4e0008c2e416bc20425fc62e1b547ae05442d12c4883f18c001316385912c58e253ad06e116b0ef201152634994cab1600caa03841d12858cc91640ca906c829b06ecde33e782050808e0a3888b96 else (if page < 16 then 0x28ad1a72e44bd327ed10440a8b954350f023eb51fb4445019459913747e901c3b950103c81016373cf3e424910744d4bba3ae4dd23d0d0b740943650bcc76e0d3455822488c019b85332538c441a4833e38c8a66022098b3cd05a43e008ff01189dc3ce8b1f0794dd7304408b31a0c67 else 0x13689cb27289c445e074c40687293a39186459cb9f2d8c0dd3778ba12d90ba23014c1b0c401a103f0e332f01045410cb9030a8bb9410904406300c13c643091e391f937c51884564fed3cbd0f043b90ef44c4ee32d3c0da45dc0c22fc0bf12e5d1932e48dc946b8f6645e51b40bf51b0)) else (if page < 19 then (if page < 18 then 0x28ccd6a28b4526278cb832d10b812194bea06fc2a42fa0ef537f8dff19b468a3810c2f2110fde320505a4348e543b50bc245345323648fbf4708be93968cdb338886425bcacc2588f052800f283d00f1a3d3115d45686222c90d43189d1aa374d1de37e8fbe1ff0784034c5e01c1cf5c else 0x47b0be746d88b03458bfe2fe8d764344e912344e4d414c7fb233cfdb177cf1b4004bff3d74e3640bce033200c7c3720f292f60bd646e069c0b6c7ed2f6cbf931fc0e238091b73375144460c5110adc9c828dd1b92fec0e43ccc765420cbed1ebcb821fe07e0281405e2a7c5e61da4860) else (if page < 20 then 0x25f0bd430b029325b48ea28545ca02dc05a04650d72950bac3208a0d3aa06122ff4a3441f065702d82a049b863335907582c3caaf38e8cfc3b182d545f0b082850e9f179c7a53c28ddb0b3cc841ef8f3016f4ded2e710b5473515f038d1ac4454a18036c90002e4df22714d84347911c else 0x2a2cdc619686583f50cf233b8a6e0160c3a31e4a92337ccf33124e002c28d07238494b37acdf3470c2fe2b2cebf2dc0dd934c45483c1913d360d04f2d70e7d05e0f2335ad199445c547451c73d31eca4a3a60c7d0380fdc09f805d05886b2423cac133e0ca230f8e053bd0fc535c481e))) else (if page < 24 then (if page < 22 then 0x364a1a00540ba2cecebd3b48dda02f050617a8a97037ce9330cc9fe31409ef1b248df3c5cca6167cb6f185ce38146827d0b600261fc8e5137e0f393c009ff30eccd7328c2d602506242068f690578a111e447a81e2069f13a40b82d40a3c33c4fff329cf123f480a92fd48f83be0a6f else (if page < 23 then 0x1da876c17906c419700a825eca100a745bc0c20d361fd47d21ea8c601ea47d117a00b11d1091503447fa287480028d8dea1894b052de4b7d2df82a715f858d28842901a90a4325c4b7f2bc86030a78e581aa91b50b200b41d540971fdcf131f607d92db0bb500b86c3010082b25f48db else 0x34008de23c096b25d83580d689681dd89ea3e849e927b055f41489723b446d137882c71b409590c2c95a0c345390b110264358f9c0a3c77b3798dad02606a63c245d71d0496c17b45f13d085cf0a6809f023c75709d0d2b1ed08eb3bf8a272848d3834ec5be3b10ab60a042f53f24963)) else (if page < 26 then (if page < 25 then 0x2fd0ee43c987cf3bf084e31945ae40a0d2817950741d389c91db45c327cc7ad0d647681d7059717dc95b23746040c30c4c02246ce29189f102843281eb0dab0be05ff0df479440785fc3cb82603d0435d15e0dd53af86790b80042279c6ca2a24d290aa48dc0bd828c37740bb1e18f91 else 0x32e4d7c1f404d2408c7a71ac06b31de488d1fa026f3190c2915d09bd31d4f7b31746c61a34d631f1cd5c32fced32f2c97a3cecec51fc4d6d3ce080a28b058b32f8c5e13e880115d48911e788ee1cec65932f507533e827a1a88de014e079017707ef1ed46a11af0593165075018e4de7) else (if page < 27 then 0x33ec09633c0f220238d1716d85f43488d6002d42620a7c6a016285ab18301711d4cd6907f0fc115745313bc4d0d30ac5770beccdc292c26e45787b6166cc581ec46bd0a487b70a84c2e1fccac626fc7601d7c7b30b98cbb33509ee276c9d6336096724fc2f117487cd2730ae7280c2ee else 0x128102f8a2f21187b832c8ee228a4930256059a35847f034d09cd1758f2c1764c301ab49ce271ca30204ccbc1760f2128f8f0d3d2c6b11e987fe271820117b05ba1d085d316e05bb2700d663ca854c30b453a2a28cb71d8473f28b87b935bcd37136c59e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x42890a21a3d0a242890a242890a242890a2428869142890a20a950a242890a21a550a242890a242890a242890a2428858242890a242890a242890a200690a242890a242890a22c6880724ecbf909d4b111cf80a11ac87de246cda02c28001000068c15c86f83740b1b21fc84724b8c60 else (if page < 2 then 0x42890a2428865642890a219990a242890a242890a242890a21c206c342890a242890a242890a21b050a242888cc42890a242890a2428890734bcc5b42887431ba10a21a38d5e42890a242890a21b090a22ee86a824950a21bc90a242890a21aa50a242890a242890a209d0a664288744 else 0x42890a242890a242890a242890a242887e942890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a24288b2e232d0a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2)) else (if page < 5 then (if page < 4 then 0x42890a242890a242890a2428872c42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242888fc42890a223990a242890a242890a242890a242890a242890a242890a242890a242890a219d10a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2) else (if page < 6 then 0x22fd0a223890a21add0a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2428856742890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a21cf10a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2))) else (if page < 10 then (if page < 8 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242884bb42882bf42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else (if page < 9 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2)) else (if page < 12 then (if page < 11 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2) else (if page < 13 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2428864342890a242890a242890a242890a242890a242890a2)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else (if page < 16 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2)) else (if page < 19 then (if page < 18 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2) else (if page < 20 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2))) else (if page < 24 then (if page < 22 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else (if page < 23 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2)) else (if page < 26 then (if page < 25 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2) else (if page < 27 then 0x42890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2 else 0x10a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a242890a2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x308164092019f206102c8127081640ae049a784be9212ffe03f017807ff80fc06e02ffc06e02f00fff01f80ec05ff80ec05e01ffc076037017cec25f3b08fce817403e01e00ec06402a00d4e817407a01f00f00760320154dc25f3708fcd816c03e01c00dc06402600b7701f80dc02fc406202f014f101880bc05b880bc05a0299784b65e12997847e5e11d978467101780b4057ac07602f015f602f015802f580bc05a02bbc05a02b005f602f01680af480c4052009fc06e02f013e202f014809f380bc04e007ce037017809f7017809c00f9c05e029013de029013801f701780a404f8404201d00ce1010807c0338404201f00ec201f00e80663e11d8f8466d80ec03e01bec03e01b005db01d8074037d807403600bb601f00e806fb00f8074037f00e806c017840b202100cc201f00c805eb80dc03e017dc03e017003d700c805c00fb807c032017f806402e0079202900c8026480a4012007,0xad20aa40a760a480a320a1c09ee09c0099309650938090b08f508df087b0817080107eb07870759072b06fd06d006ba06a4068e067806620635060705da05ac057f0552052404f704ca049c046e0441041303e603b9038b035d032f030202ec02d602a8027b024d022001f201c50199016b013e011000e300b50088005c002e0000) else (if page < 2 then (0x8103e81c40c30207f0388186040fe079038c081fc0fa0618103f81f40e37f0bcdfc2e37f0b0dfc2777f097dfc23f7d0b8df42c3fc0f605b01dff03e81ec0b7790b8de42c3fc0ee05701bff03b819c06fe40ee06702bff03c81dc06ffc0f207702bff03c81dc0cf710b0dc429f7109ddc426f71097dc425b71094dc423f7108edc42330207103681a7881b409a02dfa07103680b7e81c40da04dfa06d0358137881b40d602dfa07103681af881a4092029f207103480a7c81c40d2049f20690338127881a40ce049b0853ec214db08526c2137b084bec2129b0847ec211db08466040c205d02ce102e81640a30207d0308177e81840ba01dc205d0268077e81840ba04dc205d02d8077081740b604df20590248067c81840b2019,0x8d008a108720843081407e507cf07b907a3078d07770761074b0735070706d906c306ad067f0651062305f505c705990583056d05570541052b051504ff04e904d304bd048e04600432040403d603a8037a034c031e02f002c20294027e02680252023c0226021001fa01e401ce019f01710142011400e600b8008a005c002e0000) else (0xfb03dfc81e7dc0efda06deb035f481a7740bbb605bd902ceb815f540ab9a04dcb025e481271c08f7e03fb3019d880c6bc05f5a02dab015d480a69c04f420219f00fce80766c037320199700bc880463401b1200985002c041fa0f506ec041fa0f5076fe83ec1d60bb8083e41ea0e98083e41ee0d9ff07b839c16ffa0ed06682b7f41da0eb066fc83a41920a9e90738324153f20e907382a7741b60cd04efd82fc1760abfb05f82ec1677c0b805b82c814c09601b7b02f81700b7059025806d7e0b7059829fac15a0ab045f582ec15a0abbb05682ac1176e0a9053821edc13e097043e882c412208db104882341139a0ad04882373413a091046d6824411a08b9d0488234117920a90488226a4122089043c081e40e2061,0x8b808a3088e08790864084f083a0825081007fb07e607d107bc07a70792077d07680753073e0729071406ff06ea06d506c006ab06960681066c06570642062d0618060305d305a305740544051404e504b604870458042903fa03cb039c036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x3c015009e03800a003dc00a804f018005001ecc054027809802800f6402a013c048014007ae815009e01d00a003d6c0a804f00d805001eac054027805802800f5d027807402300f7803801380700300073c017409c03800e8039c00ba04e018007401cf005b02700e003600e7002d813806001b0072e816c09c01d00d8039fc0ac04e01f805801cf005602700e002c00e7002b013806001600732015809c02400b0039740ac04e00e805801cb6056027006c02c00e7f02a013807e0140073c015009c03800a0039c00a804e018005001cba054027007402800e5b02a01380360140072b015009c01600a0039fc09e04e01f803c01cfc04f02700f801e00e7c027813807800f0073c013c09c0380078039c009e04e018003c01cc804f027009001e00e5b027813803600f0072b013c09c01600780395009e04e00a003c01cf805d02600f003a00c7802e813007001d0063f016c09803e00d8031e00b604c01c006c018cc05b026009803600c5d02d813003a01b0063f815809803f00b0031740ac04c00e8058018b6056026006c02c00c7f02a013007e0140063c015009803800a0031740a804c00e8050018b6054026006c02800c5602a013002c0140063f013c09803e0078031f009e04c01e003c018cc04f026009801e00c56027813002c00f0062a013c09801400780315809c04c00b00380189c04c008c038018ba05b00e806c013f804f01e003c013ba04f00e803c013b604f00d803c013a804f00a003c013808207fc0fffa07d,0x114a110110b8106f10260fdd0f940f4b0f0f0ec60e7d0e340deb0da20d590d100cc70c7e0c350bec0ba30b5a0b110ac80a7f0a3609ed09a4095b091208c90880083707ee07a5075c071306ca0681063805ef05a6055d051404cb0482043903f003a7035e031502cc0283023a01f101a8016c013000f400b8007c0040002a00150000) else (0x3f81900ac03f0120059fc0ba05601f807402cf005d02b00e003a0167002e815806001d00b3201740ac02400e8059fc0b605601f806c02ce005b02b00c00360166402d815804801b00b2e816c0ac01d00d8059fc0fc05401f80f8028fe07c02a00fc0780147f038015007e03000a3f01c00a803e0180051f00e005401e00c0028e005401cc0c0028f007002a00e006001478033015007002600a3801980a80300130051fc0c805401f8090028e006402a00c00480147f02e815007e01d00a3c01740a803800e8051c00ba0540180074028fe05b02a00fc0360147002d815006001b00a33016c0a802600d8051900b6054012006c028ba05b02a00740360147f02b015007e01600a3f01580a803e00b0051f00ac05401e0058028e005602a00c002c0146602b015004c01600a2e81580a801d00b0051fc0fc04f01f80f801efe07c02780fc07800f7e03e013c07c03c007bc01c009e038018003df80cc04f01f009801ef806602780f004c00f78032013c070024007b3019009e026012003dfc0ba04f01f807401efc05d02780f803a00f7802e813c07001d007b8017409e03000e803df80b604f01f006c01ef005b02780e003600f7002d813c06001b007b2016c09e02400d803d740b604f00e806c01efe05602780fc02c00f7e02b013c07c016007be015809e03c00b003de00ac04f01c005801ee005602780c002c00f6602b013c04c016007b2015809e02400b003d740ac04f00e805801eb6056027806c02c00f7f02a013c07e014007bf015009e03e00a003df00a804f01e005001ea804f01cc05001e,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000)) else (if page < 6 then (0x69033809f4819c08fdc0d2067f605b00ddd02d806fd81740b7740b604bee05700bd902b805fb81640afcc027f407a01dfa03d016fa02d00efa03b00efa03b016f901c8067c80e4053c80a4033e4072037e406e019e406e029f4067c80cfb01b80ced01480973011d60239c047d00c80573009ec0277009d40272c05600bac03600b9c02e007ed4757e8072dfe07e03e00fc07c03c7f03f01e007e03e01c3f81f00f003f01e00e1fc0f007001f80e0060fc07c03300f80780267e03300f80730267f03c019807e0380133f01e00cc03e01c0099f00f006601e00e004cf007003300e00600267f03e019007e03c0123f81e00c803f01c0091f80f006401f00e0048f807803200f00700247803801900700300123f01980c803e0130091f00cc06401e0098048f007002e80e006001d78038016c07003000dbf81740b603f00e806de00ba05b01c0074036e005d02d80c003a01b7e038015807c03000b3c01c00ac0380180059c00cc056018009802c,0xb6f0b4e0b2d0b0c0aeb0aca0aa90a880a670a460a250a1109f009cf09af098f096f094e092d090d08ec08cc08ac089908860866084608330820080d07ee07db07c907b707a5078407640744072c071406cb0682063905f005a7056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xe58717073019b961c0c1c8064e2c6ed0720193811b641b405add86c306d016b6c1abc1a8054d606870660133ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1dac1fc07eed60fc03e73e38beb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bffe83cddd869fa70c9f4c192e482fded20fe07e01f80f955010c0840030012fc08003f81f40dc05e01f00ef981ac0c8063821a000c205e02c014007c02000f806801d6004001840bc05c02800825c06e01f00c005e02a0135800f207103081780b00500107e83e41ebd60cb055f683ac197ee0d906bed83575c1abe80bc05c02c8148094b904ad98256cc14b7a0b3bb05b82ceb41520a59d04c8256ac11a08b9b046822e9c12e087c7044821e2c10f0e085fa07903aeb02580af681ac097dc0ce027,0xa0c09da09a809760944091208e008ae087c084a080b07d9079a07750750072b071306fb06e306cb06b3069b0683066b0653063b0623060b05f405dd05c605af05980559051a04b6047a03fd03a6034f02eb02c902a702850263024e023901f001db01c601b1019c017a01580136011400f200d000ae009900840063004200210000)))) else (if page < 10 then (if page < 8 then (0x1d80dc068033419408cff07d03d81dc0de05f4001fe0fa07b03b81bdfa0fa07a03b01b80bce006c83581a80c804c5c028013209604a02225006801800a404c008bc02000f20760340163401600910470230111d00d8068032418c088d0058028012208e0446c02e014009904a0222000ff07b03b81bc0be8003fc1f40ee06f02fb7817c0a004f825811dbc0be050027c13408eb805802a414c0a40447e03c01da0ea07203333015809c04682281091c01d807c03a019006740381ff03c81840a003700f80672015009804482181093a05d00f8076039015006b811ac7fc1dc0e706f036817c0ba05bda604e0072d302600316a013809800e0062aa002800c004dc05e028013a09a0464b00e206501e00c005a02abc04e82681320910464b00e206501d80bc05bbb0d5fe00e406a03481980c8048014008a600b004401200800340140060027203881b40cc02d011004801400600273831c1700b005482921804c016004001a00a0026d02e813c09b0457203501980c805a02b0150044012e406a033019004401200500180095903901a80cc0640114340e406a0330190045c80b405602a008802400a00300125607202d01580a80128b808802400a0030012190fd41a0050f307460bc01e74437705c02c8070032dd869a0aa01545c21983600b12688ba0de02f6362fc82d806d7e8ba20ac0165fa2e882a0051930bf413401a9360ee03765e31a82e80757e0b4c128014e046ed0700182d415fc130018b4811c00e,0x110d10c4107b10310fe80f9f0f560f0c0ec20e790e300de70d9e0d540d0a0cc10c780c2f0be60b9d0b530b3b0ae60a9d0a460a2e09cb09a609810942091008c70870082707dd07c5075606e7066b062205cb058f052004b10467041d03ae0364031a02e802b7026c023b020901d701a501730141011000eb00b90088005600240000) else (if page < 9 then (0x63405b00dae882b015002c0145fa05602a0058028e2c0e407001900c1c08d5e05a02b01523005801b808003a01900b5e010007903a01c40920199401c40ce03701800a40491802c00dc04001f00c8022f808003e81e40d806b01dcb00fa07101d80bc05a02994012407003001480980497f03d01780b805b025006a3a04a015006801c00c005c7c08c02600b0038010007be02000fa074030813405b7003f81f40e205001780b7301900b605400d8051760b0056829012208be705c02c01520a40444001fa0fa07c83341777803e81e40c2049014ca80d403a01600ac0152c01d80bc05a0290064580ac03600c005c00daa0b604c00d8031f80fb07502e8137cc0ae054029c10dd40ba05702b0157b40ba04e026c115f80fb0750368175ac0b604c025c10da809c04c0254109f80f807a83901a90007d03081780a002000e80500196004001c40c205e026808003b1802480e004001900b00523006102b80dc04001900a4700b803c010007402800b9601c40d803b01780b40494803401600a00490230022b007802c81580a804800c4b80dc03e01800bc04c00eb002000c205e02c01400412c03600f006002d01500925803c01800b40540240064a00700300148098048008bc02000f207403401600714c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e0160074b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d00500184b80dc03e01800bc05400e8c016007002000c8050011fc0bf05d02d815c09e8083f81f80f807803832815409a0470230117f40ee07603ac1940aa,0x13bf139a135b131c12dd129e124711f01199114210eb1094103d0fe60f8f0f380ee10e8a0e410df80daf0d650d1b0cd10c870c3d0c010bc50b890b4d0b110ad50a990a5d0a2109b1094d08f6089f084807f1079a074306ec0695063e05e70590053904e2048b043403dd0386032f02d80281022a01d3017c012500dc009200490000) else (0x5800fa07103081600a002000eff03e81c40c205e02680ec0417e03f81e40e206e02f00f806f1e02f00f807602000f807401d0007d03081780a001d00c80325c07103580f8076030017803a5c06e01b80c005e02900f803a3806102d80ec04001d00a4780bc03b010007c02c00e9601c40d603b01800b4049b80d803b01b80bc05a029ba05702b015609b8e00ec05a02000e80640177e04001fc0e206702f00f806fac41e0070b802000e206e0338184092030d6206a03301925c07103700f806e02f014803aaa00a403200a004f57358eb1011eb1009f602ec15a0aa0548246000c205e02b814006e02000c8053f815809c04c01f8058015f907382dc1600a90525e02b41540a904882325c07103700f806e02f01500a71a02b8150037013e362e882b8150037013ec02dc140099048821f5883800c19a0bc05802b41540a4aa8013bf02000fe073037017ba001c80b405602a0048014006002740376808f9f1bb6fc08003f81f40dc05e01d80bfab1c0caa812e037019007c03001780a401c0048e018409a03c010007402800c8003081780a004d01e008003a01400676a35781a80cc064cc06401a80cc0640260122000c205e02c014007002000c80580296004001fc0c205b02c008003bd58e0655409701b80c803e01800bc05a00e00276a357808f811abc027c08d5e073ed4703ed407203501980c805a02b0153b51abc0e406a03301935881680ac054e046af03c81840b40598f01840b603e01d808003e00eba60ac0165d305400a2fd82d806d8dc17403ad5c0cc0265f805600b2fc02a005197017403a,0x123b11d71175111110ad104a0fe60f820f2b0ed40e7d0e280dec0d950d310d0c0ca80c760c120bd30bbb0ba30b8b0b420ad20a7c0a3309ea0986094708fb08b2088d0844082c07e2076f074a073206ce063405d00553051404be044103dd0343031e02f902d402bc0256020a01d8018c0128010300de00b90094006f004a00250000))) else (if page < 12 then (if page < 11 then (0xb802000e206e0328140061ac40e797025c0ba05702b00dc03e018003a740ba01f00f007602a009e3405b02b80fe03fb802000f20710370140060029fd066828013a094048de01f00e004001f00c805802800e0044001840bc05c02800f004001d00d00525c06e01f00c005e02900f801e5807d03580bc05a029fa07103701a00a003001480980116004001840bc05c02800663c03e010007c02600ee7e0fc07802040fe0619b02d80ec03e01d80e006e0269b02d80ec03e01b809802d1c02e008003a01a0066e01f00f006e02f01680a805200c8c016007002000c805000ff00e006c83201319701740ae05600afa01c08d5e17e04001fc0dc06402f015007c03bf907382f816e0b205480db1a02d815c0a8013d5409701b807c02f01680a403e004e046af0b002000c205e0280134040019eac7030b803900fa07903881b80a0030eac7030bc03900fe07903881a80c8058dc05e01f00c005e026010007c02c00e8003e81c40dc05001f00ec05e02d0074001fc0e206702f00dc06002f01570235784600c205a01b8074032016aa812e03700f805e02d0148038009780b003e010007c0320160070022aa04a00600290130064014006fa07403881b80c204d01e00c2e0080038819c0a002f014d8010006102e015c03e0199400dc060029012006400f2803400dc06002f0148092e007d03881b80d005001847009a03b010007403200b8e01f409a02d0100074029760a004f82741180859401a006e02f01680a63005801b807c03a019cd05e02b41540a9048f3f07f03f00fc07ce7e0fe07801f80e155413c09800f0062e9027813001e00c5d204f027003c01cba409c04c0070031da80d4066032004f9f83f01e007c03855507f02a00fc028e006a82d80c0036b4e0b605600d8059c0c04755025c06e03380f807603001780380090007103701b00a003e01800bc04c00e8003f81c40ce05e02800f806002f00772035019006e02f0138048014004,0x165015f915e1156e151714d81474142b13af133212ce1284121511be1174112810c4106d10230fb40f5d0f210ee20e480df20db30d400cc00c400bc00b440ac70a5709e409710902089c083a07e3078c073506de0687063005d90590054604fc04b30474043503f603b70378033902fa02bb027c0240020101e9016900ec006f0000) else (0x9701c80dc06401f00dc06002f016804801c0048f017806e02000f806801d74005a025009002800dfa0cd05682a412318030812404001900b001f2e02e816c0ae05602a00180088003f41d60db066e48244114089aaa0fc05401f00515541f80e003e0182aa83f013c07c00f57e01b806402e00a00255507f02b00fc02cba009c04c01840435541900980240062aa832013c04800f5d22aa83c013007000c5550540260050018aaa0e005601800595a091046821abf1554025140860427f839c1bc0d806b831812d7804001e40ce058013cb80dc03e01780a805200ebc04901b80bc04001f00c805001df40f2071030817809a02000ed8010006102f01600a001dbc05d02c015c0ad05202301150006102f016c0a003b0100074029d00dda07103501a40537e8ba20ac05400965c07101f00bc0540260075d204f027013001e00aeaf07001a80cc06403076a35781c80e206d03300b7f41f20bb05c02c8148094ba409e04e02600c20218e013407602000e8068033c0c1e0070e0607203501980c99702740ba03980f807802a9d02e807c03c01d808c0351e02f00dc05e02000f806401dc00bf05882b00c002c9d02e807c03c01d80c801a00be0617807e03e01e00720248066aa83f813807e00e555056027805801eaaa0fe04f01f803d5541f80ac03e00b2aa838013c06000f55507002a00c0028aaa09e04e0078039740130018ed45a702d01580a95541fc09803f0062aa83f81c007e0305d004f007ae80270039740b4e022ba45a90115d22d3827804401ef807803901900b805802a4148088,0x120c1174111d10d11095103e0fd80f9b0f6c0f2d0eee0eaf0e630e240de50da60d670d1b0cdc0c9d0c6e0c490c270bd10b870b300ac10a5f0a0809a5093508e908aa0853080707bb0762070c06c006690644060505ac055504f104a8044403de039f0360032102e202a302640225020001c101820143011e00f900d400af00700000)) else (if page < 13 then (0x1f20ea07482a7b41cfff41cc0e405d82c015a0a48003c81d80e806102f016009a0380107402c0152097043e3405702a00e2031c6c5d105702a00e20318003e41ec0e806c5d004f026006e017e705f02e016e0b204b00dbb51bb41e0070ed46af07801c2c006102f01700a00490100066d80ec06e01f00e006e03201800bc04c00e9d02e80b405602a00f807803b00d00480140060025e02c00f807002000f806803201600a6102f01700b005001e008003a014005e6827c13a091ed60fe07e02000f207603701a00bc03e01c76a3a09abff81c80dc06402480dc05e02d014804801c004c680ba05601b807c03b01900c005e01a00755402f017007c03c00f807403200e0060012000fe07d037017807602f010007c03a00ee046af2aa04780c205401b80bc04001f002702357858010007b03b81840bc0500106e02f00dc06002f014808003e0190076e02f00dc06002f013007c03a01900775638184b80e206401d80dc06002f0074001ec0e206b02800f806002f0075e02e00f807602000f807401c00cd6216004001f40c205e02801240410007903401840bc0500100064011780b803e01d807c03a0190077f03e81e40dc05e02e00ec05ff40f206102f014009a02d00cfc03c010007c03a0130070033700f807602f01680a401c00cfa05b01f00ec05402000e80667813007903081680b201e9601b009a03001680a403b1c03e818404001d00d0052000fd07603ac1600ad0464e80fe06b01e00ec05e01a8f017807602f00f80640172c03e813406002d01480335783800f205a02c80663805c01d807c03a019be01f40f206102680b65004901b80bc05a029d5e0fc03881b40cc02d8e01840b603b00e8067a083c01c007003073f07f03e00fc078aaa0f807801e00e1cfc1f00f003c01c3a083e013c07800f55507802780e001eaaa0f004e01c00395541e00e00380182aa82a013c02800f55507f03200fc048d5e0e00398183ab1c0caa812e037019007c03b01800bc01c004,0x16b11682166a16141597155b151c14d01493145413fe13cc139a133612ac1207118b110f10e01053102e0f980f0b0e7e0df40d670ce70c6b0bef0b6f0aff0a900a1d09ad094b08e90887082607c40762070c06b5065e060705b00559050204b6046c042203d8038c0342030302c402850246020701c80189014a010b00cc009a0000) else (0x1ac4ba455504e02600c2021ba009e04e018404374013c09c04c0086e80278130061010dd008c027813809802c00deaa833013c04c00f6f02dc14009f04e8238117d041f00e003c0182fc08003f81e40e206101b80bc03ff80f00768330159740aaa13a05d01e807c03c01ddd02aa83c01900700245d22d383e013c07800f6af2e815541c0060ed45d02aa83800c1dac1f80f804081c7b51abcba455504c0063589748aaa09c00e4001fc0ec06e03081780b005001f00771b174426c0b605400f8070032017805b2e04d81740b605702a0070016c680b604f01fc07f9701740b603f80ff2e02e816c09e01fde02c015c07c02000f806401c008eac6af039e5c05d02b815809e04e01b807c03c01900c001dac42fc0d404001fc0f206402f015007c02fed473f07801c23c05e010007c02600eba0555003eaf0bc04a01f80f804001f00d406401b80c0053550047d041fc0e003f0182e8047013c09c02680ec040014b002000c205c02c014003fa1c2c00f806602000c205e028008003b0007e83d01e00e406e03301780acbc05c01d80bc04001f00e805001d55025011801b80c005202601000640158d8ba212805b02b81580a803400c32f17e425c0ba05701b807c030016809b1a03a01700b0057022006e027f807003501900b805002641280888003e41e80d706382e32e04e817409e04e00f80780320156b12e81557b51abcba0555ed455503501980c80220050018009900a804c025c112084ed60fe07c02d80dc06102f00ec06e026e806ed2aa04b80dc06401f00ec06002f0070013b518d425c0ba03700f806e030017803a000fd07c837c1a80bc05c7303341780ad05482475781c80d406603200880140060025d02d8167fe0fd07c83b81c80de06a033417e099ea07202dc1520a7ed073033415bd5c0e5da8e82072da06b0353a81cc0e4,0x151114b81479143a13fb13a21363130d12ce125d122111bb116f112310e410a51066101a0fdb0f5e0ede0e780e390dfa0dbb0d4c0d270c8d0c000bce0b840b5f0ac50aad0a6e0a0809b1093108c0085107d1075e06de0678060805be054b052604f40481043803b8031e029e024701fe018b016900ec00b000810069004400220000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x174013809804001f40f206102f00fc04001fc680ae04f00fc06f7407a03700f807603001780a803400ecb80dc0460070031c00cd05f02e015c09c030007f8019a0be05c02700c002f00fdd005d82dc13c091042018404374013809804001e40c205e02e0080011da8d5e17004001e40e4071037014006002de806ed0bf02000fe07103201780a003e01800bc01da242c00e006602000f2071010007e000f206102f014007002000c8058029cf81c80e00305d22aa838013806000e5fa2e883d01780b70590250058028d5e12e03901b80c803e01780b40520220070013681980be05d02c01580a004f8270122087b0033019008003081780a805000e80678185f810007f03701900bc03e01d80de000fa06102f014004001d00d0052aa046005202000f806402800a0026b109703c00c803b01b80c005e00ec205e02b814009a03700e80672f17442580ba05702b015000cfa07a03c81d80e206801c00b6740ba01e00ec06e02f016806af807d03c81c40c203c0168077c81c40dc06102f0124060020fa079038812404001900b0023f81e40e203e01b80bc05200ebe02000fa07903581340772803c81c406e02f0148092740ba03f81ac07602f00d5a02b015006600a00300123004901b807c03a0198e013407601f00e8066f807d03c81840b603bb705802a4148091043db82c015a0a904882375783800fa05d02b00763806102680b403a019d80548280132094048d5408f017807c02b013808003e00e00273e2aaf3e2d3f4135783c00e1ac4ba455504c0063b515541e0070ba0555002dd02aa802f1b17442500b605702b01500490185d02aa81ce3007903080dc03e01d00ceaf2e815541e00708e00f005602000e80640178d016c09802f00f807003201780a404001f0074b0078030016809003600bb805b028013c099042ec035416e0a004f82672e04b01740ae05602a00198d8ba212c05702b015003b0067602ec1600ad048821adc14009904a024410fbb41f00f007001c00b2049,0x16d1164416051588154914e61483141d139d1310126911f61179114710fb10880fee0f640ee60e660df60d830d100cae0c480be60b820b1e0abc0a5a09f809a1094a08f3089e0854080a07c00777072e06e20698064f05cf05b7059f056d052e04fc04d704b2043f041a03c30384032d0293023c01f301aa015100eb00a200590000) else (if page < 16 then (0xb802000e206c02f80c3bc1a3c40a2049e2061028f103780bee416f0005f02c0141a40b20498002f81780b8058508264123720998083fc1fbfe0bf05bff82fc13f0107f82fffc17e0bb8083fc1f3fe0df04fcf824411f7e0b704fd0827c1237e0bb04fc48216c4152091b9054df82ec16f7a0bbe2051026e6832c11b1a085b10568246f415b7c0bc05c02c01417e016202c0086b032e838010007f03c81c40c005e01f00c005e00ecba10107c83c01c006001800bc03f7e00580210085550560260058018aaa0ac05400b00515541f00a803c00a2aa82a013802800e55504e0260038018aaa0f805601e00595541f00e003c0182aa83e013807800e5fa058827805001e0087383241600a9043f0236c9abc1c80be05d82e016e09e04c022c10c05a02a00e806d55017c0b705902a410803600f806402e004d5e0e003881b40cc060016f602f015a0aa052024788184092030014809803a0198003e41e80f007203801ac0d406402e0150098d5e0f803881a80d2029e046af2aa01b80c205401b80c005e029010007c01c004d6217e04001fc0dc06402f015006e02ffd07c83901760ad0548246f808003e81e40e206b01dc001f40e807102680f003e01d00a0033701780a004e824410bac41f006102d0166aa047c06002d014808003e01d00c8013b583f81f8081030f6b07f03e0102061,0xf880f3e0f290f080ee70ec60eb10e810e600e230e010dec0dc90da70d850d620d400d1d0cfb0cd90cb70c950c730c5e0c3c0c270c050bf00bcf0bad0b980b760b610b250af30a4c09d909a70968092908ea08ab086c082d07ee07af07630727065905cc0573052a04c8043003e4033002b0025a02030186013d00fe007e003f0000) else (0x8c01a409203801000640297004001c40d806101800bee008003881a00c2030017dc0100071034012406002fcd064d8010006102e013404001fdf06a027e020ff04f01e00c001eeb065822f6c19a0cbd7064831ed81340979c092047ca00595042ed026812f4812408f44097840be057c205f02ddf007de00f005de00f003e4831c10fb40ba04d8082fc1437e0bd050e10288127f81840bf840a204d8082e41430105e8287481240132005a104e8246f00f803f0817c03f0107e83e69410bd60cd065fe82f6f413b620a1048c0417e0b18082e41637e0bd058fc82e7b81bc0d0065031811d7e03f81d80e206101f49002e68327400b640ab740ab94093aa0cdaa049e406a0330190084d906aea825754193ea0d5a701b80bc050025011801dba0d5,0x90808b1085a080307ac07970740071e06d406b20690066e064d062c0618060305e205c105ad058c056b05570537051704f504d404b1048f046e044d042c040903e603c503b4039203720351032e031902f702e202cd02ab028802650243022e01e5019b018701720161014d01390125011000fc00c000ab00960081006c00150000))) else (if page < 19 then (if page < 18 then (0x17004001c40dc0650186682a413a0910425c0100071034019c0c2030ba40a100f00700317e03f81f40c203b017eae0260122fc08003f81f40dc05b01f6b032e81300912e01f00ec06002f016809b5783800fe05f02a6e01f00ec06002f016808003a00b8f016c07c03b010007c01dc08d5e06102f81535017c09f04b02472410b9a085d5054027005001ce006a82700c001cd5c085d620d5030817e5e08003881b809203801800a40497c0b8058027c13bab80cbd00ad054829bfc1fa0b7058548244114089d405f028013e09a04765026c001fa0fa07a0334179980c804e0260038018d405f028013e09d0426a82f014009d04d7e83e41d00d8d6206102f8153901a80cc0548244113f80f806603200f8078ed610103e01e25c03e01800bc054026b802000e206e02680c005b6e037fe07d03880ec05e02dbe05d82a4132091e8071703780bef81760a90500247f419a0ad0550246f815209d048c0017c0bc05c0247fc1f20e406a02fbfc1f20ee07203781a80befe03001780a804001f00d5d80ee4411e0848f01fc05e02000f806bfc1be0d4d0050024411c085ff0778392f01600ad0550217341960bc05002741356003f81c40c20580105f80fe07d03880ec03f1c01e008003a01a002d8010006102f0124040019ac04f021405801ef405d82dc148094,0xf2d0ee30ea70e500e110dc70da20d4b0d190cc20c830c140bbd0b7e0b420b2d0b180adc0aa00a880a5609e509a9099109620933090408bb08a7085d081407cb078f0760072e06e5069c066a062005c905b4056c053004fe04c204860457041a03de03880333031e02fc02b202900254023201f601ad0163011900cf0078003c0000) else (0x1fa0f907b03a35783f80c205f02a76a2aa8356aa82a009804801466828012208c04402132f81680ad97c0abc80d404e82681320960424001fe0bc05b82c3401600a004882335819740dc03b01b80bc05a029e805682a4111580a8052d8010006102e0160041b809a03b01b80bc05a029d505d828013e09db002000c205c0248080033000548274123fe0fd05c028013fbb00b4056f405902b4152094d00488238118088ff07e82dc14197c10b97c0cbac010a0658003f41d80e406603201780848002f01520a0048eae03081475819740c2051cbe0d5ba00d505d827c039c40ca03e01d80bc05a00ee0465d0b002000fa06102f0140041ac0cba071028eb032e81575819740cbac0cba005d6065d042eb032e8357b583b01b807c03c7f83f41e80dc05dfe83e41d80e8064e3405b02b815008003f81e40bc016d5c0b6037013007c03001780a404800eeac70335819742e008003c81c40dc05001800bf5705c010007103701b0061ab81abab80abab800bf20c905482901232e03880dc05e02900fc0017c0ad054eec03f817c0a97f04001c40dc06102f0124060020cbe04c02458010006102f01540416004001840aa0500106342bf04d825c12805b02b815008403700f8070030aa802f0078013fc1f20e406f035016e036e046af0b002000fa06102800800330007f03b01c409a02f016807e5006501c00c0052026,0xfe50fb60f770f520f130eca0ea50e8d0e370dfa0dbe0d580d290d070cbd0c680c2c0bd50ba50b690b440b080acc0a9d0a850a6d0a4809e409a709820950093808f908a4083107ff07da07b50790076b0746070706cb068f061c059c050204a9049104790461042503db03ab0379030802e30299024f01a80176012000ad004a0000)) else (if page < 20 then (0x1ac02e00cc06402000f207103700c005be00cc06401840a3aa09e030817f5784781c005401f00ec04001f00e803bab1c0c2e00e404001c40dc04901800b75785c01f008003881b809a030014dc010007903881b8092030b001f40c204900f806758955025c06e03200f806e0300178012e9028405e022009003c0092e03700f806002f014801ffc1f20be05e02c33413e091018e5d07c01c40d406903301332e83c00e006a03365d07f03f01e00e003000f8061d80b005682901199741ac0d40308164098019e0465d02d015ae00800388194061920c705c02c015a0a9ba00d405f028010801e00e55409701c80dc06401f00dc06002f01680135884780a803b01b808003e00ee2c6b032ec001fc0fa06e02f00ec06e01acd06582801320910424b80dc03e01780a804c01fcbe17e04001fc07c03bbf02000fe07102b80f806fa00b0050027c122088ed60f905f02c014007cee06b83401940b8050026412808e9701fc07c03001780a801dfe0f9074035c1937e04001fc0e205b01f00eee0080038819c092030d505e028013a08ccbe16004001fc0c20500100067e81c40c205e02680c005e0208002b4132091ba05702b412208597019c07c03001780a401d97c0d4066cbe08003c81d00d006102f0124070020d906b03501900a1048c001fc0f2037017808003e019bc05d028013c09d042f6b07e83d80e2069024ff83ac17c0bb05902b7f41f20eb06e4001fe0fd072035017d97c00bb081a9fe0f907203781a80b7b802000e206b02680c2680175881c40d4069014f6a357955025c07203200f80760300178012e01600a90530216e008003c81c4092030017ea02f814009f04c8213a016e0b00548244114084ff07c83d01b00b7,0x13b5133512f912ca124a11ca1157110010b610360fdd0f860f4a0f1b0ec20e830e1d0de10d880d560d190cd00c770bea0b840b5f0afc0ab30a5c0a1009b90970092408b4085d082107ca0780074406de067c064c061005b90594051404cb0468041f03d3038a035b031102f902e10298024e023a01fb016e013200db0092003c0000) else (0x1c80d4066832c17c0b704200dbe81ec0e705e02ec16e084ba00bb04700780397401a80be0420078039fe0fd07002ec13c09ced60ee06a02f817607e03e76b06a02f817609c03f01f32e03e81ec08401d00db1a155025c0ae05602a00fe03e0070013801980c80328183c01980c803801971b17e41760a604b00dbb59ac0cba10007c83bc0f8078ed60f406e02ec0fc07cfe070033019007e0306a8216fc08003f81ac0bc03e01dd5507f033019007eaa813609704a016c06e01f00dc06002f014f80354158070016500274134085eb05682a410bfa0f907503629c06e02f016409404900776b06482e00fe07c03b80df2415a09d048823bc01aa0700260122c0140091042ef035017c09f04c823810974016e08e00f0063301900a904c8246000ff0720350177c80df06a0274132084fd07302c015a0aa0525e02e012208101ff703ac1bc0d6068032011c08baa80170050027501a00a904f82475016e09f0488213f41f20ef0720336000ff072035016f74016e0940440078031fe0fd06f02eee803fc1fa0ee072035003d97410a065be0500204063b60a004e82501199741980c8032eb0066032000bac0cba0be050027c13bbb0aa811e02f00f804001f00c803b8013c060017803c0098d016c0ae04f027013005e01c0080011fc0fa06102800ec05e02000ec001fc0f906a82d8153dac2f010103c81a00b0037ed610103f01f3f81e00cc06401f80e1e00e006603200e0060b004e8244110086dc0568274128091fe07e03681760b704d7203501a20910425d82dc160021,0x11c91166111010d11085103c0fe30f8a0f3e0ebe0e820e460dfa0d940d480cff0cea0c930c540bc70b8b0b5c0b2d0afe0aa70a4e0a1209d609a70951091208d608990850080707cb0768073606fa06be0682064505f905ca0571054c051d04e104af047d043103be037502f50293024901f001be0175012c00f000b4006b002f0000)))) else (if page < 24 then (if page < 22 then (0x65d09401a80700300148016e008003e81c40dc04d0186362aa04b815c09e03700f80760300178018009d58e06554097019007c03b01800bc009abc2fc0e407002000fe07d03201800a803ed0056826412208eff06803341760b704c823ad815c0a904882175897e825c0ac05402780c803e01800bc0099701740b605702b015003e01c00c002dc08dda65d0b0038010002000cfb02ec16e0a601b65d066032000bac0cba0cc05802a412208cd860fe078038013c07002fff03c00de02faaa0e006603200c1e00e0037818005f00071037013406002d01200775885c0100071037014005a029b0056828013a091aaa0f004281c3811abc2c0080030814004001d00cf802140e004c02470235781840b405900ceb032e82c012208c04470232e955029c06e028007c036017cba5d008f02700bc03e010007c03200ecba55409703800dc06403000f806002f016803b2e97400b401f00c805c014004b003f41f208003081780a0020e706c03401920a90447402e01600a9042dd82dc15a0a9048ea82a4140099048e5d07801bc05fe00e003801a80cc060e7e10107f01f80f8078aaa0fe07803900fc070cba55409701b807c03701800bc05a00eaa811e042018407c03b00f80640091e03080f805e02000f806ab4122021d505c0280132096c680b605702a00dc03e01c00c004801f00465c09702e816c0ae05602a007c030cba0e002f807f57974023c0e006a027813005401f00dc05e020d5e0e002f815003fabc23c0e002a00ec05e02000f80763806d030813407802000e8053a01bb4aa812e037019007c03b01800bc0099742fc0fe07e03c01c808003801b807dac0cba17007e03e010007103700c3b583fc1a80bb05b81f80f9780b7058028013f5541e00d50386a82e813c09d048ee8358137abc25c072037019007c02f01680a404401f00265d06603200abf00cc0640260072029d005682a013a098048e5c07b0258074036,0x161315ba156314c9144913bc1380132a12ee126111e1117b113f110d10b4105b102c0fed0fb10f4e0ee80eac0e7a0e070dcb0d7f0d330cc00c400ba60b400adc0a930a570a1b09df09ad0964091808cc084c07d90782076007240697062405f20558051904a6044203b5033502c20269022d01fb01bf019d010300d10088003f0000) else (if page < 23 then (0x1ac42c20e406a02000e206102f00bc05a01fd6217e09702000fe07103201840bc030017807f5899742c00d504001840bc05001000675899742c00d504001c40c202000edd0072035016009100f007358955023c08403f815006e02000f801358997c2e00e404001c40c8030016e340b082d815c0a803700f8061ac0b603e01d80b404001f00775638181f40bc03e01b80c005e02d015008003e019aa808003e81840bc02f00e806401fdc0e406f03501a00c805f02e016e0b205702a011c084d6216007c02000fa06102800832f83f81f80e004000f8041974ba00e004f027013008003e81e40c203e01780832e97401980c804e02600fa079030eb132e97401c009e04c02000fa07901b80bc04197c1fc0f807203801a808001f00835819742c00fc07002000c205e0100066e804b417406e01f00f007603001780a8052004b0047810007f030816c0a002f010007f581978c6a17007f83e410007103701b40cc03001780b40571802c00e0040019002e5d0b0038010006102a8082e008003c81c40ce05001870235819742c008003c8184041ac0cba17004001e40e206b0187c03801700a004c82172e84781c003e017808003e01ae7e6af0bf03f81e008003801900a803e01deb004281300915541aa04c02465d06a81300918d8bf212e06a02ec0dc03e01800bc05201f0075d007e827411808800c5d00ec06e01f00e8067ab1c0c2e008003881a00a0030e046b032e83f81c008001f00dc04001f00e803b811ac0cba16007f038010002000f8077b519742e00fc07c03c0100030ed465d0b802000e206402800c005bac01aa04c0247f83f41c00d405d8270075c0cd606af32e85e02e00e004001e40e205001c00c0033c08cba5540b083801a806e02a014007c02f010007c01dfe0e406a03401920b604f026012208e044d80100061026807c03bfa0f906ae5d2aa04b80dc03e01800bc05a02900755409701b807c02f01680a4009da8d5e65d09700f806002f01680a404401faa80be05d82dc15a08400f8074036004cba5d00b003e01c009e04c02000c20500105802b413e09d048eb032e85801000790308178098020d5e65d2e815542c00e004f02000f204c0107003540c004c0246b032e82c015a0910440132aa04780bc03e01b808003e00a0026b032e858010007903881840bc02000ef02357955023c05401f008003e01900700125c03e01800bc047abc2e00fe066032010007e03880c005b7c09602000fa07402680c005a029,0x1c3d1bb01b161a961a2319ca194a18d71871180f176816f5164415de158514de146b13d1135e12de124411c6110510bb1062100b0fa50f3f0ef60e900e030dd10d9f0d6d0cd30c870c3e0bd80b3e0abe0a5809e509b3095d08a907f5076b072106ff067f0619058c050c047f044303d00343030702ae023b01bb012e00f100710000) else (0x1dac1fe0e406a02f80f9dac1f80f8068028012208e03880c005a029ed617007f03e00e206e02800c00539741fc0f807001c40c003e01800b75805c01f80f80660320100071037014006002dbf00d40500264050010bf00b101400435883f01f007a0388140078030016ff038017406001f80bc03ffc0e006a82780c003f017ff838017c0bb04f8267801aa0ba04f018007e02fcbc0ba05b01fc07e02ffe05b027813003f0178063541760b70526af0b803f010007103701980a0030016ea02ec13e09904765c2aa02e816c0a803700f806002f0168077e41760a40500278132085aa812e07001b80c003e01800bc05a02900765d2aa03c01c00ba05b02a013c06001f00c005e02d00ee5d2aa03c01c008003000f806002f016e5d2aa03f810006e01f00dc06002f014809801f97caa80f007202000dc03e01800bc05b5501aa09e017803eaa03c00c002f01600740317e011008003881b80a003e01800bc0580280077f82f01700b00507e83e417c0b80586a82d814009e04cf6b07f03f010006e01d80bc04001f00e803bb585f81fc0fc07c021010006e017807edc14009f04c8217fc1f20e406a03341600ad05482132e95501c007f03c81c407c037017808003e01d00265e2fc84001fe0f907203500e202f014807c03bfe0ad04c8247b519741c008003881900a00300168080033abc2e016007002000e206e028012406002d010007f2e85c01f008003881b80c805002480c005ba009104702000f2071036014005a0290108066000e206e02480c005a02900cc001fc0fd07a03341740b00568246000e206e03081780a004901800a4040019e046af04001fc0dc05401800bc04c02000f803ba01c08cba55407001b80c805e02800ec06002f010007c009da8d5e55403901900a803b01800bc04001f00c80131a02b815007102480dc04801fcbe17c0a7047023007d03881b80c205e026808003a0190074001fa0f407703901bc0d4064031815a091047021358997c2e016004001c40dc06102f00c0041d58e0665f0b802000e206402800c0053aa0a904f8264123d58e0617007202000fa0790388140061d58e0617004001f40e205002480c3b81c80de068032416e0b005682a411c084ee07383781a00c905e02c015a0a904702131b17441fa0e406a034015c0ad048823810007f03c81c406202000f8067f41c80d406802dc1600ad054824411dac4cba5d007f039013c09c04c021010006e03200f806fac4cbe17c0bc05381f80f007202000f206803201780a80190076b10bf04b80fe071032018407c030017803bfc1fa0de06d8334135ac41a808003f81f40e206403080f805e02d,0x1e0d1dc11d341cc11c4e1bb41b681b361ac31a6d1a1719ce1978192c18d618a7182717eb175e1708167b15c7154714ad142d13ee139512fb12bf1283124711ba113a10fe108e0fe70f4d0f1e0e910dea0d5d0cc60c630bf20b680ace0a0d09660900083f079a070d068d065105d1055e04d4044a036202e50231016300d6008d0000))) else (if page < 26 then (if page < 25 then (0xd6008502ac001fa0f9072035019208eff07203501a009f048f403811ac0cba07f03c818407c020f90648274132091be04b017c0bb05902000fa06102680e806002d01276b07f02f81700910408187f81e40dc06102800f806e01d00cff03e01e00e005f02e01600a0e405b02c013c0990488238109bb0d5c16004001840bc0500100067fc1f20f006a82a35785801fe0f0072035017c07903801840a002000fd5408083fc1e00ae04f02100c0030017d5408083fc1e00ae04882100c0030017807e020ff078038015c09104201c00c002d014007c0335502020f005702100e2060017e5c06602f81780b705702b013c09c046821007c0300105f8072035014002800865d07f03e01c007103000c005e02d00fdc01fc0fc078038010007d03881800bc04801800bc05a02900fdf807f83f01f00e006602f01700ac04e024410808003e81e40e206e03000c005a02000e80672e83f01f00f007002000f207103000c005e02d00ce5f2aa03c010006e01f00c005e02dd0050024411c07d03c81c406002d014fd03c81c40dc0490180066aa03f01f00c805602a013c071017803eaa04041e00ae05682100c15501fc0f807803901a00c905f02e016e0b205702a012208400f806402e0048003e81e40e206e028013405201dd600ae056827c12208403880c6aa04041f00f007002c015a09e04e024411c07003000bf57955023c0e003f81800a802f010007c009fc0fc07002b815a0a804f021010007103000c405e0190085d02aa03f81f00f007003541980b005682a413c091042018005e020d405f02ec16e0b005682a41099741fa0e005802b415209e048821010007f03c81b80c002f00765d07e03e01e00ee070037817c0b005682a413c09104202000fa07103000bc033e00e0056827c1080700300042020e006682c015c0a904882100c001fff05682a4141fe0fc07c03c01c00be05702b415209e048821010006001800bc033f80f8078035415a0a905082475783800f206002d015007c038010007c0320140077f83f01e00e406602f81760b805b82c015a091aa80ff07003541780a805002780dc06001800bc058010aa806000c580264122085e406a0340160099048823b2e83801740b605602a013806001780735783f01f00e005b01fc0dc06001f00ec06e030017803b57955023c0e003001780a803e010007c03a00e0027002e816c09e03000fc05fac0aa80ba05b02a00dc03e01d80dc06002f01680a403bdc0e406f03501a00c805f02f01760b805b82b815008401b72035016009d048823810997426c0e005d02d80f206e03000f807603701800bc03e00eed217007e03e0100071037014006002d014e3408003e41a80bf057027413209104201b806002f0075c01f00e005f82700e206001800bc05a01c0077e03801a80a004e825010bd58e06554097038016c0a803701900c003e01800bc0099701a80ae04f027413203f00fea82b013a099,0x2140211b20c4207b20081fcc1f271ece1e5f1dfc1d991d261cea1c431bc31b361a911a2b1977192b18ab17df16b6160f159c151f14ca144a13f112fc128c1226117210e510270f4c0ee90e1b0d190cb60c380c090b310ace0a27099008dc08b70888083207b206fe06570601054d048f0439037802eb0237019f01490095002f0000) else (0x37683f81c80e006a032411c081038c001fc0fd07c83c01c80e006a02ec13809904265f07f03901c00d405f02e016008001f00832e838010007f03881b80c203701800bc04001d00c8052ec16e0b005065f07f03901c00d404001fc0dc06102800f806e02f010756358838010007b03b81c40dc06102f00c005e02000ee5d0bf838010007103701840bc03001000772e18d02000a001f80bc03f7e01f20e406f033416c0ae0470210058028cba16007802000e006102f01400419742c20f0070035013c09803f81c00dc050010006001ddac1fc0e406a032411c081030ff03c0198070030817fc01c00700300063c005dac4cbc5f90be05e01f00ba05b02000fa07103265c05d02d813c09c04c76b07f83901a80cc06402040e2061d625d008083fc130080030808003bac4cba5f807e03b81c80d405882781220840388184039dc0e406f035013a099048821358997cb5009c04c02000fa0790388184076020ff07e83e41c80e006a02c81280910426b107f03801020718003f81fa0f9072034019a0990476b107202ec13a099048821010007102f0143581a1cba00de06802ec13a0990488210100071037018406002de805d82b4152091ed60fd07c83a01c80d4058024411d974ba016007e838013c09804001840bc0500106a02ec13e09104265f07e83901760b005682a41237481a80bb04e0260108061010eaf2e803c01c009903000c35802e815008504001c40c202000f8074033bb41fc0fc07002040e3cfc1fc0fc04081c40c3ac01980c804001840bc05001c00b404001d00c805b581978bf20fe07c03801740b604f027013008003881b8041c00980300062fd17441fe0a001600a34419741fa0f904001c40dc06102f014006002901074035819742e00fe07802000fc0710370140060029ed45d22aa827803d7401f80e00428078039bb41fc0f807002040e30007c83c01aa0a8ed60f9072035019208e03e6b10b082000fe06e02a00f804001f00c803b589974aa808504001840a003e010007c03bc009e04e826410b9701b80d800e0063f81c005f00fe5f04001fc0c205001f00ec040019d6065d0b004041fc07e03081780a0020d6065d0bf82000e206e0308178060020d6255407002000c205001f00ec04001f00eeb10b0038010006102f014004001daaa0f005d02d80e001f00e80672f17e41740b600f8074033c08d5e16003e81e40c2050010007f811b64cbc63507e82f81760b201d007c03a01bf8070027c132085,0x1c2e1bbb1b231a9619e219b318ff184b17be176516d8166515b1154b150214c614b1141713cb135812e5123111ce113410b7107810070f7a0eac0e700dfd0d630d270cc10c5b0c020b750b290add0a360975094608fa085307ac076d072106d50698063f05b2052504e904aa047b040803880308027b020801a2014900d6003c0000)) else (if page < 27 then (0x3b599701fe0f406e02f016009c04c02440f9abcba055407f83c01760a904881f40e006102a0140032004ed60f0072035415807e03e5d82a413e091e8070235795500fe06e032015006002f016808003e0190027f83901c00d406803301600ae05602a413808e04682201099741fe0f007203801a80be0380074033970aa80ba056027810806e03080c005e02900cff83c01c80de06803301920bb056027011c08d0427f83901a80cc05d82dc15c0ac0540260122084cb85d006a02e815809104201b809a03001780a4009840ae03e01c008003e01900a003b2e058410007f037017807c03a01b008003e00eaa80bb05b82b410808003f818409a02f010007c03b5501fc0f006602ec15a0a804202000e006101f808003e01d00cc001840bc04d0168074033744aa80fe07803901c00d406602a01420840380184074019cb80ba05b02b81580a801f00c0052008cba0fc07c03c01900b605402000e006102f008003ffe0f0072035019809904882132e174017409e03700bc05a0290065e02ec16e0aa04d5d006a02100fe03f0178062e903fc1920ad0488238038018f00720380121ac41fc0f00700207f810a06102ff003540c0018d6265e2fc84b81e00ba05b019006000eed60d503e01e3fc1780b805982040636c07101f00e006e03201800bc04c0160077f83f41c80d405f6b107f83901a80be04001c40dc06101800832e83fc1c80e006a02f817608003881b80c20300100074033cfc1f80f807802040e0061d6265f07c82000fa07103081780a003001076b0b003e410006102f014004001dd620e004001840a003e01d808003e01d00765f07c01c40c203001065d08f03c0138070030817806e02000f803b81038013c06102feb132f85801f208003081780a0020cbe16107202000fa079038818406fac4cbe55407f83e01c80d404001c40dc06101d80c005f0007903881b80a003701800bc05201fd5e0f804001c40dc04d01b80c005e02900feb107f83901a80bb04001c40dc06102f00c0041ac0ba20fc07c02a010007103700f806e030017803b2e83fc1c80e006a02f8102071e7e10007f03901c00d404e823810807e03e01e32e02e813c03f017e5e05d027807e037017ff02e816c09e03f00fc06c02fed60e4070035013a08e04201f00f10007f03881ac0bc03e01d80c005b7441fc0e407003501760b705802a410808001f00b32f82000fe07103701780a003e01800bc01dfc0f2071037018406002901000672e83f81e00e406a02f010808003f81c00c205e02800f80419742e00d504001c40dc06101800beaa838017406001d65d09782000fe07103080f807603701875638182000fe07103701900bc05001f00c005e00e,0x1eaa1e1d1d5c1d031cd41c131b551ad51a3b19971900185917ea175016a915db158514c41444139d133a12c7128b123211cc119d115e112f11001080104e10050f7b0f3f0eb20df10d980d0b0c980c0b0bbf0b320af30a800a0d095908dc084f07b5070e06a8060e05cf0583052004ad043d03960309029a01d90166012700a70000) else (0x68832e84b82500fe07003501a00ba058828013c09d04c825012208e04201f80dc03f01d00c005e02d014807c01dda8d5e5d12aa04b82580ba05602a00e206401800bc009974aa80fe07803901c00d404f021010007f03080c3b584a01c80d405b828013a09904882100e20300148092aa03f81e00e4070035010806101800835819741fc0e407003501a00ba047021010207e03e01e00e30007f03ec1f20f407703781ae0d006682e811d9742e00fe07802b015008003f01c40a0030cba6362aa03f816c0ac05402000fe07103080ec06002f01665d2fd05c01fc0e406a03241580a804702000fe07103080ec06002f016e5d07002e816c0ac05402000fe0710308178074030017808003a019e006a02f013e09d04c8244109974ba0160070027813008003f81840bc0500107e83e41c80e006a027411c084b802b41520a104882000e206101800bf2e85c01c80e006a02c012208e04001c40c203001780b4040019e406a02b4140091cba6350b882e810007f03c01c40c205e01780800339741fc06102fe5d2aa05802500e0043021010007103081780b203001780a404001dcba5fa2e885c01580a804001c40c2030017e372aa02e810007f03881780a0030017d5407f03c01c80e005d82100c2030ba00d505d82600c2021fe0700354102071d5e5f82d303f81980c805d82dc15209104001c40c205401800bc040019d505d82dc15009f048e3407f03901aa0bb057026412208404001c4061aa0bb05b82641230005d82dc1237e01fc0e407003501760b7054824410808003f01c40c2030017808003b8d0aa80b6054027812208003881840bc03001780832e85801aa08003f81c40c2020cba6362e895501fc0b605602a010007f03881780a0030017eb032e955025808a04201c409003001780b4019a1c2f0128068033012208e04001e40e205d02c014006002f01680a404802100ce5d31b038016c09e04e01fc0e206101800bc04001e00cdd82dc10007f037017806002f010007f2e83f81e008003f01c40c20300148080033780b604f02440fe078038818407e030017808003c019cba16008082780fe07803881840bc048010007803397caa808003f81c40bc05001f00c005fc80d405d82dc15c0a804c8244109c80d405482801239741fc0e006a02ec17009c04c01fc0e206102f00c005e02000f8063f81c009e030817f901a80bb054024410808003f81c40c205e01f80c005e0290100078031c80d4068032017c0bb05b82b815008401b6ed07f03901c00d4068026411c08404081c72e97441a80bb05601fc0e206102f00c005e02900fe5d2fc83f81e00d405d82dc12208003881840bc030014808003fe00e407002100e006101865d2aa83f81e00e405d824410807003080d8041fe0f007203341760b70548244109dc0e406f03501a00c805f02ec16e0ae05402381097808c02f81700b705902000f206102f014009202000c8053fc1e00d505401f40e0061028008003a019,0x21a7203d1f891ee21e2e1dae1ced1c551bc81b071a1f194418e1184717e417661698165c15b5158314a8141b139b132812dc12a011b8116f10d5109910690f810eda0e740db30d190c170b630ae60a5909a809010881081107d506fa06be05d9054f04c2041b034d02f7025d01ed0149008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1785 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4737 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x10000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000004000000100110000040200016212401040004000000000008401a20080004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4738 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4738 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4738 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4738 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4738 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4738 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4738 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4738 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4738 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4738 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4738 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4738 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4738 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4738 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4738 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4738 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4738 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4738 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4738 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4738 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4738 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4738 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4738 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<4738 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<4738 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<4738 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<4738 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 57, refAt (1728+i.val)<4738 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1785) : refAt i<4738 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4738, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1785) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4738, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1785
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb150199c2a44066705890199c1a3c0667047f0199c255c0667006b0199c0b3c066704c70199c120c06670b710199c0b5406670c8b0199c1d7406670a1f0199c164c066709090199c1fac06670aa90199c051c1a81031586e080c561242031580b580c5612fa0315805e80c560222031580a780c5606aa031581a880c56069a0315824080c5610220315840380c560ff2031580ad80c560aaa0315824280c5605c20315818a80cce06ca0333858180cce056a0333824d80cce018e0333806480cce01a20333836680cce079e033381e080cce143e033384c580cce00d60333823f80cce148a033382a580cce110a0b2c818ac0d54062b0351018ac1214062b015b018ac1554062b0111018ac1f5c062b034d018ac1204062b0811018ac201c062b0921018ac05ac062b06bf018ac1fdc062b006f018ac3444062b03150199c120c06670abb0199c164c066702ff0199c03b4066700c90199c0274066704bb0199c26e40667081f0199c21ec066708ff0199c222c066708850199c188c066702fb01dc40bfe090202ff81aa80bfe06a202ff824280bfe05c202ff80ad80bfe0aaa02ff81a680bfe097a02ff83fb80bfe0af602ff819980bfe10aa02ff842980bfe121202ff82fd80bfe131e02ff840c80bfe103a02ff843280bfe084a02ff825480bfe018e02ff817f823ea062b006f018ac3444062b06bf018ac12f4062b07f9018ac1fdc062b016d018ac03b4062b00c9018ac0274062b04bb018ac26e4062b081f018ac23fc062b0535018ac222c062b02ed01d6405b60666016d858e805b60062016d8432805b609be0a1e8088c0d54022303510088c0d34022304810088c1fe402230bcf0088c2a3402230d190088c162c022305890088c005402230c8d0088c13e4022303370088c0264022300c30088c2c8c0223087b0088c1fc4165900bd8490802f602d600bd84be802f6102200bd8403802f6101600bd84a1802f60ff200bd83fb802f6028a00bd81ac802f61a0e00bd8498802f6144200bd8573802f601e600bd8062802f6019200bd8068802f601c200bd81e7802f6121200bd824d802f606ca00bd86d8802f6170a00bd85be802f602a200bd80b0802f600de00bd85f3802f6071200bd83fa802f606a200bd81a6802f60f6e00bd82c5802f6148a00bd8385802f6002200bd82b3802f60bca00bd8416802f6114a00bd846a802f6136a00bd8241802f6022200bd8166802f6175a00bd86d5802f6167e00bd80448351200770dc5001dc338400770d8b001dc1fdc00770d4f001dc226400770145001dc056c00770a03001dc37a400770151001dc2aac0077003b005ec3534017b00fd005ec03fc017b0101005ec379c017b0355005ec1204017b0555005ec0d44017b07b7005ec316c017b02cd005ec05b4017b0a33005ec11fc017b006b005ec13ac017b04c9005ec02f4062b00510297405b602a2016d80a2805b606aa016d81a8805b618b6016d83db805b6069a016d8080805b601fe016d807e805b6030a016d8555805b61406016d83fb805b61132016d80ad805b60b16016d837c805b60dfa016d86ab805b61072016d83f5805b61b22016d8416805b6062a016d840c805b60776016d8451805b61ad6016d8243805b61816016d82b980ac200770d4f001dc37a400770151001dc366c00770aab001dc371400770ce1001dc362c007707f7001dc05140077015b001dc00ec02db035500b6c120402db055500b6c0d4402db07b700b6c316c02db02e100b6c05b407530a3301d4c11fc0753006b01d4c0b3c075302d501d4c13240753055b01d4c357407530aed01d4c01a4075305a5051b405b6028a016d81aa805b606a2016d83db805b6059a016d8240805b605c2016d81a6805b61556016d80ad805b60aaa016d835f805b60ff2016d83fb805b61a32016d82c5805b60df2016d837e805b61aae016d86b8805b61072016d8013805b6105a016d80a1805b61032016d82bd805b6127e016d83bc805b6077e016d85ac805b60192016d804e805b600d2016d80b9805b61516016d8276805b610f6016d82ba805b60a6a016d82d6805b60d72016d80b680ea6015e03a981d4810b6102e042c801dc353c00770de9001dc054400770d9b001dc2aac00770dc5001dc362c007707f9001dc226400770145001dc338400770359001dc0d740077053d001dc053c00770873001dc28cc00770451001dc0d9400770de3001dc0ad40077049b001dc0314007700c7001dc0324007706cd001dc0f3c00770935001dc24dc00770def001dc00ec0a83098b02a0c05840a830a4702a0c230c0bc9003b81b2800ee0936003b81e7800ee126a003b8484800ee126e003b81ac800ee06ba003b83fb800ee04ae003b813e800ee0516003b8166800ee163e003b801d8150608e20541820981506008604aa8228c373408a307f90228c1fdc08a30dc70228c36bc08a303530228c1a6408a30d9f0228c235c08a303890228c378408a30d110228c00fc08a3045102a0c120c0a83039302a0c340c0a83054105e9c102c17a7090905e9c219417a704df049a411460fee045185e981146018e045180648114608a20d53840c82c7217a707f905e9c1fdc17a7087b05e9c377c17a70ad905e9c02bc17a7035f01b54235e02a208d783fb8235e02b608d781a88235e08fe08d782a78235e0f6e08d7862d8235e05aa08d785e98235e085608d782828235e059a08d7846b8354e01920d53805d8354e15b208f0834cc05840d330d53034cc00ac14f1053d81ac814f606ba053d81dd814f61a9e053d86f4814f602a2053d86cd814f61556053d8501814f61b8a053d86c5814f60ff2053d8670814f60fee053d844c814f61bda053d81b2814f61bc6053d824d814f60cb2053d8062814f6018e053d8064814f6079e053d849a814f6126e053d8484814f61bde053d82c5814f60df2053d837e814f6183e053d829e81a6600da0698829ec0c540a7b0365029ec126c0a7b03cf029ec24d40a7b0909029ec0d7c0a7b0899029ec095c0a7b027d029ec37c40a79) (ReplayFast.packedGroup 3 0x98a817dc120405f707f7017dc344405f702ff017dc03b405f700c9017dc207c05f7041b017dc21ec05f7087d017dc05fc05f702fb01d4c05e40753061b01d4c20bc07f1033381aa80cce06a2033380a280cce0f6e0333855580cce02a2033381a680cce09020333840880cce100e0333840580cce1242033380ad80cce02c20333803780cce1a320333803580cce16060333823f80cce018e0333838580cce0bca0333841680cce114a033384da80cce02860708818ac3704062b00bd018ac0d54062b0351018ac0d34062b0481018ac2484062b016b018ac25f4062b0805018ac2044062b0807018ac2024062b07f9018ac1fdc062b015b018ac0444062b07d7018ac0c54066707c10199c1f0c0667))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b80ad800ee1b8a003b801d802f602d600bd8490802f6100200bd8403802f6102200bd8402802f61b8200bd84be802f6017a02fb81aa80bee090202fb81a880bee062a02fb855580bee0f6e02fb82aa80bee05c202fb819980bee05f603a981b280ea6160603a9815a80ea6093603a9806380ea6019203a9836680ea6079e03a981e080ea6143e) (ReplayFast.packedGroup 0 0xee1b16003b86a7800ee1132003b80a2800ee19c2))))
def a0 : List (Nat × Nat) := [(29,0x2aa03f81e00e407002100c2030), (136,0xcb8554070035417409e04882000e206102f00c005e020), (182,0x2aa04b81980c803701a807c03001780b4054029), (383,0xcb855409703301900ba05602000e206a03080f806002f), (409,0x32e03f81aa0ba04882000e206101f80c005e021), (844,0x5d006a02100fe06101f80bc04201e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31584fa80c56193e0684809ac2aac026b0359009ac0d74026b07f9009ac01d4026b051b009ac1654026b0135018ac0344062b0885018ac10e4062b0c8b0478404d600ea013583e1804d61556013583e5804d60ff2013583fb804d610f60135843e804d61baa013580ba804d602f201358303804d60e0a013585d4804d61a1601358185804d60bc2013586d1804d610ee013582f8804d610a2013586db804d60dea013581f6804d61362013584fa804d6026a031584bf817aa017b0d4f005ec3304017b0359005ec0d74017b0dcd005ec00ec017b0d8b005ec1fe4017b0ce1005ec1fdc017b0899005ec0514017b00bd018ac0544062b0d9b018ac0ea4062b031501dfc167c077f07b701dfc1ecc077f083901dfc01d4077f0d8f01dfc3434077f06a301dfc1c64077f06a101dfc1dcc077f06fd01dfc0d5c077f093701dfc1a1c077f0b3d01dfc0e4c077f0d0101dfc03b4077f06ef01dfc2714077f0d1301dfc23cc13b503a980a880ea61b3603a9866080ea606b203a981ae80ea60ff203a9867080ea60fee03a980ad80ea606ca03a982ce80ea60a1e03a986f180ea6093603a9835080ea6107203a9801480ea6019203a981e780ea6069a03a982c780ea609e603a981af80ea61b3a03a981ad80ea606ae0392818ac0544062b0d9b018ac3304062b07f7018ac2264062b03a9018ac0ee4062b00f3018ac0324062b00cb018ac12ec062b0b05018ac0efc062b031501e0c0f3c078304d501e0c126c078305d701e0c0d2c0783058301e0c0d3c0783035301e0c0d5c0783094f01e0c25cc078306c901e0c2e040783079101e0c22dc07830db7024540c561982031582c580c56069a031580a880c561b360315830380c5606be031581ad80c5606ae031581a980c56069e031582c180c560696031582eb80c56057e0315816180c56075a0315845880c560f9a031481dfc0ea4077f015101dfc366c077f035901dfc280c077f07f901dfc1fdc077f083901dfc00a4077f002701dfc3434077f035701dfc0d4c077f03bf01e0c1774078307af01e0c0e3c07830a3f01e0c332c199103bf841c80efe160a03bf81ac80efe06ba03bf83fb80efe1b1e03bf835180efe0e3e03bf849b81d82077307f901dcc1fdc077308ff01dcc22cc0773045f01dcc0bec07730b2f01dcc181c0773097901dcc009c0773098701dcc344c0f5d03a980a880ea61b3603a9866080ea6113603a981ac80ea6140603a983fc80ea6113203a980ad80ea602c203a9803a80ea600e603a9834c80ea60c0e03a981a680ea6059a03a9817d80ea6018a03a9806380ea601a203a9807080ea601d203a9818a80ea6079e03a9826a80ea609ae03a9824d80ea60bae03a981a580ea60b0603a981a780ea606a603a9824580ea606ae03a9818c80ea61b3a03a986db80ea61b2603a9828d80ea602ca03a9843b80ea6002203a982b380ea6122203a986d580ea618ea08b6818ac3304062b0151018ac366c062b0607018ac0bec062b00e9018ac0384062b00d1018ac031c062b00c5018ac0b34062b089b018ac0d64062b0a03018ac1fe4062b0899018ac056c062b035f018ac0d6c062b0357018ac0d4c062b0393018ac0d3c062b0319018ac3674062b0db7018ac364c062b0ca7018ac1464062b0165018ac21dc062b0011018ac159c062b08f1018ac36ac062b0c75045b40bee0ff202fb83fb80bee10f602fb845980c52017b0d4f005ec3304017b0359005ec0d74017b0dcd005ec00ec017b0d8b005ec1fe4017b0ce1005ec1fdc017b00bd017dc0bec0753036501d4c1674075305e701d4c0ad40753049b01d4c1a840753083901d4c1b34075303cf01d4c127c0753034d01d4c0d7c0753093501d4c24dc0753035b01d4c2cbc0753035701d4c0324075300d101d4c17fc07530c9101d4c36dc072502fb866080bee06b202fb81ae80bee1b9a02fb83fc80bee0fee02fb817d80ea60b3e03a9824280ea6107203a986d380ea61a1a03a981ab80ea606a603a981c980ea6072203a9835180ea60e3203a9838f80ea60e3a03a9864780ea6126e03a9849c80ea60d0e03a9820d80ea61a0203a9832280ea6093e03a9828082e9a05f70cc1017dc1f2c05f70359017dc0d7405f70dcd017dc1fe405f707f7017dc226405f7015b017dc0ea405f700c1017dc03cc05f700c9017dc032c05f700d1017dc12ec05f7081f017dc106c05f70b05017dc2d4405f70429017dc0cd405f70687017dc05ec05f702ed017dc05fc05f7064d017dc0bd405f70975017dc125405f70357017dc24d405f70937017dc340405f70839017dc215405f70853017dc162c05f702fb01dcc0e940773073d01dcc366c077302bf01dcc181c077303ad01dcc22c4077307f501dcc1f340773031901dcc29f407730ae901dcc047c0773030f022440eb6069a03ad81c980eb605aa06d881d4c3734075307f901d4c1fdc0753087b01d4c23fc075308b301d4c117c07530b2f01d4c0d8c0753031501d4c0ea4075b0d9b01d6c25e4075b091301d6c267c075b017b040f40ea60fee03a983fc80ea610f603a9845980ea6062a03a986e680ea60fda03a9841d80ea6105603a986e980ea60a3603a982ee80ea60f9e0d98818ac2b64062b00af0478402f61a9e00bd8660802f606b200bd81ae802f61b9a00bd801d802f61b1600bd83fc802f619c200bd80b0802f6017a031581b280c560b3a031582f380c5609360315835080c5600e2031581e780c56069a031581af80c56126e031581ad80c56176a031581ab80c560b1e031581a980c5607260315845680c561b1a038e805ec0584017b0cc1005ec1f2c017b07f9005ec1fdc017b0075005ec167c017b00bd018ac0304062b00d1018ac0bec062b0d9b018ac181c062b0d95018ac342c062b0bad018ac368c062b0da106db40bee0fda02fb841d80bee0a3602fb82ca80bee110a02fb839780bee191608f0805ec1fe4017b07f7005ec23fc017b08b3005ec2cbc017b045f005ec1bd4017b0877005ec1784017b0749005ec2ec4017b08b7005ec208c1145) (ReplayFast.packedGroup 3 0xaab018ac0564062b089b018ac3734062b07f9018ac1fdc062b0839018ac369c062b031501d1c030c074700f301d1c0324074700d101d1c15940747089701d1c1054074704bb01d1c106c0747040b01d1c2d440747042901d1c2d5c074702b901d1c0bbc0747064501d1c0e8c08a5031583fb80c560ff2031586e680c5610720315868680c5606ae031586e880c5615560315847f80c561baa031581d480c56191e0315818a80efe097603bf824180efe0f5e03bf834380efe072603bf868082cd2075307f701d4c0f3c075304d9068040c5610f60315805780c560fee0315847f80c5606b2031581ae80c560776031583fc80c5606be0315864780c5611e2031581b580c560976031583b680c561362))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11f86608047e0f96011f86e68047e0fee011f80ad8047e026a011f818a8047e0a36011f82ca8047e19e2011f81628047e0976011f840f8047e0836011f867c8047e0d0e011f80bd8047e02fe011f86798047e06be011f81ad8047e06ae011f86d48047e0fea011f83e68047e0632011f861c8047e14fa011f85748047e023e030f818781122062b) (ReplayFast.packedGroup 0 0x47e1132011f83e18047e1822011f85018047e15ea011f86e88047e1556))))
def a1 : List (Nat × Nat) := [(94,0x32e83f81e00e407003501760ac04202000c2030), (143,0x32e95541fc0e407003501760ad048821010007f038818406002f), (381,0x65d0b802000e206101800bc05a029), (468,0x1ac410007f03881900bc05001f00c005e00e), (470,0xc6c5d109b02d815003e01900bc052016), (476,0xcba5550b803901c00d4054027811c08404001fc0e206101800bc05a021)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb050180c0bec060303570180c0d4c060303150180c0e3c06030c5b0180c1ecc060306a30180c1c7c060306c30180c1c74060303510180c1ab4060309370180c0e2406030301019dc34440d21031583fb80c5605f6031581ab80c5606a60315858280c560976031581ac80c5606ba031584f580c56031e031583db80c560722031581a880c5607260315835180c560e3e0315838e80c5607120315827280c56126e0315852f81a4205f7035b017dc253c05f70973017dc271c05f7035f017dc122405f706a3017dc1e4405f7039301a64063e160a018f80ad8063e05ea018f82c38063e0696018f82eb8063e0582018f81618063e031e02fb817080bee007e006480c7c0e24031f018f017dc0b54121502f581ab80bd6069a02f5835680bd6098a03928176c353c05db0ce10176c362c05db003b0176c373405db00bd0176c04d405db01510176c366c05db0aab0176c280c05db07f90176c1fdc05db08990176c21ec05db08ff0176c05d405db02ed017ac1ecc05eb08b3017ac117c05eb0b2f017ac25e405eb05ef017ac059405eb0bb1017ac267c05eb08bf017ac20d405eb032f017ac203405eb0823017ac0ca405eb0ccd03cb40bb610fa02ed80bc80bb610f602ed80ba80bb60fee02ed847f80bb60ff202ed817d80bb60aea02ed805780bb60f5602ed817680bd6079e02f5826c80bd60d4602f585cc80bd6072202f581ab80d4a05db035f0176c23c405db036b0176c2bf405db092b02cd407c61b9a01f1809a807c603ca01f180a8807c61b3601f18555807c60fee01f1844c807c603e202ed82cf80bb6031602ed830380bb6077202ed816680bb605c202ed801f80bb601e602ed806380bb6019202ed806680bb6116a02ed821280bb6084e02ed825d80bb6103e02ed858280bb6081602ed84f580bb60af202ed818080bb6103202ed842a80ed203e30dcd00f8c04d403e301e500f8c054403e30d9b00f8c2aac03e307f900f8c1fdc03e3014500f8c20e403e3002900f8c009c03e3050300f8c343403e3035700f8c07c405db00f30176c031405db00c90176c12ec05db041b0176c102c05db06450176c0bb405eb0c5b017ac1ecc05eb0351017ac00fc071102ed858280bb606a602ed81a780bb61b3602ed83fb80bb602b602ed84f580bb605da02f581e780bd60d4602f584c680bd60e4602f5836e80bd6093602f582e080bd61bd606ae8176c0d6405db035d0176c24d405db09370176c2a2405db06910176c0e440e3901f183fb807c60ff201f186e6807c6107201f18686807c606ae01f181a9807c6005201f180a8807c61b3601f18555807c606b201f181ae807c6113201f1843d807c611fe01f181dc807c61b9201f181d4807c60f6601f183da807c60d4201f1837e807c606be01f18057807c617f601f1863b80daa03cb006f00f2c01d403cb007300f2c1a6403cb01af00f2c122403cb034d00f2c28cc0725013581ac804d606ba013583fc804d60fee0135844c804d6026a01e583e1807961ba201e58608807960fae01e580d78079603ca01f18079807c601a201f1840f807c6083601f185a8807c6085201f1819a807c60c9a01f18176807c605ea01f1824d807c6092a01f1849b807c6061e01f1808f8165203cb0dd100f2c1f5c03cb01af00f2c0d6403cb035d00f2c1fe403cb07f700f2c21ec03cb08ff00f2c375403cb011f00f2c181c03cb059500f2c062c03cb053500f2c02bc03cb0cf100f2c297c03cb033b00f2c178403cb04bb00f2c125c03cb0c9f03ca406be00de01af803a8062a026b0359009ac0d74026b0a03009ac1fe4026b07f7009ac2264026b013500d7c07c4035f07d700d7c28cc035f0a3500d7c06bc03cb01e5018ac03cc062b00c9018ac032c062b00d1018ac12ec062b081f018ac106c062b0b05018ac2d44062b0429018ac0cd4062b064d018ac1a1c062b02ed018ac0bd4062b049b018ac25d4062b0495018ac0d5c062b0935018ac24dc062b0353018ac3404062b0855018ac214c062b073d018ac0e94062b02bf018ac0c3c062b031501d1c0eb4071d031581ae80c5611320315853c80c5616ee031582c480c56104a0315832e80c561bb6031581b980c560b26031584d880c560c460d128187c1fe4061f0d350187c2c2406cd01e583fc807960fee01e5843d8079611fe01e580f280c3e0f66030f82ba80c3e015e030f83d580c3e061e031581e780c5609b20315835180c561732031581c880c5606ae03528187c1fe4061f07f70187c0d7c061f08f10187c32ac061f09b102cd407960fee01e5847f8079610f601e583fc80796116601e5822f8079605f601e58597807960bde01e584bc80796122601e584cf8079602f6081e80d7c0584035f006f00d7c01cc035f098500d7c230c035f01af00f2c377403c901f1809a807c606b201f181ae807c60ff201f183fb807c60b3e01f180c5807c600de01f18688807c6115e01f182f5807c603e2030f807980c3e018e030f806480c3e01a2030f825d80c3e103e030f820d80c3e077a030f847780c3e0c9a030f8180816ba03e307f900f8c1fdc03e3087b00f8c23fc03e308b300f8c0bec03e30b2f00f8c05d403e306f500f8c181c03e3087700f8c1f4403e305e100f8c33141761018b82448062e031601f180f880c3e06a6030f82eb80c3e069e030f82c180d2a026b07f9009ac1fdc026b0839009ac01d4026b0d0d009ac0d5c026b0353009ac047c026b0937009ac2764026b06a3009ac031c026b034d009ac0e44026b03bd009ac0e2406a1011f803a8047e1072011f81ac8047e06ba011f83fc8047e0fee011f81d48047e191e011f825d8047e103e011f820d8047e0d0e011f86808047e0c9a011f804c8047e112e011f820a8047e05f2011f81788276a017b0d4f005ec280c017b003b005ec362c017b0899005ec3384017b0cc1005ec02f4023f0aab008fc1f0c023f0dd1008fc2bd4023f0c11008fc047c026b0365009ac1674026b058f009ac1684026b049b009ac3694026b03cf009ac2ccc026b050f009ac03441ba9) (ReplayFast.packedGroup 3 0x2ed80a180bb6086202ed827680bb612aa02ed82dc80bb60b8602ed80a080bb6006203f280f8c0d9403e3049b00f8c0f3c03e30dcd00f8c10a403e3033500f8c24f403e30b4d00f8c05bc03e3017300f8c147c03e3061500f8c266c14a501e581b280796093601e581e780796126e01e581ac8079606ba01e5832c807960ff201e58670807960fee01e5859780796195201e582f3807960a1e01e586ea83742026b00bd009ac0d64026b035d009ac3734026b003b009ac3384026b0d8b009ac1fdc026b0d4f009ac0514026b015b009ac04d403cb015100f2c2aac03cb0d9b00f2c079403e301f10176c28cc05db02ed0180c03cc060300c50180c0324060300cb0180c0334060304bb0180c207c0603))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd80ad802f606b200bd81ae802f6077600bd805e804d6026a01e581b280796056a01e5824d807960cb201e58350807960d9a01e581e780796069a01e581af8079606a201e581ad80796071201e581ab8079606a601e580f280bb6018a02ed806380bb601a202ed80f880bb602a202ed855580bb61b3602ed82f380bb60e0e02ed82e080bb60a1e) (ReplayFast.packedGroup 0 0xbd86a7802f6140600bd801d802f60e5200bd86c5802f60ff200bd844c802f619c2))))
def a2 : List (Nat × Nat) := [(94,0xcba0fe07803901c00d404202000c2030), (143,0x197410007f03881900c205e01800bc04001f), (197,0x55505d027807401e), (199,0x32f155427413609704a01740b605402100dc03e01800bc05a029), (215,0xaaa0ba04f01fc07e02f), (248,0x73f32e85801fc08003f01840a0020), (378,0x1978ba212e05d02d815c0a803700f806002d), (381,0x197caaa17e05d02d810007f037017807c02f), (391,0xed66b032e8580100071030817804001d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d50021c135c008706a30021c1e4400870b7d0021c36c4008705d70021c0d34008701510021c2aac0087034b0021c0e4c008705830021c1c2c008707d90021c1bfc0087082d0021c2584008708a50021c26d40087014303a8400ae0076002b8394800ae1b16002b86a7800ae1132002b8670800ae1406002b8021800ae030a002b86a6800ae01fa002b807f800ae0202002b865a800ae1a36002b830a800ae105e002b8197800ae18fa002b82d0800ae1046002b8406800ae0c0a002b834a800ae1462002b8666800ae118e002b82c7800ae005600b38162802ce016600bd81aa802f6017a013586f2804d60d06013581fb804d60be60a52805ec3304017b0db7005ec365c017b059d005ec11fc017b083902e6402ce01fa00b380c2802ce113200b38080802ce0e5200b3807f802ce1a3600b382d0802ce0c2a00b3865a802ce140600b3863e802ce101a00b38666802ce0b1e00b38162802ce005600b381af802ce06b600b381ab802ce0c0a00b381b2802ce06b200b386e6802ce1bce00b381ae802ce198200b386db802ce0d4200b382ce802ce069a00b3841c802ce0b9a03928021c00ec00870ce10021c362c008707f70021c353c008701450021c056c008700bd0021c0d54008703510021c0d340087071f0021c1b0c0087071d0021c02cc008703650021c1a84008708d30021c04d4008700c30021c0324008703010021c1674008702ed0021c20e4008701510021c1edc008706f90021c1bf400870c5b0021c300c008709ab0021c2c140087040b0021c010c0d3d030181aa80c061406030180ad80c060fae0301851980c0619820301851a80c061ba20301823f80c0609020301803582a9205db0d970176c167405db08390176c1b1405db05d70176c0d2c05db05870176c0b1c05db02c90209404d606aa013581a8804d6069a01358059804d606ca01358350804d60fee013580a2804d610f60135809a80bb602a202ed83db80bb618b602ed845980bb6015e08f4809ac21ec026b0355009ac0d44026b034d009ac02cc026b0365009ac1a84026b071f009ac1fdc026b0145009ac04d405db02ed0180c1f5c06030dd10180c316c06030d6b0180c02bc11e902ed824080bb606aa02ed81a880bb6069a02ed81b280bb60d4202ed83fb80bb6028a02ed80ad80bb61b2e02ed82ce80bb61a3202ed817680c0610720301828780c0618b6030186ea80c061076030182bd80c060b1203018027813e2026b087b009ac05d4026b0351009ac0d34026b0365009ac1a84026b07f7009ac0514026b0cc1009ac365c026b01350180c0bb40603050f0180c316c060301e50180c36d40603083b02d040bb610fa02ed80bc80bb610f602ed80ba80bb60e5202ed833e80bb60ff202ed83fb80bb60aea02ed805780bb60c2a02ed830280bb611ea02ed849580bb61362033e809ac3304026b059d009ac365c026b0351009ac0d34026b0365009ac1a84026b0729009ac0584026b0071009ac11fc026b0db7009ac04d405db050f0176c229405db0db502c4404d610f6013583fc804d60fee013582ba804d6015e0135855a804d6136208f48059c0d54016703510059c0d340167071d0059c1b0c0167071f0059c1c64016707f70059c056c016700b3009ac030c026b00f3009ac0324026b00d1009ac0bb4026b058b009ac20e4026b0075009ac04d40603042b0180c26f4060301510180c2aac060306f90180c155406030d9b0180c36740a9d02ed850180bb60fae02ed851980bb6198202ed851a80bb61ba202ed836982a92026b07f9009ac2434026b0847009ac20e4026b0075009ac2d5c026b0565009ac1054026b0b05009ac207c026b02f101d2402ce06aa00b381a8802ce069a00b38501802ce0ff200b383fb802ce113200b380a2802ce10f600b3843e802ce026a00b380a8802ce0f6e00b3862d802ce116600b3822f802ce016602ed829a80bb60aea02ed805780bb611ea02ed835080bb617c202ed83ca80bb61a2602ed845b80bb6193e02ed82f280bb6199a080c809ac0d54026b0351009ac0d34026b0719009ac1a1c026b0145009ac056c026b01350176c120405db02ed0180c316c060304830180c1f5c0603083b0180c37540603058b0180c1624060305550180c0054113902ed81aa80bb606a202ed81a680bb60e3202ed834380bb6026a02ed824080bb600de02ed83fb80bb611fe02ed843d80bb6108e02ed838f80bb6140602ed83fc80bb602b602ed80aa80bb6015e02ed817680c060b16030183eb80c061466030186e880c06154a0301823f80c0616e2030182a780c061ad60301807680c0600c2030183ad80c0605aa030182b080c0611ea030183268106a05db087b0176c02bc05db07f90176c1fdc05db05750176c14d405db01550176c120405db006f0176c21f405db01790176c23fc05db08470176c0d5405db03510176c0d3405db07190176c1a1c05db08990176c20e405db0d010176c0bb406030af50180c2a0c060305930180c1624060302db0180c18f4060300150180c0b14060304f90180c0234060302e30180c05cc060308150180c021c06030d690180c019c060306290180c24bc093102ed824080bb600de02ed842380bb606aa02ed81a880bb6069a02ed838f80bb60ff202ed83fb80bb602b602ed824280bb61ad602ed82bd80bb605c202ed847a80bb601da02ed804e80bb600d202ed837580bb60c9a081e809ac21ec026b0175009ac21f4026b07f7009ac23fc026b0847009ac0d44026b034d009ac1fe4026b015b009ac3304026b058b009ac20e4026b0da7009ac01d4026b0d01009ac0794026b0155009ac04d405db0b710176c213c10e901e5823f8079606a201e581a6807960b1601e5841c80796028a01e580ad8079618b601e582418079617e601e583f680796107601e583e7807960b2601e583378079605ae01e582a280796142e01e580a081aaa026b047f009ac01d4026b0839009ac1fe4026b07f7009ac056c026b0155009ac02bc026b002d009ac2dc4026b08f5009ac2434174d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd44818ac1f04062b082f018ac1214062b045f01b140bb612f602ed83fc80bb60aea02ed805780bb61a8a02ed827e82d02017b0351005ec0d34017b016b005ec2484017b097d005ec1fe4017b0899005ec36ec017b00bd02c9404d611920135840982d02017b0351005ec0d34017b0811005ec201c017b016b005ec162c017b0a7b005ec35e4017b075d005ec36f4017b057705b8402ce0e3200b38343802ce0fee00b3841c802ce00ea00b38680802ce093e00b385d3802ce0bae00b38163802ce0b0e034a8021c250c008703570021c0d4c0087034f0021c2044008708070021c202c0087016b0021c1fdc0087015b0021c341c008709310021c2884008700f30021c031c008700c90021c03440087) (ReplayFast.packedGroup 2 0xbb6069a02ed83fc80bb602d602ed849080bb6026a02ed805980bb60b1602ed835180bb612f602ed840280bb6102202ed840380bb6101202ed83fb80bb610f602ed817680cee0906033b85f980cee062a033b854880cee0d1e033b84ab80cee090a033b822f80cee13fe))))
def a3 : List (Nat × Nat) := [(21,0x7f03c01c80e006a02100c2030), (33,0x1974aaa0d504882000fe071030817806002f), (89,0xd5e5d02aa82000fe07103201780a805001800bc04001f), (94,0x18d01fc0e406a82ec15c09104202000fe071037018406001e), (154,0x15541aa065), (242,0xc680e8072035016c09e04881b80bc03e01800bc050020), (374,0x2fc15542e00d505d028010007f03881840bc03b01800bc040010), (384,0x65c09703901a809f048821006002f), (394,0x3b597e02e00bd03f81c40a002f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a3820580e8e16aa0cec8176c00ac05db0d4f0176c280c05db0c7b0176c027c05db058b0176c338405db0d8b0176c21ec05db01750176c21f405db00d30176c1fe405db07f70176c226405db0d590176c203405db05930176c0bb407470d3d01d1c0ccc0747016101d1c0bf40747033501d1c10a407470b1701d1c213c074709bb04ee40bf6107202fd844c80bf6028a02fd804c80bf616fe02fd856480bf60f7a0c108176c20e405db087d0176c1fdc05db08ff0176c21ec05db03590176c0d7405db07f90176c24e405db03730176c26c405db09910176c213c05db08610176c0cd405db00a50176c037c05db08030176c0bf405db04ab0176c2ffc05db0c9f0176c058405db03670176c2c9c05db02df05944027e19c2009f86c58027e10f6009f80698027e0d7e009f80158027e1a9e009f85018027e18f6009f83fc8027e0fee009f844c8027e05da009f804f80e8e02d203a3843b80e8e067603a3869e80e8e0fc603a3804d80e8e085203a385cd80e8e191603a383f880e8e06ae03a380e080e8e06a603a3841d80e8e12ba03a386e883722013707f7004dc34f4013707e7004dc0584013704d9004dc0f3c013708ff004dc02740137009b01d1c1fb407470bb701d1c366c07470dc901d1c0d4c0747048b01d1c0d5c0747099704f740cee10f6033b80a280cee06be033b847880cee06b6033b805780cee06ae033b81a980cee069e033b81c780cee0f4a033b82c180cee1b36033b86ea80cee183e033b81e480cee1ba60390804fc0bb4013f0ce1004fc362c013f087b004fc05d4013f087d004fc034c013f0359004fc00ac013f0d4f004fc280c013f0c7b004fc1fe4013f07f7004fc2264013f0d59004fc2034013f033b004fc0f3c013f04d9004fc34f4013f0161004fc1f9c013f0b25004fc026c013f0335004fc10a4013f084f004fc05bc013f0199004fc0fb4013f086b04ee4026e0fee009b847f8026e013a009b804d8027e06ae009f82448027e132e0af8804dc027c0137009d004dc026c0747034d01d1c1fdc0747014501d1c0d4c0747039301d1c0d3c07470a5b01d1c14640747038f01d1c1e9407470d9b01d1c375407470dd301c840cee069a033b81a880cee0ff2033b81af80cee06e6033b81ad80cee1166033b842780cee06ae033b81c480cee066a033b81a980cee012e033b81a780cee0722033b852680cee0a2e033b82de80cee05c60a9a8176c0d3405db03510176c338405db0d8b0176c21ec05db00d30176c1afc05db0d4f0176c280c05db002b0176c1fe405db08990176c20e405db03330176c0d7c05db09350176c0d6c05db03570176c0e2405db03530176c01b405db034f0176c161405db02ed019dc05a4067708f1019dc1fc4067700af019dc10a406770337019dc0e3c06770099019dc0054067707d1019dc23f406770aaf019dc307c078d02ed81768203206670ce10199c20e4066703510199c1fdc066708ff0199c34f4066701610199c1f9c06670333019dc2d4406770b9b019dc0d5c06770389019dc351c06770393019dc013c13a10333867080cce10720333804c80cce013a0333820580cce0856033386a380cce132e072a8176c20e405db034d0176c0d4405db087d0176c0d6405db035d0176c1fe405db07f70176c226405db035f0176c24d405db09390176c0dcc05db035b0176c22cc05db084f0176c0d5c05db03890176c0cd405db03530176c01b405db00990176c0d3c05db03910176c2abc05db09f906a84034e06b200d380158034e1a9e00d385018034e18f600d3844a8034e030600d386708034e1b1600d383fb8034e113200d380a28034e148200d383f08034e145600d383ef8034e1a7a00d386988034e152a00d381ab8034e01a200d380708034e06a600d381a78034e01a602ed841b80bb610b202ed869680bb607ae02ed824d80bb60c1e02ed850780bb6060e02ed815c80bb602d202ed847880bb608e602ed822a80bb60a3202ed83d28307a05730a03015cc31ec05730d59015cc0dcc05730631015cc022412c900d380158034e112a00d385158034e1b1600d386708034e0fee00d383f08034e1a7a00d385208034e0fbe00d3854a8034e01a200d380648034e018a00d380618034e1a6200d381ab8034e06b200d381ae8034e077600d3825a8034e0cfa00d386a78034e140600d3863d8034e112200d383fc8034e066a00d385ad8034e01a602b9858b80ae61ab202b9866a80ae602d202b982c480ae6162602b9804680da201a706bf0069c0d4c01a7034f0069c161401a709350069c1f8401a703590069c280c01a70c7b0069c338401a7015b0069c0d3401a700430069c22c401a700bd0069c146401a70bb70069c22b401a70d590069c1c6c01a701690478402f6121200bd8038802f60bfa00bd8585802f60572040a8021c0d4c0087034f0021c2904008707df0021c1f8400870ce10021c056c008703930021c00ec008708ad0021c229400870d870021c1adc078d003b8520800ee0fbe003b83f0800ee1406003b844c800ee1b26003b86ce800ee10ee003b86b6800ee0d6e0d508015c338400570d8b0015c1fdc00570d4f0015c05140057015b0015c00ec0057002b0021c05ac008709210021c201c008708110021c37040087097b0021c25f400870a5d0021c010c017b0355005ec0d44017b034d005ec1a8c017b0719005ec1c7c017b06c3005ec1c74017b0135005ec02f401a707b70069c0bb401a704810069c0ccc01a708af0069c344401a70d450069c27fc01a700f30069c032401a7081f0069c2c1401a700d3034840bb606a202ed81a680bb61b760dc2805ec04d4017b016b005ec2484017b097d005ec201c017b0811005ec2974017b0043005ec0d54017b0351005ec0d34017b071d005ec1b0c017b071f005ec1c64017b097b005ec1fe4017b07f7005ec0514017b015b005ec02cc017b058b005ec1f5c017b00bd0176c120405db006f0176c0bb4067700f3019dc03240677081f019dc12cc06770a5f019dc2c1406770d45019dc034c0d21) (ReplayFast.packedGroup 3 0x9f80158027e1a9e009f85018027e18f6009f844a8027e1122009f86c58027e0ff2009f86708027e0fee009f844c8027e013e02ed82c580bb60b0e02ed817680bf6074602fd869e80bf6066602fd80b080bf605fa03a5864580e960b1203a5860880e9619aa03a586618335a05fb0a03017ec31ec05fb058b017ec2dfc05fb02fd01d2c1214074b0bb701e440e8e02d203a3841c80e8e10fa03a3843d80e8e112a03a3844880e8e0ff203a383fb80e8e02b603a381af80e8e126a03a3847880e8e06b603a3827080e8e0fe203a3805780e8e10be03a381ab80e8e085203a3804c80e8e013a03a3805280e8e017a03a3840180e8e060603a384f280e8e113e03a384c980e8e02c203a381c980e8e08fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f781c480bde00da02f7827780bde15f602f7815b810aa05db08390176c1fdc05db0d3d0176c058405db0b470176c105405db02f70176c0bbc0929009f80698027e0d7e) (ReplayFast.packedGroup 0 0x2f783fb80bde02b602f7841c80bde05da02f781af80bde126a02f781ad80bde06ae))))
def a4 : List (Nat × Nat) := [(21,0x3f81e00e407002100c2030), (29,0x1a1cba416007f83901a80bb05b82b815009104202000c205e02800d8040018), (33,0x1a1cc6c5f92d405801fe0f0072035017609104202000c205e02800d8040018), (77,0x6b132e9744aa81700b083fc1c80e006a02e813c09104702000e206101800bc04001e), (79,0x65d2aa05c01e00e407003501080800308178060020), (94,0x155025c11e037017806e030017808003e004), (105,0x32e95501e00e407003501760840400184060020), (348,0x6b034385801fe0f0072035019809104202000fa079030816804001e), (374,0xd6265d08f03fc1c80e006a02000e206102f01740b205401800bc04001f), (379,0xcba6352aa04b823c0ff07203801a80ba04f02000e206102f01740b205401800bc04001f), (413,0x3581974ba217007203801a80d004f024411c0800388184098030017808804001e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a385cc811f2066706fd0199c33540df102f7841c80bde0fee02f781ab80bde091202f784cb80bde00da02f7828380bde09ea09a88154c2254055308910154c060c05530ce10154c1fdc05530a410154c1f8405530a2b0154c1f7c05530a950154c2cc4055303cf0154c136405530a750154c152406cd007b8015801ee1a9e007b8501801ee18f6007b8670801ee1b16007b83fb801ee1132007b80ad801ee00f602a981aa80aa606a202a981a680aa60b1602a9841c80aa6106e02a9815480bde018602f7806480bde01a202f7817b80cce09020333868c80cce0af60333827c80cce0f86033386088162205ef0a03017bc31ec05ef0351017bc0d3405ef058b017bc20dc05ef0ce1017bc20e405ef07e1017bc0bcc05ef02a7017bc22c405ef05a9017bc36cc05ef08ad02c940bce148202f383ef80bce112a02f3851580bce0ff202f3850180bce18f602f382c580bce106e02f3821480bce19c202f386ac80bce0b2602f3804080bce057202f3863580bce090e02f3825a80bce136202f381b4819f20553002b0154c353c05530a030154c31ec0553007b0154c0d54055303510154c0d340553058b0154c20dc05530ce10154c20e405530d8b0154c1fe40553087b0154c21f4055302a90179c120405e70d190179c0bb405e7090d0179c0cd405e704290179c05cc05e7084f0179c05bc05e707f10179c23d405e702f70179c013c05e704f90179c0bcc06670149064b40bde1a3202f7824080bde10f602f781aa80bde06a202f781a680bde0b1602f7841b80bde107202f7844a80bde0fee02f780ad80bde0af602f7827a80bde1ba202f786ea80bde090602f786d980bde132607948179c0d4405e7034d0179c164c05e700810179c162c05e708390179c225405e704910179c2a8405e70acf0179c11fc05e7049b0179c264c06cd02ed863d80bb61a3202ed824080bb606aa02ed81a880bb6069a02ed82c580bb6106e02ed841c80bb60fee02ed80ad80bb6013202ed804e80bb609f202ed82bd80bb60b1202ed85db80bb61ba202ed86ea82a0a05530ce10154c21ec055301750154c21f405530a030154c31ec055303510154c0d340553058b0154c20dc055308950154c1fe4055308990154c2904055307e10154c28ac055307df0154c0aa405db03350176c10a405db084f0176c1fc405db08f50176c0ae405db05930176c356405db0af30176c22b41b6502b981dd80ae6096a02b9833e80ae6010202b981b380ae606d202b9824d8241205530ce10154c280c05530c7b0154c0d440553034d0154c162c055308390154c1fdc0553015b0154c02640553009d0154c034c055302a70154c22c40553077d0154c13cc03c902a7843b80a9e0fc202a7850180a9e19c202a780ad80a9e08fe02a786c38364a01a70a410069c1f7c01a708950069c28ac01a70ce10069c280c01a70c7b0069c0d4401a7034d0069c162c01a708390069c060c01a707f70069c356401a7080d0069c164c01a701650069c16a401a7047f0069c026c01a700b90069c02ec01a70a930069c0aa401a702a70069c1dbc11e9009b83fa8026e0fc2009b80a28026e090a009b83de8309a00f7002b003dc353c00f70a03003dc31ec00f70d8b003dc1fe400f70ce1003dc1fdc00f70359003dc034c00f7007b004dc215c01370837004dc21640137085b004dc34b40137058b004dc25d4013703d7004dc126c0137034d004dc0d5c01370351004dc0d4c01370389004dc0d3c0137009b015cc0324057300d1015cc038405730b51015cc22f405730935015cc0704057308a1015cc2ffc057300bd015cc183c05730169015cc23c40573007d015cc115405730c4d015cc13fc0573038f015cc23e41b3501c180ad8070602c201c183f380706085601c1857d8070600660392805ec280c017b0c7b005ec2284017b0bff005ec0ae40c1d009b842c8026e10b6009b84ba8026e06ae009b81a98026e1406009b863d8026e1a5a009b824d8026e106e009b82c58026e06b2009b81ae8026e0d7e009b83fc8026e1132009b804f8026e0676009b845e8026e0136090c804fc21ec013f07f7004fc2264013f0169004fc22cc013f0afd004fc2644013f080d004fc0e44013f0c9f004fc1e54013f0dd1004fc3754071d007b8069801ee0056007b86a7801ee1406007b863d801ee112a007b8448801ee1b16007b83fc801ee19c2007b83fb801ee028a007b804f801ee0186007b8062801ee0192007b8068801ee16a2007b819a801ee0852007b80b7801ee00f600bd81a6802f60b1600bd8176802f605ee00bd849a802f6017a01c1823f80706132601c1858b807060fda01c1866a80706098601c1862d807061b960588803dc362c00f707f9003dc027c00f700d1003dc10a400f70335003dc2d4400f700c9003dc030c00f700d3003dc00ac00f70d4f003dc280c00f70c7b003dc338400f707f7003dc0d4400f702f7003dc01ec03830d3d00e0c322c0383016100e0c1f9c038301c10179c0d5c05e70d2b069840706019601c1806480706018a01c1844c80706028a01c181a980706072601c181a78070614b601c1828b807060f4a0c1080dfc280c037f0c7b00dfc2254037f089100dfc1fb4037f0bb700dfc3354037f0d9b00dfc06ec037f01c100dfc06f4037f061d00df401ee1b16007b83fc801ee013e007b8068801ee0852007b819a801ee019e007b835f801ee0056007b86a7801ee1406007b863d801ee112a007b8448801ee19c2007b83fb801ee06be007b849a801ee06b6007b8484801ee06ae007b81a9801ee069e007b82c1801ee05fa007b80b4801ee11e2007b8528801ee00f602f3844280bce05e6033384ed80cce0a320333824d80cce19aa0333818780f2a05fb035f017ec0d6c05fb0357017ec0d4c05fb034f017ec362c05fb07f9017ec10a405fb0359017ec0d7405fb03bb017ec00ac05fb0d4f017ec280c05fb0c7b017ec226405fb0ce1017ec356405fb0373017ec146405fb09b1017ec10e405fb0081017ec2bac05fb0517017ec344c0935) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b186cd806c6155601b18670806c60fee01b1844c806c602b601b1841c806c6005201b180d880e9610ee03a586c280e96036a03a5803880e9609e603a58558811f2036b034d00dac0e4c036b048b00dac0d5c036b038f00dac0e44036b035b00dac2ff4036b035f00dac126c079d01b18670806c6107201b1844a806c6145601b18501806c618f601b1844c806c602b601b186ac806c6101a01b186b6806c6164a01b184aa806c6028601b180d8806d600e201b58279806d61562019e80d8c0f240363050b00d8c06c4036b01b501d2c1894034103a381a680e8e06a203a381aa80e8e0ff203a383fb80e8e11fe03a386e480e8e06a603a381ab80e8e06b603a381af80e8e079e03a3826c80e8e16e6) (ReplayFast.packedGroup 2 0xda61556036983fc80da601120369842780da606d203a5810b80e96175e020480ccc06740333019700ccc066c0333061f00cc406c6148201b183ef806c6112a01b18515806c60fc201b18448806c6140601b1863d806c6066601b181a6806c606a201b181aa806c602a2))))
def a5 : List (Nat × Nat) := [(61,0xaa80f007203801a80840400184060020), (77,0xbf00ff07e03c01c80cc05d82dc12202c), (79,0x1dacd5e5fa2e885c01c80d40488210100071030813406002f), (94,0xed67413581a1c2c00ff07803901a80cc05f0244108080030816804001e), (105,0xc6817008f03fc1e00e406a033017609104202000e206d02f0140060020), (204,0x2f80fc07c033015809e04c018403c018), (216,0x155025c12c07f83c01c80d405d824410807103080c004201f), (218,0x5d107e03e01a00b605602a014009104701c406c030), (223,0x9403fc1c80d406402d813209104200bc03c01c), (224,0x6362fc955025c0ff05f82780dc03b01800bc01c004), (339,0xc680ff07803901a80cd05d8244108036), (340,0x19742e00ff07803901a80bb04001c40a0030), (348,0xd5e16007e03e010006102c8140040019), (374,0x19702e016107f83901a80d005d024410007103080c005e020), (377,0x17402c00ff07803901a80cc05d82441080800388184060020), (379,0x31b955025c0ba03880c005e01f), (382,0x1ac0cba16007803901c00d4066021010006102f00c004001e), (409,0xba00ee07203781a809e04882100c2021), (436,0x3b483f01f00d0054027812208e04001c40c205d026808403c019), (465,0xba217007202b0150080038818406002f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3510031c0d5400c707f90031c1fdc00c70d310031c0d9c00c703570031c0e2400c7049b0031c01ec00c703930031c0f3c00c7019b0031c071c00c709350031c0b1400c709090031c070400c7004d0031c012c00c706190031c10d413b5001980b080066069a001981a88006606aa0019852080066145e001983478006614060019863d800660ff2001983fb800661132001980a2800660032006380678018e09360063803d8018e079e006381af8018e126a006381ad8018e1212006381ab8018e0712006381a98018e0726006380e08018e059e006381a78018e0722006380258018e00d2006381708018e007e006384b58018e0e9a006380318043e071e010f83d28043e05f2010f84ae8043e183e010f84ed8043e0b7a010f821a81462019f08950067c2244019f08990067c0d8c019f0c9f0067c344c019f0cd10067c2034019f068d021f401ee06aa007b81ac801ee06ba007b824d801ee0cb2007b81e7801ee06be007b849a801ee126e007b81ad801ee174a0388800cc0d3400330351000cc0d5400330359000cc0d74003307f9000cc1fdc00330145000cc34c400330367000cc0d5c00330389000cc0ad40033049b000cc196400330353000cc0e4c003306cd000cc0f3c0033034f000cc0e4400330935000cc24dc0033096b000cc0b84003309d3000cc2e940033038f000cc1e940033004b000cc01a4003306e7000cc257400330c1f000cc1d340033034b000cc0f2c003303c9000cc006400f7001b003dc17a40a7d00018015800061a9e000185018000618f60001844a80006112200018670800061b16000183fb8000611320001803d8000602a200018555800061b360001819980006069a000181a88000606aa000181d1800060192000180008033e10ae00cf842c8033e10b600cf86968033e12ea00cf824d8033e06ae00cf81a98033e071e00cf81c88033e163e00cf80b08033e114200cf869f82ff200030ce10000c362c00030d4f0000c01ec00030aab0000c054400030d9b0000c00ac000308910000c225400030a030000c31ec000303330000c0e8c000300cb0000c0324000300c70000c0314000307f70000c22640003015b0000c0004019f00cf0087c0664021f08770087c043c0363089f00d8c264c0363016100d8c06c403f301f300fcc314405e901b1852d806c6043a01b18104806c6103a0b1c8087c2aac021f01510087c366c021f08910087c2254021f0a030087c31ec021f03330087c0e8c021f00c70087c0324021f01330087c2264021f00cf0087c0384021f00c50087c0d34021f07f70087c056c021f03670087c043c036301b100fcc0d4c03f3039300fcc0e3c03f305c103a0406c60fee01b181ab806c6091201b181ad806c61a4e035e8087c0d9c021f08770087c0544021f0d9b0087c2aac021f0a030087c31ec021f08950087c2244021f08990087c22c4021f07f50087c1f9c021f0a7f0087c2da4021f0bff0087c0c6c021f031f0087c2f24021f010f00d8c06c403f301f90107c3134032901b18627806c608aa020c8099c0d34026703510099c0d54026703590099c0d740267049b0099c0f3c026709350099c24dc1bdd010f844c8043e112a010f84108043e02a2010f84a98043e0fce010f83fa8043e1556010f83818043e0d52010f84df8043e0baa010f819c8043e021e0133851c804ce026601b18223806c607fa01b182258100a03330ce100ccc226403330a0300ccc054403330aab00ccc22440333089500ccc31ec0333033300ccc366c033303a300ccc031c033300c900ccc033c033307f700ccc056c03330d5900ccc20340333019900d8c227c0363099300d8c058403630b2500d8c25540363014300d8c1d440363035b00d8c253c0363099700d8c2f440363035f00d8c24240363020b00d8c1d54041101998406806661ab201998670806661132019985018066602a2019985558066611220199844a8066618f601998199806661b36019981d180666018e0199806480666019e019983fb8066602b6019980cc806c60fd201b184cc806c612a601b180b0806c6164a01b184aa806c6028601b183a8806c606b601b185e8806c606be01b186938082a019f034d0067c0d44019f03550067c0d64019f035d0067c366c019f08950067c1fdc019f08390067c0bdc019f03530067c0e3c019f03910067c2464019f0b1f0067c0e4c019f006d0067c264c019f09530067c0e24019f0bfd0067c253c019f099706f74000619c2000186c5800061a9e0001803d800061556000180a8800061b36000180158000611220001844a8000614060001863d800060666000181d18000601c20001806880006019e0001806480006018e0001806280006069a000181a88000606aa000183fc800060fee0001844c8000602b600018520800060fc200018515800060fbe000180d88000603320001843b800061b0a0001862580006036a00018118800060aae000181198000602c600018401800060002020f81018083e040a020f80fc8083e032a020f810780aee060e02bb805580aee05be04208119c21dc046708950119c280c046708910119c2264046708210119c1f1c0467086d0119c20c4046709550119c1a0c046706810119c1a740ba502318501808c618f6023186cd808c610ee02318625808c6112a02318448808c60ff2023183fb808c61132023184e5808c6037e02318410808c60b92023180b1808c610060231810780006005a0001816a8000606b2000181ae800060fee0001820980006060a0001815d8000615fe00018480800060f2a000180fd80006078a00018360800060ad20001800080832041f02030107c01f403f101fb83ca8149203330ce100ccc2aac0333015100ccc366c0333089100ccc225403330a0300ccc31ec0333033300ccc0e8c033300e900ccc03440333034d00ccc0d440333035500ccc0d640333035d00ccc0eec033304b500ccc19f4033307f900ccc226403330d5900ccc066403f7056700fdc0da403f7023300fdc08c403f7020f00fdc313c03f5) (ReplayFast.packedGroup 3 0x698242801a60efa00698031801a6009e0069803c801a6155a0069820a801a60296006980a3801a60cde00698565801a612e2006983f6801a617ea00698240801a60b12006986cd8305200c7015b0031c2ac40af5001980c280066148200198517800660d1e001980808006601fe001985018006618f6001983fc800660fee0019844c80066069a001981a88006606aa001981ac800661a3a001981ae8006602c2001981dd800660032006385db8018e0f86006386088018e087e00638031801a6019e00698668801a609360069832c801a600f600698111801a60452006980ce801a60392006981e7801a6058a0069849a801a6126e0069854c801a6009a00698025801a60c320069821a8276a00c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6980348033e107200cf803d8033e176e00cf83e18033e06a200cf823f8033e0b2600cf83378033e182200cf83be8033e0c9600cf816b8033e0a8a00cf82418033e142e00cf80a98033e0f9e00cf818b8033e028203de803cc2ffc00f300cf01b3401a60b160069841c801a6028a006980ad801a609360069803d801a6079e006981a8801a608fe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19863d8006601fe0019808080066030a0019852080066145e001983478006600f20019824d800661a5a001983fc800660fee0019844c8006602b60019800c801a60b16) (ReplayFast.packedGroup 0 0x661406))))))
def a6 : List (Nat × Nat) := [(0,0x55407803901c00d404202000c2030), (12,0x55407f83901c00d4048821010207103080c005e020), (49,0x155025c0ba05601b807c03701800bc05a00e), (60,0xed60ff07203801a80b204882100f8078), (61,0x3b518d4aa80e005d01b80bc05001800bc04001f), (153,0x1da8ba255409704b01740ac05401c406002f), (253,0x6af09403e00e206a01b80bc05a029), (281,0x1fe0e406c035019a0c60540260122084)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff0021c2e541909003b800c800ee0002003b8015800ee1a9e003b8501800ee18f6003b86c5800ee0ff2003b8670800ee069a003b81a8800ee0076004383478010e008600698067801a602fa006980348034e06ae00d381a98034e069e00d386538034e00f200d384d88034e0dea00d3843b8034e0bc200d380698043e018a010f80688043e110a010f869a8043e037e051a8069c21ec01a7087d0069c02bc01a700b90069c181c01a70cad0069c37540b3d00cf81a68033e06a200cf81aa8033e06b200cf81ae8033e140600cf863d8033e0ff200cf86708033e0fee00cf86988033e06ae00cf81a98033e069e00cf86538033e06ce00cf83a48033e0bc200cf843b8033e1ab200cf837a8033e0a3600cf804f8033e010200cf8068810a200870a030021c31ec0087034d0021c0d440087003b0021c1a3c008703550021c2254008708910021c1fe4008708990021c20e4008700430067c05f4019f089f0067c0584019f00690067c0d5c019f03890067c0d4c019f03930067c033c01a703910069c2edc01a707c30069c304401a700d30087c030c021f05a90087c13e40f5900d386e88034e176e00d381ab8034e06a600d381a78034e0fbe00d3841c8034e069a00d383fb8034e10f600d386ea8034e071e00d383258034e015e00d385dc8034e1aa205e28067c1fdc019f003f0067c150c019f093f0067c102c019f00790067c0324165d006980be801a60ff2006981ad801a606be006981e7801a61a6e0069803c8126a008708390021c280c00870c7b0021c0d34008703510021c00ec0087068f0021c0d54008703590021c0d74008707f90021c226400870d310021c0d5c008703890021c0d4c008703930021c01b40087034f0021c010c00d303910034c2edc00d307c30034c374400d30c110034c10fc00d300690067c0e3c019f0dd50067c255c019f00c30067c10f4019f05a90067c13e4019f05f90067c354411890069841c801a60fee00698692801a60c96006981b381b7a0087006d0021c20e4008703590021c0d74008707f90021c1fdc0087003f0021c102c0087004f0021c03240087009d0021c1244008708b30021c2ecc008704290021c1e1c11e1003b81aa800ee112a003b83fc800ee0fee003b8458800ee0fce003b84c9800ee1a7e003b869e800ee1a62003b849a800ee152a003b81ab800ee0712003b8061800ee0192003b8068800ee06a6003b8214800ee16b6003b81a7800ee0076004386538010e0bd6004381b38010e13620b12801dc20e4007704ef001dc01b4007706c5001dc0bbc00770b47001dc10ac00770b05001dc0074007702b7001dc0e84089d00198000800660056001986a78006614060019863d8006619c2001986c5800660fee0019844c800660fc20019803480066176e001983e18006618220019800c800ee106e003b82c5800ee0a36003b82ca800ee069a003b869d800ee06aa0350800cc353c00330899000cc01a4003307c3000cc30440033002b000cc2edc00330159000cc280c00330c7b000cc362c003307f9000cc3384003307f7000cc056c00330019001dc00ec0087058b0021c010c019f05930067c1624019f08390067c0d54019f02c50067c0d44019f047f0067c1df4019f066f0067c192c019f02d70067c15c4019f014105e5401a61b1600698015801a61482006983ef801a61a62006981ab801a606a6006981a7801a619c2006983fb801a60fc20069869e801a6112a00698515801a60002006986a7801a614060069863d801a600d200cf841b8033e1a5a00cf82c58033e194e00cf82cf8033e0bd600cf82848033e069a00cf81b38033e060e00cf805c8033e05ce00cf82c18033e06a200cf829b8033e0ffe00cf81a58033e06aa00cf84788033e01c200cf80748033e0bae00cf86268033e08aa00cf83a58033e030e00cf847c8366a00d3002b0034c290400d307df0034c225400d30a2b0034c000400d307290034c19f400d30d4f0034c280c00d30c7b0034c362c00d307f90034c338400d307f70034c051400d3015b0034c006400d3058b0034c20e400d3003b0034c010c00d303550034c0d4400d3047f0034c121400d3077d0034c01a4019f0c5b0067c0794019f07ed0067c05d4019f05930067c1034019f00c302d4401a60fee00698606801a6019204dc8021c00ac00870a410021c1f7c008700010021c353c00870a030021c31ec00870d8b0021c1fe4008703590021c0aa40087035d0021c0344008706a10021c0bcc008703670021c05a41621003b800c800ee0056003b86c5800ee0ff2003b86a7800ee19c2003b8458800ee0076004381aa8010e054e004381798010e0132004380688010e01a6087c801dc00ac00770a41001dc1f7c00770d4f001dc280c00770c7b001dc362c007707f9001dc2264007702a9001dc034400770b17001dc2bcc05e5001986c580066005600198520800660fbe001986988006606ae001981a980066069e00198670800660fee001983f0800661a7a0019844a80066145600198000800661a9e001985018006618f6001983fc80066069a001981a88006606aa0019815480066018600198062800660192001980688006616b60019800c800ee0726003b801d8010e194e0043817e8010e0a36004381878010e10ee01be801dc1fdc00770839001dc1b1400770071001dc347c007705d7001dc2c14007708ad001dc16140705001981a88006606aa001981ac8006606a6001981a7800661482001983ef800660fc2001986708006602b6001984588006600860019801d800660b0a001986c380066115a00198452800660d6e01908000c00ac00030d4f0000c280c00030c7b0000c2254000308910000c338400030d8b0000c1fdc00030001000cc0614003300ff000cc040400330a2f000cc29040033068f000cc01e40033049b000cc0f3c0033035f000cc0d6c00330357000cc0d4c003300190034c054400d30aab0034c0ccc00d30d9b0034c0d3400d303910034c0e3c00d303510034c0e4c00d303550034c25ac0711) (ReplayFast.packedGroup 3 0x4380218033e02c200cf83f38033e019e00d381aa8034e05da00d3823f8034e03ca00d3819a8034e1a4a00d380578034e109e00d381b38034e0d4208f48067c1fdc019f08ff0067c1c64019f06870067c1c74019f06c30067c1c7c019f06a30067c1fe4019f03590067c0d74019f06a10067c0d9c019f09250067c2d2c019f0b4f0067c127c019f0b4d0067c0eac019f009d0582401a6107200698061801a6019200698362801a60bae006981a5801a60b0e00698163801a6059204128021c34fc008707190021c1a1c00870c7b0021c162c008706a30021c1fe4008707f70021c21ec0087087d0021c2a54008702ed0021c0cd4008704290021c213c008707f10021c23d4008706a10021c0d9c0087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7b0058c162c016300690058c21f4016308ff0058c1c64016306870058c1c74016306c30058c1c7c016306a30058c1fe4016303590058c0d74016306a10058c01e4016309b10058c02c4019f08f10067c1384019f0b930067c1a44019f093d0067c02741609004383fb8010e18f6004382c58010e00d20043843d8010e02ea0043843e8010e0ff2) (ReplayFast.packedGroup 0 0x16307f70058c280c0163))))
def a7 : List (Nat × Nat) := [(0,0x2aa03c01c80e006a02100c2030), (12,0x1e00e407003501760840400184060020), (29,0x17441e00e407003501080800308178060020), (33,0x2e815541fe0f807203501a00ba04882000e206102f00c005e020), (52,0x5d02aa85c40dc05e01800bc04001f), (88,0x1974ba055507f83901c00d4059024410808003c01c40c205e01f00c005e020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9210013c1fe4004f0ce10013c1fdc004f0d4f0013c056c004f000d0013c0d54004f03510013c0d34004f00270014c11fc005300290021c1f5c008707dd0021c2fac00870d790021c2504008703e30021c164c00870c690021c120c0087054f0021c051c008707990021c00b4008700bf0021c0344008702b9023a400b60aea002d84fa80a42005308010014c20140053092d0014c0034005303550014c0d440053034d0014c1f84005307cb0014c2044005308070014c05ac005307f70014c0514005309fb0014c162c005300290016c25ec005b06a30016c01a4005b03630016c21f4005b0afd0016c02e4005b0b2d0016c1ef4005b07490016c27a406cd002981a8800a6069a002982c5800a610720029823f800a60ff20029835f800a61b66002982c3800a6115a00298452800a60792002982c4800a60b520029804c81d72004f0ce10013c2004004f08050013c24b4004f000d0013c0d54004f03510013c0d34004f07e10013c2044004f08070013c202c004f016b0013c1fe4004f07f70013c2604004f0db70013c2f8c004f0db90013c026c004f05930013c0564004f09670013c35e4004f08a50013c27ec004f05890013c3364004f075d0013c034417ed000d83fc800360fee000d8683800361262000d806880036079e000d846c800360936000d81b1800361362000d832082cfa0003002b0000c224400030ce10000c362c000307f70000c353c00030a030000c225400030c7b0000c0004001b000d0013c0544004f0aab0013c0ccc004f0d9b0013c0d34004f03510013c0d54004f00270014c0614005300ff0014c040400530a2f0014c29040053068f0014c01e40053049b0014c0f3c0053035f0014c0d6c005303570014c0e24005303530014c0e4c005303910014c25ac071d002780a88009e1b36002784488009e112a002785018009e18f6002781998009e1556002783fb8009e0746002780628009e018e002780648009e0196002780668009e008600278013800a60052002d80c5800b60b3e002d8303800b6059a002d8235800b609da002d82f5800b60fd2002d84cc800b602c2002d80c7800b611de002d8018826a2005303330014c0d34005301510014c366c00530aab0014c00b4005303930014c122c005303570014c12240053035b0014c253c005309970014c01b400530aef01af4009e02a2002786cd8009e1556002784488009e112a002785018009e18f6002781998009e0746002780218009e018e002780c18009e145e002784c98009e12a600278013800a60316002982f5800a60b3e002982358181a004f01510013c366c004f0aab0013c0e8c004f00e90013c0384004f00c90013c031c004f034d0013c0d44004f0a030013c2264004f00290013c009c016300bd0058c02c4019f07ab0067c1ec4019f07a70067c11ac019f0cd500dc402f606aa00bd81ac802f606ba00bd8507802f60b3600bd82f7802f6093600bd8250802f6079e00bd858d802f606be00bd8036802f606b603888058c20e4016307f70058c027c016303530058c0d5c016304890058c0d6c0163006d0058c1cdc0163078d0058c0d7c0163042b0058c1e1c016305d104d44027e0722009f862780e3a008700c90021c031c008700c50021c2244008708950021c280c00870c7b0021c0ccc0087034d0021c0d44008703550021c0d640087035d0021c054400870d9b0021c2aac008708990021c056c00870a410021c28ac008707df0021c0064008701b50021c00b4008705eb0021c167c008706070021c15ac03f5002d80a8800b61b36002d8014800b6004e002d848c800b60bba002d866a81eba003307e1000cc225400330a03000cc224400330899000cc361400330d9d000cc206c1ad9000d8000800360056000d86a7800361406000d863d8003619c2000d86c5800360fee000d800c80036030a000d807f800360202000d8517800361482000d83478003600f2000d824d80036079e000d86968003606be000d81ad8003606ae000d81a980036069e000d8653800361072000d801680036069a000d838c800360e3e000d8361800360e3a000d8350800360d0a000d81ae8003611a6000d848f8003606b2000d81aa800360da2000d82408003608fe000d801d80036009e000d83628003611d2000d820a80036001a04b8801dc1fdc0077042b001dc13d400770035001dc144c0a01002d841c800b60936002d81e7800b606be002d81ad800b606ae002d81a8800b60726002d81aa800b60712002d868b800b60d2e002d8027800b611d2002d820a800b6001a09da800cc00040033002b000cc353c00330a03000cc31ec00330895000cc362c00330899000cc3384003300190016c00b400770857001dc20dc00770859001dc216c00770d2d001dc162c0077018b001dc25d400770509001dc126c0077034d001dc0d5c00770351001dc0d4c00770355001dc0d3c00770359001dc160c0077035d001dc0d2c007705d7001dc0bac007704d5001dc1a1c00770937001dc00ec0087018d0021c264c008703930021c191c008700c90021c027c0675003b8501800ee18f6003b82c5800ee069a003b81a8800ee06aa003b8284800ee069e003b82c1800ee0696003b82eb800ee09aa003b849b800ee05d6003b8343800ee0582003b815e800ee06b2003b824d800ee07ae003b83fc800ee19c2003b83fb800ee1132003b80a2800ee124a003b8060800ee0192003b8068800ee01c2003b8323800ee0312003b83f3800ee17fe003b805e800ee0c5a003b80b4800ee0b2a003b8478800ee1822003b822a81e92005b00190016c0004005b002b0016c353c005b0a030016c31ec005b08950016c2244005b0d8b0016c1fe4005b0ce10016c1fdc005b003b0016c162c005b08390016c01a4005b087b0016c05d4005b00430016c05f4005b089f0016c264c005b07df0016c0584005b068f0016c02c4005b03550016c1204005b02ed0016c11fc005b01e50016c10a4005b02cf0016c00b4019f02d50067c05bc019f06650067c05ec0ce1) (ReplayFast.packedGroup 3 0x8010006c1fe4001b0ce10006c1fdc001b0d070006c24c4001b000d004dc0344013708d9004dc2de401370b7b004dc20bc013707e9004dc1ad401370bb7004dc281c0a29002784a18009e06ae002784028009e1022002784038009e1002002784908009e1a9e002786708009e0f96002783f08009e125a002780148009e004e009b80a88026e1556009b84548026e12ce009b86348026e17c6009b80218026e1b86009b85f582f12008703530021c0d34008703910021c17040087038f0021c0e8c008703930021c0314008700c70021c07ec008707410021c15ac1171002980c2800a601fe00298080800a6114600298411822e2004f08010013c2014004f092d0013c1f84004f08110013c201c004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b83fb8026e13f6009b82c58026e0222009b85468026e1a32009b841c8026e12f6009b809a8026e0e32009b838f8026e0d86009b838e8026e00d2009b82c48026e06ce009b854e8026e002a009b81718026e169e009b80278026e00ce009b82d58026e09ea06908006c250c001b03570006c0d4c001b034f0006c2014001b08110006c2024001b) (ReplayFast.packedGroup 0 0x26e06aa009b81a88026e069a009b82408026e1242009b80b58026e0ff2))))
def a8 : List (Nat × Nat) := [(0,0x3c01c80e006a02100c2030), (6,0x19741fe0f007203541220800388184060020), (12,0x1fe0e406a02ec16e0ae05602a0122084), (19,0x1fe0f007203801aa0bb04701c40c2030), (20,0xfc066032017c0bc04882040e2061), (22,0x35785c01f00cc06402000e206e0280120060029), (29,0x76a09701c80e206401f00ec06e0300178038014004), (33,0x35798d8ba20fc07c03901980c805b02b0150080038818406002f), (77,0x65c07c03801aa0ba04f024410007103080c005e020), (79,0x2fd17441a00ac054028012208e03e81e40e2030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9950006c2b8c001b08b10006c3384001b0ae10006c056c001b000d0013c0d54004f03510013c0d34004f05930013c1624004f058b0013c20e4004f00270015c21dc00570d930015c00ac007b02ad001ec0a5c007b0075001ec359c1109002b8670800ae1072002b8162800ae06aa002b81a8800ae069a002b844d800ae1162002b82d8800ae15c2002b8040800ae05be002b8015800f6128e003d8424800f60536003d803a800f61ad2003d86b3800f6121e003d8252811da005702df0015c0204005703190015c1f34005707f50015c22c4005707690015c10a4005700950015c037c00570b530015c360c005706e903cf4009e1466002781aa8009e06a2002781a68009e0b160027844c8009e02ba002786088009e0b12002785018009e183e002782c98009e0f96002782718009e06be002781ad8009e06ae002781a98009e069e002782da8009e101a00278013800ae157a002b8082800ae07de002b81ed800ae0626002b818883552004f03550013c0d44004f08b10013c3384004f04830013c0154004f04850013c009c005706130015c0a8400570d6501564009e06aa002781a88009e19c2002782418009e00aa002782428009e05b60027841c8009e058a002781a68009e1136002782d88009e15c2002780408009e004e002b84a3800ae108a002b838a800ae054a002b86b1800ae1ad2002b86b3800ae121e002b8252811da004f00810013c0b6c004f07690013c10a4004f01470013c0254004f00df0013c2a04004f04090013c05ec004f003d01f8400360632000d83e6800360002000d80ae8003619ee000d83e5800361136000d86a7800361132000d850180036183e000d82718003606be000d81ad8003606ae000d81a980036069e000d8608800361466000d82da80036132a000d8571800360fea000d84588003619c2000d857080036128a000d86c480036139e000d849a8003619d6000d81b0800361212000d804a8003601be000d828e800360c22000d86848003619d2000d803a800360102000d816f800360b16000d82de800360ab2000d825380036069a000d86c180036067a000d80a380036045e000d85348003610ee000d808a8357a00030d4f0000c226400030ce10000c056c00030d8b0000c1fdc0003002b0000c0004001b08010006c202c001b08090006c201c001b08110006c2014001b00270006c003401370185004dc03fc01370101004dc35140137049b004dc25ec013703cf004dc24c401370a1f004dc0d5401370481004dc242401370351004dc026c018b047f0062c01ac018b02cf0062c02c4018b04850062c1954018b02e10062c052c018b00bf0062c2a340d9500bf83eb802fe0fba00bf83f280f8201630bb70058c1f0c01630a070058c3374016307d70058c1f940fe5009b83fa8026e0fce009b84c08026e1146009b8417822e2001b0d4f0006c2264001b0d8b0006c00ac001b00010006c009c001b01830006c0514001b0ce10006c003401370151004dc2aac0137009b0058c02c4017f00c7005fc0324017f00e1005fc03a4017f00b9005fc1f74017f07e5005fc0f8c017f00c5005fc0334017f0c69005f4033602b600cd81aa80336090200cd85528033600d6047e805fc2044017f0807005fc250c017f0931005fc2884017f03cf005fc126c017f0367005fc35ec017f0cdf005fc0c1c017f07b7005fc120c017f0b01005fc1154167d00b980a8802e6128600b981ab802e606a600b981a7802e6151a00b985e2816d2016308110058c201c016309210058c1fe4016307f70058c341c0163087d0058c0d54016301790058c0d44016300bd0058c1edc01630be10058c22cc016300b90058c26dc0525009b85558026e02a2009b84a18026e06ae009b81a98026e100a009b84088026e1016009b81938026e1122009b83fc8026e1132009b86708026e02b6009b83f38026e1302009b84a98026e0dda009b804d802c6018e00b18058802fe0fba00bf81f1802fe07c200bf8385802fe079a00bf8089802fe09d200bf8340802fe0baa00bf8437802fe0de600bf8200802fe0bca00bf80bf802fe069a00bf81c8802fe06a200bf81aa802fe071200bf8498802fe05c20bf08058c2aac016301510058c250c016303570058c0d4c0163034f0058c2a34016306fd0058c16d40163034d0058c0e4401630abb0058c0d440163038f0058c0d54016303890058c11ac016309310058c0d8c0163049b01e74026e02a2009b84088026e100e009b84048026e1016009b84908026e0ff2009b83fb8026e1a0e009b843d8026e06aa009b80168026e06a2009b82418026e069a009b83968026e114a05e48006c353c001b08990006c362c001b002b0006c0004001b00270006c3384001b015b0006c003401370355004dc0d44013700b1004dc11fc0137009b005fc1f5c017f07dd005fc1f94017f03e3005fc051c017f00c5005fc31a4017f0483005fc02fc019b02d50066c032c0dad00c583f2803160fae00c5840880316064e00c58192803160fa200c585cb80316185e00c58452803160ebe04408060c11fc018303510060c120c018302d50485402fe102200bf8403802fe124200bf8192802fe0ff200bf83fb802fe028a00bf843d802fe02ea00bf8016802fe090600bf85f9802fe172e00bf833b81102005b00af0016402f6105e00bd83f48252a01370ce1004dc2a340137009b005ec3374017b0c69005ec1fb4157500b181aa802c606a200b181a6802c6100a00b18408802c6100e00b18405802c6124200b18193802c6112200b183fc802c6113200b180a2802c60fea00b183f3802c6130200b1804d802c6029e00b183eb802c60fba00b181f1802c607c200b18385802c6148a00b184ad802c6079a00b18089802c6029600b18340802c60baa00b180bb802c60de600b182c4802c6058a00b18058802f6018200bd8068802f60c5a00bd8569802f606c6049a8058c0d34016307f90058c1fdc0163087b0058c1e54016304830058c2fcc01630c2f0058c1fcc016304850058c336417ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4868015c3384005700750015c2acc1ac5002783e68009e1136002782718009e06be002781ad8009e06ae002781a98009e069e002785198009e0b6a002783fa8009e1162002782d88009e19c2002785708009e06b2002784a28009e1b12002784e78009e126a0027849c8009e06ba002786758009e06c2002781ba8009e012e002780788009e0a3a002782888009e152e0027803a8009e038a002782de8009e011a002781748009e0eb2002782198009e0296002781b68009e140a002781858009e02e207a08006c1f34001b089b0006c353c001b08990006c0004001b015d0006c280c001b0c1f0006c138c001b035f0006c0d6c001b03570006c0d4c001b034f0006c3044001b0a330006c16d4001b) (ReplayFast.packedGroup 2 0x9b86708026e1072009b844d8026e1162009b85708026e013600c5839080316156600c586b3834d2013702c5004dc1f34013705b1004dc338401370ae1004dc00f4013702a5004dc0abc0137098f004dc2c640eb1003d841c800f61136003d8458800f61ace003d86b2800f615a6))))
def a9 : List (Nat × Nat) := [(0,0x1e00e407002100c2030), (6,0x7f03e01e00e407003501760b704202000e0061), (19,0x32e83f81f80f007203501760b704e026012208404001c00c205e), (21,0x7f03c01c80cc05d82b415008404001c00c203f010007c03a019), (22,0x35785c01f00cc06402000e206e0348140060029), (30,0x3811970aa80cc05d82dc15a08404001fc0dc06102f014007c02f010007c03a019), (77,0x65c07f03f01f20f007203301760b7056821010007003081780a003e010007c03a019), (88,0x65c08003fc1b80ba05b02b4128091), (92,0x3541740b604f02440c2021), (94,0x3fc1fa0ec0720330190084), (95,0xff04f826812208e), (96,0x31a15f826c12e09402d815c0a804201b807c030), (102,0x32e04b81740b605602a006002f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8608800361406000d860f8003619c2000d80ad8003609c6000d81af8003606b6000d81ab8003606a6000d804880036001a001780438005e002e00278013802160fae008584f38021613860085851a802161ba2008584b680216101a008580a080216028600858673802160bea008583348021606ba03588013c3384004f015b0013c101c004f0cdd0013c0d64004f00270042c0d74010b08230042c31cc0cd1001780438005e19c2001786a78005e00020017844c8005e02ba001785018005e183e001786088005e09c6001781af8005e06b6001781ab8005e06a6001780488005e001a001784ca8005e02b6001786608005e15c6001780498005e0e42001783348005e0cd6001783638005e06ba0017848e8005e0e4e001781ac8005e1212001781e48005e0796001781aa8005e058a001781a88005e08fe001781a68005e0efa0017816b8005e0b160017850d8005e142e001786b48005e0b9a001780118005e0282001784ac8005e11ea001781f78005e010a0017800b8031e0286055c8049c1f2c012701850049c226401270a030049c307c01270c110049c10fc01270ce70049c1e0c012707810049c203401270cc50049c208c012704570049c228c012701230049c0494012701390049c16dc012708a70049c19fc12cd008786708021e1a9e008780008021e1132008780ae8021e14060087860f8021e1822008782718021e06be008781ad8021e06ae008781a98021e0122008780068021e030a008784ca8021e1466008786db8021e15c6008780638021e06aa008782408021e1a32008781a88021e069a008782c98021e0b12008782c58021e05c6008781628021e10720087800a8021e0d660087827c8021e102a008780498021e010e00cf80118033e004200cf80338033e110e00cf81ec8033e028600cf84aa8033e028200cf82048033e0a7600cf83678033e05a200cf815f8033e000a00cf82d28198a018f0d4f0063c3384018f00010063c2264018f015d0063c280c018f0c1f0063c3044018f04e30063c0d7c018f035b0063c0d5c018f03530063c0244018f000d0063c0614018f0db70063c28cc018f07f50063c0d64018f09cf0063c009c018f035d0063c0d84018f017d0063c19a4018f051d0063c339c018f07830063c03e4018f080d0063c20bc018f06950063c0cbc018f0a670063c231c018f0de50063c1a0c018f03f70063c17cc14a5009180a8802461556009182f2802461b36009181c78024600aa03908006c0244001b000d0063c353c018f08990063c0004018f015d0063c3044018f0a030063c3384018f015b0063c033c018f07d70063c279c018f09c30063c28d4018f0dd10063c25b4018f0ce50063c0504018f03db0063c050c018f03110063c17d4018f08cb0063c0584018d00cf80488033e001a00cf86a78033e113200cf80008033e02ba00cf86088033e140600cf860f8033e132a00cf85718033e019e0cdc8048c0034012304e30048c0d7c0123035b0048c0d5c012303530048c0d3c012305b10048c353c012308990048c00040123015d0048c304401230a030048c307c012309950048c33840123015b0048c330401230cbd0048c2b8c012300cf0048c0d54012303510048c11fc0123034d0048c1df4012305930048c16240123058b0048c19bc012302d70048c0b14012308390048c16a4012305710048c1734012300230048c0084012300990048c0504012306f70048c2c8c012303ef0048c23d4012301430048c2b4c0123053f0048c024401a7001702ae4033e09c600cf86708033e139e00cf80638033e06c200cf828e8033e00ea00cf803980882001b04e30006c0d7c001b035b0006c0d5c001b03530006c0d3c001b05b10006c353c001b08990006c0004001b015d0006c3044001b0a030006c307c001b09950006c3384001b0a330006c2b8c001b05b50006c0034019f009b0067c273c019f03610067c1474019f00c70067c01bc019f007501134031e09c600c784e78031e06c200c7828e8031e128a00c786758031e01e200c786708031e15c200c786848031e105e0a96804dc0d5401370481004dc346401370351004dc0d3401370593004dc16240137058b004dc0b1401370839004dc1acc013704f9004dc205401370087004dc022c01370023004dc0264013703d9004dc221401370143004dc23d401370955004dc11dc01370acf004dc05040d9d002782718009e0b62002786708009e06b2002784e78009e06ba002781b08009e0e4a0027828e8009e0c220027863c8009e00de0027803a8089a001b0d4f0006c2264001b00010006c0574001b0a030006c307c001b04e30006c0d7c001b035b0006c0d5c001b03530006c0d3c001b0c110006c28cc001b05b50006c2654001b0ae30006c22c4001b05b10006c3384001b0ae10006c226c001b0db70006c1f34001b03190006c0034004f08350013c009c01370355004dc0d440137034d004dc164c01370589004dc162c01370839004dc026c018f0abd0063c1214018f02e50063c3584018f00c50063c21dc018f00c70067c2174019f09470067c2124019f029b0067c0a64019f00750067c0234019f0d670067c14cc019f090f0067c11dc019f08f30067c038c019f001702334031e19c200c7841c8031e116200c782d88031e15c200c780638033e00ea00cf86b38033e15a600cf8442823d2018f02c50063c22c4018f029b0063c2acc018f02af0063c2074018f007f0063c27c4018f008d0063c1e7c018f065f0063c0254018f05f701e2403160f9600c5850180316113200c5840680316117600c580968031607de00c584c180316062600c581888355201370ce1004dc20e4013702c5004dc0d5401370351004dc1f340137089b004dc22c4013705b1004dc2b840137015b004dc120c01370d93004dc0154013702db004dc21dc01370485004dc00ac01370d69004dc026c018b085d0062c251c018b08450062c0a94018b02a30062c359c018b008d0062c243c018b04770062c23cc018b00e30062c005c08cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xac90013c0264162d001781ac8005e06ba001781dd8005e096a0017818c8005e0f9a001784588005e19c20017802b8005e0ff20017844c8005e02ba001786088005e14060017860f8005e06ca0017830a8005e03e20017824d8005e0132001781e78005e126a0017849c8005e06ea0017800b8009e157a002782f38009e035a002782678009e0f3e0027816f81da2002f0365000bc126c002f03cf000bc0d7c002f035b000bc3384002f0839000bc0c64002f07cd000bc1fd4002f08b1000bc226c002f0059000bc2264002f015d000bc3044002f0a03000bc307c002f015b000bc364c002f0675000bc143c002f01a7000bc075c002f0c47000bc320c082d000d86a7800361132000d80008003602ba) (ReplayFast.packedGroup 2 0x5e19c20017841c8005e0f9a001786a78005e1b6e001783fa8005e1982001786cb8005e0002001780068005e00ae001783fc8005e1132001780ae8005e1822001785018005e183e001780ad8005e080a0017800b8021600ea0085867d8021606ae00858013802161a1e06728013c164c004f))))
def a10 : List (Nat × Nat) := [(6,0x7f03c01c80e006a02100e0061), (11,0xcba0fe07c03c01c80e006a02ec16e084040018404001f), (19,0x1974ba00f8070027813809804001840bc05001f008003e00e), (72,0xbf40e406a027013009103080c405e021), (77,0xe0465c06802e813c09c04c024411c080030817805e020), (98,0x1f20e406a03301760b705802a4122084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd002dc015c00b707f9002dc226400b7015d002dc304400b70a03002dc2b8400b70359002dc0d7400b703bb002dc12d400b70093002dc162c00b700cf002dc016c018b00c50069c034c01c300c70070c0e4401c302190070c0d4c01c30cf501ab4034e0f9e00d382c58034e1b2e00d3860f8034e16ba00d381ab8034e06a600d381a78034e072200d3828c8034e0a2e00d3818b8034e08b600d384668034e07de00d3822c8034e028600d3833d8034e09ee00d3828f8034e18e20236802dc338400b70001002dc2b8400b7000d002dc353c00b70cc1002dc005c00b70093002dc033c00b70057002dc1fe400b70899002dc057400b70c11002dc280c00b70c1f002dc2f9400b7005b0069c031c01a702090069c01cc0431005b83e78016e0f96005b86a78016e02c2005b84518016e06b2005b81ae8016e0776005b825a8016e19c2005b82028016e01a6005b80398016e0c2a005b810c8016e03e2005b80e58016e0102005b86638016e012a005b806f8016e08ea005b80ba8016e00b603f08069c162c01a7034d0069c0e4c01a702090069c32fc06ad00cf82c58033e00b200cf83fc8033e02b600cf80fa8033e040e00cf83398033e00e600cf867a80d5a012703590049c0d74012703bb0049c12d4012700170049c353c01270cc10049c365c012700010049c33840127000d0049c015c012707f90049c22640127015d0049c304401270a030049c307c01270ae10049c20e4012700850049c024c019f00c70067c033c01a704850069c164c01a700a70069c021c01a70ac90069c026403e100cf81a68033e014e00cf80628033e072200cf81a98033e06ae00cf81ad8033e19ea00cf81af8033e06ca00cf824d80f3a018f07cb0063c331c018f012d0063c04a4018f0693040640316069a00c581c980316091600c581ab80316072200c5865f82d92014f00750053c01c4014f03650053c0e4c014f049b0053c0d5c014f03cf0053c0d7c06b5009386708024e0002009385708024e1a9e0093844c8024e02ba009385018024e183e009386088024e001a009386608024e002e009380428024e0f9e0093841c8024e06b2009386cb8024e0f960093802b8024e0ff2009380498029e004e00a780b08029e00ea00a780388029e114600a7813a8029e080a00a786638029e062e00a782fc8029e0cf600a7809582032012707cf0049c3384012708390049c1f2c012707f90049c353c01270c1f0049c2b840127034d0049c024c014f0b5d0053c0d5c014f03530053c0e4c014f034f0053c0e44014f0cc70053c0c5c014f01750053c116c014f08cd0053c0fbc014f04590053c0434014f06810053c0464014f079b0053c05e4014f040f0053c030c014f00d10053c16a4014f06b7028a4024e0f9e009383e58024e1a9e009386708024e02c20093803a8024e00e2009384518024e04ea009381c98024e080a0093865f80d5a010b08390042c0d64010b035d0042c0eec010b04b50042c365c010b00590042c1fe4010b00850049c0284012700930053c029c018b00870062c2b24018b009900f84029e00b200a780508029e107200a783fc8029e02b600a783398029e071e00a781ab8029e091600a785b28029e0b5200a7804c82b0a012700590049c0284012708390049c365c012707f90049c024c004d00a1803a8028600e202508049c01640127015b0049c19cc0127038f0049c0d5c0127048b0049c01c416b90085802c802160ff2008580ad802160b26008580d08021617ca008580d3802160ce60085867a80d5a002f0d4f000bc3304002f0d97000bc0004002f0ce1000bc0034002f0057000bc2b84002f015b000bc0214002f00170049c0d54012703510049c19d401270abd0242402160632008583e6802160fea008584588021619820085802b8021600b2008583fc802161132008580ae8021618220085850180216183e008580ad802160b16008580428024e178e0093804980286157a00a182a880286018a00a181c880286042e00a180de80286032e00a183408028610ee00a181a98028609ee00a180468028602ee00a181068028606ae00a180a18028612be00a184d48028600fe00a180538028610ce00a184aa80286014200c780a0810ba0127058b0049c1f34012708b10049c0164012707f90049c056c012706730049c364c012702070049c0814012701950049c181c012701bb0049c0d5c012701650049c2dac012709b30049c2444012700970049c0254012700a50049c039c173d008582c5802160632008583e6802160fea00858458802160ff2008580428024e157a009381c88024e091e0093810a8024e0b3e009380cb8024e06a6009382de8024e01020093816f8024e06ae009383b48024e0662009384cb8024e028e0093804a8024e0242009382ac8024e022a033c8042c162c010b07f50042c22c4010b07f90042c19cc010b02030042c081c010b048d0042c0804010b01950042c0d5c010b00810042c0b7c010b05bd0042c1a1c010b035b0042c253c010b09b30042c129c010b035f0042c037c010b01470042c0f3c010b066d0042c151c010b017703404005e0f9a001783fa8005e1a9e001786608005e1b2e001780008005e19c2001780068005e00ae0017802c8005e0ff20017844c8005e02ba001786088005e14060017860f8005e02b60017841c8005e002e008580428024e00ea0093867d8024e06ae009380438024e1a1e06728043c164c010f0ac90043c02641bb1008583fa802160f9a008585e38021606b2008581ae8021607760085825a802160cfa0085818c8021611620085844c8021618220085850180216183e008580a28021606ca0085819f8021603e20085824d8021609420085804b80216012a008581e780216093e0085849a80216010a0087855e8021e018a008780f18021e0bce008780d68021e099e008780b48021e011a008781748021e0876008783cf8021e11e2008782198021e0bee03b68042c1f34010b050f0042c091c010b01a70042c075c010b0b190042c0b140eb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd385b28034e106a00d381978034e18fa00d385d582032018b00590062c024c018b08390062c365c018b07f90062c056c018b005b0062c19cc004d009380368024e00ea0256802dc0d5c00b70489002dc01b416b9001780008005e19c2001780068005e00ae001783fc8005e1a9e0017844c8005e02ba001786088005e14060017860f8005e02b6001786608005e1b2e0017800b8016e00b6009381aa8024e06a20093833a8024e08fe009381a68024e090a009383378024e0b26009382c48024e0b16009380638024e05ae009381628024e1072009382d48024e0b9a009383b48024e0132009381b38024e08720093824d8024e15a608f4802dc005c00b70d4f002dc330400b70001002dc338400b7) (ReplayFast.packedGroup 2 0x62c20e4018b03590062c0d74018b03bb0062c12d4018b0d970062c015c018b00590062c1fe4018b08990062c0574018b0c110062c280c018b0c1f0062c056c018b00930062c031401a700d30070c164c01c300870070c2b2401c3009900f84034e02ba00d3844c8034e0ce600d3823e8034e06ae))))
def a11 : List (Nat × Nat) := [(11,0x1fc0f007203801a80bb04202000c2020), (45,0x18dc1fc0f807203801a80ba04000bc04001f), (66,0xcba0fe07203801a80b6054027813809804001c40dc06101880bc04001f), (67,0x1974ba00e004f027013008003f81840bc05001f008003e00e), (73,0x3f81740a801f80bc05001f), (80,0x3f816c0a801f80bc05001f), (83,0xbf20fe05b00fc05e01f), (98,0x65d07f03901c00d405d02a013c09104202000e206101880bc04001f), (99,0x7c83901a80bb05682a4122084), (103,0x3f81c80e006a02d815009e04001c40dc06101880bc04001e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1f0062c3044018b00850062c3304018b0db70062c365c018b00c50067c033c021f023b0087c0864021f078f011c4033e198200cf86cb8033e030a00cf86db8033e020200cf807f8033e01fa00cf844c8033e182200cf85018033e183e00cf841c8033e019e010f81aa8043e06a2010f823f8043e069a010f82428043e0b26010f82c48043e062e010f80638043e058a010f822d8043e0562010f82e68043e0baa010f833d8043e0f46029c8067c20e4019f01850067c36dc019f01010067c03f4019f03590067c273c019f035d0067c0d84019f03bb0067c32d4019f06150067c33fc019f078f0067c09fc019f02750067c06b4019f04cf02e640316040e00c5812880316034e00c580eb8031604da00c5813580316107200c581628031618fa00c582e68096a010b01510042c2aac010b05e50042c366c08f9001780008005e19c2001780068005e00ae0017802c8005e0ff2001786a78005e1132001780ae8005e1822001785018005e183e0017800b80216010a00c583eb8031613ce00c5851a803161ba200c584b680316047e00c580e680316048e00c580cf80316047a00c580a180316058a00c5817180316108e04ac8042c0314010b00170042c0004010b0ce10042c0034010b00570042c1fe4010b0d4f0042c2264010b015d0042c3044010b0a030042c307c010b0ae10042c056c010b0d970042c101c010b0cdd0042c0214019f058b0067c033c021f034d0087c1f3c021f03510087c03cc021f0cfb0087c0d5c021f03890087c0d4c021f03930087c0d3c021f03910087c1464021f05bd0087c145c021f09170087c1344021f05c50087c276c021f049b0087c0d94021f0a150087c31c4116d00f380798043e1a2a010f8035808aa01e700730079c01bc0435008586a7802161132008580008021602ba0085850180216183e0085806280216002e008586088021619ba008581ac8021606ba008581dd80216096a008586708021602b600858203802161b2e008580068021600ae008583fc80216087e0085857080216107200858042803ce0f9e00f38069803ce19f600f380798043e021e011182c980446010e0111856480446013201f08087c0d5c021f03530087c0d3c021f08390087c1a3c021f08990087c280c021f0c1f0087c3044021f043f0087c0d34021f03910087c0d44021f03930087c1f04021f03170087c245c021f09570087c0e24021f091b0087c04dc021f080d0087c2344021f04bf0087c054c021f01570087c16fc021f004f0087c16a4021f04f9028a403ce19c200f38570803ce02ba00f386a7803ce183e00f3866e803ce010a00f383e7803ce02b600f38203803ce01a600f3867d803ce06ae00f381a9803ce069e00f3841c803ce1b2e00f38347803ce00ae00f383fc803ce004e00f381a6803ce072200f381a8803ce196200f3848b803ce12ae00f381c4803ce079e00f38202803ce027a00f3809d803ce1a6600f3824d803ce030200f38497803ce0a2a00f385c680d9201a7006d0069c01d401a70071014540316002e00c580008031619c200c580068031600ae00c583fc803161a9e00c5844c8031602ba00c5860880316140600c5860f8031602b600c58519803161b2e00c580628034e06aa00d382408034e013600d381a88034e0cea00d3824d8034e069a00d382428034e06ca00d382c48034e171600d3850a80d8a018b0d4f0062c28cc018b0d970062c005c018b00010062c3384018b000d0062c015c018b00590062c1fe4018b08990062c0574018b0a030062c307c018b0c110062c10fc018b00c50069c162c01a700d30079c043c01e700f30088c03a4022303910088c0864022300e301a9403ce021e00f382c5803ce069a00f381a8803ce1b2e00f383fc803ce1a9e00f3860f803ce19c200f38570803ce16ba00f381ab803ce06a600f381a7803ce072200f3828c803ce0f8200f385c5803ce0e6600f3818b803ce01e60111821e8044612aa011184ef804460ec6011180a08044602f20111808e8044611a2011180ba80446081e0111831f804461b9e02388087c353c021f0ce10087c0584021f00f90087c03a401e500f9810c803e600de020a8079c353c01e70b8b0079c1014122d00d382c58034e00b200d383fc8034e02b600d381038034e032a00d380fb8034e0ce600d380378034e192603568062c0d64018b035d0062c0eec018b04b50062c353c018b0a330062c365c018b00170062c0004018b0ce10062c0034018b00570062c1fe4018b08990062c0574018b0c110062c280c018b0c1f0062c20e4018b00c50069c034c01e700e90079c03cc01f30485007cc164c01f30351007cc038401f30087007cc2b2401f3009900f8403ce107200f381ac803ce06ba00f381dd803ce096a00f381a6803ce06a200f38070803ce072200f381a9803ce06ae00f38244803ce01c600f384b9803ce03e200f380f1803ce013209f88074c1ccc01d303170074c255401d309df0074c133401d30689045d4038e06ae00e382448038e16ca00e384e38038e01e20ac28070c01b401c300750070c0e2401c303650070c0d6c01c3049b0070c0f3c06bd00d386708034e1a9e00d380008034e001a00d3800b8034e146600d380628034e107200d386cb8034e00ae00d383fc8034e113200d380ae8034e182200d385018034e183e00d3806980386004e00e180b08038600da00e1803a8038604fa00e185c580386080a09168069c338401a700170069c016c01a703530069c20e401a70d4f0069c28cc01a70d970069c1fd401a700010069c003401a700570069c1fe401a708990069c057401a70a030069c307c01a70c110069c10fc01a70ae10069c0d3401a703910069c0d4401a707c10069c2e2c01a707330069c0c5c01a704050069c10f401a709df0069c0c8c01a707ef0069c05e401a7011d0069c058401a708d10069c2d7401a701750069c0e2401a7040f0069c030c01a700f30069c034401a704150069c124401a704f90069c2f0401a7090d0069c10a401a702ef0069c16440795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b81e7800ae0d46002b804c800ae0936002b858c800ae112e0364800bc2f8c002f0967000bc201c002f0811000bc27f4002f0921000bc05ac002f097d000bc3384002f0ae1000bc16c4002f04e3000bc2a3c002f0a0d000bc24c4002f0355000bc0d44002f034d000bc164c002f0589000bc162c002f002b001e400360002000d80ae800361a9e000d844c8003619c2000d80ad800361406000d860f800361822000d80068005e00b20017802b8005e010a0017800b803161a9a00c5807e8031601fe00c5808080316018a00cf86f38033e06aa00cf81a88033e0cea00cf82428033e146a00cf866e8033e171600cf807480ac2018b01010062c03fc018b00fd0062c0614018b08990062c280c018b) (ReplayFast.packedGroup 2 0x1784038005e1022001784fe8005e1286001781ab8005e1242001780b58005e12fa001780ae8005e19c2001780ad8005e1b720017867b8005e0f9a001785f18005e1076001784b38005e002e002b802c800ae0cea002b8339800ae11be002b81aa800ae0b26002b82c5800ae1262002b8573800ae0eba))))
def a12 : List (Nat × Nat) := [(6,0x3f81e00e40700350108061), (11,0x1fc0f007203541760b705402781220840400184062020), (105,0x1fc0ba05b00fc05e01f), (112,0xc6a0fe05d00fc05e01f), (113,0x31b83f81f20e005d02000fe06102f014007c020), (116,0x1f20e406a034016e0b005682a412208e), (121,0x3f81740b604f00fc05e01e), (124,0x7f02e815809e01f80bc05801e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85833a80216090a008583e08021612ae0085854881a3a010308070040c2044010309fd0040c250c010303570040c24840103016b0040c25f4010308050040c202401030ce10040c2b84010309310040c2884010303cf0040c126c010303650040c36c4010300f10040c0344010307910040c0204010b07cf0042c0214018b068f0062c0e4c018b095702424021606ca00858670802160fb2008585488021618de0085818a802161382008581a88021611ee03888040c250c010303570040c0d4c010308110040c201c0103047b0040c1174010307c10548400f61242003d81dd800f6096a003d8403800f61022003d84fe800f602d6003d84be800f61012003d8400800f619c2003d8570800f60b62003d8271800f6151e003d8334800f614d6003d8506800f61262003d850f800f606aa003d8240800f606a2003d8037800f6069a003d85a2800f601da003d8078800f6007a00818521802060b26008182a580206110a0a4a801ec0d44007b034d001ec01bc007b0909001ec1f5c007b015d001ec056c007b0483001ec29bc007b0039001ec1f04007b0a07001ec2a44007b0589001ec11fc007b0d35034d400ae1286002b81ab800ae06a6002b81a7800ae100e002b8408800ae13fa002b8490800ae02d6002b84be800ae100a002b8404800ae19c2002b8570800ae02ba002b86a7800ae02b6002b8546800ae0056003d802b800f6007a008182c580206069a00818339802060722008181a8802061486008184ab8020606aa0081828c802060d1e0081818b802060f8200818408802060e66008182e38020613be008182658020615ca008185bd8020602f20081808d8020601a200818207802060d16008180ba82342007b0921001ec05ac007b097d001ec2044007b0807001ec0204007b0931001ec00f4010b03cf0042c0d940935008180ad8020606aa008182408020606a20081833a80206069a00818521802060b12008182c980206153a0081804c81d72007b0075001ec20e4007b016b001ec24c4007b0db1001ec0264007b00f1001ec225c007b0415001ec207c007b041b001ec0bc4007b02f9024a400ae1022002b8403800ae1242002b80b5800ae19c2002b8570800ae0b62002b8271800ae151e002b8392800ae14d6002b8506800ae1262002b85e7800ae06aa002b8240800ae1a32002b81a8800ae0aa6002b81a6800ae01d6002b82c5800ae09f20588800bc250c002f0357000bc0d4c002f0807000bc2044002f09fd000bc2484002f016b000bc25f4002f0ce1000bc2b84002f015d000bc2264002f015b000bc1f2c002f00170015c053c005707d70015c1f5400570d790015c258400570a910015c1efc005707eb0015c208c0057002b001ec0164007b0057001ec19d4007b0673001ec11ec007b08df001ec1174007b0355001ec164c007b0c43001ec1d74007b0a21001ec0f3c007b00f1001ec126c007b079101b2400ae1242002b81dd800ae096a002b8403800ae1022002b84fe800ae02d6002b84be800ae19c2002b8570800ae02b6002b8271800ae141a002b8308800ae1262002b81aa800ae06a2002b82bb800ae08fe002b81a6800ae01ae002b82c9800ae14f6002b804081b6a002f0943000bc0d5c002f0353000bc0d3c002f0807000bc2044002f09fd000bc2484002f016b000bc25f4002f0809000bc2004002f0ce1000bc2b84002f00170015c290c0057002b001ec00f4010b00570042c0214018b058b0062c1464018b034d0062c0e44018b03510062c0e4c018b0a070062c0d54018b05170062c24c4018b0a210062c1d74018b03cf0062c03c4018b049b0062c1e4406c9008584908021602d6008584be802161022008584038021610120085840080216010a00c581b28031614ba00c5824d80316079e00c5849880316143e00c581aa8031606a200c5823f80316069a00c58242803160c9e00c582c980316140e00c5804c8031615a605888042c20e4010b08110042c201c010b08090042c2004010b016b0042c01d4010b00850062c0d54018b03510062c11fc018b034d0062c1214018b066f0062c164c018b0a070062c1054018b05890062c02640eb9008584a18021606ae008581a980216069e0085840880216100e008580b580216126200858573802161b620085864e80216013200858226802160e460b74801ec201c007b0811001ec27f4007b0921001ec05ac007b097d001ec3384007b05b1001ec138c007b0a8f001ec19a4007b0a0d001ec24c4007b0bcf001ec0d54007b0351001ec1b54007b047f001ec0d34007b066f001ec164c007b058b001ec1054007b03d5001ec0264007b090506a2400ae100e002b8408800ae1486002b80aa800ae0f96002b844d800ae1286002b81ab800ae06a6002b84fe800ae1242002b80b5800ae12fa002b8402800ae1012002b80ae800ae19c2002b8458800ae19ee002b818c800ae157a002b841d800ae0056003d802b800f6090a003d83b1800f606a2003d82c9800f60b16003d82c4800f606aa003d841c800f60eba003d8498800f60132003d81e7800f61592003d824d800f600ea03648015c201c005708110015c27f4005709210015c05ac0057097d0015c338400570ae10015c16c4005704e30015c2a3c00570a0d0015c24c400570bcf0015c0d54005703510015c0d34005705930015c162c005705890015c01d400570d6705694005e1286001781ab8005e06a6001784088005e100e001784048005e1002001786708005e15c2001780ae8005e1132001780ad8005e002e002b8636800ae0056003d802c800f600ae003d833a800f60ce6003d822e800f608f6003d81aa800f60b16003d8038800f6140e003d8498800f614420b888015c201c005708110015c27f4005709210015c05ac0057097d0015c33840057015b0015c16c4005704e30015c2a3c005706690015c2834005709310015c2f3c005703550015c0d44005706d50015c11fc0057034d0015c19bc005705930015c162c005704150015c24a4005700990015c24141a89) (ReplayFast.packedGroup 4 0x23000d0008c250c002303570008c0d4c002309210008c05ac0023097d0008c2044002308070008c338400230ae10008c00040023015d0008c353c002301450008c005c002301510008c2aac0023002b0008c00f4002300810008c0214002300590008c015c002307b70008c11ec002303510008c1f3c00230a430008c0d54002303890008c1794002305930008c24c400230a210008c20b4002308d50008c2304002300110062c0f3c018b04d90062c2a44018b01610062c052c018b049b0062c0e4c018b03650062c1d6c018b09cd0062c03bc018b00f50062c3514018b073f02a340216155600858015802160102008580a8802161242008581dd80216096a0085840880216100e008580b58021602ba008586708021609c60085853580216141a0085852c8021612620085802a8021606aa008582408021606a2008580378021605c20085824180216168a008585218021601de008582f280216105a00858460802161522008580a5802160e9a047e8040c2a340df9003d80a8800f61132003d83e5800f61402003d86e1800f60fd6003d8636800f60faa07be8015c250c005703570015c0d4c00570ce10015c0d34005703910015c0d44005700570015c0d54005704e304984005e001a001784028005e1012001780008005e02ba001786a78005e19c2001780ad8005e002e002b8015800f60fae003d801e8020600b20081802b802060102008581aa8021606a2))
def a13 : List (Nat × Nat) := [(8,0x3f81e00e40700210100061), (21,0x5d10780354158031), (64,0x17401aa0ba04f02440c2021)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34d0044c0d44011303890044c1cdc011309db0044c0214011309e30044c0c0c08d9008580548021601b203f0801ec3384007b0255001ec07fc007b0a9d00ea4005e001a0017844a8005e1162001784838005e09c6001786708005e1a9e0017844c8005e0002001780ae8005e1822001782d88005e14060017863d8005e00220017860f8005e1a5a0017804d8005e139e001781b08005e0c22001784678005e0a22001781838005e06b2001781ae8005e0776001783928005e096e001781af8005e06b6001781ab8005e06a6001781a78005e093e001784a28005e19d6001780738005e01320017849c8005e126a001784488005e101a001781b98005e08c20017800b800f61ba2003d84f6800f600e2003d85c8800f200e305930038c162c00e3077f0564400f6060e003d8271800f606be003d81ad800f606ae003d81a9800f6128a003d8675800f601ce003d81ac800f606ba003d82d8800f6069a003d81c7800f606a2003d816e800f60712003d839b800f60e86003d84ed800f60926003d84f1800f601b20678800bc3384002f027b000bc084c002f0a9d00f0400461a9e0011844c800460002001180ae8004614060011860f8004618220011821f80046001a0011863d8004619c2001180ad80046113600118520800461656001183ef80046087a0011800b8004600ae00118008800f6007a007181aa801c606a20071833a801c608fe007181a6801c6090a007183e7801c60efa007182c9801c60b1600718337801c6062e007184ab801c605ae0071841c801c6106e0071820a801c608b6007180af801c600be00718466801c600ba007180a980f7a007b0011001ec0004007b0ce1001ec005c007b0057001ec0034007b0a41001ec1f7c007b0d4f001ec2264007b015d001ec3044007b089b001ec2cac007b07e1001ec1f2c007b0a03001ec31ec007b0c1f001ec060c007b003d0038c05a400e308770038c01c4010b00850044c0434011305210044c0fbc011301170466402160ff2008586708021600fa008581e7802160afa0085824d8021614e6008581b38021616ce0085806f80216010a008985af802261a52008981c88022606ae03528042c09c4010b05a300d4401f6090a007d81af801f611e2007d81ad801f606ae007d81a9801f60726007d81c8801f60b26007d82c4801f60b16007d8162801f61072007d841b8173200e300590038c1fe400e300190038c0d5c00e3035b0038c25cc00e309110038c0d7c00e303cf0038c22f400e3049b0038c29cc00e303670038c2d9c00e303070038c34a400e300ab0038c269c00e302df00d0400f60022003d800b800f6001a003d8520800f60fbe003d83f0800f60f96003d86a7800f61406003d863d800f61132003d8000800f602ba003d8608800f6183e003d844a800f61122003d80c1800f619c2003d8406800f602ca003d8592800f612aa003d80a1800f61ade003d82ec800f610a2003d8410800f602ce003d801e801c606ae0071800c801c6171e00718340801c60232007181958134a007b07f9001ec0d6c007b0911001ec0d7c007b03cf001ec126c007b0a73001ec2d9c007b0089001ec02dc007b00a3020f4006600b200198241800660ff2001980ad800660ce6001981c9800660b16001980388006610720019841b8009a0023000d0008c2904002307df0008c353c002308990008c00040023015d0008c30440023089b0008c2cac0023043d0008c280c00230c1f0008c10fc00230ce10008c056c002303190008c004400330957000cc361c003308bb000cc35d412a9001780068005e1482001783ef8005e1a9e001785018005e18f60017844c8005e0002001780ae8005e18220017860f8005e19c2001782d88005e1a5a0017800b8006606aa001981a880066069a001982c9800660b12001982c580066058a0019841c800660032003d823f800f60b9a003d82d4800f60042003d804c800f60e2e003d8591800f6052e003d840d80a8200330d4f000cc226400330001000cc057400330c11000cc00340033089b000cc2cac003307e1000cc280c00330ce1000cc056c003308b1000cc1fd400330011000cc0a9c00330c27000cc22ec00330d7504aa4005e09c6001781af8005e06b6001781ab8005e06a6001781a78005e001a001786a78005e14060017863d8005e0b62001786968005e1482001783ef8005e1132001780008005e02ba001786088005e1136001785958005e0fc20017860f8005e19c2001781ac8005e128a001786758005e139e0017849a8005e06ba0017804a8005e0132001780518005e01be001781b08005e0776001783928005e093e001782888005e0c220017825b8005e002e0019800c800f602d2003d801e801f611e2007d86cd801f613da007d803e8021603d2008586b9806ca00fb007d0042c0d64010b035d0042c19a4010b04e30042c0d7c010b035b0042c0d5c010b03530042c0d3c010b0d2f0042c0b64010b0a110042c1464010b05bd043f40066139e001984a28006606b2001983f0800660f96001985018006618f60019844c80066183e0019844a800661122001984068006606e60019800c80216164a0085804480216159a008580a1802160bb200858428802161042008580b380216083e008580bc80216016a008581b780216133a0085808c80216063a079a801ec138c007b09cf001ec0d84007b0611001ec1444007b0945001ec33ac007b00df001ec05a4007b0877001ec23c4007b0d5b001ec115403fd001985018006618f60019844c8006618220019860f80066112a0019840680066164a001986b782b32002f0d4f000bc2264002f0001000bc0574002f0c11000bc0034002f089b000bc2cac002f0a03000bc3384002f015b000bc0044002f0d87000bc22ec002f0abd000bc35d415c9001183fa800461162001183f0800460f960011844a800461406001184488004619c2001180ad800460032001186098004610360c268006c0034002309210008c0044002f0dc1000bc19a4002f0783000bc2c840f01) (ReplayFast.packedGroup 3 0x3d81a8800f60b16003d81c4800f61072003d80368009a002f000d000bc2254002f08b1000bc241c002f0001000bc0574002f08cf000bc1f9c002f0011000bc353c002f0a03000bc31ec002f0899000bc3044002f0c1f000bc2244002f0ce1000bc16c4002f04e3000bc34b4002f035f000bc026c002f035b000bc0d64002f0ab9000bc2514002f0ceb000bc273c002f0935000bc24e4002f0357000bc0d74002f0099000bc0294002f00df000bc039c002f0361000bc0d4c002f03bb000bc1c94002f049f000bc1444002f0611000bc0d3c002f04b7000bc005c007b0169001ec29fc007b08f1001ec2084007b0455001ec1c04007b0163001ec00f400e30d9b0038c27b400e300710044c200c0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9730044c265c011309110044c0d7c011308bd0044c0f3c011304d50044c135c0113049b0044c27b4011305850044c2ffc011303670044c2d9c01130cd30044c02ac011300a50044c037c011300e70044c2e1c0355003d81ab800f606a6003d81c8800f6007a0089841b8162a00e303170038c0ecc0d25003d81ab800f606a6003d8242800f60722) (ReplayFast.packedGroup 1 0x44c05a4011307f90044c353c01130ce10044c366c011308410044c01c40113003d0044c123c0113035b0044c253c0113))))
def a14 : List (Nat × Nat) := [(6,0x1fc0f00720380108061), (8,0xf007203801a80bb04202000c2020), (11,0x1e00e4070035016e08404001c00c2020), (12,0x1974c6c0f807002d815009e04e026010007103080c405e020), (30,0x1978cba0f807002e815809e04e026010006102800bc058020), (56,0x66831c1780b805802b4152091), (62,0x358197416c0ac04f027013006102600bc058020), (66,0x5e010007903381600ae049), (68,0x32e84041fe0fc07c03c01c80e006a033418e0be05d02e01600a904f02701300800388184058020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed0032c089c00cb02c502e64007619c2001d82718007606be001d81ad80076001a001d86a7800761406001d863d800760002001d844c8007602ba001d860f800761822001d800b800760022001d80c2800761482001d85178007619ba001d80b48007611e2001d834780076012e001d803e800760092001d800c800761a2e001d849a8007606ae001d81a980076069e001d81ac8007606ba001d82d880076093e001d81dd800760e4a001d825b800761b36001d84f6800760702001d83e7800761272001d81ba80076112a001d8448800761572001d81c5800761a5a001d81ca80076128a001d833480076096a001d821f80076059e001d817080076003a0065828c801960b7a006580e2801961ae60065816b8019600fe006581c380196109600658032801c602fa0071803c801c6011e00718319801c60cce007184ed801c6012a04348032c0d0400cb03430032c21dc00cb05b10032c338400cb015b0032c155c00cb0d390032c0e5c00cb039f0032c0d2400cb039d0032c0e6c00cb03470032c0e6400cb03450032c13a400cb038d0032c2e0c00cb001b01bc40076059e001d827180076126a001d8670800761572001d869780076009e001d8033800761392001d8032800760066001d800a80076003a0071830580f12003304e3000cc0d7c0033035b000cc0d5c00330cdd000cc24e400330935000cc16c400330d2d000cc0d640033035d000cc338400330289000cc07a400330221000cc06cc00330071000cc0e4c003302c5000cc00540033006d000cc01fc00330023000cc019c0033034d000cc13c4003303d1000cc1984003304e705624005e02a2001785558005e0b6a001786cd8005e091e0017802a8123200230d4f0008c2264002300010008c057400230a030008c307c00230c110008c10fc0023000d0008c31ec00230ce10008c056c00230011000bc005c0033068f000cc337400330089000cc1fe400330059000cc015c003300b5000cc203400330165000cc2c94003303eb000cc255400330143000cc0314003300cf000cc1234003300d9000cc0d6c00330973000cc265c00330911000cc0d7c003308bd000cc0f3c003304d5000cc135c0033049b000cc27b4003300df000cc1224003301a3000cc0744003300190073c13dc193d00df81ad8037e06be00df84b98037e117a00df83fc8037e01be00e782de8039e0a2e00e78171812b201bf035b006fc0d7c01bf03cf006fc126c01bf0973006fc22f401bf07f9006fc274401bf0099006fc34ac01bf076b01b3403660cea00d981ab80366071200d98339803660b2600d982c4803661672058a8067c0924019f024d0067c07d4019f01cf0067c20e4019f08370067c01b4019f008b032140316101a00c5844a80316112200c583e7803161aea00c583e08031612d200c5818b8031612ae00c584eb80316171e00c5809680316087a00c58410803160d0200c58196828f2016b068f005ac2264016b0a03005ac307c016b0c11005ac10fc016b0c7b005ac2254016b0891005ac05a4016b0877005ac02d4018b00c50067c3744019f010d0067c025c019f03ef0067c028c019f02330067c2084019f09a50067c155c019f03290067c21b4019f08310067c1f7c019f0cd10067c110c07f500c5866e8031600fa00b7805b80316106e00c5845e80316101e020c805bc02dc018b01ab0062c082c018b01db0062c09dc018b02d70062c01fc018b00070062c0b14094d00b78247802de016e00c58106803160a3200c582de803160a2e00c58407803160b8a00c5826881252016f006b005bc20e4016f0d33005bc064c016f01dd005bc2214016f009902d4402d610ee00b580b4802d60d1e00b58501802d618f600b5844c802d6182200b5860f802d6016a00b7804b802de049200b780fa802de039e00b780d0802de049600b7841c802de106e00b78036802de002a00b7803f80cda016b0cdd005ac01f4016b01d9005ac0824016b026f005ac20e4016b006d06994025e1132009785018025e183e009786088025e087e009785de8025e12ae009782fc810f201130cdd0044c0d640113035d0044c3384011305b10044c138c01130d2d0044c0d7c011309390044c25140113035b0044c33ac011300990044c01c401130d170044c2a840113034d0044c0d44011303890044c0224012f083906974022609c6008981af8022606b6008981ab8022606a6008981a780226128a0089867580226012e008982d8802260a32008982de80226038a0089830c8022609a209da8038c338400e302890038c07a400e30a9d01104005e001a0017844a8005e1a9e001785018005e1122001780008005e02ba0017844c8005e028a001786708005e02b6001784588005e0fea001783f38005e145e0017800b801c600b20071802b801c60112007181aa801c606a20071833a801c618b600718242801c6014a00718420801c614fe0071803882082011300010044c3384011300170044c01640113000d0044c2254011308b10044c241c011307e70044c004401130d4f0044c280c01130c7b0044c22640113015d0044c304401130c1f0044c056c01130089005ac2034016b0165005ac0294016b048d005ac02a4016b035b005ac25cc016b0911005ac0d7c016b08bd005ac0f3c016b04d7005ac126c016b0585005ac2ffc016b0367005ac172c016b0cd300e8402a602b600a9833a802a60ff200a981ab802a6071200a98339802a60b1600a9841c802a6106e00a980368009a014b080d0052c2264014b0c110052c2254014b0a030052c2244014b0b910052c22ec014b0d7504aa4022600020089867080226002e0089802b8022600b20089800680226112a0089845880226120e008980ae80226119e00898517802260fce008983fa802260022008986a78022614060089863d8022611320089860880226183e008984488022610ee0089853f8022610420089804480296014600a584aa80296021a00a5812280296048600a580f98029608fa00a5811e8029600da0b628051c0c3407a5) (ReplayFast.packedGroup 3 0x19844c800660002001980ae8006614060019860f80066001a001986708006618220019863d80066002e0019800880066030a0019852080066145e0019866e800660d1e0019821f8006602b60019800c8007615ca001d845d8031200330ce1000cc353c00330899000cc00040033015d000cc280c00330c1f000cc003400330c11000cc31ec00330017000cc004400330185000cc290400330a2f000cc3374003304e3000cc24d40033035f000cc0d6c00330357000cc0d4c0033034f000cc0d640033035d000cc16c40033049f000cc0eec00330725000cc12dc00330d9b000cc27b400330d2d000cc1a3c00330169000cc025c003308f1000cc01f400330049000cc0064003b001d0032c06dc00cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49860880126145e0049866e801260d1e0049821f80126112a004984488012602d20049843b8012600fa004986e880126161a004980518012604660049841080126134a004982ab801260652004984368012610620049866880126088603fa800ec138c003b035f000ec0d6c003b0483000ec07fc003b01d5000ec321c034900198271800661a9e) (ReplayFast.packedGroup 0 0x12611320049850180126183e004985208012618f6))))
def a15 : List (Nat × Nat) := [(8,0x7803901c00d404202000c2020), (11,0x1c80d404f027013009103080c405e021), (12,0x7803901c00d405482100e0061), (14,0xf005d02d815009e04e02600e0028), (36,0x1ac02000ff07203801a80cd05802a012208403080bc058020), (75,0x1fe0e406a03341640b005682a4122084), (81,0x1900c70540260112084), (82,0x3fc1c80e006a033016e0b005702a4122084), (84,0x1978cba0f807002e815009e04e026010007103080c405e020), (91,0x1ac41c00c805d02b013c09c04c02000c205001b80bc058020), (98,0x7f83901c00d406803301640b005702a41380940470234110084), (108,0xcbc0ba05702a013c09c04c01c406e031)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc29000cc0d3400330287000cc2dbc003308e9000cc1b94003305bb000cc013c0a0d001182608004602d2001184788004606b2001181ae800460c0600118343800460776001181c28004619c20011849a8004614320011802b8004615ba001184fb8004601920011800880066182e001985ea8006608160019801f8341200230ce10008c015c002308950008c22c4002307e70008c28bc002308cf0008c241c002307750008c314c10e1000d86a7800361406000d863d800360002000d86708003602b6000d82d8800360c12000d867180036070a000d80a4800360776000d81ae8003606b2000d80058003618ca000d8006800461892001181308004600aa02828006c1f7c001b02350006c338c001b06090006c2264001b0ce10006c056c001b01550006c1f44001b0c410006c31840505000b85178002e14820cdc8000c353c00030ce10000c00040017015d0005c0034001701830005c002c002309430008c0d5c002303530008c00440033082d000cc20ec00330ad7000cc2f240033002b000cc3004003307cf000cc208c00330593000cc0064005300590014c015c08f5001984908006607760019825a80066100e001984088006613fa001980b58006619c2001982d8800660cd20019852c800660c2200198473800661af60019802a800660c72025e8008c250c002303570008c0d4c002308110008c201c002303270008c0574002308990008c33840023015b0008c004400330059000cc015c003300190014c1f5c005307e50014c02fc00530a250014c1fcc00530cad0014c162400530029001cc11ec00730c43001cc2edc00730aab066c400a60b12002983f2800a60fae002983f9800a61af200298521800a6185e00298222800a60bca00298242800a606220029866c800a606a20029857280d5200330ce1000cc015c00330059000cc250c00330357000cc0d4c00330805000cc204400330807000cc200400330183000cc056c003300190014c31a4005306750014c0e3c0053047b0014c0d54005306fd0014c2edc005309310014c0f3c0053049b0014c0d9c005301010014c2d8400530a6500544006619c20019802b800661286001981ab8006606a6001981a7800661022001984038006602ba001983e7800661486001982da800660032002983e5800a60fc20029853b800a61792002984f4800a6005200398451800e6185600398015800e6090a003982c4800e619b2003981a8800e612620354800cc201c00330811000cc290c00330ce1000cc015c00330805000cc202c0033015d000cc006c003308cf000cc260400330019001cc0d5400730351001cc121400730c2b06174006e100a001b84048006e1286001b83478006e12ae001b80158006e090a001b82c48006e0b16001b86438164a00330931000cc0f3c0033049b000cc250c00330357000cc0d4c0033034f000cc201c00330811000cc290c003305b5000cc27f400330805000cc202c00330ce1000cc233c00330981000cc1b840033003d000cc30ac185d00118403800461022001184fe800461242001180b5800460306001180ae8004619c2001182d88004609c6001183348004611ce001184988004606aa001181a880046069a001182c4800460022001983eb800660fca0019805f80066144a001983f9800660296001985078006605d20019804680066002e001985db8006615760019852c8006600aa0482800bc1624002f05e5000bc164c002f02c502b74004609c6001184988004606aa001181a880046069a001182c48004612420011833480046151e00118403800461022001184fe80046100a00118405800461002001180b58004602ba00118670800460dfa001180088005e09060017802a8005e14b2001783e08005e176e001786bf8005e1b0205928008c0d54002303510008c0d34002304e30008c287c002305b10008c239c002306690008c0eec002304b50008c27f4002301830008c290c002305930008c0044002f0d7d05324004606aa001181a880046069a001182c4800460b2600118162800460b160011837e8004619ba0011824080046119e001184c080046002a00118288800461a7207588005c0034001700010005c057400170d4f0005c226400170ce10005c056c00170a030005c307c00170c110005c31ec001700170005c0044001701850005c28bc00170a410005c1a3c00170cdd0005c002c00330059000cc015c003300ff000cc040400330079000cc126c003303cf000cc0d7c0033035b000cc0d5c00330019000dc03640037039302414006611320019850180066183e0019860880066087e001980ad800660032001b85728006e117600c4800cc280c00330c7b000cc226400330c11000cc307c00330169000cc025c00f9000b86a78002e1132000b80008002e02ba000b85018002e183e000b80068002e19c2000b86088002e18f6000b800b8002e0022000b80c28002e1482000b85178002e19ba000b81ac8002e06ba000b81dd8002e0b62000b82718002e0e4a000b86968002e093e000b81af8002e126a000b84a28002e096e000b81ad8002e06ae000b81a98002e069e000b800c8002e003a000b802a8002e0072000b80248002e101a000b81b98002e164a000b81f58002e12aa000b84f68002e0286000b80328002e1a2e000b80058006e044e001b828c8006e0b7a001b83068006e038a001b81098006e0ea6001b81718006e0212001b84ed8006e095e001b81b68006e0036006d8434801b6008a04648005c0b54001704e30005c0d7c0017035b0005c24d400170ce10005c2ae400170d2f0005c008c0017004f0005c017c001709c90005c002c00db01b70036c0e2400db01ed0036c1c4400db02c50036c0b4c095d000b82718002e06be000b81ad8002e06ae000b81a98002e069e000b86708002e059e000b80228002e00ba000b8005801b6000e006d82ef80f1200cb0cdd0032c138c00cb09350032c338400cb02890032c07a400cb02210032c06cc00cb0c890032c0b8c00cb008b0032c01b40ca5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298143800a60dca00298564800a6009e0600800cc058400330359000cc0d74003303bb000cc0e1400330509000cc0f5c00330603000cc130400330935000cc286400330937000cc015c00330caf000cc0d7c0033035b000cc0d5c00330353000cc0d3c003306f1000cc0b7c003300190014c1664005301c30014c16f4005305830014c08940053021f0014c274c0053034b0014c23ac0053004b0014c17a4086d001981ac8006606ba001981dd80066070a001981eb800660de2001980b08006609820019849c80066126e0019849a8006600ae00198551800660032002980f5800a603ce00298604800a601960c0e800cc0b7c003304c1000cc0d7c0033035b000cc0b1400330c87000cc17340033) (ReplayFast.packedGroup 2 0x1cc0d640073035d001cc180c00730687001cc0eec00730385001cc2a8c00730029001cc07ac007301e7001cc00fc16d900298551800a606b2002981ae800a60c0600298343800a60776002981c2800a609820029849b800a6126a002981af800a606b600298162800a6190e002982e6800a6069a))))
def a16 : List (Nat × Nat) := [(0,0xf00720380108061), (5,0x32e04001fe0e406a0278138098), (6,0x7f83c01c80e006a0270108070), (8,0x65d07f83c01c80e006a03341740b80580278138080038818005a019), (11,0xba009c04c02000c205e02e014007801a), (12,0x32e83e01c00bf05d02d813c09c04c01c40dc06002480bc05a020), (13,0x1e00d505d02d815209e04e026006202c), (20,0x32e83801740b604e01b80c004901f00c005e02000f807403200e), (28,0x65d07002e816c09c03e81b80c004901f00c005e02d010007c03200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb001ec33bc007b0cbb0493400e60fc60039841381dda00530d4f0014c1f0c0053015d0014c05a4005304c10014c0d7c0053035b0014c0d5c00530ce10014c2b740053015b0014c0d64005308f10014c0d7400530029001cc32bc00730c23001cc1fac00730cbb001cc166400730597001cc176c00730775001cc02bc00730161001cc1f84007307e7001cc1abc00730051017a400a606b2002981ae800a60776002981c2800a60936002981eb800a61a9e002983e1800a602ba00298670800a615ba00298024800a6145e00298520800a6183a0029801e800a604f200298108800a6167202728001c21dc000701690001c003400070d4f0001c280c00070c7b0001c3384000700010001c2b74000708990001c056c00070c1f0001c32bc000700390001c000c005303550014c002c005303510014c1fa4005307df0014c317c0053034d0014c1ea4005305ed0014c1b9400530c4d047a4000e10ee000386a78000e1132000385018000e183e0003801c8000e0002000386578000e02d2000380068000e19c20003856e8000e0982000381ac8000e11e2000381ae8000e0776000381c28000e07ae0003824d8000e0092000385208000e0002000386708000e15ba000380068000e1a9e0003844c8000e14060003860f8000e195e0003843b8000e0072000380b48000e0982000384788000e06b2000381ae8000e0776000381c28000e07ae0003824d8000e0092000385178000e0c06000383438000e12760003849b8000e126a000380088000e18f60003801e8000e182e000383478000e0052000386028000e0096000380648000e00ee000380018019602fa0065803c801960a5a006583f880196015e0065841f8019603fa006580e980196049e00658012811ba000703590001c0d74000703bb0001c0e14000703d70001c05a4000704c10001c23c40007093b0001c226400070a030001c307c00070caf0001c21dc000705570001c1bc4000702330001c020c000700ab0001c058c000700a30001c10bc00070b0d0001c000c04810029860b800a609820029849a800a61432002981af800a606b6002981ab800a606a6002981a7800a60b32002983b2800a6004a00288024c060c009307df0024c283c00930c4d0378400f619c2003d8260800f6126a003d850c800f615ba003d80ac800f6007a0049851780126183a0049860b8012617ae004982cc80126004a0028801ec3384007b0add001ec0614007b07e9001ec1f7c007b0bad001ec314c04c900398000800e6195e00398008800e6001a003986a7800e614060039863d800e60982003981af800e606b6003981ab800e619c2003980ad800e600b200398339800e60cea003982cb800e604b2003980fe800e603a60039837d800e606aa0039862f800e6107200398551800e6058a00398517800e60b9a024e8008c353c00230a030008c31ec002300010008c226400230ce10008c056c002307d10008c307c00230caf0008c10fc00230011001cc2034007300a5001cc22ec00730955001cc03140073003d001cc35d40073031d001cc1a3c007300390024c246c0093089b0024c2904009307e10024c2cac009301850616400f61a9e003d8501800f61132003d8008800f61176003d84aa800f60286003d8670800f602b6003d83e8800f6014a003d8406800f60002003d860f800f6195e003d8006800f618f6003d844a800f60982003d81af800f606b6003d81ab800f606a6003d81a7800f619ba003d81aa800f60016003d844d800f61656003d86b7800f6018e003d81a8800f6030a003d862f800f60bda003d83d4800f6069a003d82cc800f60eca003d8183800f60dca003d8162800f605d2003d83c58121a00730d4f001cc0044007308bb001cc33840073015b001cc1f44007300a5001cc203400730899001cc280c00730c1f001cc10fc00730001001cc32bc007307cf001cc003400730c7b001cc225400730891001cc060c007304c1001cc0d640073035d001cc0eec00730385001cc126c00730ae5001cc35d4007300c5001cc1f0400730317001cc2e3c00730d43001cc1a3c0073091b001cc19ec007307e1001cc30d414e500118008800e6001a003986a7800e614060039863d800e600020039800c800e6145e00398520800e6113200398501800e60fa20039860f800e6195e0039863d800e60d1e0039804b800e604220039813c800e604e60039859c8077a003307d1000cc33840033015b000cc317c00330c3102cc400460002001186a780046113200118501800460fa20011860f80046195e001186cd8004602a2001183e780046001a0011863d800460982001181af8004606b6001181ab8004606a6001181a78004619c20011856e8004602b6001180ac8004600ae001180088006606aa001980058006606a2001980c2800660fd2001983ef8006618be00198420800660bda001983d4800660b32001983b28006618620c548008c003400230ce10008c015c002300010008c353c002308990008c280c002307d10008c307c00230caf0008c0d640023035d0008c0eec002303850008c0f5c00230011000cc226c00330a41000cc2cac00330185000cc1f7c00330c530378400461a9e0011844c800461406001183e880046183e0011821f800460002001182608004619c2001180ad8004600220019805280066117600198572800660d1e00c48008c0004002303590008c0d74002303bb0008c0e140023049b0008c1424002306030008c338400230d4f0008c280c00230c7b0008c1304002309350008c2864002309370008c0034002300570008c2264002307d10008c307c00230caf0008c366c002301510008c1f3c0023035f0008c0d6c002303570008c0d4c0023034f0008c2b74002301690008c23c400230011000cc061400330d1d000cc28bc00330161000cc1a3c00330019001cc05f400730079001cc00e4007b0599001ec070c007b05bd001ec160c007b0225001ec087c007b09d3001ec0d2c007b08eb001ec0b5c007b004b001ec17a4086d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x62e801cc060c007304c1001cc0d7c0073035b001cc0d5c00730353001cc0d3c00730ce1001cc2b740073015b001cc0614007307df001cc317c00730a0f001cc1ea400730c4503b2400a60002002986a7800a60006002986ac800a6195e00298008800a6001a00298501800a618f600298260800a606be002981ad800a619c2002980ad800a60b2e002980fe800a603a600298241800a618be00298517800a614820c868001c00440007000d0001c353c00070a030001c31ec00070ce10001c000400070add0001c05140007015b0001c05a4000700030014c05740053082b0014c00a400730355001cc0d440073034d001cc120c007307bd001cc162c007302cd001cc20e400730039001ec28bc007b) (ReplayFast.packedGroup 2 0xcb03590032c0d7400cb04c10032c24e400cb0aa30032c192c00cb01e70032c0a1c00cb00150032c16cc00cb002304fc400f606b2003d81ae800f60776003d81c2800f60a12003d8301800f60982003d849b800f6126a003d802c800f602b2003d805d800f60ec2003d860e800f600a6))))
def a17 : List (Nat × Nat) := [(1,0x7f83c01c80e006a0334138084), (8,0x7f83c01c80e006a02a4138084), (12,0x2020f0070033415209e04882100e2060), (20,0x7f83c01c80e006a0270108028), (28,0x3b584041fe0f00700270108071030014009a029), (30,0x19741c00ba05b02a0138071037018009a03e01780b405200e), (36,0x1dace8210107f83800e206e0300124060019), (50,0x32e83801740b604e01b80c004d01f00c005e029010007c03200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84148003613aa000d803a800360a9a000d80278003601da000d850d800360836000d820e80036001e000d80bf8003602f6000d820c8003605f2000d84ac8003601ba000d806a8003614e2000d8259822da000b00010002c16c4000b03850002c0eec000b035d0002c0d64000b03550002c0d44000b00030002c0aac000b091f0002c2454000b0ce10002c1824000b091d0002c2424000b0ce30002c0524000b0add0002c353c000b01450002c056c000b01ef0002c0b14000b00050006c0984001b02db0006c0034002302830008c1edc00230c330008c3124002302350008c01d400230a1b0008c008c002300210008c013c002307570008c173c002307130008c0114002302d30008c0a3c00230db703884003604c2000d80f7800360b62000d81c2800360776000d81ae8003606b2000d8304800360982000d81af8003606b6000d86708003615ba000d802a80036001a00118519800461982001185f382f72001b0ce10006c0154001b01ef0006c16c4001b03850006c0eec001b035d0006c0d64001b03550006c0d44001b034d0006c247c001b09150006c1824001b091d0006c2424001b0ce30006c0524001b02350006c1bec001b00750006c1e141435000580008001619c6000580f780016058a000582d880016070a000581dd8001606ba000581ac8001606aa000581a880016069a000580018001605560005848f80016122a00058670800160c120005848e800161212000584698001608f20005830b800160566000586a7800161406000586cd80016146a000580a880016046a0005803a800161436000580118001600420005802f80016001a0005800280046052a0011847a80046020a0011835d80046051e001186db80046051a00118003800460a46001180b7800461582001181bf8004601b60011801a8157a000b05b10002c0e14000b06090002c338c000b0ce10002c0eec000b091d0002c2424000b091f0002c2454000b00750002c286c000b00670002c008c000b07d10002c0b14000b08990002c1734000b028d0002c36dc000b028f0002c0054000b03d90002c1cfc000b01430002c2adc000b03ef0002c219c000b01410002c040c000b033d0002c0014002300370231400360002000d82d880036070a000d8304800361a9e000d850180036146a000d811a8003619c6000d86cd8003602a2000d8670800360776000d848e800361212000d8001800360556000d848f80036122a000d803a800361436000d8075800360046000d83e8800360f9e000d80f780036058a000d81ae8003606b2000d81aa8003606a2000d81a6800360ece000d83638003615ba000d80ad80036030a000d8624800361862000d820d80036083a000d814180036101a000d814f8003602fe000d80bd800360d76000d829480036149e0a708001c353c00070a030001c0004000708990001c33840007015b0001c2244000708950001c31ec000700030006c20ec001b0c110006c3354001b0d9b0006c3744001b015d0006c32bc001b000d0008c00e4002303550008c0d440023034d0008c120c0023058b0008c0b6c00230011001ec28bc007b0a41001ec33bc007b0aed001ec19bc08fd001186708004602b60011862f80046002206e2801cc003400730d4f001cc226400730003001cc30440073015d001cc20ec00730dd1001cc366c00730891001cc225400730cd5001cc280c00730c7b001cc338400730001001cc2b74007304c1001cc0d6400730935001cc0d7400730a19001cc0eec00730385001cc126c00730011001cc28bc00730a41001cc305c00730029001cc203400730373001cc059400730b25001cc255400730143001cc041c00730039001ec00f4009702110025c169c009702730025c228400970d1d0691400f606b2003d81ae800f60776003d81c2800f60a12003d8301800f60982003d849b800f6126a003d83b0800f60c6a003d8029800f61a0a0dac801cc0d640073035d001cc180c00730687001cc0eec00730385001cc130400730937001cc24d400730597001cc0904007304a3001cc014c1b590029841d800a6105a0029844c800a610ee00298085800a612ee002981e9800a6014600298185800a6104200298436800a6075e088c8008c060c002308990008c33840023015b0008c1f7c00230c5f0008c283c002307a90008c165c00230c4f02ed400361a9e000d844c800360006000d86088003602ba000d841d800361ba2000d86cd800361406000d863d8003619c2000d80008003615ba000d80ad800360b62000d830480036046a000d8130800360506000d81c28003618c6000d841c80036059a000d81dd80036145e000d852080036051a000d860b80036051e000d84b18249a00070d4f0001c280c00070c7b0001c0004000704c10001c0d7c0007035b0001c338400070add0001c05140007000d0001c0044000700030014c35640053080d0014c32bc005301650014c00a400730065001cc0d6400730935001cc24ec007308f1001cc012c0073035d001cc2864007307c3001cc0eec00730385001cc126c00730039001ec28bc007b0a41001ec305c007b0c1d001ec00f400db07bd0036c321c042100658014801961a9e00658001801961ab2006580068019614060065863d801960002006586708019602b6006581aa801960016006581a88019618be006581a6801960dc60065837280196090e006583e4800e20097000d0025c3384009700290025c0164009700030025c2034009701650025c000400970d4f0025c356400970caf0025c004400970a030025c31ec009704c10025c0d7c0097035b0025c0d5c00970add0025c22640097015b0025c0d64009709350025c24dc0097093b0025c23c40097035d0025c2864009703bb0025c180c009703850025c1a1c0097049b0025c00e400970a2f0025c290400970c170025c2c94009703eb0025c0544009700650025c1664009701c30025c162c009702250025c087c009704b10025c13140097004d0025c012c00db00510036c14ac0d61) (ReplayFast.packedGroup 3 0xf81ac8003e06aa000f848f8003e122a000f86708003e0c12000f848e8003e1212000f856e8003e02b6000f811a8003e00ea000f82a68003e009e000f80288003e00a6000f80308003e1436000f8007800460832001180088007e1b6e001f81468007e0a9e001f82988007e0a72001f802e8007e05a6070e8008c052c002302350008c20ec0023082d0008c16c4002303850008c0eec0023035d0008c0d64002303550008c0d440023034d0008c2474002309950008c338400230add0008c0a3c00230d570008c35ac0023001f0008c050c0023029f0008c0ddc0023012701e1400360776000d81ae8003606b2000d81aa8003606a2000d81a680036123e000d848a80036123a000d848480036030a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3850002c0eec000b035d0002c2474000b03590002c2424000b03550002c0d44000b034d0002c0014001b014d0006c20ec001b0c110006c366c001b0dd10006c316c001b015d0006c1ef4001b02cd0006c0034001f000f0008c28cc00230cc10008c2f9c00230d6b04934003e059a000f86718003e05b6000f82d88003e070a000f81dd8003e06ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30002c0004000b04c10002c0d7c000b035b0002c3384000b0add0002c1d9c000b0d4f0002c2264000b01450002c16c4000b06090002c0aac000b06c70002c338c000b) (ReplayFast.packedGroup 0 0xb))))))
def a18 : List (Nat × Nat) := [(1,0x1fe0f007203801a8084), (2,0x1e00e40700350108070), (20,0x3b81bc0d006682e815009e04e8260122084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bd000cc0044003301c3000cc0064003f07cb000fc1fbc003f0161000fc2784003f0bf9000fc31f4003f032f000fc3314003f080d000fc231c003f0139033f4006619c2001980008006615ba001986a7800661b36001980a880066000a0019802b800660006001981ac8006606ba001981dd80066070a001981eb800660d7a001980088006609360019826080066126a001983e8800660f9e00198501800661132001981128006600de001984578006611d6001984f08006617f20019864f8006606da0019841780066065e00198662800660d2a001980be80066101a00198463800660cfe00198533800661bca0a388008c1304002309350008c2424002303590008c0d74002309390008c24dc00230c3f0008c01d40023004f056340026113200098501800260fa20009860f80026195e000986cd8002602a2000982608002606be000981ad8002606ae000981a980026069e000980088002606b20009849a800260012001981ae800661432001982c6800660eca001982cc800660bb6001981dd800660dca001981a6800660032001f86db8007e018e001f81c98007e0f52001f86518268a00330385000cc126c003307d1000cc307c00330caf000cc366c00330151000cc13040033035f000cc0d6c00330d05000cc321c00330b8b000cc32dc17850011844c800461406001183e880046183e0011821f800461b36001180a8800460f9e001181aa8004606a2001181a680046090a001182c580046062e0011848b8004610720011864a8004602c200118008800661b6e0019822d80066018e0019823f80066119a001980038006605ae001982d48006607be0019822c8006600be001980a9800660cf60019802e80066087a001980af8255a002307c10008c0d54002303510008c0d340023058b0008c162400230d9b0008c0544002307d10008c307c00230cdd0008c1204002307330008c2e2c002300e90008c0b8c002304f90008c132c0023043d0008c019c002301570008c255c0023015f035240026113200098501800260fa20009860f80026195e000982608002606b20009849a800261272000981ae800261212000981dd80026070a000981eb8002609360009835e8002611da00098008800260032000980e18002604220009848b800260012001f86db8007e018e001f86638007e043e001f86518007e0de2001f80ba8007e05ae001f861b8007e01ae065a8004c0c5c001304c10004c24e4001303590004c0d74001303bb0004c0e14001303d70004c1af4001308ed0004c126c001309350004c226400130a030004c1f4400130c1f0004c32bc00130d9b0004c05440013015b0004c0894001304070004c1ccc00130b8b0004c03a4001307350004c2b94001303ef0004c0d8c001306f10004c0cf4001301690004c05040013063b0004c1cc400130009000fc1d1c11e1001981ac8006606ba001981dd80066070a001981eb800660d7a001980088006609360019826080066126a001984848006612720019844c800661406001983e880066183e00198657800661b36001980a880066187e00198011800660042001980338006601d60019800c8007e1b6e001f800f80096018e00258651800960de20025861b82f02003f04c1000fc24e4003f0359000fc0d74003f03bb000fc0e14003f03d7000fc1af4003f08ed000fc126c003f0937000fc0d7c003f01df000fc09cc003f073b000fc13ec003f036b000fc1bc4003f0cff000fc2bdc193d001981ac8006606ba001981dd80066070a001981eb800660d7a0019826080066126e001981be80066093600198301800660d0e0019844c800661406001983e880066183e001986578006602b60019800c8007e122e001f82038007e1716001f80748007e196e0bc0800cc077c00330279000cc005400330621000cc0f6400330739000cc22240033073f000cc05cc00330143000cc0a0400330285000cc0dc40033012f000cc20c407fd001180b08004600ea0011848b80842001b00050006c000c001b0d4f0006c280c001b00010006c1304001b035f0006c0d6c001b0ce10006c056c001b0c5f0006c1634001b000d0008c1f5c00230a330008c330400230a350008c374400230be70008c3414002305970008c176c002308af0008c0164002305ed0008c20d400230bf90008c1ea4002303550008c2a94002300ad0008c11fc002300510292400360002000d82608003606be000d81ad8003606ae000d81a980036069e000d80028003619c2000d80ad8003618be000d83b2800360006000d82c680036030a000d86a7800361406000d856e800361132000d80a2800360b32000d864a80036001a001182cb8004600b2001180088006606aa001981a880066069a00198372800660032001f86578007e0fd6001f860f8007e0f7a001f84148007e059a001f83ba8007e15b60486800cc0d440033034d000cc1b94003306e3000cc016400330075000cc20e400330185000cc00940033064b000cc11fc00330da7000cc01a400330d05000cc248c0033063d000cc19440033084f000cc22dc003309f3047a4004619c20011803a800461072001180c2800460982001183dc800460f7607a88006c0004001b00030006c0014001b0ce10006c056c001b0c5f0006c1634001b05990006c01d4001b0c950006c20e4001b04c10006c0d7c001b035b0006c0d5c001b03530006c0d3c001b07650006c353c001b0a030006c2b74001b08990006c1f44001b0d9b0006c0064001b0c1f0006c0544001b084d0006c2104001b080d0006c22ec001b0caf0006c2554001b01430006c0034002305db0008c015c002302e50008c18dc002305d70008c0d2c0023000f0008c0d5400230c5d0008c0d440023047f0008c0d34002306490008c0b1c0b0d000f86708003e00ae000f83dc83162001b0d4f0006c1f44001b07cf0006c3384001b00010006c1664001b08390006c1634001b01850006c2b74001b03170006c1ccc001b091b0006c1164001b04050006c1ea4001b067b0006c30dc19b9) (ReplayFast.packedGroup 3 0x9000cc015c00330159000cc226400330a03000cc1f4400330c1f000cc32bc00330d9b000cc0544003307cf000cc0064004303550010c0d440043034d0010c16240043058b0010c0b14004308390010c32540043001f0010c1f2c00430db70010c1fbc0043047f0010c0584004300070010c0b5c004305a90010c1924004305710010c013c004300330010c20f40043040b0010c01040789001f864a8007e1072001f80ad8007e17de001f82408007e0af6001f8027813e200330005000cc338400330d4f000cc000400330add000cc000c0033000d000cc002400330057000cc366c00330151000cc1f44003307cf000cc226400330359000cc0d74003303bb000cc0e14003303d7000cc126c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2181ac8008618b2002184f08008606ba002184178008618fa00218197800860d2a002181dd800860dca002184068008606d60021846380086070a002181a6800861462002182e6800860936002181c980086198a002186db800860cfe002186f2800860be60682800cc001400330ce1000cc353c00330001000cc2b7400330003000cc00340033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21803a80086000a0021802b800861a9e0021844c800861406002183e880086183e00218657800861b36002180a8800860f9e002182608008606be002181ad8008606ae) (ReplayFast.packedGroup 0 0x21800180086192a0021867080086107200218000800860b1a))))))
def a19 : List (Nat × Nat) := [(4,0x4001fc0e4070035015209e04e0244108071037018005e02c), (6,0x4041e00e40700350138084), (7,0x65d08083f81e00e0038818005a01f), (8,0x1974aa80e003f81b80c003001780b404001f), (12,0x55407803901c00d40548278138084), (15,0x32e03f81c00ba05601b80c0030017808003e01d), (16,0x32e95542000f007203801a80a904200b403e014)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd41000cc0b4c0e1d000f816d8003e06aa000f81a88003e069a000f82c58003e059a000f82408003e1aae000f83138003e1032000f81e28003e09b6000f80178108a001b0d4f0006c0024001b083b0006c0004001b04c10006c0034001f0a1d0007c0034001f0d4f0007c2264001f00090007c3044001f015d0007c20ec001f0dd10007c20b4001f00050007c000c001f00010007c3384001f00190007c1664001f05db0007c003c003f0c59000fc208c114500198006800661a9e0019844c800660012001986088006602ba0019841d800661b360019841680066000a001980008006619c2001980ad8006618be0019801080066064208a28006c353c001b08990006c0024001b0c110006c0574001b083b0006c3744001b00050006c000c001b00010006c0584001b05a70006c2784001b0dd705fc40026000a000986a7800261406000986708002600020009856e800260012000d83eb800361466000d866080036146a000d86e8800360032000d80068007e06aa001f81808007e0902001f81a88007e08fe001f80288007e00d6001f81a68007e0906001f82428007e12c6001f830e8007e0b12001f85ee8007e0dca08f48006c353c001b00090006c1f5c001b0dd10006c280c001b0a350006c3304001b0a330006c0004001b04c10006c0d7c001b035b0006c0d5c001b0ce10006c2b74001b03590006c0d74001b000d000fc165c003f0d05000fc176c003f06e5000fc25ac003f039301a6400360002000d82608003606be000d81ad800361a9e000d8004800361982000d8670800361466000d80018003606b2000d81ae800360776000d81c28003607ae000d835e8003617ce000d849a80036000a000d850180036146a000d83eb800361ba2000d800c80036001a001f86118007e1212001f80a48007e087e001e800cc016400330057012040026001a00098002800260006000986a780026140600098000800260982000981af8002606b6000981ab8002606a6000981a78002619c20009856e800261132000980a28002602b600098004800660032002380128008e0b1a002383b28008e0b32002382cb8008e00ea0023841c8008e192a002380198008e06aa002381a88008e0046003186db800c608fe003182a7800c60e8a0031826e800c60c92003183d4800c6019200318028800c6195e0031860f800c619fa003183de800c60bda0031830e800c601ee0c568011c0d54004703510011c0d34004706e50011c234c0047071d0011c1b0c0047071f0011c1c64004705990011c20e4004700750011c13040047035f0011c0d6c004703570011c0d4c0047034f0011c1d94004701450011c3414004702e30011c0054004700310011c1214004707b70011c26bc004704f90011c227400470caf0011c008c006b004f001ac0b24006b0047001ac0f64006b0739001ac26ac006b03a701d8400c606aa003181a8800c6069a003180ad800c602b200318166800c6007e003182bd800c61ad600318365800c616b200318213800c600a20031847a800c605a200318161800c60596003181da800c6006204688019c000c006700010019c0094006705990019c325400670ce10019c20e40067058d0019c01d4006700190019c00240067000d0019c001400670d4f0019c280c00670add0019c1304006708990019c0d64006709370019c24ec0067035d0019c0eec006706030019c0e14006706870019c340400670d910019c10fc003d0025800c8009600120025800680096000600258000800960982002581af8009606b6002581ab8009619c20025856e800961a9e002580ad800961846002580a480096087e002580108009606aa002581a880096069a00258241800960b12002582c5800960df60025841c80096192a002583258009608fe002586db8009617de002582408009605c60025800a8009609f20025801180096009e00258443800960ada0afa8010c000400430c230010c0524004300030010c130400430d4f0010c3384004303590010c24d40043035d0010c2424004303bb0010c0e14004303d70010c1af40043001f0010c01d4004300730010c01bc0043021f0010c36dc0449001f80008007e0982001f849c8007e06b2001f81ae8007e0006001f81dd8007e070a001f81eb8007e0d7a001f84768007e0936001f83018007e0d0e001f80028007e1276001f849b8007e1a9e001f85018007e19c2001f856e8007e1132001f84f08007e1a02001f80c08007e105e001f807d8007e1946001f867f8007e14ce001f84118007e065e001f834a8007e101a001f84518007e0f2e001f84638007e0d4e001f86f28007e173a001f80918007e12ce0322800cc00240033000d000cc001400330003000cc353c00330a03000cc0004003304c1000cc0d7c0033035b000cc0d5c00330899000cc051400330ce1000cc056c0033015d000cc016400330057000cc19cc00330675000cc307c00330269000cc165c003301fd000cc074c00330bcd000cc090400330355000cc1bec00330075000cc20e400330c95000cc0b1400330359000cc24d400330937000cc2b240033035d000cc008c00330067000cc03ac003303bb000cc0e14003303d7000cc0df400330019000fc36dc003f024f000fc2eec003f05cd000fc1bc4003f0259000fc31f4003f0cff061e4006604c6001983438006604a60019800a8006607b20019839c8006611120019839f8006602860019812e8006604ce001981b8800660262062a8004c0034001300050004c000c00130d4f0004c280c001300010004c13040013035f0004c0d6c001303570004c0d4c0013034f0004c338400130add0004c2264001301550004c1f4400130d9b0004c307c001301510004c32bc00130009000cc056400330057000cc0064003f058d000fc1d94003f0599000fc01d4003f02c5000fc20e4003f0c95000fc0084003f0355000fc007c004b03510012c36dc004b034d0012c11fc004b01e50012c1b94004b00690012c1734004b01750012c23d4004b07c90012c02ec0821) (ReplayFast.packedGroup 4 0x386a78000e00120003841d8000e1ba2000380068000e06aa000381a88000e090a000386cd8000e0906000381668000e069a0003844c8000e1822000380ae8000e000a000380018006619c2001980008006615ba001982c58006610720019864a80066000e001982c6800660dca00198371800660e3e0019803a8006600420019800c8008e1b6e0023823f8008e124e0023826e8008e0e8a002383e48008e01920023822f8344a00330355000cc0d440033034d000cc1c7c003306e3000cc1b940033083b000cc374400330485000cc366c00330483000cc226400330c11000cc057400330d05000cc0064004708af0011c03ec1a250021803a800861072002181aa8008606a200218242800860906002181668008602ba002185018008602b6002180c28008610520021800c80086003e0021847a80086124e002180b28008617420d92800fc01d4003f0839000fc056c003f07c9000fc02ec003f0903000fc1414003f017b000fc054c003f054f000fc131c15d1001981aa8006606a2001981a68006602b6001982bd800661ad6001980648006611ea00198057821e2000f0ce10003c0d54000f03510003c0d34000f058b0003c20e4000f04830003c0b34000f0add0003c056c000f0c230003c317c000f02db0003c33bc000f0bd90003c013c000f00510003c014c000f000f0003c36dc000f047f0003c153c000f0aa70003c001c003304db000cc10640033))
def a20 : List (Nat × Nat) := [(1,0x1e00e4070035013c084), (3,0xcb855407803801500a004f0244108071030017806002d), (4,0x1e00e40700350138084), (6,0xcba0f007203801a8084), (7,0x65c2aa04a023c0ba04f01b80bc03001780b4052019), (15,0x31a02ec15008003f81c40dc04d01800bc05a01f), (16,0x35719702020e406a02c41580a804882100fe07103700bc03e004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30006c2b54001b00570006c353c001b015d0006c2924001b07d70006c0c24001b07d30006c2824001b0a610006c2544001b03570006c0d4c001b0c210006c0244001b08e30006c2384001b09fd0006c20cc001b015b0006c1f3c001b0af10006c2afc001b05810006c19fc001b00090006c2954001b0d4b0006c179c001b08830006c1214001b03910006c03f4001b00750006c20e4001b03510006c021c06a9000386a78000e0002000380ae8000e1492000383eb8000e19c2000381848000e0fa6000385048000e14c2000384a88000e06ae000381a98000e1842000380488000e11c6000384708000e13fa0003809f8000e02b6000384848000e0006000d802c8003600ae000d80068004e0cea001383398004e08f6001381aa8004e0b16001383e08004e135a001384478004e0e0a001384998004e106e0013808c8004e079e001381ee8004e09360013853b8004e06ca001386678004e00ea00868006c3384001b00030006c015c001b00010006c04fc001b09090006c353c001b015d0006c2924001b07d70006c0c24001b07d30006c2824001b0a610006c2544001b03570006c0d4c001b0c210006c0244001b08e30006c2384001b09fd0006c20cc001b015b0006c1f3c001b0af10006c2afc001b05810006c19fc001b0a550006c220c001b04850006c0e44001b08370006c0d44001b03550006c24cc001b03cf0006c126c001b00090006c0d94001b0ccf0006c01d4010d0009844a8264a00070ce10001c00040007013f0001c242400070d4f0001c057400070a490001c1f5c000703090001c1f4c00070a090001c2984000709510001c0d5c000703530001c3084000700910001c238c000708e10001c27f4000708db0001c0eec000704b50001c218c000708330001c056c000705b10001c138c000706c70001c34b4000709330001c31fc000703550001c0d440007034d0001c164c000705890001c162c000700030004c0d94001300750004c2c1c0013004f0004c026400130ad30004c0614001305630004c1e040013082f0004c208c0013032f0004c1fbc001303230004c057c001300090006c120c001b0a6f0006c0b6c001b07110006c36dc13590009857880026023a09888001c138c000709330001c0d54000703510001c0d34000705930001c1624000702c50001c162c000708db0001c0eec000704b50001c1b1c000708e30001c2384000709fd0001c1f4c000708330001c2984000701830001c002c00070a0f0001c0614000707df0001c210c0007008d0001c1d64000706110001c1604000707710001c004c000704db0241400061a9e000186708000602b6000180008000e09820003856e8000e00060009849080026100e00098408800261a9200098498800260776000985058002615be000980a48002606aa000981c28002618be000981a88002607ae0009824d800260012000d801180036001a001b800d80096194200258241800960de20025854280096015a00248006c3384001b0add0006c201c001b08110006c282c001b015b0006c2b7c001b0c5f0006c008c001b04c10006c24c4001b03550006c0d44001b034d0006c2484001b016b0006c0514001b058b0006c0034005f0a9f0017c20b4005f083b0017c2574005f000706124008e0046002f8260800be100e002f8408800be143e002f856f800be1212002f8490800be0c06002f8343800be0776002f81c2800be1262002f81aa800be14da002f80b5800be02b6002f8531800be1b82002f8476800be1a02002f8037800be0aee002f86db81202004b07d70012c0514004b01830012c2244004b07dd0012c1f94004b03e70012c0f94004b07f30012c05ec004b017f0012c1f0c004b07bd0012c1d3c1af5001b83eb8006e0982001b84038006e1022001b850f8006e15be001b84848006e1262001b84908006e0fa2001b86bc8006e1292001b83f98006e0902001b84178006e02c2001b83f28006e0fb2001b85318006e0a1a001b85098306a001b08dd0006c1304001b09310006c0d54001b03510006c0d34001b08070006c2044001b0a1f0006c2b7c001b09090006c3524001b01490006c2484001b016b0006c162c001b06fb0006c2a7c001b00250006c006c001b04830006c192c001b050d0006c1fd4001b07e70006c36dc001b08a30006c1f040019002584908009602d600258260800961262002581aa8009606a2002581a6800960b160025854f800960046002584038009610220025850f8009615be00258484800960c0600258343800960776002581c28009614da00258531800961b82002585f683402004707fb0011c1f24161d001b83e88006e0f9e001b86a48006e0292001b82608006e1262001b81aa8006e06a2001b81a68006e0df6001b846e8006e0032001b866e8006e001a001b83e0825ba003307cb000cc1f841145000d84908003602d6000d8260800361262000d81aa8003606a2000d81a6800360b16000d854f80036100e000d840880036143e000d856f800361212000d80ad8003617d2000d82bd80036009e0c188004c0004001304c10004c000c001309310004c0d54001303510004c0d34001309210004c0eec001303850004c126c00130ce10004c201c001308110004c287c00130adf0004c242400130a0b0004c056c00130c5f0004c3524001301490004c29b40013016b0004c353c001301450004c0574001300570004c19d4001304850004c1edc0013095d0004c1f0400130c430004c245c001308dd0004c162c001301610004c2a7c00130c190004c03ac001300050004c298c00130dc10004c30ec00130af70004c05f41a89000580ae8001612de000583f08006a00070ce10001c000400070add0001c353c000708990001c0014000700090001c20ec00070c110001c366c00070dd10001c05740007000d0001c0d54000703510001c120c000704850001c0b3400070003000cc28cc00330cc1000cc197400330301000cc11fc00330481000cc014400330963000cc13ac00330471000cc1e74090d) (ReplayFast.packedGroup 3 0x13f000dc0ad40037049b000dc1b34003703cf000dc253400370c7f000dc2e8c00370481000dc36dc0037018506df4004e1a96001384a88004e06ae001381a98004e069e001384998004e144e001381e78004e09b2001386678004e09360013859b8004e06ca001380688004e023e001386458145a001b0ce10006c2b84001b08db0006c0eec001b04b50006c238c001b08e10006c04fc001b05b10006c138c001b07250006c29ac001b051d0006c24cc001b0c7f0006c0d54001b03510006c0d34001b04850006c164c001b0d7702c54000e0002000384a88000e06ae000386708000e02b6000380018003615aa000d80068004e0cea001383398004e06aa00138351824ca001b0ce10006c0004001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b83e98006e1412001b84718006e11c2001b85218006e13fa001b86708006e001a001b80098006e06aa001b81a88006e069a001b82c48006e0b16001b800d8008e06ca0023807e8008e10f600238068834d2003706bf000dc0d5400370351000dc0d3400370587000dc238c003708e1000dc290c00370593000dc056c00370af1000dc236c0037) (ReplayFast.packedGroup 0 0x1b86a58006e0f9e001b83e88006e157e001b833f8006e14aa001b80ba8006e0612))))
def a21 : List (Nat × Nat) := [(0,0x7803901c0084), (1,0xf007203800c2031), (2,0x8003fc1e00d505f82f015209e04e026006202c), (4,0xff07c83901a80b7), (6,0xaa80fe07802b013c09804281c0060020), (9,0x65d07f038013c09c04281c40d006102800c005e020), (12,0x10007f82ec170091), (13,0x2aa03f81f20f007002a413c0910428184060020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338431800ce106600338530800ce11c6003383f6800ce0d52003381f4800ce17b6003380b7800ce09020033868c800ce002a03368018c31fc0063094d0018c352c006307f70018c238c006308e10018c236c00630cb90018c2ea40063075d0018c369c00630b430018c0344006303650018c26440063053502554004e1a96001384a88004e06ae001381a98004e069e001383e98004e10c6001384198004e14c2001384718004e1266001385138004e079e001386678004e0936001381b28004e07520013803a8004e00e6001380378004e0b16001381a68004e071e001381a88004e0726001381c48004e0fea00138009800c602a2003182da800c617b606a88009c2544002703570009c0d4c0027034f0009c145c002709330009c333c00270d4b0009c238c002708e10009c004c00630c8b0018c2634006300af0018c0344006309910116400be0002002f8431800be14c2002f86a7800be112a002f8017800c6105a0031841d800c6180e0031851582682005f0ce10017c005c005f07f70017c0024005f00030017c0004005f08e30017c2384005f09fd0017c2984005f0d4f0017c00bc0063058b0018c008c006305890018c20dc006300310019c0d54006703510019c120c00670033001ac36cc006b0185001ac002c006b07eb001ac1fb40e19003381aa800ce06a200338530800ce112a003383fb800ce11b6003381dd800ce096a0033833e800ce10c600338419800ce02b6003383f3800ce145e003384c9800ce00360033869f800ce030a0033821e800ce18fe00338440800ce135a00338240800ce090a0033854e800ce01860c0c8018c2984006308e30018c2384006309330018c0f3c0063049b0018c336c00630d3d0018c05841935002f8670800be002e002f83fb800be0002002f809f800be1212002f8004800be0006002f84a8800be06ae002f8530800be11c6002f8470800be11b6002f86a7800be069a002f81a8800be06aa002f8499800be144e002f8543800be079e002f826c800be117a002f824d800be19b6002f800d800be0726002f8012800be0192002f86a3800be0c8e002f8690800be1482002f8595800be1556002f83ef8010a004b00010012c2384004b08e30012c2984004b034d0012c0d44004b03550012c24cc004b03cf0012c126c004b0cdb0012c0024004b00030012c27f4004b0d4f0012c3384004b015b0012c0e8c004b02a904d64006e11c2001b84718006e14c2001b81e78006e0936001b866d8006e112a001b84a88006e06ae001b81a98006e069e001b83fa8006e0fce001b84c98006e1a7a001b80a88006e169205b4800bc3384002f0001000bc04fc002f0909000bc0024002f0003000bc236c002f03bb000bc12d4002f07c5000bc218c002f0a61000bc238c002f08e1000bc353c002f015b000bc16c4002f04e3000bc1c94002f0a6b000bc24cc002f0c7f000bc0dec002f0375000bc22ac002f001b000bc1f5c002f0dd1000bc005c004b051d0012c0094005f05270017c295c005f0a230017c1204005f05550017c052c005f03790017c01bc005f00e503bd4009611b6002581dd80096096a0025828e80096028a00258271800961266002581aa8009606a2002583eb800961492002583de800960fb60025824180096069a002582d88009618fe0025847380096093a002584708009611c600258535800960d8e0025867080096027e0025848480096097a002584fe8009614c2002580ad800960b1200258012800be08fe002f82bb800be13a6002f832b800be17ba002f8026800be15a2002f85ef800be0e5e05928012c24cc004b03550012c0d44004b034d0012c1624004b01450012c1f5c004b0a490012c1ef4004b014f0012c1f4c004b08630012c2984004b08e30012c2384004b07f50012c2efc004b07d90012c28b4004b05e50012c2394004b0c730012c0b6c004b014706594005e1a9e001783eb8005e0002001783ed8005e1126001783fe8005e028a001782718005e1266001781aa8005e06a2001785248005e0f7a001780a78005e069a0017846d8005e0b620017863f8005e11ce001784718005e11c2001784fe8005e07760017825a8005e10c6001785308005e1452001783f28005e017e001786528005e180e001782888005e1142001780a58005e05ca001780468005e19020017869c8005a00370009000dc0004003704e3000dc24cc00370355000dc0d4400370483000dc0d34003708db000dc1c9400370ce1000dc0eec003708e1000dc238c00370a6b000dc0dec003708ab000dc16c400370c7f000dc239c0037013f000dc242400370003000dc12d400370d4f000dc056c0037058b000dc008c00370793000dc006c004b047f0012c1474004b07f50012c0094005f09ad0017c369c005f018506db4009609c6002584998009606aa002581a880096069a002582c58009619c20025846d8009607760025825a800960a3a0025803a80096027e00258484800960fa6002584318009602b6002580068009614de002583f68009607ea0025802780096028e04148011c1bf400470c99037c4006e0002001b85308006e112a001b82718006e1266001b81aa8006e06a2001b81a68006e0b16001b80048006e0906001b846d8006e0e4a001b86708006e0776001b84708006e11c6001b85358006e06f6001b84558006e18fe001b82d88006e027e001b84848006e0006001b84fe8006e096a001b84318006e1066001b86a78006e02b6001b83c98006e08fe001b83f38006e1326001b869f8006e0c22001b821e8006e18ce001b84408006e013a001b84d68006e1a32057a8004c000c001300010004c238c001308e10004c27f4001307d30004c20cc00130a610004c0c2400130d4f0004c33840013015b0004c1f3c00130af10004c1f4400130abf0004c366c001305810004c2824001301750004c0544001307d70004c002400370ae1000dc352c0037001b0011c2b5400470a5d0011c004c004700fd0011c0d540047087b0011c0d440047034d0011c01a40b15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1380ad8004e0026001581aa8005606a2001581a6800560906001582c5800560046001582c4800560062001580c2800561a9a0015807e80056196a001586518005618fe001581b280056105e001581978005610460015824d80056147600158191800560f26001580af8005608fe001586db80056135a0015824080056002a06548018c04fc006309090018c004c006303550018c0d440063034d0018c1624006300230018c162c006306bf0018c161c006304830018c352c006307f70018c36cc006307f50018c00cc006303c90018c00c4006b03cf001ac322c006b049b001ac03c4006b00d1001ac0274006b0365001ac15fc16f9003381aa800ce06a2003381a6800ce0046003382c5800ce0fa6) (ReplayFast.packedGroup 2 0xac352c002b0951000ac0d5c002b0353000ac0d3c002b0933000ac289c002b03cf000ac333c002b049b000ac0d94002b03a9000ac01d4002b058b000ac1464002b0dc9000ac03440acd001386708004e0fee0013809f8004e1212001384718004e11c2001384fe8004e11b6001381dd8004e096a001384318004e1066))))
def a22 : List (Nat × Nat) := [(4,0xf00720380152061), (9,0x2aa03f81e00e0054027813809104281c40c2030), (10,0x19741fc0e005602a013c09804281c40c205c02800c005e00e), (11,0xaa80f007203800e0061), (13,0x35883fc1c80e005b827813808503881b80c2030), (17,0xba00e004f02140c2021), (18,0x2e885c01fe0f007203800e2061), (23,0x15501fe0f0072038013c061)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc07000ac2684002b0dd1000ac05cc002b00150018c0d54006303510018c0d34006304830018c162c006300230018c2cec0063064b0018c11fc00630db70018c04f41101) (ReplayFast.packedGroup 0 0x2b082d000ac20ec002b0789000ac3264002b))
def a23 : List (Nat × Nat) := [(10,0xfe07203801a80a8052027813a094048823011008503881b80c205e02800c005e00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1785 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1785 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1785 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1785 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1785 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1785 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1785 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1785 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1785 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1785 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1785 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1785 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1785 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1785 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1785 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1785 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1785 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1785 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1785 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1785 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1785 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1785 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1785 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1785 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1785 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1785 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1785 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1785 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1785 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1785 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1785 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1785 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1785 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1785 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1785 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1785 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1785 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1785 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1785 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1785 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1785 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1785 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1785 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1785 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1785 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1785 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1785 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1785 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1785 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1785 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1785 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1785 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1785 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1785 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1785 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1785 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1785 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1785 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1785 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1785 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1785 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1785 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1785 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1785 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1785 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1785 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 34, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1785 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4258) : outRef i%2≠0 → outRef i/2<1785 ∧ newAt (outRef i/2)=i := by
  by_cases he0_33 : i<2112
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4258 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4258 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4258 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4258 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4258 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4258 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4258 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4258 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4258 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4258 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4258 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4258 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4258 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4258 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4258 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4258 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4258 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4258 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4258 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4258 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4258 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4258 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4258 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<4258 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<4258 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<4258 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<4258 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 57, newAt (1728+i.val)<4258 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1785) : newAt i<4258 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
