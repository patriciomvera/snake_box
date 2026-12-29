import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3fa8fa2577cf393c74f2a3cc4c9827c519e28f93f84a8d2b74f2d4ae47085cb0f0533f0f003be4ce43bd4ce032d0cac329abb422e471c22d08a91bc08a51bbac0eaf128c85bcabc0471333c3ad0eb0ccd33303ab28ec21c086ca2b28a821817181fc07dc3860e10476051837104ec1e3 else (if page < 2 then 0x842e10a80d99d7ad7eb1ead7983ead75ca45c557215c91c9553a54e5539ab65ac0aac94c2ab5b70acf503d34f4e3d90f4f38c0e3d38bce3b3154c666b9cc616b91adc6cddbd0177c5de6fb9b046c09bda1209a6fab1419a0665a720655a6c69aab4fad26b3facd6b27ac5ab09abdcf9f else 0x82269a46a15a8e6a35a8b98eda3e982e6149f8a7e8a19e6129f7a61da1ce8d4985a8665f5d7dc5f6169a5ac56a45a6e3e28eca3c98f4e23486c61af9dae1ae9da66d9820a0809b4207e9b3e38f8cae3688d9e31497e646e866247181a6465819a1028a8e2aa8a9622485ae16a8426110)) else (if page < 4 then 0x47651733dace413398c6b29409c100045e212203cb0cdc23a067e96ea5d2a7fa5d6a80aae6942a51eabea3ee8eea3f6880a2267faa87aaac9ee27caa81e7c19f1aaa79d327529d529d39a0a62f98baa15a7f252f8fee3f48fde3f68fe63f88a79c1f706223988e223686ea1b9849a08a else (if page < 5 then 0x4edd3ac4e653984e4935f4999263495d256494124d47cd10243550d143410c93b60ed33adceaf3ab8e4c3634b1e2c5cb082b58ad42a508d2233999b608a9806979e28780ddff7799de27739d9d7631d8475e1d6c7551cde731dcbb72a5c9671ddc3f6d49af3649563454214204d3d310 else 0x759dcb53389cb372c0a4f2938a4d69dc92f249dcb92498125389d7885b2c9c045c964c26e116a591818545790e043210bf42f89b0059c9a924508d923248c80ec43730dac21d0788186052c1400ee81e8058c141af15b246b45ac66af1ab86ac1aa4520d476517945d51614555151452))) else (if page < 9 then (if page < 7 then 0x8ef854e9418c9da8129d23e549d527969c1907524aa8f2778aa9a6e4a6ce6e2a6c6a9b9aca9a0a9829aea8c9f739ea27a7a32e7a2a32a4fe945273e942a737a1766b590d26b1a2d66afa10e6a685c616f85b2167813603b7e31f7d71d1d4c777964b7751dd2774534e4d3116d69f9a7d else (if page < 8 then 0x38218d6af19bf700180b841ae0519ccceefa912a7822a801342e10ac00448c122d48ba007001b0064018005401e264d6bc521d3bf49cd7ec7465c4e6f28b3b6cd1dc701c1ad477f29496ece8c85fc285b5b11e237862bccaf12bc3af0abc0aefebbeaef6bbcaeeebbaaee003f05de289 else 0x97aa45e99b2a1fa53648080260df885254ba455c9a95d6576896208e8a1a82383e60b3827e08d870266aa0a2826898225583326ef796ea6878885ea7fec2c41022bd08e7804244cd73b02dd857327c5604c323dc6d3190caf24b3c843e4889c9906f00e5e409e5de6e7ebdb1d74c10dd)) else (if page < 10 then 0xd9a80da65e3b47eda18a433c17687361c58f360d881d20a00aa63b90d4c1c80d5c1ce071e142805a0218502a5e8505f00a3d0fc124e0a4b05fa79c25669f00e7897e893202e10040046c9455d417905244584320b5c2d363344eb13d4514155c4ea15bc298890c3f425a23d97fae7cd else (if page < 11 then 0xbedd1762d9be33d6c0e26ad89312362bce00add2d9e548f57102216443119224cddd7af46796711848014b403114b8c648dd89dd2ee9c5250cdb354f0527574617ee5af94896b5920371168d68e289c8101946832b975408d27d87ff606f69483b50aaa1bb46389650fe42da2d2575e else 0x250b8405f0c1f37a49f4088cc8725cc50d10d4c848e6239d46109cb5050b610600b455c29e1576ecaa02ca24f9521148576d545f444008a15b003c15118bb28d8509147053a5ca50330b6036f8f2818f9575be08ff14f80e8e8e2770dd2e9b30300af2910d24d23b78e64a2d473d1ce)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x36790bc42f4e4278ea37177645978854900584a3d523c90463d2c51258520941384228a6d271aa03d19f27d5d5525441a25f69fff641586740c976ca03961884d88a81071c7a17842123194bb00a9d4f6924599f4d414e2a8f8f4c37b40be111102e7e791db062637d8f9c10074cc3db else (if page < 14 then 0x514cbd345d09b125adce1584c54c6734fb738b226e3f1e0a39d657571089fe2277cb427716825a38d055066d24774a93253244db83dd450613d2a9637919b50ffcfed538c37550fdc50a520fb07db4f4553908f023bc541147d04741763757911b2863dce743b68ecb4994b3d2cdcee0 else 0x5859dac3985ad373ec0fe144456d8ea20964b120cf70de0ad8c8e2455304df86955ee68721ee55fa806583f9ee374112203b6406389363618d8a24a2c44eb02b0536a51d13af9e2a00c83f5eaa22ae86d7b81eac231deab892de2e88c80bf62a98b463298c35d551d415844e338cc568)) else (if page < 16 then 0xa0f402c68b10283e450487b6119658c20e088016170a8d5d50451ce87ca423158e00fd32bcbc12fc095e284d4b03c058b53f8cb442eb22ff44c0b967b402ee0b28be125c91a1a4ccefb308d6933748e0c05c09692dbd1257caa5e5590a2f3318dbde873cb658fb19bc2e2e39738e8ba1 else (if page < 17 then 0x18923c400d1e9d7dbaa2f9cca7fd7da6631a83aa1a7742a89a83e632a90a62ba8aea88aa053718cda3338fb512431e4e349aed31e97898a8479a3a913bc2957a01f2d63d8f83826de608cb56331a163799e2404369054230b3222198e8a4a720a2f28170c4077080148f7a3e071e019e else 0x6859a17a05a95da040f9d6e856b44c851429b35a278f9161e58420ae68714b26e21bc758456193d5ebb772c8c69aed8e2604719c1816a2a6541856502f5e7c893a3228909efb7971f9a753c577a0fd7d958d969202e4c994dc9f5a7cf23189929f187d55ef29341f4c86a9ea36de5f64))) else (if page < 21 then (if page < 19 then 0x71f98b13d9c90c63a636f743a36d7eb5ccf6d723df8f004316e966f0378db102fb5b11618db136dd055e3c14beb597019147b569f47b85385dc0f4a0bfc23b0269ee47be0294871d10b742a3af5828df78e0c1a18dea3eb754dbe506343f1273434e573699933944300fe9fed147a7a9 else (if page < 20 then 0x609eea15023cc03000ac7bc15129a2c34f3991d157d523167d8136578512e825c1f0a8120dec3eb5adb6190faf6e9809813798f42ce81816eb021025182252d0e4797c212af68752b32c802ec6d9830825f0ba32df82245d49e217ff9a7b63e28d00ce9bf92fdd68b7bce1625a048e2 else 0x8c8560d8119e5e286954d894d11f8f6100a67616e98e7006601909bf05f42b0805205583f231e89024459e6e23f911a4ec05c4e2a2d3971e41a9e6b6ccdd138cc0b9d8c6dab52c601a07fa4a0267d804067f0582000903719585668e4ca7784fe247994177a75659e45fc99dc02467ed)) else (if page < 23 then (if page < 22 then 0x88406c3328ccb06a4efd7d38060250c1a5235022015c01ef0cf494231b00f6225966127ad6592710b9727257d32e6407701a0b4d2e609c5017004954e908193323358c7177d4f7511e79e672b810dece4a7148f7e724e57a664ed2a324eb934a65186f63038c1153084e62f88c1860c else 0x9615ef2df1ab187399077fc18e32be138747a9f3a7d8cc6d313953b0214c04226cc3d2f292c93124f49019c0ee36b4b5702103a2825c3800710b662f0853b163450a054034b225c57b14168650d04f52270cb4c039e3a28e8c5e817ea3c20e70061251e3ab8e997db0ec10de01b80f7) else (if page < 24 then 0x54b4dab93a1a1b950a33a3c1c107106900079f50695575c0f7bbdf6504192cb47ecef236fa031787e0c03d4453302a8daa6878b647a0561a2dec25c582553254c637b4a6e2fe0bd816d547e2fa7b8416c3c701228d8e364990237868bcc800bd56e861e1ede7b9dec68c0437a7cc1526 else 0xaf5ddd676bc06d4ec95635271e0536c59ef3860c5036c8b678cdc03e2d5465236cddc168c1a2b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xb01812814bcdc1044a4020496c062e2ec06b01961f6492c06b018f1338b2c060001b6630e5a6441b4e018f7e3262da810840822801584e1738445d503cc06b4e91f19393da6214ba3a622c8bb503f0b8a2640e502e1811c01b8e5138fe373370db903900194395e3cc01dc5086e3ce52 else (if page < 2 then 0xb01ac06b01ac06b0188e7b01ac06b0181815d46c066496281548413133c4b54049cf1e377ec06b0196090d64f88b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac0638f0c0a38d6c06b01ac06b01ac06b01ac0601bec068dd2c06b01ac06b01ac06b01ac06b01ac06 else 0x2d4ec06b01ac06b01ac06b01ac06b01ac06b0182b6b01ac06b01ac064084f14b01ac06b0180fb55ec0fdb01ac068d02c06b01ac06b01ac0611600990409fe78dc8098b01ac06b01ac0622b6c067c600f1b01ac06b01ac06b01ac06b018e3e25cec06b01ac06b01ac06b01ac06b01ac06)) else (if page < 4 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac062d96c063d0ec06b01ac06b01ac06b01ac06b01a401b01ac06b01ac066012c064b3e26d3c7ce2db01ac06b01a89bb01ac06b01ac06b01ac06b01ac06b01ac063ab163e else (if page < 5 then 0x3fac06b018b9d161cf42372ec063c8ec068d7d5512fa0f532eaec067e0cdd6b018068b01a3fb37fec062ddec06b01ac06b01ac06b01ac06b01ac06b01ac06b018de4693ac06b01ac06b01ac06b01ac06b01ac06b01ac06b0185d6b01941ab01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb019f91b01ac06b01ac0603fc191b01ac06b01ac06b01ac06b01ac067bdec06b018e2ab019a60b018120b01ac06b01ac06b01ac06b01ac065466c0603bac06b01ac066976c06b01ac06b01ac06504ec06b01ac06b01ac06b01ac06b01ac06b01ac06b0192d323d6c06b018f21b018ead))) else (if page < 9 then (if page < 7 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b019114 else (if page < 8 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06)) else (if page < 10 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else (if page < 11 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac0636e6c06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else (if page < 14 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06)) else (if page < 16 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else (if page < 17 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06))) else (if page < 21 then (if page < 19 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else (if page < 20 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06)) else (if page < 23 then (if page < 22 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06) else (if page < 24 then 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06 else 0xb01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06b01ac06)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2800c0040010407c03c01c0082800c0040010407803801800830408203f018ff02080fc03f0407e02f00fc101f80dc03f0407e03b00fce817403e01e00ec06402a00d4d816c03e01c00dc06402600b4d816c07601f00e006e0320137701b809c02fc4082031016c101880b40530406202f014c101880bc05b0407e031017ef01780ac04f780ac04e00fd602f015802f580ec05e02bec05e02b005f602d015802f580bc05a02bbc05a02b005f602f01680af480c4052009c4052027004d202701280264e117ce02f013801f380dc05e027dc05e027003ee029013801f380bc052027bc052027003ee02f014809e3e11d8f8466f807c036017f806c02e00f8e8466e807402a00db603b00e806ed807403600bec03a01b005db00f8074037d807c03a01bf807403600bae03700f805eb807c02e007dc03e017003d700f806402fb807c032017f806402e0079e02f00f803e780bc01e0079e01f007801e780bc01e00b9e01f007802e680b403a00db403a00d002da01d006802e900c802400b48064012007,0xc160bb20b4e0b1f0af10ac30a950a670a03099f093b090d08df08b108830855082707f907cc079e07700743071606e806bb068e06600633060605f005c205940567053a050c04df04b2049c04860458042c041603e803ba038c035f0331030402d802aa027c024f022101f401c8019a016c013e011000e200b40087005a002d0000) else (if page < 2 then (0x1920990488226a4132091044d482441120878103e81e40837f0a0dfc23f7d0a0ff03d81ac077790a0f903b81a40b3e40ee05701bf903b819c06ffc0f207701bff03c81dc0affc0de04f017ef033813c05fbc0d604f017db428b6d08dda4213e40d2067014d84283840ba059028ff02f813c03f7c0ae04f00fdf02d813c03ffc0c205f00fe102f813c03ff40ba04d00efd030817403b840ba04d00ee102e816c03be40b204900cf90308164033e40c2059024f902c815c033840b2057024e1028813c093840a204f026e102f814409f9e06f027803f3c0be04f007e781bc0be04fcf037813c097bc0be04f025e781bc0a204fa204d0228036e814409a045a28427140ca045002e2815408a005c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a0020008203e01e00e0060020,0xa2d09fe09cf09a00971095b0945092f090108eb08bd088f08610833080507d707a9077b0765074f0739070b06f506c70699066b063d060f05e105b305850557052904fb04cd049f04710443041503e703b9038a035b032c02fd02cf02a002720244022e01ff01d001a101720143011400fe00e800d200bc00a60090007a00640000) else (0x35c19e0c7043eb833c1920c7e5062821408bca0d506281175419a0c5022ea832418a04580030417c0bc05c02c0141010608284083fe0bf057827ffc17e0b704fff82fc16e0afff05f82ec15ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc13ffe0c105f82dffc1820bf05de082fc17609fc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb0590268075f40bc05d82c815409a01d5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b788304162091f105882a4123e20b10568247c41620af048f682b415608deb05782ac117d60ad055822fac1760ad055dd82b415608beb05782b41577e0b7057829f9c15e0a7043f382a414e087e705782a414f5e0a9053821edc15e0a9053f08304142091e10508264123c20a104f82470414209f048d0827c132091df05f828413f7e0a104f825eec13e09b045eb82dc13e097b704f825c10f6e09f04c825e7c132097043d0824411a089a104f824411f9e0af048823f3c13e091047e682b412208dcd04882341175a091046822e84132091044e482a4122089,0xcfa0ccb0c9c0c6d0c3e0c0f0be00b890b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b209830954092508cf0879082307cd0777072106cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 4 then (0xa7013d280967c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107883841830107e83c41830107e83c41c30107f83c41830107f83c41c30107f83f41e30107f837c17f0107f83ec17f0107f83ec1effe0fb07582eff41f60db05dff83f41f60bbff07b835c16ffe0f707382dfc41de0cf057ff83c41de0cf8083f41e20edf1076833415bfa0f107682b7f41e20ed066f883b41ca0adf107683ac15bfa0f107683afc41d20c9054f883a41ca0a9f1074839c153e20e90738326020e106c8287fc1be0cf04ff0837c19e09fff070837c19ffa0e106e8337841b20d504cf883841a2091f10688324123e20d10668247841a20cd048f8834419e091e1068833c123dc0de068033c1940c604777837c19e04fdf067831c09fda0cd06282377419a0c5046e6832c18a08deb067832c117b60cf065822f641920c5044f3833c18e087,0xa6c0a570a420a2d0a180a0309ee09d909c409af099a09850970095b09460931090108d108a108710841081107e107b107810752072306f406c5069606670638060805d905aa057b054c051d04ee04bf049004610432040203d303a403750346031702e802b9028a025b022c01fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1fc0ac03f01cc059f80e005601f00c002ce006602b00c004c0167f032015807e02400b3381900ac0270120059e00ae05601c005c02cf807802a00f00700147e038015007c03000a3f81980a803f0130051f80cc05401f0098028fe06402a00fc04801478032015007002400a3c01580a803800b0051f00f003c01c0047980ae02600b8047740ae01d00b80476c0ae01b00b80475c0ac01700b0047fc0fc04f01f80f801efe04f01f80e601efe06602780fc04c00f7f032013c07e024007bf019009e03e012003d9c09e027008c03df00f004e01e00e001cfe06702600fc04e00c7f033013007e02600633019009802601200319c0ae04c013805c018c8057026009002e00c67027813004e00f0063f013007c00c004f3013004c00c004f3c18a0c102781140839e0c505d813c08a03be283138a044808207ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f62031af017d680b6ac05752029,0xbdd0ba10b580b0f0ac60a7d0a3409eb09a20959091008c7087e083507f907bd07810745070906c00684063b05f205a9056d052404db04920449040003b7036e033202f602ad0264024e02380222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x35819fd817c0b7740b601bf605d02ddf02e816fb815c02f7c0ae017b205700bdd02a81179804ed804f9816eb804e8806402a01300900450024101e8077c810407304072037ea015ea025ea033cc02b98097b01b80ced0128016d01480973011d60239c0472808ea807402bd00a8017a01900ae6013d804ee013a804eb00d802eb006802fc01a00b9c02e007b802400f1404a0058a00d002c500480163005d801e6005b002ec2357ff038019807e0300133f81f80c803f01f0091fc0e006401f80c0048fe06703200fc04e0247003381900600270123f81980c803f0130091c00cc0640180098048fe07e02b80fc07c0177c03c015c07803800bbf81980ae03f013005df80cc05701f009802efe06402b80fc04801778032015c07002400bb801900ae030012005d9c0c8057013809002e,0x982096e094d092c090b08ea08c908a8088708660852083e082a081607bf079e077d075c074807340720070d06fa06da06ba069a068706740661064e062d060e05ef05dc05ca05b805a60586056605480528050904e804c704a6049304820470045f044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x78833c17c0af05502465c06e01f00bc04600ef1070830417c0bc05802667407a01f00f007602a00d7141ca0cde2839419340060020008203c01c00bc0411e02780f804001f00d005a3c05e02d80f807602000f805b8a0cd064fa03041760b70520252d007003481980c80480147e83d41abf60eb055f783b41d7ee0e7053fb839c18fd20e7053f4839c18fee0e9073f2831414bea0e5062ef83741b7b20d7063eb8357901a80cc0640314109fa0bd056e082f415bfa0bd05dde82ec15b820bd05ddc82a4133820b904ce082e4153720b704cdc82dc153820b905bfa82969412b7a0a5bd05cd98296ec16e0b3ad05482972c11a08bab046822e6c11a08b8f046822e5c11e087a7044821e2c10b0e085f207502af903a8197e81e40ebcc067ec0e7dc0e7d40e7ec0d602bda06b015e502280976819408ba40ca045,0x9cf0986093c08e6088f086c084907e5078e072a070706be066706450623060105df05bd059b057905570535051304f104cf04ba0471044f042d040b03e903c703a503830361033f031d02fb02e602d102bc02a702920270024e022c020a01e801c601a40182016d01580137011600f500e100cd00b900a500840063004200210000) else (if page < 8 then (0xa081e40aa03c01c00c804801dbf02000fe07303700fb761abfab1c0c1c807f037819009f30058022009004001a00a0030012aa021009e01f0078013801a00c005802781380910470230041700b0054829011e087f1076039c1a00cf05802a6800c00400104078037010007ff81f00f7073035bf01f60ef06ff203501980c805a02b0150044012e406a033019004401200500180096d03901a80cc06401146c0e406a0330190045c80b405602a008802400a0030012da07202d01580a80128d81c80b405602a004a8a07202d01580a801295808802400a00300124e022009002800c0048d808802400a00300122e022009002800c00484808802400a00300128a022009002800c004a081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf8260031ac0d0e0cc0267563a083c00e15501140840050013441974190048ed60f803c71419c0c0e2830009dc405d710075c405b71006ddac1fc07eed60fc03e70236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c0048e011407802000e806800bdc0bb05802bc14c08e,0xe540df00da60d8e0d350cc60c7a0bfd0bb40b5e0afa0abe0a8f0a2009b10967091d08ae0864081a07d00786073c06f206a8065e061405bd058b0559052704f504c304910445041303e103af037d033e030c02e702c402a1028b0275025f0249022401ff01e701cf01b7019f0187016f0157013f0127010f00f700df00a000490000) else (0x3f81800bf05d02d813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08083f81f80f80700303801800a104f02701319c0ae04f023c114086e805c02c01520a60447603701a00cd0650233e81bc0dc06d8328135fa0fa07a03b01b80bcbc02000f20760340163f01ba0da06a0330139f80e006e835019809cde05f027c1340960476802c012208e0460223b81600af055029811de20ee07603a01a00b0e806c03401920c60446c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e0464001c20de06c03401410007883b81d80d00584001e20ee0740340161bc0be050027c12c08ede050027c1340960475c02c01520a60520223e01d20e60720320151980ac04e02341140848003f41f40ec06e76b08003e81ec0ee06f01fabf03c419a0b0056828011c0120087141920858c01d40b002000c80223803b00f807403200ce80703f106782f815e0a6048ca00e406a03200dc06002d01480480140080024b009a03c01800b4054024e282dc06f55005e01f00780138a0bb01dce817407a01f00ec05401a9700f806e03001780a805200eeac70307201e40d4069014c001e20ee074038415e091e2819409bc402080ff811ac6d30260031c80d40660314152091044c001f00e106e03501a00c80500263c41da0b705782a7801bc0c005f027c13809a04c025804155001400600268033014009c04882381140880427883b01d00d006782bc15b980ac04e023c11a084d006282c0140091042f003300d40660320180099d58e0606a03301925c06e01f00c005e023,0x124a120111b8116e112410da109110480fff0fb60f6d0f240eda0e910e480dff0db60d6d0d240cdb0c920c490c000bb70b6d0b230ad90a900a4709fe09b5096c092f08d60863084007f607ac0794074b06b3065c063905fa05d70580051c04c3046c04490426040e03e90393032202e60269023701c70171012800df0089004a0000))) else (if page < 10 then (0x28204a015006801c00c005c001e20e50678314161fe0f1070835419e0c58003c41dc0c90548247c41c20c5060824410b760b0056829012208b9601b0078030016808e3802d0100074034005ec05e02b41520910466803041520990488232000f1077033415a091e705c02c01520a40445b82c01520a404c821fc419a0ad04882381111802c010403a0190047883941780ad05502463405a01d007803600a8b015806c01e00b801a5406a01d00b005600a93019806c028013801a2c05601b006002e006df04f027013608ab604f026012e086e605702a014e086ba04f027013608afe07e03ec1d40dada04f027013608ad404e026012a0848003fc1fa0f406e02ef0010006102f01700a004101f00c00411802480e004001900b0052f008003c81d00ae03800bc700fa061022808003a005ff07e83c41dc0d005802b63006102b80dc04001900a4001fa0f107703a019e0cd8e017007802000e80500171c03d816c07802000e8053401920c1054828012208ecf064829812c08e044021e3807d030808003a014006420090028008002400c004b601f00e006d03501900992e03700f806002f013003ac008003081780b805801058010006102e01600a00209401a007003001480980492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bf02000fe076037017807d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d1e01f008003e01a00b003a5c06e01f00c005e02a0074600b00380100064028008cf06482c0140099048823a3803c01000740340140064700b803c01000740340148003c41d80cf0578247141780b005682a810bfc0c005f82e816c0ae,0x13e2138b134112f812ae1265121c11d21188113f10f610ac1063101a0fd10f870f3e0ef40eaa0e600e160dcc0d900d540d180cdc0ca00c640c280bde0b610b0a0ab30a5c0a0609af0958090108aa085407fe07a7075006f906a2064b05f4059d054604ef0498044103ea0393033c02e5028e023701e0018a013300dc009200490000) else (if page < 11 then (0x5540138034014009d620e00305f810007f033815c09e03ed5e0e003f817c0a804fe046af03f817c0a801fe406402d01580a804c0240114024004d6065d0e281300915500271802c00e0040019009f3e376ea01d00b80560120050018009da8d5e06a0330193c41ca0bb05782b66c0b601f00e006e026009eaf07001800b405602a7883ac1b80cf0668233b51abc0472e02780f807603001780b404dc08d5e013e046af039f6a381f883a019e0cd05782b75881680ac054be02000fa074026811407800d8f016c09e03e01d808003e00eac036011007802e00a00300123c06102d80f807602000f803b811abc0f205a02c8067fc1e20e106c027c1231e02f00f807602000f807402dc408f01fc0b602000f806758835c0b4054c6c0b605700d805da2419804cbf00ac0165f805400a36d83800c197017403ac680b601b63405700bb4303200917e81580a801600a3811abc0b405602a7e83e81f00f407883801b80c005dfe83c41c20de06e02801231802c00dc04001d00c805a3803c01000740340190066b006702b809c02ee284e80f403e01e00ec06e01abc02000f207602a81140713605b01d807c03801b80c800f0007883b01a00cf05802bf8a0cd042f703781a00cf065025c10fc406081068203b01800b404001d005c600f20610208074032008e106782c013209104702325c04f01f00c005e02a01347009a03c01000740340148e017007801f00e80500192801b80c005a02901300223c04f02080dc03e01a00cde010007903b01d0092038,0x117f1140111b10c41078102c0fb00f710f590f0f0ef70e950e560e1a0dc30d770d2e0d090ca50c800c5b0c430bfa0bc80b640b000a9e0a3a09ee09a5094108ea08b808790854082f080a07e507c0079b07760751071206d30663060d05b6055f052004bc0465040103aa03870331030e02b70260020a01b3015c010500ae00570000) else (0xaa812e03700f805e02d01480380098007402080f80640300120074033c4096047006002d010007400b00079033815c09e02f0148066f811c04001f40b603b01000766c0b602080ec06e02600b4a006e03001480900320078f01fc0ae037010007c0351c03e813405a02000e80523c05e02080dc03e0190074b00d804101780b404800c8f01fc09e02f010007c035e20cd05d82b4148091f106782ec15e0a6048ca00f206501800a404d1802c010403a01900b5f010007d03d019405b1802c00dc03e01d00ccb006002d015007400b1c02e010403a01a00cde00fe07d03c812406fcfc1fc0fc03f01f39f83f81e007e0385d204f026003c018aaa0e004c0180031e20c905682a41335541f80ae03e00baaa83f815c07e01773f07e03c00f8070aaa0cc057013005dc0c047ac4aa811e06a01780a803e010007c03a00e0026002000dc04101f00f007003001780a801d1808400e005002000e806402c01000300130010006e02080f806002f013008001d7e04001fc0fa06b02f013c07d6004001f40c2057010007402f1e02b813c07c02000f806401d1e02f00f807602000f807401d2e03700dc06002f014807c01dd00b705802a414009904400dec008003f81840b004f02480825007902480c005202400447807c02000f805801a00b8003841820be05c02b41232c03601140780300168016e815c0ac055826f5881840be054027f101f2091e806ed03f81bc0c802f8e00ec05a02000e8064017fa0f4075837019a0bbd620f00386b103501980c98e0ae054029eaa00a403200a004f57358eb1011eb1009f883341760ad0550247c41d60bb05682901237403880af04e824404401900be3405702a006e027c6c5d105702a006e027,0x13b0133d12cd1269120611a2114b10f4109d10460fef0f980f410ef80eaf0e650e1b0dd10d870d3d0cf30ca90c6a0c2b0bec0bad0b710b320af30ab40a750a5d09c3093908ae083107cd0769070506a1063d05da0576051f04c80471041a03de039f037c033002d90290026b0239020a01cb01b3019b0183013a00f1008b004c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2e80270039740b4e022ba45a90115d22d3827804401ebb04f826c10c084e106e036019e09f048eb1039e5c09702e815c0ac03700f806000efd076036c1a00cf0668232740ba01f00f007602a009df805602a0082031ff06f034019e0ca06302bc1231e02f00f804001f009d8010006102e016009e020e046af02f815009e01f8f018409e03e010007c03400ec680ae0540104063e20d0060828012208c04447807c02000f804c01d2803c8124060029012001f58197438a0cc0647883b81d60e806802b41530007883941a00c50584d816c07601f00ec0700370134d816c07601f00dc04c016d6065d0e281963005802480a404001900a6b032e871400bf40be05d82a813403ad6065d0e282171b17e416c0ae02080fef808003e81e80f204d02280f3588580100079030815009e0490105e010007d03c81a00b0038f107703941a00c505863405702b0082031ee074839c1600af0560238115c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c0220094700b802000e8068019ac0cba1c502af14180051007c600b00380100064028007d6207902d01640331803c815406e02000f8067000b004101f00c003a01900468706701fc0de064017fc03801b20c804c64030413e09104781300839701740ae05600af5881bc0d206402780bf58197438a0d5d6205f02a013c03fac42c0080030815009e049022808003b55009e02f00780125806c01e00c005a02900658010006102f015408a020d006282c012208e042e3405b02b8150027940114070030014809800b0006082f81700ad0500246000e106f03601920c1048d5409701b807c02f01680a403e004eac70307303900cc064bc05c01f00f004001f00e806801c00c,0x13a2137d1358133312f412b8126f125711e4118e113710f81095104b0ff40fa80f440f050eaf0e650e0e0dcf0d790d2f0ccb0c740c420beb0bb90b700b3e0af20a8e0a1b09c4097b093c08d9080b07c1078f075f070806c90672060f05c30587053104f204a60474043503b50376031f02c8027f024001e90192013b00c8007c0000) else (if page < 14 then (0x1ac038a0ae04e01840ba04801771023c06102d807c0337e8ba20ac0540096e9027813809800f00563804d01d808003e01d00a6af07001a80cc0640306362e882b8150041018cb807c030017808c01d7804001e40e6068020f1028004101e00c00416003e81840bc05802080777816e0a004f826811d8008003f81d80dc05e02080f8060020c1052826412c0910447283141780b005682aaf008003c81d80ca04501c4700c205b01d808003a00cc505c02c01520a6042f0235784780c205401f00ec03e01d00b47009a03b0100074034019e060f00387e83c41dc0e806802c3fc1fa0f106e0334177ac42c00f804001840bc05a02800838a04d002d550e282a009804801470303901a80cc064cb813a05d01cc07c03c0154e817403e01e00ec04601a8e015408a03b010007c03b8006c02080ec05e02d01480823c05e01b80bc04001f00c803b5784781c00d402a013c07c02000f805801dac0cba1c5072f1028208003c81840aa03c01c008003b800bf03081540831c02e010404001d00a0033000fa06102e016009e04101f00e0041da8d5e06f032013c05f3a05d00f807803b019003401797017e09f01d00bb5883e00c205a02c8153880ff05ff903081780b005002080f80780300107883b81d80e8072035019e0c50580212fc08003f81e80dc04f020807fab1c0c0de06402780bf0010004f02080f8078038010007c0278004f02080f8078038018008003e013c002080f807803801800bc0460200076b108f01580a804f01f008003e01d0076b032e87142c008003081780b004f01065d0e285801c008002f0154041c5070835413e091d006602e01600ab054829812208e04402134484001c80cf05801f00e004cc680ae04f010407f55415809e016007aaa83f813c07e00f55507002780c001eaaa0e00540180051740130018aaa0fe04c01f803174013c01e,0x154d14e7149d145e141213bb136f132312d9128f124511ee11a5112810df1096103f0fe80f9f0f1f0ec80ea30e5a0e110d9e0d7b0d2f0cf00c970c400be90b860b220a950a6309e509a9095208d50889082507e6079a077706fb067e061a05ce055104d4045703d7035702f102b4022a01c401850146010700c80089006400250000) else (0x18d03880a802080c6aa83e01e0078038555054027805001eaaa0fe06401f8091abc1c007303075638195502fc11e072021010007f032015c09e03e010007c0091e02f00dc04001f00d003a5c07f02780f806002f015003bf419a0ad0548247c419e0af04882301117809402000f206701b80c0053e20b80548298148088d6065d0e283000c2051d006282c014009f048822358197438a0cf0580280132091f106682c0140099048823afc08003f81e40bc04f01b80bf5885801f008003081780a002000ee5f0e28107c41dc0d005f02bc14009104268033c18a0b00500244119dc0d005f02c015e0a00488213b818a0be05d82c015e0ad01d5d004c00dc04401700500132412208a044e783341600ad05002441095541f80e003e0182aa82b815002e01455507e02780f801eafc03700c805c014004d006482c015a0a0048823b4015a0a9050027c123e20cd054828013e091d005682a41400910475550640260090018aaa0c804f012003d5541500980140062aa82b815802e01655507002b80c002eaaa0e00560180059dc0cf06282ec16e0b005782b6b412208d0436282a412208a044cf824411e084afc0d0050023811004101880b40250007f83f41ea0cf05f02dfc419e0cd0548280122084cf048823c1095f8aaa012af048823c109a00cd05802a4140091047450218109de0ae05602ac11bac4ba009e042013c01e004d6217e07203500fe079032015009e04101f6b10bf03901a808003f81e40c805402780fafc08003f81e80dc05701f6b10bf035010007f03c81b80c805e02a00faf008003c81940b004501c5e0100079033816004f2e03700f805e02a014803af012406e02f010007c03201400758010006102f01600a001d97019c09e03e01800bc05200e,0x142113e213a31364132512f3122511ce116a112e10e5108110380fec0f960f300eda0e760e030dde0d7b0d250cc20c5f0c060bd70b810b420b030ac40a780a2209d909900947090808c9088a084b080c07cd076a073b06ff06d0065d060605b00581055c052d04d704b5047904200393030602af022201cb0181012a00bb00640000))) else (if page < 16 then (0x7141ce0c705f02e016e0b2b405602a00cc02400a00300138a0cd05d82bc15a091020eaf0b003f810006102c014009e0450106001fc0ec061027810407c0300178082c00cf04001bc0c20580278083fc1c80cf05782b413e0910424b819e05102780f806002f01371419a09f04880c7a01600a90530223b01600ad05502331b174415c0ac02080c6e8046013809801c008002c008c6c0b605702b0082036018d54094031814c09604702100ca04501c00c0052004cba1c507001a80cc060d406782ec16e0a004f82125c06e02780f806002f014801ef013605b02000f207402b80f80700370196b12aa047810805402780f806e02000f8012740ee07603ac1940ba01f00f007603700d5b020008203e01e00dc064030013007c0338008003c815c08203e01e00dc040019bc046010007903a012408a02000c8052f013605b02000f207603400f806e016f8078833415a0a904881e4082031017e002000dc061027810406002f013007f8185f81c808003f81f40c805702780fb000fe079037017808203c01b8082000b804101f00f006001d00d0066000fe07902780dc05e02000f80678a0e106682c015a0a805002601234104001f40f204902280c0052024fa079024811408203e01800740339e0cd065831414009904882128208003c816009203001480230010006802080b40520200045402000f204901800a4040019fa079026810405a02000e80526c0b603f81e407c03b01b809a000ff07e83b81c80de06a02fb8817e08f02000fe05b010007ef008003e81e409202900cdf02dc1640a904c821c06dc509d01ac07603700f80765806c02680c005a02900ec6006e029010007c0320058e01f40c202000e80680291c030813405a02000e80665007903380c005e0290126f033c1760b7050027c1090007f03841aa0c5050027ac80b405602a00e806c033e106782ec13e096048eaf07001e40b405900ceaf07f01840be054027fe83c415a0aa04882323805c01d807c03a019f107083701b00c1048df00fa079036016c08318030812405201d00cfe83c415a0aa05202474383300fa05d02b00763806102d80ec03a019,0x186b181417b2175b16db165e15fa1597153314f614ba147e143213cc137312cc1280122a11c6113b10ae10230f990f1c0e9e0e200da30d260ca60c360bc60b560ae50a740a0509a2093e08db0878081607b2074e06ea0693063d05e6058f053804e1048a043303dd0386033002e7029b024f020601bc0173012900df0096004a0000) else (if page < 17 then (0x2e8071003c01c00871015e0ad048eaf03901a80cc064011002800c004f107202f815e0a90470212000f1074035019e0c50580213fc1c20df06a4001e20ee072034019a0b0054f883bc1c80afe406f034019e0ca06302bc109c20df06a027f841be0d4067f883bc1c80cfeae072ff07883bc1c9fe0df06a033ffc1be0d404ffe83841ba0d6df06a033c13fb40d606a7503981c9c407f83f41ec0e1e201c406202ce106682c015e099048f0833c1600ad04c8247c41d80e80708304123abc2500fe07c01f80d406401800bc052024c6a13a05d00f804601d00d6af07001f40ba05602a0077c41ca0b805802a414d7e8ba212c05602a009a03c01800ab880ff07e83841bc09de200f71a071005c02c01471015a0a9048c7807c03b010007c03a01600760020008203c01b807c0320140047f83841bc0d405d827c12208e0427f835019e0b7050027c109978c6c0ba057027808203fcbc6362fc82e816c08003d010406002a01067832415a0a604b024411a088de06782f816e09f04d0228109d00b005682a4132091cb80c005702b0063c407802b00f007001600434019e0cd05802a4140091fd07603941740b005702b6e9046013c09c04c00e006e02201000780140080026082b4152041cbc0ba05b02b806602eba009e04e026010004101f00e006e0300100022e016e0b005682a412208dff07083041780bb05c02c014174013c09801b805f81197438a05a02b708324132096048dc02dc1600a9052024410f7804001fc0f205501b8067b51abc1e0070f606d033019004401200500180090007e83c41dc0e406483141600918003c41dc0e706482c012397438a0e502ae5d0e2833809c005,0x132e12ef12bf124c11f61192116310ff10d0106d103e100f0fe00fc80f990f6a0f3b0f0c0edd0ebb0e990e5c0e2c0de30d9a0d510cc40c6b0c120bc90b560b0c0af60ab70a870a2309b3094308ed0894080707a4074106f806b90662060c05b6050f04e0049403fa03a40341030202c30287023101da01a8013900c80071003f0000) else (0xed60fc07c0204083dac1fc0f80408106000fd078839019e0cd0587142000fd078838419c0cd060c001fe0f1076034018a0b0d620b603f81e40c805e02a010407803701800838a0af048813b5c1900c705f02e016e0b205380db2e04e817409e04e00f80780320154b00de06b01e00c005a024c705b02a014f0007883901920c506082bc12208e020f883841980c80628304123c502700c71b02b81580a802080c74018a0c1058027c122088f1072035019a0c506082c015c0ad04f0244108041bf00c102080c405fdc0cf06483141600a0048823809d97438a0d5067013afd17441580a802080c6e8830415c041018eb1030817c0a801fd625d02aaf102fc08003f81e40ba05bd5e5d02aa83800f205900cf6a3579740aab7c03e81e80f206101e0077ab1c0caa812e05702100c804f01f00ec06002f0026a830413e09803001078a0be05c02dc1600a904f824410f9e0c5058028012208fcba1c507f03380de02fd6212e037019007c03001780b405200ee004f018009e02f0078013c41c80d4062830414009904882381090007203841bc0d406803141820b0050024411dc80d4068033c18a0b00500264123c80d406803141600a004c824411de20e406a034418a0910426602c01580a004e026412208e0450213141600a0048823810b97438a085032db01e40dc06701f00e006e03201800bc01de80e406a03301900c505e02e0165978c6a0fa05e02c815409a01d6b109b02d80b405902280f80700370196803041760b7058028012208701b554027807c01e004e284e807c03c01d80c805401ae406782f81600af04200e806c02ce406782f81600af05682139019e0bb05802bc13e084e2030013e099048c001fa0e106a033c1920c50506a033c17c0a004f82641090007883b81a80d006282c0152084f1072033c17c0b70578244109800be05b828013e099e405b82bc1560a704272033c1600af0568298117dc0e405f02ec1600af0470213b81c80de06a033c192091042013b9019e0be05d82c015e084,0x171016d11692163b15d7158014e614b6144613d3137c134d12cf12791256120a11b4111010d1106110220fd60f970f580f330edc0e830e510dfa0d530d0a0c990c500c040b840b2e0ab10a1909a9093908e30866081d07eb076106f1068b060b059b055c04f80488043203dc039f033b02e50274021101c8017f012900c600560000)))) else (if page < 21 then (if page < 19 then (0x6b032e87140e406a03301680adc50a083c41c20ce06682800f205e02700fb2e87141fc0ce064017c03f4103c8194078038016804f781a80cf057028013e08e042010407ffe0f1066830413e091ff078830413e0910307f83c41a80c9060827c123c507883901bc0cc064030413e091042f141fc0f107203301900c104f824410a05ee283c419e0cc06402440be04ef1077039419e0c50580247501980c806283041740ae05682472e02e815c0ac04f027007c03001000338a0ee06f03501a00cf066824409df00ef07483901900a8d6214104001f40f206802a00ec07002000eff83381820980270132fc02a010007902480c0040019ce066030409c04cd6217c0bc02000fe07d03c81840a804101e7083381980c10270132000f1072035019e0c906282c011c08402765d0e284b81fc0ce01f00c005e0260075d0067030416c098027010407c02600fe3405b02b815008404001b809e04101e00c0040019e406d83041780bb05c02dc13409601d00db2e87142fc0fe04001b80bc03e01b8016fd174418204101600a31b17e41820bb053025806d7e018204101600a3811abc38811e030815004001f0075e01000790398160071abc1fc05f02a013c03f55008a0170050026e8155400f55025c06e03380f806002f01680380090007f83c41c80e106f035019c0c506082c015c0a00488212000f107703b01c80d406282c01220848c00dc04001f00c8050011e20d0057828013e091046554011f4107f03800fc060e202bc152091cb81c40570244082031d0e16007c033010006102f014004001dff07883041760b805002475807141980c8002c001820be05e02a4140091e283fc1c20d506082472e87141980c8032eb103f817c0a804fe283301900ac01600163803c010007402600c8c015408a038010006402d55025011801b80c005202601000640158d8ba212805b02b81580a803400c2000f107703941a00c5ba009e04e016c037740138098040017008203e01800800190005c02080f8070030010007402800cc505e02e81600ae0568217811abcba010007e83841be0d4068032414009102a010407c02000f807401d0007883b81c80d006483141820ad,0x18df187917ee1795173e16c11678162f15d9155b14d0146c141613a6132612b5126c11df1196113010f41067101e0f930f130e930dec0d620ce20c960c3d0bfe0b8b0b410af50ab60a910a11095208d4087d0827080f07d007a0075406d4067e063f05e8059e055f052004d6048c043503b5034202f802b9023901bc016600710000) else (if page < 20 then (0x6b00e284001e20ec068030015c0ac02080f8040005e284001fa0f807703a41c80e106a034019e0cd05882a0122084ba011e04f02600ae04f01f008804000e8003f41e20cf06282b41238d8aa80ae04f013c01e004c6855409702b81580a803f813c07c00e0024001fa0f107203841a80d0062830415a0910425d007083401800b0048823811804101f00dc061e20ea07202e016e0b00548292aa071025011801c00c005202000c802aaa07101f00f004881e00e004101f00c005201ed5e5d02aa83800c1fe0f107703841a80d006282c0152084c005f02dc13e099048c001fe0f1072035019e0c505802b41098d038809101700b3b587101e80e103f01f2f008003f81e40ca037014cb023804d022810406002d015008003a014e406a033c1940c9063030015e0a104f0270130084cf06482dc14c099047021f811abc2c007903081780a00410100077c81840bc04f024810407c03c01800838a04e024eb10be05e01f80e004001fc0f205402080f3c81840bc050024810407c03c01800838a0ff067833412204eed46af2aa04b80dc06401f00c005e02d00700123c07703901a80cc06402a00f804402000f805802400ec6c0b6057027808203fed46af2e9155413001880022810407603801780b4040005e2827c09d2e08c00f807003001780a804001900a001eaa050407c03b01c00c005e02d0100074032014e284d808203b01b80bc0320078e03b01a00cd065010407802000e8068033cc0c8063825f5019e0cb05702a014e09f04b8212aa04d825c12805b01b808a03e01c00dc06002f014f203841bc0d4062830413e09104201071a04d825c12805b02b815006e02280f807003001780a6e9155419c09802700625006502280e006002900465d0e283380ca04eba00c1047014401a0098e01840a204d02280f004001d00a4600c2051024811408201d00cd801980c804001840bc054028008003a0199b02d807c03801b80c8052019003de0100079034015408a038aaa1c507f033019007ee2835410b9741980c8062815408b9781740b604f010407f0007f83b81c80de06a02f81771c08d00f007402000f007402800c0056b103f81bc0c804fbc046010007903b012408a02000cf2035019e0cd06582f816e08401b7883b81c80de068033c17c0af04882133c1940bb057826811808b8403f81f40f607903b80da3805c01e008003a013,0x1b0f1a68199c191c18c5186c17df174716ad164a15ca153014f11474142b13ad136e132212cb1240119c114610c6104a10270f9a0f1e0ed40e3a0d880d3c0cf00c800c5d0bd20b380ad40a490a1a09aa0903088607d20786072f06f006a4063305cf054404d3047c0430040d03c1037503110293025401e3017300f600a0004a0000) else (0xe283c41a80d006002bc140099048dd10e203c0122041018eb832418c0a604f824411c087d8050027c13209104502131b174438a13605d02d815c0a8020805b2e04b81740b605702b015004f01f00c33c18a0b8050027c13409904b023aaa030010006c034010407c03001680a4049e20ec074033c15e091d6217e0b0035010007f03c81900c204f02280f804178078839c1a00cf064829811007d03c8106fc0fe07883a019c0cc06483141820ae056027812208003f81e40dc05402700f806fe20e806482a414c091ba01c406002440440170050012bf00dc03e0170050012e807101c205500ac700c205b01d808003a005d5e11807001e40b40250100064011d80bb05802b4122086b70500264128091043cc8244114089e106482c015a0a004c8247401600ad050026412208ee106a82dc14009904b4001fe0f107403401600adf106782c015a0a004c824411daa0c505c02801320968003841bc0d006682801331802280dc04001f00c8016f808003e81e40d604d0208076aa071423c11805b015009e038014808003e01d00d8066e8046013c09c04c016006fe20ee07203801a00cc06483141800b605802bc15009e04e026412208401072033c1920b705802bc13208e0468212aa833015e0a9048813357955438a0e006603200c1ca0c505802a4132091d620c004001840a004f02080f807001d00ce782bc1520a004c8246aa833019004c0245550660260098018cba1c5066032000bd00c505c02c0152085c6c13605b02b81580a801f00e006402c00b6ed2e807101e00ad0408106aa026412208900300137687101f00f007282dc102041ed45f906002e816c080037010407c03701800bc01d20044018009004001400900300138814107803300e004c0107102820f006601c00980200086b12aa071425c06e01f00c005e02d014803bc41920b805802a4148091ba01c40488070031fa0da066032c17c0bb0590268115fe0e406f03641a80d0067833018a0a004e024411d0007f83841b00d00628283b587102f00fd07082000f207403400e32e87141980c8035019b7687101c00910408106e815542740ba03d00f807803b8103f81071b17e4aa80c005b02b81580a803f813c08203e01e00c004000e0024001e20ec06803141820af,0x19d81967191b18b8186217e2176216f21665161c157514ea13dd1394132e12e212a3124c11d911901147111810c2106c10230fcc0f690f200ec90e720e0e0d5a0d010c0f0b920b460aed0aa40a1709ce098f0950091108c8083b07e2079607300689061a05c3055f04d2047c043d03cd032902d20252020601ba0154013200570000))) else (if page < 23 then (if page < 22 then (0x1800b602080f80760370180074032007aa81c5068030016c0b004f0270130091047010407c03a01b80c003c01d00d80280097e438a0c005782a4130091042010407c03000f807403797438a14106002ec15e0a904c024410804101f00dc03e01d00dc6008a03801b80a004402000f80740320160090040014006cba1c509b02d80b403e01c00dc04601fcf06282ec16e0b005782a4109550230038014808003e01900a0028009744aa81c509704701800ae05401b808203e01d00c003c01d00d806402997438a11e05e02ec16e0aa04d02600dc05a027810407c03c01d00e006001f007002800d97438a14101e00e004001d00d00640278004101f00c004e01d00c801f2e955038a12e03700f806e03001780b401d8d8bf21c508f02ec1700b704f02600b404f01f009c04001f007001f2e871423c0c002d010407c03601800a004e02200f807403201200800380157e438a0e106803001760ad054827812206e02080f806002f00f007403601900a50417406e027811407c03c01d80c005e02000f8074035ac4ba011e02b015009e03e010007c03a004cba5d00e2807c03a01b00c805c02597019e0c505802bc15a03a01b4d816c03e01c00dc046016cb80cf06282c015e0a904200e806d970ba01c507083401800b005782b015209c047023410804101f00c003e01b00c805ae807141c20d006002bc15a0a904f024408203e0180074033ac4ba00c004f021009e04502080f806001d00c805b2e033c18a0af05682a412203ad625d00e2830015c09e02080f806001d00ce342e8033c1800ae056013c08203e018007c03a0190068012e8033c18004f02080f806002f00f807403200a00255408c00fc070029010007c03a01b00ceb12e807141800ae054027808203e018007403355023c11802780f8070029010007c03a01900b6af31b174025c11e08c033c15c0a804f01e40b404f02080f806001d00c805802400a0024d816c07602d01580a803e01c00dc02c01200500240097402f809c04c02000fa074026811408203e01841010f883841aa0d0067031414009e04cf8838419e0ad04c8247c419e0c50548280132091ed61c40bc038416e0a9050026412208504001e40718d8ba212e09604a01a00ae05602a014009101f00ec06e030016eaf0a083f81f007e03e819006002f01680a4049c20cf06482d814009e04c824411c0848003c41dc0e4068033415e0a9ea073833c1960c905b02bc13c098048823810fe20cf06282a41400990488213b59ac0cba1c50a083f01f008001e00c005a029ed66b031a87142020f1070830008203e01b80c005fe20cf062828012208e042f883841920b00548280133c80cf06582e81600af05602a411c084d6065d0e284001c20de06782801337e0bc04d816c08003f81e40ac04f02280f807603801b807803100070837819e0cd0500267841ae0cf06282ec14009f04cf883841bc0d50628283401520a00488238119c507083401800b7055028013e09c04c82478a0e106803341800b605702b014009f04e0264123978c6c5d10e283841a00cf06602d815c0ac050027c138098048813c07c03c0187141c20d0067833014009f04e026012208ae106a034019e0cc06282d81520a004f8270130091e283841a00c005782b014009f04e026412374438a13609704a01f00c005f82b815009f040010406e0300168090030010,0x262925ac249d23e9231b225c21dc217920f920111ef51e751e121d851caa1bb51ab31a0119741901189b184417d116c21601155a14f4146713a612ff127f11e5114b102f0f7d0ee30ecf0e5f0e160dc00d190c4b0bb10b340ad00a3909d6093c0895083f07e9076c06f9062d05d60573052a04e1045603b102af0224018000f50000) else (0x65d2e8071423811804f027013003c01c0080018008bf00e406782f815e08e0420104063c08d5e16004001840a8050027808003a019aaa1c50428130091ac0cba1c506783301600a904882332f17e41740ae02080ff8a0fc07c02f01700b2042e3605702780fe04101fe36057027813004101f80631b02b815809e02080fc059abccb81c507003001600af04f026012208002080f8058028e406782dc1600af04f8213fc1c80cf05b82c015e084aa814102f013c08a03e01e008003e01d00d6af2e804702300e0060828412205f0278114082019e046af06002000c205f027811408203e0186342aa03001740b6025010407c03b018007403200e00265d2e8169caaa1c50b002000c20500278080033abcc6814107002d813c098027811408203e00c804b579740aa811e08c038013c098027811408203700cd540a082100bc04f022810406e01f00cca01dc0d006782ec15e0ad0488230070030014e5c077034019e0c506002ec15e0a904f026012208c042020008203e01e00e8033abc1c005f02a013c03fc50a082d80e405402080f807603701100740360190050012aa030010006e027810407c0300178074032004d5e11e070015009e03e01d80bc04001f00ec7009a03b010007c03a019aa80c004001b808203e01800bc03a01900700123803c015808003a019005eb032e87141c80cf05802441180888e00f004001d00c803c01755038a11c030813407802000e805000d1c030816c08201f00e80678a08002080f807803701900c004c01f00ce362fc84b81a80c105f02ec0dc03e01800bc05201f0076340e284b81a80c105f02ec1700b205702a00dc04101f00c005e00ecba5d00e2847813805e01f008003e0190075d00a0827013004501e00e004001f00780172e95f838a05a02a00dc03e01700565d2e8071413801f00d806402e012c6c5f909703501820be05d81b807c03601800bc01d8d02820c105d817807c03a01800bc04001f00c803b8a10007f83b81bc0be05d82dee8046013c09802280e006e02f014009c04402000f807402401000565d0e283800be04f00ff703401740b6057824411c04101f00ec06e031016807403401900b65d0e2850416c09e02080f807603700f0074036019e2850416c05402080f807603700e806c03201600267831416e0b005782b4152091cf06282ec1600af05682a4123974ba01c50a082d813c098045013c08203e01b80a003a0120087020e2850416c08a027810407c03701780a003e01d00c8058021c80d0067831417c0af05682465811c01e00c005a024010007402800bbf45d12aa04a02300ac05400e006002000c8050014004d605fa2e887142820ac05400f007403801b80c005c02000e80640299e0c505d82dc15e0a9048e282ec16e0ad0548247ac1960bb05802bc15a09a01d4b0078030016809003600bbf45d10e284b02500ac05400f0070030011e5d2aa071423c08a02780f804001f00e8028009974aa81c508f021409e03e010007c03a004,0x21ef214820d5204820091f961f4a1ef31ea71e4e1df51d341cde1c881bfb1b541ac71a13197918d2182b17ab1713161115c51506146c13df138812ee1297122411cd114d10f6106b0fb70edc0e4f0dc20d4f0cdc0c350b8e0b2a0a4f0a03092b088407df077c0719064b057d051a049c03e8030d02b7026e020b01b40127008d0000)) else (if page < 24 then (0x32e974038a0f807002a013c09c04001800a804f02080f8078030cbc65d2fc974038a14107f030410006e02f013c07c030017808003e01dff07083501a00cd0608280133c80e106a03301920c50608264122084020f1417c0bc05d82dc15409a8003841a80cf06682641236006002000c204f024811408202d014807f811974ba01c5060027813808002a010407c03c0180088009c50a080f807803b015008003a01a00665d2e807142820e004f02700c005402780f8078020ee06803341760af054826412208e04270034019a0c005782b413c0990488238108020bf00c005602a010006102f01700a00410184001c20d50678314132091027f2033c17c0af0568244109fe0e406782ec1600af0426af2e815502820e004f02700c0054027811407c03c01000132e05041c80d806b034019e0cc065032018a0af050027813809904882100bc04f022810407c030014df8057826412208d04400b0051ac4cba5d00e2847813808502780f804001fb002000c204f026808003e01daf05682a4132088043e5d0e283901c20cf058026412207ec906282e01600a9053026412c088d860fe070017c09e01fe284781c00d505c026411004f01f008003e00ee0465d2e8155038a0c004f027010005e02080f807803000700132e050419e0ba04f027009e04501f00f006002f010007c03bc5072038418209f0488210083974bf21c505d02d813004f02080f807001f00e8067901c20d406603141600ad050024411c084c680c10570104063abc2c00fe066032010006102a014009e02000e80672e974038a141070833c138098048810407803800600238a0e406a033c15c0a00488104063abcc6814107f83b81c00cf06002fc15e0a904c024409e04502080f0061abcc6814107f83901c00cf06002bc15a098048821009e04502080f0061c80d4067831415e0ad0500246f812c04001f40e804d02280f006002d014f142000e106a033c1920a004f826012374023009c04c0160082008a0837814009f04701140780380100074032005cb813a09702e815c0ac04001b809e04502080e0061c5070835019e0cc064828013e09c04c0247901a80cf06282c015a0a004882123004501c0080032016002eb10bf035010007f03c81900a803e017807f1a07142820c005b02b813c09802a010407c0300027141c20cf05f02ec14009f048f703501a00cf06282f814009f048c001fc0e106a83141820a0e406a033c18a0b00548280123c5070833c182091020c780bc04f01f00bc04001f00d5d0060027013005802080f8060008ed60fe07c03000dc05e02080f006fcfc2f80fc07c03c010007a0380170079fe0d406082ec13e0910427141fe0e407083301820bb0500244109c507f83901c20d406082ec1600a80500260122084e283941c00c105f02ec1600ae0548280130091e046af08f015009e03e010007c03200e005ff835019e0bb050027c1098d0ba0141067830016c0ae04f026009e04502080f8074030,0x21be20f020081fa51f1b1ec41e6d1de21d211ca31bfc1b7f1ae81a5b19f719a1194b188a174716e1165415f015a7153414c4147813e01312125111ed114610bc107d0fd60f220eb10dc90ce10c7e0bf30b750b1c0a8409dd095208e2088b07fe075706f30683062c05c9057f051b04a8043503b5035f02e1023c01a4011700c10000) else (0x38812c09404782300f004881e40e004101f00f007603801b80c005c020ba0555039f3f0e203f41e00e105781f80f8070ba05540e204a023c0c004880f8060029012008003e01d0050013880f007082bc13809103f01f00e002cf004881c4082030f0048810406002fed61c4070834014009f03f01f3811abc28208003e81e40b403e01d80dc04001f00ef6b37687101f00f004e820408341078032415c09e04881c008202e00ef02357871028208003c8168082019e046af0a083800b403e01d80dc04001f00ef1028205b020807c03a019fd070833c1920b704c82471b155025c0ae04f01b809e03e01d80c005e006002460092037010007c03a019e205041e00e105702000f2070027812408202e00f8043b59c08d5e1c40a08384100079027812407c038010007c03babcba055507801c38a0f004881079019c0cc062830415c0a904f0264122041,0xa4a0964093f08cc07fe07800744070806a205fb0595051704a4041703c0036a02c3026c01ba00f900ba008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1558 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11223 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000001100410000000001000000000000000000000002000002010000000000025981400100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11224 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11224 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11224 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11224 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11224 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11224 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11224 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11224 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11224 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11224 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11224 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11224 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11224 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11224 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11224 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11224 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11224 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11224 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11224 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11224 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11224 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11224 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11224 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11224 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 22, refAt (1536+i.val)<11224 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1558) : refAt i<11224 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11224, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1558) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11224, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1558
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf700cac021c032b008500cac0824032b01950134c214c04d30c270134c287404d305f10134c1eb404d306f70134c29840a55019586018065600aa0195853e8065603320195834280656024e0195828980656112a019583408065600d20195860280656125a0195833e80656070e0195836b806560ab6019584058065607460195816f80656083a0195855c8065610820195803f8065601de019581278065600c601958102806560b2e019581cd80656072e019581c980656074a019580f78065611c60195860b8065601fa0195855880656050a01958604806560a42019580ca809a60e4207268127c300c049f00550127c01a4049f0a7d0127c167c049f01ef0127c093c04d30a150134c21fc04d3067f0134c09a404eb0395013ac0e6404eb03fb013ac202c04eb0c190133c0fec04cf06d70133c0e8c04cf02df0133c107404cf05130133c210404cf0ab90133c01fc04cf00870133c305404cf0267013ac1bf4077d0269802a809a61806026981c8809a6124e026981038278204cf03a30133c0b7c04cf041d0133c144c04cf0ab90133c210404cf007f0133c03cc04cf00870133c005c04cf06d70133c0e9c04cf03fb0133c305404cf056d0133c150c04cf036f0133c174c04cf021d0133c0bdc04cf02fd0133c210c171d024f86018093e00aa024f80348093e0b2e024f81cd8093e072e024f81c98093e14fa024f82cf8093e049e026781008099e0efe026781c88099e072a026781cc8099e07f6026784058099e0ada02678133809a6140a0269807c809a6141202698513809a611fe026986138238a04cf0c030133c015404cf00690133c29f404cf024f0133c080404cf077f0133c0e4404cf03950133c0e6404cf0c050133c24b404cf03fb0133c1b5c04cf03a30133c0b7c04cf041d0133c144c04cf08410133c0e9c04cf0ab90133c01fc04cf01990133c021404cf00870133c1a1404cf08950133c1a0404cf02670134c0efc04d30c130134c1aec04d306db0134c1b7c04d30a5f0134c152c04d302b305324099e1572026786018099e0746026781d38099e083a0267802a8099e00d20267836b8099e049e026781008099e0efe026781c88099e072a026781cc8099e05be026782898099e10820267803f8099e14fa026780cc8099e0d0a0267844a8099e0d02026781398099e00460267807b8099e010e026780428099e00ca026780fc8099e041202678133809a610a602698611809a6143a026982f8809a60f5a0269837b809a614c2052a8133c300c04cf00550133c29f404cf05130133c1dfc04cf03910133c0e5404cf03990133c066404cf06850133c225404cf06810133c0e8c04cf02df0133c107404cf0ab90133c210404cf007f0133c01a404cf05970133c0e6c04cf03970133c0e4c04cf02090133c07bc04cf08e30133c305c04cf08510133c0a1404cf0c0901dd4093e1806024f802a8093e00d2024f82cf8093e0752024f81d28093e049e026781ca8099e0732026781fd8099e101602678133809a614460269847e809a611fe0269811a809a6140a0269807c809a6141202698355809a610ae026980e5809a613be026980e4809a6038e026981b3809a610be0269842c809a610ea026983d7809a606c604408133c300c04cf00550133c01a404cf0a7d0133c093c04cf03950133c0e6404cf0c050133c24b404cf03fb0133c1b5c04cf03a30133c0b7c04cf041d0133c144c04cf08410133c0e9c04cf0ab90133c01fc04cf00850133c021c04cf01990133c1a1404cf08950133c1a0404cf02670134c0efc04d30c130134c1aec04d306db0134c1b7c04d30a5f0134c152c04d302b305324099e049e026781ca8099e0732026781fd8099e0ada026786018099e00aa026780348099e1572026781d18099e074e0267820e8099e0dae0267816f8099e0a26026784208099e00fe0267853e8099e0332026783428099e112a026783408099e04e6026782e38099e041202678133809a6125202748133c049c04cf03990133c202c04cf05970133c1b5c04cf02670134c295404d308510134c09a4051b0c0701dd409d6024e02758601809d600aa0275853e809d60a260275844a809d60d02027581d1809d605be0275820e809d6157202758420809d600fe02758077809d600d20275836b809d60ab202758433809d6076a02758405809d60412027581d2809d6107a0275807e809d60b5e0275813a80a360446028d81328283204e700f30139c021404e705f7060d4099607f602658289809961082026581d18099615720265811680996062a026581898099613be026582ce809960f8e0265818b815da03330c0300ccc0e8c033302df00ccc10740333051300ccc2ae40333084100ccc01fc0333008500ccc0fec0333005500ccc01a4033306d700ccc0e9c03330c1500ccc066404cb078101df4093e00aa024f86018093e0722024f84938093e040e083e80ccc300c033303a300ccc0b7c0333041d00ccc144c03330ab900ccc21040333007f00ccc03dc033300f300ccc02140333005500ccc01a4033306d700ccc29f4033303a700ccc07bc0333080b00ccc3054033305f700ccc30440333002b00ccc1a04033306d900ccc17640333012500ccc286c033308cf00ccc06641839006980348215200ab0c03002ac0e8c00ab02df002ac167c00ab041d002ac144c00ab0841002ac0e9c00ab01ef002ac2ae400ab06ed002ac020c00ab0087002ac022400ab008b002ac307c00ab0c21002ac30ac00ab028d002ac0ebc00ab0265002ac1df400ab087d002ac24a400ab080b002ac209c00ab0273002ac0e6400ab02cf002ac27ac00ab0395002ac0e4400ab038d002ac0e2400ab05fb002ac093c00ab0a15002ac161400ab09ed002ac01540b5305a90250417ee059e05fb8045817ee011205fb8043817ee010a05fb81d3817ee0bf60c2582888309218570c210615c307c18570ab90615c300c185708410615c1bb41857008b0615c0224185700870615c020c185703a30615c0b7c1857041d0615c30ac074d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x24f842c8093e06c6044080ccc015403330c0300ccc0e440333092700ccc24a40efd019586018065607460195816f80656083a01958289806561572019584208065600fe0195804380656010a019581278065600aa01958034806560dae0195853e80656074e019581fd80656180a019580cc80656125a0195834280656112a019583408065600460195827880656032a026981df809a618260269835d809a60db6026984a0809a60dbe0269815982992032b03fb00cac15b4032b0c0300cac0154032b006900cac2ae4032b03a300cac0e9c032b041d00cac1b5c032b02df00cac144c032b084100cac01fc032b0a7d00cac0664032b068500cac2254032b068100cac09cc032b05c700cac008c032b) (ReplayFast.packedGroup 2 0xf98601803e600aa00f98034803e6033200f981ca803e6073200f98405803e607f600f982cf803e6075200f981d2803e6046a00f98502803e601f201c785048071e144601c7847e8071e11fe01c784ef8071e0d5601c7842b8071e039601c781b38071e039201c780e38093e10ea024f83d78093e10be))))
def a0 : List (Nat × Nat) := [(42,0x780244082030), (52,0xe201c4082031), (124,0xf004882040f2041), (202,0x1abc1e009104001e408201d), (204,0x32e03c0122041), (306,0x1dace8070235787101c207903a810405e01f), (307,0x1abc3880f80780274100079038010403e019), (313,0x3811abc28208003e81e407c03b01b808003e01d), (765,0x5d02aa07102820c004880f806002d014808003e01d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x285813a80a1608360285832480a160c620bf0813ac0eb404eb0199013ac10b404eb03ab013ac03dc04eb0ab9013ac155c04eb01c7013ac0d1c04eb03a1013ac0e7c04eb00e3013ac0ff404eb06a5013ac034404eb06e7013ac16e404eb06cb013ac22ac13050261800980986011e0261804680986011202618043809860792026184d880986007202618055809860c16026183b980986092e026180108298a032b009100cac021c032b008300cac0214032b01fb00cac0b8c032b01f900cac0b84032b023700cac2ae4032b01950130c10a404c300730130c008c04c304370130c1e3404c306c70130c07ac04c3021b0130c19f404c303870130c097c04c303ab0130c0eb404c30261013ac2f2404eb039102984097e00aa025f80cf8097e0252025f83c58097e0cba025f810b8097e03ce04e280cac07ec032b02e300cac0b84032b075b00cac0e4c032b005500cac2ae4032b025f00cac065404eb020b013ac271404eb0b71013ac20cc04eb0b6d013ac01dc04eb03c7013ac14e404eb095b013ac097404eb01d9013ac066404eb03ad013ac0cdc0b4d025d8160809760106025d8042809760742025d82e480976050e025d82ab80976158a025d81b6809760836025d828480eda032b025f00cac065404bb0087012ec07e404bb0ab9012ec0a1404bb041b012ec192404bb0631012ec097404eb0b97013ac0eec04eb0663013ac2cd404eb0013013ac227c04eb0735013ac09d41195025d820d809760c62025d83248097603f6025d81718097603f2025d811c8097600aa025d81d580976075a025d85f880976058e025d815380976059a025d82af80976158e025d82fe8097604ba028d818980a36073e028d80ee827e2050b00870142c07e4050b02e10142c1d6c050b03930142c0e3c050b00550142c170c050b05570142c19f4050b03870142c0984050b01490142c04a4050b01e10142c2e5c050b02750142c14b4050b053b0142c0e34050b03c70142c0f04050b03430142c09dc050b03c90142c0564050b033700b9409de03ea02778047809de010e02778041809de05c20277855c809de085a02778314809de0072027782b2809de129e0277838f809de14860502813ac015404eb0149013ac067c04eb0239013ac078404eb0653013ac2e5c04eb0129013ac13dc04eb01f5013ac03cc04eb0087013ac08dc04eb0ab9013ac1f0404eb08e7013ac240404eb0175013ac1d0c04eb0865013ac27cc04eb01ed013ac0e8404eb039f013ac2cd404eb0313013ac2aec04eb00d104aa4098603f6026181718098603f2026183ad8098607260261811c8098600aa0261855c809860756026181d68098615960261834f809860d7a02618322809860c3602618324809860c620261838f8098613ee0261859a80986127a026180558098603b2026185a680986078e0261829d80986028a09e2812fc07ec04bf075b012fc0e4c04bf0239012fc097c04c309c50130c20cc04c30b0b05b64097e00aa025f80a38097e0402025f80ca8097e033e025f83ad8097e0726025f811c8097e1572025f813a8097e0836025f835e8097e0c8a025f830d8097e0c62025f812f8098603c2026185cb80986128602618447809860776026181e380986045202618432809860cc60bfc812fc106c04bf0631012fc192404bf01fb012fc0b8c04bf01f9012fc08e404bf03ab012fc0eb404bf0bf1012fc0a9c04bf02c9012fc0b3404bf092d012fc2b1c04bf0b3b012fc1cd404bf0261012fc2c2c04bd0275802a809d6028e02758100809d601ee02758043809d60106027580fd809d6033e02758170809d60eb6027581c9809d604720275855c809d60b86027582ab809d60cfa027581c3809d604d202758094809d603c2027585cb809d612860275840f809d6067a027581c6809d6078e027581e0809d606860275840b809d6123e0275845f809d60742027580ac809d6079202758314809d61816027583e1809d604ee027581b6809d603660a688134c07ec04d302e30134c07e404d3075b0134c0e4c04d302390134c2ae404d303ab0134c0eb404d30acb0134c1a7c04d306bd0134c191404d3061b0134c192404d306310134c1c7c04d308690134c27dc04d309e70134c24f41669019580fa8065603f60195811b8065600aa0195855c8065607220195829a80656071a01958347806560a620195829d8065601f20195829c80656032a026982ab809a61196026980e5809a60a6602698127809a603c2026980ac809a6066e05a68127c021c049f00830127c0214049f01fb0127c07e4049f02e10127c08dc049f0ab90127c0eac049f00130127c2b04049f05b50127c08d4049f090b0127c0334172902358160808d605c60235855c808d60a9202358295808d60c4e02358177808d6096e093a80e5c021c0397008300e5c07ec039701f900e5c177403970a4700e5c005c0397054900e5c10ac0397090b024840656068a019582988065603f6019583478065600aa019580ca8072e0a6601cb80e38072e03c201cb80ac8072e066e05a680e3c0cac038f00f700e3c0234038f008700e3c2ae4038f03ab00e3c0eb4038f001300e3c0664038f03a100e3c17a4038f00e300e3c1a94038f077100e3c07dc038f023300e3c080c02a5019980ec806660386019980b380666034a0b2880cac0e34032b053900cac14c4032b01fb00cac1a3c032b01f500cac023c032b008d00cac0224032b008300cac0154032b019f00cac0b84032b023900cac08dc032b0ab900cac10b4032b062900cac1774032b0a4700cac160c032b0ba100cac26b4032b021700cac178c032b012900cac0784032b0b9700cac1894032b0a0f01d0403e60d1e00f9811c803e6046e00f9840f803e6161600f981d5803e6170203ac802ac300c00ab059f002ac015401f30069007cc066401f30395007cc0e6401f3080b007cc0ebc01f30199007cc0e5401f30399007cc300c01f30055007cc01a401f30a7d007cc167c01f301ef007cc03e4032b019500e3c2854038f087f00e3c099c0cfd) (ReplayFast.packedGroup 3 0x2b380f080ace0ca602b3827b80ace024e02b3852a80ace11be08e68146c0154051b019f0146c08e4051b01270146c07ec051b0b970146c2adc051b01490146c0784051b06530146c13dc051b075b0146c0e4c051b0ab90146c0804051b0c010146c223c051b09430146c2fec051b0a490146c08a4051b038d0146c0f1c051b021d0146c0e44051b0bfd04be40a16024e0285804680a1603f60285817180a1603f20285817080a160eb6028581c980a16071e0285811c80a16046e0285802a80a161572028581d580a16075a0285834f80a16156a0285855980a160a5a0285829d80a16071a028581e380a160722028581e080a1600260285834e80a160e020285833e80a16070e0285838f80a1604c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19f0142c1d6c050b03930142c0e3c050b02390142c0a14051b033f0146c0524051b04f70146c0784051b0b970146c194c051b0ab70146c22e4051b01ed0146c0a3405bf02b3016fc14b405bf053b016fc0e3405bf0391016fc0f0405bf0343016fc248c05bf0173016fc056405bf03c9016fc0f1c05bf003904a840ace00aa02b380a480ace033e) (ReplayFast.packedGroup 0 0x50b01270142c0234050b01fb0142c0154050b))))
def a1 : List (Nat × Nat) := [(42,0x3c0122041), (124,0xc685d00e285041760ae05682a413c0980488104074030), (202,0x3579a1cba01c50a0838415c09104001e4082030016007c03a019), (204,0x7141fe0f1070833c1760b7), (227,0x3b587142820f107083001780bb05b820008203e01d00c005e01f), (229,0xe046af2e8155028207902280f806e02f010007c03a019), (282,0x1c08d5e55408e03000f205a02b011408203e0180074032017), (295,0x3811abcba05540e2850418007902080f806002f014807c03a019), (302,0x34387142820fe05701f809003f01e00e005c029010007c03a019), (303,0x1180708370182091046010403a019), (304,0x6362fc95f8aa814106782d809e04501f00e006002f014808003e01d), (308,0x3579974ba057e0e284781e20e106803001600ae054810407c038018007c03a019), (314,0xe0665d0e285041e20e106002ec16e08003c819808203e01d00c005e01f), (315,0x1740afc1c50a0833818207902080f806e02f014807c03a019), (322,0x2e807142820e1057026412208003c810407c03a01800b003e01d), (345,0x1c20d4062830415c0ad04f0264122041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabd00c0c070c030304bd00c0c107c0303039f00c0c0c34030300e900c0c2914138d016b80fd805ae05c6016b8170805ae0eb6016b81c9805ae0472016b802a805ae1572016b80b58060601020181803e8060604160181803a8060600ee018180948060603c20181816a806060a7e018185b680606066e060880b5c07ec02d7005500b5c067c02d702e300b5c08e402d70ab900b5c021402d7008300b5c05ac0303019500c0c0e540303039100c0c0e340303068f00c0c14c40303053b00c0c060404bf0429012fc08ec04bf0129012fc2e5c04bf024f012fc1a1404bf0ab701594093e086e024f83c68093e03d6024f810d8097a047701fb011dc07e404770237011dc0eac04770bc901d64060600aa018180b580606032a018181ca806060722018181c6806060a76018180a2806060a62018180fd806060d1e0181804780606011a0181804480606033e018181708060604720181811b80606157201818142806060a6a018183428060601f2018181a28060612b60181829c806060a5e018181ba806060876018181b68060602ea018180c0808ee0252023b80f0808ee1786023b8480808ee03da023b8114808ee135a023b8195808ee02b2023b819b82cda0303068500c0c14c4030301fb00c0c1a3c0303023700c0c0eac030303ad00c0c2e04030301c700c0c155c030308cb0127405ae00aa016b80cf805ae0472016b80a1805ae05aa016b81d6805ae021a016b80e2805ae0c1e016b84b4805ae02d6018181058060600e60181803a8226a02d7023900b5c0b5402d703ad00b5c015402d7014300b5c071402d7096900b5c067c02d7010d00b5c183c02d708f300b5c03bc02d7009100b5c022402d7008700b5c021402d702e300b5c0b8402d7075b00b5c0e4c02d7038f00b5c08dc02d70ab900b5c1a7c02d7018100b5c08ec02d706c500b5c008c02d706c700b5c0e0c02d7037100b5c19f402d7038700b5c1c7c02d7089f00b5c2d9402d7054f00b5c087402d702f300b5c186402d7093d00b5c261c02d701d900b5c05ac05bf04fb016fc0bf405bf0877016fc223c05bf053b016fc088c05bf052d016fc0e3405bf03c9016fc1bbc05bf0391016fc1e9c05bf076b04bf40b5600aa02d580a180b56033e02d5827b80b56025202d580f080b560e3a02d5822980b56140202d5832980b5611d202d580c68239a030308f300c0c01540303014300c0c0224030301fb00c0c067c030302e300c0c07e4030302e100c0c1d6c0303039300c0c0e3c0303023900c0c08dc03030ab900c0c0eb40303010d00c0c07140303060f00c0c25a403030181016ac1a1405ab0127016ac214c05ab0ab5016ac22cc05ab050d016ac28cc05ab0457016ac122c05ab0759016ac110c05ab053b016ac0d3c05ab0213016ac13ec05ab01a1016ac14b405ab01e7016ac0c9c05ab0325016ac24f405ab09a9016ac2f7405ab045f016ac1d8c05ab0bd3016ac04d405ab08f501e4406060472018181d68060600aa018180a180606038a018184b480606033e01818086806060c1e018184798060605c6018181708060615720181834f80606011201818043806060106018180fd8060603f2018183ad806060726018181c780606046e018180fa80606030202d5829d80b56071a02d581e080b56070202d5844080b5602c602d580ff80b56079202d5831480b56148e02d583e980b560a0602d583ea80b5615f602d5848580b56004202d5816a80b7e0a5a02df82f981ff20303023900c0c0eb40303005500c0c050c030301c500c0c25a40303019f00c0c04340303060f00c0c23cc030302e300c0c0b8403030ab900c0c1a7c030301fb00c0c1d6c03030be300c0c2b44030302df00c0c0bdc030303c100c0c0e340303053900c0c256c030302fd00c0c11fc0303013500c0c221c0303045f00c0c1c640303013700c0c216403030181018ec0c5c063b08d1018ec0e6c063b061b018ec0ec4063b0ba7018ec2014063b01ad018ec1d3c063b01ab022d40c5e05820317804380c5e01060317804280c5e05c6031780fc80c5e046e0317855c80c5e15820317859780c5e0f8a0317828480c5e16ca0317817780c5e0c320572817ec076405fb04fb04f140bde03f602f7802a80bde033e02f7856880bde075a02f780e280bde021a02f7847980bde05c602f7855c80bde0d3e02f780a180bde011202f7804280bde0eb602f781c980bde047202f781c080bde0e5e02f7847580bde05ee02fd84f880bf616aa02fd81e4814e205ef07fb017bc015405ef0143017bc0eb405ef010d017bc071405ef0381017bc07d405ef0239017bc25a405ef060f017bc23cc05ef01fb017bc0b8c05ef01f9017bc08dc05ef0ab9017bc07ac05ef072d017bc148c05ef031d017bc04cc05ef01f7017bc2b6c05ef0457017bc216405ef0acf017bc2c2405ef061b017bc27640cad02df80fa80b7e05c602df817080b7e157202df834f80b7e075a02df804780b7e010e02df804180b7e03f602df80fc80b7e047202df811b80b7e072202df829a80b7e15b202df81c680b7e070202df839780b7e0c5202df852380b7e002e02df840d80b7e0fa602df828180b7e0a7202df80ff80b7e00de02df800080b7e121602df801081ff2032b009100cac021c032b01fb00cac0154032b019f00cac0b8c032b02e100cac08e4032b0ab900cac065405bf0685016fc049c05bf028d016fc0a1405bf0429016fc008c05bf06c7016fc19f405bf0387016fc0b7c05ef0149017bc13dc05ef01e1017bc2e5c05ef0653017bc2adc05ef08b9017bc0acc05ef01ed017bc14ec05ef083b017bc16cc05ef038d017bc07cc05ef021d017bc0e4405ef0811017bc24d412f502df801180b7e085202df80fd80b7e051a02df817180b7e0eb602df81c980b7e046e02df802a80b7e157202df81d580b7e075a02df834f80b7e156a02df838f80b7e0a7602df85b280b7e078e02df805582b7a051b075b0146c0e4c051b00550146c082c051b08330146c2db4051b01450146c2ad4051b03450146c0dec0759) (ReplayFast.packedGroup 3 0x19585858065606520195827a806560b0e0195858c806560a7e0195800980656166a019582da8065601a201958066806561026019582ab806560742019580ec80656149e0195827e80656035e085880c0c0b04030302e300c0c2394030302e100c0c2ae4030306a100c0c0eb4030300f300c0c023c0303008700c0c020c0303020900c0c07ec030301f900c0c08c40303023900c0c08dc0303005500c0c07bc0303039100c0c14d40303065f00c0c14c40303020100c0c2c2c0303032900c0c004c030307cd00c0c14cc030304f500c0c16d40303062900c0c291c0303001700c0c20e40303050300c0c1b0403030ad700c0c2b7403030b1700c0c242c0303002100c0c24f4030303b700c0c155c0303))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55012fc07bc04bf0ab9012fc019404bf0013012fc14e404bf0b35012fc16d404bf00d1012fc033404bf0813012fc155c04bf03a1012fc076404bf0199012fc13ec04bf04fd012fc0f2404bf09e3012fc0c6c1631019580fa80656010e019580fd8065600aa019580cf8065603f2019583ad8065607260195811c8065603de0195855c806560402) (ReplayFast.packedGroup 1 0x12fc07d404bf0087012fc239404bf0209012fc07ec04bf01f9012fc1d6c04bf0393012fc08e404bf))))
def a2 : List (Nat × Nat) := [(181,0x357974038a0e104882000f204101800b003e01d), (192,0x3579a1ccb85d00e285041a00c005702b412208003c810407c03a018807c03a019), (202,0x1974ba01c50a0838419e0bb05802b815a0a9048813c08203e00f8074032012), (285,0x32e07142820c005d00f8078030017808003e01d), (295,0x238118070830412204101d807c03a019), (303,0xcba5d00e285041c20cf05d82b415009102080f806202f00f8074032012), (326,0x1c507082b813c099048810407e02c), (362,0x1c20c506082bc122041), (382,0xff07883901c20cf06282c015a084), (395,0x65d2e8155038a141040013c09004101f00e006002900f8074032012)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9023c4024e05c6009380b58024e11ca009381708024e04720093800a8024e05aa0093855c8024e0d42009381d68024e00aa009381048024e038a009384b48024e033e009380868024e0c1e009380478024e010e009380418024e010a009380fd8024e03f2009383ad8024e07260093811b8024e012600d1829d80346071a00d181c880346078200d182f28034617c200d184408034602c600d180ff80346019a00d181e480346166a00d1831480346148e00d1800b803460fa600d182818034600de00d185a080346001e00d1848581ff2012702c10049c07d4012702e30049c0b84012702390049c0b5401270ab90049c1a84012703ad0049c0154012701c50049c25a40127019f0049c04340127060f0049c03dc012700870049c0214012701fb0049c07e4012702370049c0bf4012700930068c14d401a300cd0068c2cd401a30b330068c02bc01a307150068c227c01a306310068c232c01a3071f0068c0e8401a303870068c1a9401a3049b0068c19f401a304b50068c039401a305c302954024e0582009380fa8024e05c6009381708024e1572009383508024e00aa009381d68024e038a009380478024e010e009380418024e010a009380fd8024e03f20093811c8024e046e009383fd8024e1636009383978024e0bca009380ff8024e012600d181ca80346019a00d1859a80346166600d1838a80346113e00d181db803460e3e00d1828480346070e00d1856d80346121600d1833e803460bc200d182e181522012702c10049c0b8c012702e10049c2ae4012706a10049c0eb4012701fb0049c07e4012702390049c08dc012703910049c2b640127038d0049c18a401270a470049c005c012708390049c1f4c012705030049c01bc012705390049c00040127090b0049c00840ff9001580418005602d6001580fd8005605c600158170800560eb6001581c98005604720015802a8005615720015800a8024e00f6009380308024e00f2009384e28024e1066009383478024e16da009381468024e075a009381e38024e0332009381c88024e1616009383428024e0a72009381ca8024e05820093812e8024e017e064a800ac0244002b0087000ac020c002b0085000ac05ac002b08e5000ac0154002b019f000ac0b8c002b075b000ac08e4002b0237000ac2ae4002b00150049c04a4012701e10049c2f04012700930068c0f0401a300230068c093c01a306c70068c0dc401a306850068c19f401a302bb0068c07cc01a303870068c204401a3071f0068c239c01a30b650068c08741491009385e08024e0722009381048024e00aa009380cf8024e0472009380f08024e0ca6009385cb8024e02520093827b8024e01ee009380468024e010e009384728024e03f6009380fc8024e0eb6009381c98024e046e0093855c8024e0686009380258024e0d0a0093819f8024e156e009381bd8024e1246009381598024e1172009380ac8024e019a0093829d8024e11c6009380f68024e0792009383338024e078e0093854e8024e092e0093824a8024e003e0093800d8024e117e009383af8024e04f2009384858024e0042009381be8024e12920093813f8024e012603de8025c2f04009703910025c04a4009708e50025c08240097075b0025c0e4c009700550025c2ae40097004b0068c14ec01a308e30068c0f1c01a3033d0068c004c01a309230068c03341669004b80fa8012e00aa004b80cf8012e0472004b80f08012e0ca6004b80948012e09ee004b855c8012e103e004b83e08012e11ce004b85c58012e0e86004b80668012e03da0b34800ac03bc002b0091000ac021c002b0083000ac0214002b016b000ac2394002b02e3000ac0b84002b0237000ac0154002b01ef000ac2ae4002b03ad000ac1a84002b0181000ac1a14002b02c1000ac012c002b0437000ac2d24002b0429000ac1b14002b0023000ac0aac002b06c7000ac0dc4002b067d000ac0064002b00150068c0e1c01a303f70068c1c7c01a306b10068c2d0401a30b450068c2e1401a30b650068c0c4401a302d90068c153c01a304270068c155c01a3021d0068c0344032b093d00cac0f64032b07d100cac08cc032b01d900cac070c032b02e500cac10fc032b022f03704012e02d6004b81d68012e0302004b83428012e010e004b80418012e11ca004b811c8012e00aa004b855c8012e0096019581ca80656072201958414806560a6a0195832f806560a620195858580656002601958299806560bda019583148065618160195849e806560a5e019580ec80656038604f880c0c1d6c0303039300c0c08e40303005500c0c049c03030ab500c0c2acc11c5004b81d68012e010e004b80b58012e11ca004b81048012e00aa004b80cf8012e03f2004b83ad8012e0726004b811c8012e1572004b8025806060a7601818471806061052018181e380606050a0181800980606166a018180668060603860181827d8279a009703ad0025c021c009708e50025c0824009700550025c067c009701f90025c1d6c009702390025c2ae4009701810025c0a140097004b00cac0f04032b065f00cac14c4032b001300cac2cd4032b00cd00cac070c032b04fb04f34012e0582004b80fa8012e05c6004b84728012e05c2004b855c8012e0d42004b81d68012e01ee004b80438012e0106004b80428012e0412004b80fc8012e0eb6004b81c98012e046e004b802a8012e032a004b812f8012e078e004b829c8012e009602df80cc80b7e019a02df859a80b7e168202df859980b7e015e02df857880b7e0e3e02df82e480b7e070e02df835280b7e093602df833e80b7e096a02df807280b7e0b8608128066c0344019b00cd016fc033c05bf03a1016fc155c1025028585ec81912009702c10025c0b8c009708e50025c0b8400970ab90025c1a840097008f0025c021c009700830025c07ec009701f90025c1d6c009703930025c08dc0097053f0025c18a400970a470025c005c009708390025c1f4c009705030025c012c050b00010142c242c050b00210142c1ff400dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9380e28024e010e009384728024e03f2009383ad8024e07260093855c8024e012600d1834280346024e00d1842980346156a00d1853f803460a1a00d18245803460eaa00d1848b803460a7600d1845780346042600d181c680346064a00d181c88034608be00d1830d80346026a00d18468803460fb203c88049c0b8c0127016b0049c2394012702e10049c08e4012700150049c0b5401270ab90049c1a84012703ad0049c0244012700830049c0214012700550049c067c012702370049c024c01a304290068c1b1401a300230068c10dc01a3078d0068c1b1c01a301eb0068c086c01a3067d0068c1db401a303870068c079c01a3071f0068c138c01a30b650068c085c01a3021d0068c24f401a3) (ReplayFast.packedGroup 2 0x2b016b000ac0824002b0055000ac067c002b0239000ac0054012702d50049c0eb40127010d0049c07140127060f0049c25a4012700930068c082c01a300730068c01d411350093811c8024e02d6009381048024e00aa009380cf8024e002a0093816a8024e075a009380868024e0c1e))))
def a3 : List (Nat × Nat) := [(10,0x357974038a141070824410007902080b003e01d), (37,0x174038a11e07083041760ae04e024408203e01880b003e019), (102,0xcba1c507f017c09e01f), (192,0xe2838419e0ae04c8244082031), (322,0xcba5d00e2847813808502780f804001f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab900aec020402bb009100aec008c02bb06c700aec021402bb023700aec0e0c02bb00ef00aec023c02bb008900aec0e4c02bb03c700aec0f2402bb0a7700aec0b4c02bb07a700aec00e402bb076b00aec147c02bb02bb00aec006c02bb007100aec178c02bb030f00aec015c07c9013b8094804ee071a013b81c8804ee071e013b81c5804ee046e013b80ae804ee0792013b801c804ee0276016b8305805ae03da016b8009805ae0856016b8529826aa02bb015900aec0cdc0c11013b801c804ee0b62013b84a8804ee0452013b80ae804ee123a013b843a82642009700550025c05140097019f0025c08e4009701e10025c194c0097081f0025c2e5c009701290025c13dc0097038d0025c0e440097075b0025c0e4c009702370025c07d40097024f0025c1f04009703c10025c239c00970b8b0025c05d4009707430025c22fc009701ed0025c16c400970b390025c05640791003783ad800de0726003781c4800de078e003781c6800de07220037802a800de028a00378171800de05c2003781c7800de07160037811c800de1572003781d5800de075a0037803f800de00260037855a800de010e00378047800de00f60037824b800de172a00378012800de00420037801b8012e0b66004b83798012e0782004b85858012e0792004b800b8012e019e004b857a8012e0cf603b8801bc2ae4006f03ab001bc0b84006f02e3001bc01fc006f0087001bc0154006f0145001bc0e24006f038d001bc0e44006f03ad001bc004c006f007b001bc2e54006f0021001bc0094006f0497001bc0234006f0ab5001bc1a84006f075b001bc0e4c006f038f001bc0e2c006f0239001bc08dc006f06f1001bc19ec006f0079001bc0f04006f0345001bc00dc009703b90025c1c7c0097093b0025c033c009703c90025c012c02770b0b009dc071c027702f1009dc0074027703c3009dc155c027707b9009dc103c0277041b009dc1b3c0ae500cf811c8033e046e00cf85318033e01360b30803dc08e400f700cf003dc033400f7002f003dc076400f704fd017e400de157200378171800de0756003781d6800de05c20037803f800de00f200378043800de010600378009800de071a003781c8800de0eb6003781c9800de0b6a0037801b801ee009603c8803cc021c00f30013003cc08dc00f30429003cc008c00f305b3003cc02ac15bd004b80438012e075a004b81d58012e0722004b83ad8012e1572004b81e08012e068a004b80cc8012e038e004b80668012e0aae004b85ca8012e004a0812801bc004c006f05b5001bc00bc006f0239001bc18a4006f06c1001bc24f4006f069b001bc1af405f9002f811c800be046e002f828b800be0876002f8322800be132a069a800ac0154002b019f000ac0b8c002b02e1000ac08e4002b0ab9000ac05ac002b0209000ac0054005f002f001bc0b54006f03ad001bc01fc006f03ed001bc0434006f01c5001bc082c006f0073001bc183c006f0969044d400be02d6002f8472800be03f6002f802a800be033e002f8170800be0eb6002f81c9800be0472002f855c800be0096002f8105800be00f6002f8030800be00f2002f8039800be00ea002f84e2800be1066002f8347800be16da002f8146800be075a002f81e3800be0332002f81c8800be1616002f8342800be0a72002f8066800be0b92002f81d0800be072a002f82ab800be0836002f8324800be0d7a002f8322800be0c36002f844f800be10d2002f8390800be10d6002f80aa800be02fe002f8017800de006e013a80bfc0b0402ff02e300bfc2ae402ff050900bfc0edc02ff01bf00bfc2624136d015581a28055603ee015580108055617ee0155809c80eca0277041b009dc186c02770645009dc1af402770631009dc19240277039d009dc0b0402770345009dc0cac0277020b009dc07ec027701f9009dc2b1402770af1009dc1264027702a5009dc07a402770019009dc0e1402770813009dc0ef402770219009dc05fc027704cb009dc064c02770bf7009dc055402770989009dc284c0277013b02664012e002a004b80b58012e0412004b80fd8012e00aa004b80cf8012e05c6004b81708012e0eb6004b81c98012e0472004b855c8012e00fe004b827b8012e0252004b80f08012e172e004b83298012e0096018383428060e067e0183855b8060e05660183845c8060e11c60183807e8060e09da018381908060e0e32018381f88060e063e06e48025c01540097016b0025c0b84009700150025c2ae4009702e30025c01fc00970b970025c2f04009703910025c0654009708e50025c0824009701f90025c1d6c009703930025c012c030703c100c1c008c030700f500c1c140c03070b9500c1c0344030703c700c1c060c0a750195810480656033e0195811c8065603c2019583298065602520195827b8065611ca0195810e80656019a01958548824d20307033700c1c07d40307005500c1c07840307012900c1c067c0307023900c1c2ae40307081f00c1c1824030707c100c1c057c030708e700c1c03340307074300c1c07b4166900f5801b803d6006a024e8025c0b040097016b0025c0b84009700150025c2ae4009702e30025c01fc00970bc10025c0e44009700550025c0784009701290025c2394009701fb0025c067c009701f90025c1d6c009703930025c08e4009703430025c012c01eb0035007ac03d40307018300cac14ec032b08e300cac0f1c032b033d00cac247c032b001300cac248c032b015900cac1e64032b00cd00cac1f94032b070500cac1d7c032b062900cac005c032b052500cac0e84032b027900cac085c032b055700cac0db4032b060700cac240c0125018380fa8060e04120183802a8060e033e0183811c8060e03c2018383298060e02520183827b8060e03f2018383ad8060e07260183811b8060e103e018383e08060e11ce018380ba8060e13e6018380498060e042e018380c1806560bba0195832e806560e5a01958450803460a7e00d181e482372012701e10049c1e2c012706070049c0d4c08cd) (ReplayFast.packedGroup 3 0x7d30025c140c009706290025c01bc009700010025c00940097002103fe400de002a003781c4800de071a003781c8800de072a0037802a800de0eb6003781c9800de071e003781e2800de028a003780fd800de033e00378171800de05c20037811c800de046e0037855c800de078e0037801b8012e0252004b80f08012e172e004b84a38012e0692004b840f8012e11aa004b83298012e0102004b80428012e0106004b80448012e011a004b807b8012e0096013b809d805760782015d8011805760d8a015d80ae8057e066e015f80b98057e02be016b845f805ae0f32016b856f805ae0566016b81dd805ae049a016b84d382e8a02bb038900aec0e3402bb075b00aec0f0402bb02e300aec0b8402bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e500aec2c6c02bb072f00aec07fc02bb03c300aec0f2402bb004b00aec04ec02bb00af00aec1f1c02bb094900aec1a0c113d013b824a804ee092e013b8012804ee0042013b857a804ee019e013b833d80ee2009702e10025c2ae4009702e30025c01fc0097008f0025c021c009700830025c1a84009702c10025c005c009707a30025c20e40097) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2e100aec2ae402bb02e300aec01fc02bb00f700aec023c02bb008700aec015402bb03ad00aec071402bb014500aec1d6c02bb039300aec0e3c02bb038b00aec08e402bb) (ReplayFast.packedGroup 0 0xaec23cc02bb038900aec0e3402bb039100aec033402bb))))))
def a4 : List (Nat × Nat) := [(10,0x1abcba01c5070824410007902080b003e01d), (23,0x197438a11e042815809e03e010007c03a00e), (27,0x35787141c20ae04882000f204101f00b003e01d), (37,0xc005b02000f204f02080f806e029013007c03a019), (60,0xe2850419e04f01f00f0076030017808003e01d), (61,0x197438a11e078838419e0b0056817c09e03e010007c03a00e), (73,0x1f80f107083601a80cc0648304138091), (103,0x32e95f838a05a01b807c02e00a), (104,0x18d81820b6057010406c031), (122,0x11f070830412204101d807c03a019), (157,0x32e974838a13608f02d813005e01f00e006e02000f807403000e), (170,0x155038a0be05d82dc15a08400f8074036004), (174,0x174438a0fe06002ec15e0ad04c024410007902080f803e01d), (191,0x6b034384701e20e406a034019e0be05b82b410804101b0074034019), (202,0x197438a0f107083381820ae048817c06201f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25381268094e0e42025382308094e03ce025382468094e017e025381d88094e04a6025781cd8095e0bee062a812ac077413f1024d81d5809360472024d855c809360c8a024d8455809360c1e024d836e809360836024d82c78093603da024d80ff809360d4605ba8119c10a4046700910119c02140467038d0119c0e44046702e30119c1d6c046703930119c08dc04670ab90119c0f2404670aff0119c0b4c04670b210119c2bac046703830119c1b1c046704890119c1424046706b101fb405ae00aa016b80fc805ae075a016b800a805ae0eb6016b81c9805ae071e016b81c5805ae156a016b82e8805ae0df2016b8170805ae1572016b8171805ae00fe016b8079805ae010a016b81c4805ae071a016b81c8805ae072a016b80a2805ae078e016b80cf805ae0462016b811c805ae046e016b81e0805ae02d602338379808ce065202338585808ce0f9a0233827a808ce079202338395808ce0fa602338119809360e42024d82308093603d6024d8244809360d6e024d817d8093605de024d83c1809361026024d82a9809360aae024d835e809360cae024d81cf8093610d2024d80ee813e2046700550119c0514046702390119c08dc046703190119c10ec046706450119c296c046709950119c106c046705530119c089c046701bd0119c155c0467078901cf405ae0712016b81c6805ae0eb6016b81e0805ae00aa016b80fc805ae075a016b800a805ae0726016b81c7805ae0716016b855a805ae0ba2016b837c805ae05c2016b855c805ae05c6016b803f805ae011a016b8042805ae0756016b81c8805ae078e016b811c805ae046e016b80b5808ce1616023380cc808ce0786023383da808ce030602338200808ce0cf2023381c3808ce0466024d8575809360706024d838f82d32046702bd0119c1c7c15dd018380718060e04aa018381d08060e06da018383598060e083e025680b5c015402d701f900b5c0eb402d7001500b5c1d6c02d7039300b5c0e3c02d7038b00b5c2ad402d705d100b5c0b8402d70ab900b5c0b8c02d7007f00b5c023c02d7008d00b5c022402d7008300b5c021402d703ab00b5c0e2402d703c700b5c0f2402d707d300b5c05ac030703c300c1c16040307056500c1c142c030702cb00c1c2d140307067900c1c244403070387038f405ae075a016b8171805ae00aa016b80cf805ae071a016b81c8805ae068a016b80b58060e0e42018380fc8060e002a018383ad8060e0726018381c78060e07160183855a8060e0ba20183837c8060e15720183803f8060e010a018381d58060e028a0183811c8060e046e018381948060e09ea018383958060e08c2018380f58060e0912018384838060e15c20183817d8060e05de018381148060e01c2018380718060e01be018382a98060e12d2018384bf8060e05fa025880b5c0eac02d7005500b5c051402d7023900b5c191402d708ab00b5c120c02d7060f00b5c106c02d7058f00b5c1a8c02d7020300b5c07b40b7d015d80058057600aa015d80cf805760472015d8340805760d2a015d84368057602ba016b80a4805ae09ee016b80f0805ae0ca609ae80aec002c02bb068100aec1a5402bb012500aec26fc02bb005500aec067c02bb02e300aec07e402bb02e100aec1d6c02bb039300aec08e402bb023700aec2ae402bb03ad00aec01fc02bb010b00aec022402bb008d00aec023c02bb0a9f00aec005402bb053b00aec0e3402bb03c700aec0e4402bb015d00b5c1d9402d7075700b5c079c02d701eb00b5c2ef402d7018100b5c2a9402d708b500b5c1d8c02d7076100b5c122c02d7003700b5c087c02d7041b00b5c163c02d708d100b5c28b402d708c701e04057600aa015d80fc80576075a015d800a805760a76015d81c680576024a015d811c805760216015d854f80576011e015d8046805760112015d834a8057610da015d84df80576033e015d8170805760eb6015d81c980576046e015d810480576028e015d801b805760782015d80ae805ae0d0a016b80af805ae151a016b82d181ba202bf012500afc08e402bf03ad00afc042c02bf0a9f00afc1a5402bf089100afc005402bf086d00afc067c02bf0a8b00afc120402bf054700afc076402bf01c300afc24341421015d802a8057603f2015d81d680576002a015d804780576011a015d8042805760216015d834a8057610da015d809280576137e015d80cf8057605c6015d83ad805760726015d811b805761572015d80fa805760582015d85d68057600e6015d83748057603ee015d824480576090e015d80f5805760436015d822a805760cea015d80f380576042e06268039c0e3c00e7052d0039c14ec00e703c70039c0f2400e702d30039c00e400e70a290039c142c00e702cb0039c015c0ea1003781c7800de0a5a0037829d800de078e00378085800de10da00378092800de0f2a003783cd800de106e003780f9800de079200378514800de15ae0037801c800de057e0037833e800de0bc600378327800de070e00378073800de0e3e003781d0800de0d6609b0800ac0494002b0239000ac042c002b0a9f000ac067c002b0145000ac2ad4002b0757000ac1d34002b010505434002e0eb6000b81c98002e071e000b811c8002e00aa000b800a8002e0712000b81e28002e071a000b80a28002e001600378105800de00e60037803b800de0782003781e3800de0ace0037843881d4a001700150005c0e240017038d0005c0e44001700550005c1d6c001703930005c0e3c001703c50005c0514001701fb0005c067c001702e30005c0b840017038b0005c08e4001702370005c07bc00170ab90005c00dc001708f30005c0b54001703ad0005c01fc001706a10005c0434001701c50005c2ad4001700850005c021c001700910005c183c001709690005c2264001702fd0005c03340017015d0005c0f040017047f0005c008c001705b30005c04d4001703830005c1b1c00170b650005c003c0017000b00afc117c02bf067b00afc1c7c02bf020300afc0ee402bf0bef00afc2d2407ed) (ReplayFast.packedGroup 3 0x257012cc097c04b30401012cc19e404b30387012cc096404f30aeb013cc0e0c04f3071f05a640966057a0259801580966004e0258812fc051404bf0239012fc08a404bf0183012fc25a405f902598170809661572025981718096600fe02598046809660106025981d5809660eb6025981c980966071e025981c58096608020259833c80966070e0259838f80966169a025982c8809660c92025983158123204af03ab012bc08e404af01e3012bc10ec04af0645012bc22ac04af060f012bc1ce404af041b012bc163c04af06a3012bc07b4168d025381708094e1572025381718094e00fe025380798094e0106025380428094e075a0253802a8094e028a025381948094e06720253840c8094e142e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38f0119c0574046703c50119c0eb4046702550119c002c0467016b0119c07e4046700150119c0e2c04670ab50119c1744046706f90119c0b8404670ab90119c0b8c0467007f0119c0234046700850119c0eac046703890119c0e34046703910119c0514046703c70119c067c046702370119c07bc046702330129c094c04af03c3012bc1ed404af) (ReplayFast.packedGroup 0 0x46700550119c08e40467075b0119c0e4c0467))))
def a5 : List (Nat × Nat) := [(5,0xd5e1c5070824410007902080b003e01d), (10,0xe283c41c20cf056827c138091), (27,0x1abcc6c5d009b04b82500e106a033c1760ae05602a013e09104201e409e04501f00e006002c), (57,0x31b174026c12e05b02b81580a804c013c07c03b01c00c0058004), (174,0x357974038a0e1057024410007902080f805801d), (175,0x7141e20e106002e816c0ae04f8270132091), (181,0x1abcba21c5070830015c0ad04882000f204101f00e803c01d), (193,0x6af0e283f813c06f027812005e01e), (281,0x6af0e283841800ae04882000f204101f00c005801d), (294,0xcba1c506803001700b0054824410a08002080f806002f), (298,0x3f41e20e1067831415a091)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f811c8017e046e005f82788017e0bb6005f804d8017e0c16005f804e8017e1216005f80298017e127a005f802f804de109a013781fe804de09360137807280f9a007702cf001dc14c40077079d001dc004c00770205001dc1814007709f5001dc103c007700df001dc0e840077003b009bc178c0ad10061829880186002600618299801860c1a006184d680186084a00618305801860156006180288018614c604968005c07e40017075b0005c0e4c0017038f0005c08e4001700550005c002c00c301370030c082c00c3015d0030c1a0400c303c50030c018402d7012900b5c078402d702d500b5c182402d7033704e24018600aa006180a2801860416006180cf801860472006181d68018600c2016b80e2805ae12d20b148030c1d6c00c303930030c0e3c00c3038b0030c015400c303ad0030c2ad400c305d10030c07e400c306f90030c08e400c302550030c1a0400c303890030c0e3400c303910030c0b8c00c302e10030c08dc00c30ab90030c271400c308330030c2dc400c303c70030c2c2c00c301990030c0e8400c3025b0030c018402d7037300b5c0f0c02d7055700b5c0c4c02d707b500b5c021402d700f300b5c106c02d7057300b5c031c02d70551035b4057600aa015d80cf805760472015d80ae805ae075a016b80a4805ae09ee016b80f0805ae0ca60bc680aec1a5402bb012500aec082c02bb005500aec067c02bb075b00aec08e402bb001500aec2e7402bb0b9f00aec14ec02bb01c505ba404de00160137802a804de033e01378171804de03f201378170804de0eb6013781c9804de071e013781c5804de04720137811b804de1572013780ae804de02860137816a804de075a0137803f804de021a013780e2804de010a01378041804de012201378077804de0c1e013784b4804de02d6013781c4804de078a013781c6804de002a0137855a804de04aa0137817e804de17c6013781c8804de0df2013782e8804de04b201378214804de08fe01378216804de163a0137809a804de078601378443804de08be0137838c804de04060137809b8097e03ca025f842c8097e04f2025f812f809fe0912027f8284809fe084e027f8038809fe03d6027f825a809fe05b2027f83b6809fe0fa2027f80f3809fe0ae6027f83158123204bf02e1012fc00ac04bf0027012fc097c04ff041b013fc18ac04ff0557013fc138c04ff039f013fc01340c79025f83248097e04be027f8207809fe041e027f83a3809fe0f560572813cc08e404f30055013cc050c04f303ad013cc043404f3060f013cc1c6404f301e5013cc071404f3045f013cc080c04f30429013cc25a404f302e1013cc2ae404f302e3013cc01fc04f30091013cc021404f308f3013cc1ed404f30279013fc122404ff0509013fc109c04ff01eb013fc15cc04ff04b5013fc1db404ff062b013fc079c0c4d02798170809e6157202798171809e600fe02798077809e6075a0279811b809e6005602798013809e604f2027f82b9809fe041e025e813cc0b8404f30ab9013cc0b8c04f3007f013cc03dc04f300ef013cc020c04f3041b013cc163404f3062b013cc155c04f30627013cc178404f3070b013cc0e7c04f303a1013cc0aa404f307c902a64097e00aa025f83248097e0cae025f82078097e0e9e025f853581d1a04b30389012cc0e3404b30391012cc0e5404b30055012cc08e404b30143012cc0b5404b303ad012cc071404b30969012cc067c04b3010d012cc183c04b302fd012cc23cc04b302e3012cc07e404b3075b012cc0e4c04b3038f012cc2ae404b303c1012cc1fec04b30b1b012cc1cbc04b303c3012cc0f2404b30257012cc0edc04b301ab012cc07dc0a110257855c8095e0836025782ab8095e0742025784ee8095e101a0257848c8095e131a07c680d5c08e40357014300d5c0eb403570b1b00d5c07140357072f00d5c1794035708eb00d5c2ad40357001500d5c25a40357019f00d5c04340357060f00d5c186c0357065700d5c2ed40357086b00d5c276403570b0900d5c216403570aa700d5c20140357036100d5c1c64035704d300d5c06ac04af047d012bc061410b5016b811c805ae05aa016b81d6805ae00aa016b80a1805ae033e016b8171805ae03f2016b8340805ae024a016b800a805ae0eca016b8541805ae0eae016b829d805ae03ce016b80f5805ae071a016b85de80e4202bb000b00aec015402bb019f00aec0b8c02bb01f900aec0b8402bb075b00aec0e4c02bb038f00aec0e2c02bb023900aec08dc02bb0ab900aec057402d7038900b5c0f1402d703c700b5c051402d7016b012bc13dc04af0129012bc078404af0947012bc235404af0653012bc020404af0bc7012bc021404af0083012bc023404af0233012bc239c04af0a55012bc05d404af0743012bc240404af05d1012bc27cc04af01ed012bc08a404af0093012bc1bc404af048f012bc085c04af0679012bc2d1404af04e3012bc15bc04af0387012bc1c7c0b210233802a808ce028a0233811c808ce046e023380bb8237a02d7015d00b5c0e2402d7038d00b5c0e4402d7005500b5c1d6c02d7039300b5c0e3c02d703c500b5c051402d703c700b5c002c02d7019f00b5c0b8c02d701f900b5c0b8402d7023100b5c0e2c02d7023900b5c07bc02d70ab900b5c0eb402d7007f00b5c005402d70ab500b5c021402d7008300b5c03cc02d706f900b5c174402d7016b0119c095404670233012bc1bcc04af07cd012bc094c04af0721012bc095c04b30339012cc206404b30461012cc2ddc04b301e7012cc106c04b3048d012cc155c04b3062b012cc17dc073d025782148095e0122025780478095e010a025781c68095e0722025781718095e0eb6025781c98095e046e0257855c8095e0792025781698095e1372025785908095e113a025785758095e0706025783638095e0912025782848095e00ae03f68129c10a404a702390129c08dc04a7043b0129c191404a709050129c265404a7041b0129c0cbc04a705570129c28ac04a7039f0129c088c12bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x685012cc069404b300cd012cc017c04b30bcb012cc181404b30557012cc038c074101a5809380696033e01a580ec80696038601a5827d80696034a0259850780966121a025985fa8284202d702e300b5c0eac02d702e100b5c2ae402d706a100b5c01fc02d707b5018b405760a62015d8030805760026015d81c3805760de2067c809bc0b3c026f00f7009bc023c026f008d009bc022c026f0089009bc021c026f0085009bc0eb4026f03ab009bc08dc026f0391009bc14c4026f023b009bc004c026f06f1009bc19f4026f0387009bc1c7c026f0061009bc0664026f005f009bc1814026f003b009bc02a4026f0005009bc0144026f0b07027f4017e059e005f83ce8017e03f6005f80fc8017e0462) (ReplayFast.packedGroup 2 0x4b303ad012cc2ae404b301f9012cc0b8404b302e3012cc01fc04b30087012cc0eac04b30285012cc1c8404b30055012cc051c04b30209012cc1a8404b301fb012cc03dc04b3008d012cc022c04b30089012cc021404b3000b012cc08e404b30013012cc1bc404b3067d012cc0e1c04b3071f012cc05ac04b3))))
def a6 : List (Nat × Nat) := [(5,0x6af0e2838412208003c810405801d), (29,0x6af31a155025c12807f02b815007902780f806002d014807c014004), (47,0x1abcba01c50bf04b025011c07f02000f204f01f00e006002f01680a404402000f8074024005), (48,0x18d0afc13609704a023c0cf05b02b815004f02280f807003001680a404001f), (155,0xd5e65c2e807142820f1070830015c0a804001e407c03c01c00c005a029010007c03a012), (174,0x18d0ba013609704a023c0cf05b02b815004f02280f807003001680a404001f), (181,0x1974ba05540e2830015008003c810407c030014807c03a019), (210,0xff078838419e0c504e026412208e), (213,0xd6065d0e283c41c20cc06002ec15e0ad04e026812203a), (281,0x38a0e4066830415c0ad04f0244108041), (297,0x32e87142820fc06602c015c0ad054821410007901d80e004001d), (299,0x35885e01fc0c004001e409e04101e00dc052019), (300,0x3579974ba01c5070830016209104001e408203e01780a403e01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5310134c29d404d309ad0134c20dc04d300e301d0409660b22025982078096615d2049c809bc0494026f010b009bc2a7c026f01a7009bc067c026f0147009bc09ac026f0a8f009bc1c6c026f0443009bc2a14026f032303744039605c200e5855c8039605c600e5803f8039601ee00e5804380396010a00e581d680396075600e5800580396040a00e5802a80396033e00e580fc803960eb600e581c980396047200e5811b803960d4200e5812c80396026e00e580c08039611c600e584148039600c600e5834280396050a00e581608039604be00e5806680396166a00e5859980396015e00e5844f803960e3e00e582e480396070e00e5835280396093600e5833e80396096a00e58072809a60b860812812fc070c04bf04fb04f3404de04b201378170804de157201378171804de00fe01378043804de075a013781d5804de0016013780fc804de0eb6013781c9804de04720137811b804de00aa0137809b8097e050a025f83908097e04d2025f812f809e6078e0279829c809e604f2028d834280a36024e028d83b180a360ec2028d824580a36034a028d846880a36145a028d8066809fa04bf03ad012fc2ae404bf01f9012fc0b8404bf02e3012fc01fc04bf0087012fc0eac04bf0285012fc1c8404bf06a1012fc023404bf0055012fc004c04bf06f1012fc19f404bf0387012fc1c7c04bf025f0146c14e4051b016b0146c1a14051b01270146c1d8c051b07610146c122c051b041b0146c163c051b0a190146c246c0d45025f855c8097e0756025f81d68097e05c2025f81718097e00fe025f80438097e011a025f83508097e0026025f83788097e0cfa025f81c38097e0e3e025f812f80a3600f2028d807b80a360eb6028d81c980a360472028d811b80a36071a028d81e480a360782028d80cc80a36051a02a7832480a9e013602a7820d80a9e0d3602a782ab80a9e04ea02a782bd80e8204d30ab90134c07e404d300870134c0eac04d302850134c07ec04d303ad0134c015404d3019f0134c0b8c04d302e10134c08e404d3026b0134c1a1404d302c10134c09a4054f0acb0153c0e1c054f06490153c1af4054f061b0153c19f4054f08690153c0b1c054f02a7015fc0b34057f092d015fc223c057f0ac7015fc0f2c057f01dd015fc0c4c0b9501378171804de075601378170804de157201378350804de00fe01378046804de075a01378005804de00aa013780cf804de0472013781c8804de071a01378298804de047601378009804de0de20137833e804de070e0137838f804de046a01378135804de026e0538811ac14c4046b008d011ac0eac046b0013011ac1bc4046b0ab9011ac0b8c046b03ad011ac01e4046b01fb011ac022c046b0087011ac020c046b0085011ac0814046b01f9011ac0b84046b0239011ac08dc046b0685011ac2e04046b09fb011ac0b04046b0acb011ac10b4046b032b011ac0aec046b04f1011ac0b44046b05a5011ac2e94046b009b011ac242c046b0227011ac08d4057f0797015fc27fc057f0557015fc0f2c057f01dd015fc0c4c073d02bb816080aee0a6202bb817180aee157202bb856380aee159202bb80108122204d7012705594096605c6025981d58096605c20259855c809660d420259803f8096601ee0259804680966010e025981d6809660016025980fc809660eb6025981c98096604720259811b8096600aa0259810480966028e0259812c809ae0a72026b81c6809ae078e026b81c8809ae0026026b803c809ae0de2026b81e0809ae0cfa026b81c3809ae0e3e026b812f809ae0792026b80cc809ae019a026b859a809ae092e026b8342809ae03e6026b8093809ae1022026b8528809ae051a026b8324809ae012e026b804d809ae013a026b85d1809aa051b03ab0146c0eb4051b01990146c0334051b02e30146c0b84051b0ab90146c1a84051b007f0146c0234051b00130146c1bc4051b067d0146c0e1c051b071f0146c01e4051b01fb0146c07e4051b0bcb0146c09d4051b00e1049b4097e0026025f83788097e0cfa025f81c38097e03f6025f80fc8097e15ce025f80558097e172a025f824b8097e1216025f80108033a04b30055012cc051c04b30209012cc0b8c04b303ab012cc0b8404b30ab9012cc1a8404b3007f012cc022c04b30087012cc0eb404b3000b012cc07e404b30231012cc08e404b30237012cc04dc04b30285012cc1c8404b30259012fc097c051b02790146c1a14051b01a50146c0334051b028d015dc09fc05770649015dc176c057705a5015dc0aa40577009d015dc0c1c057707b7015dc035c0b29028d811c80a361196028d846880a361546028d835e80a360c36028d80ee80a36181e028d85fa80d3204ff02cf013fc022c04ff0089013fc021c04ff0b65013fc227c04ff0b07013fc125c04ff040f013fc24ec04ff02b1024e409e6059e02798171809e6075602798170809e6157202798350809e603f60279803f809e6011602798042809e6046e02798160809e61586027983da809e602d602798589809e60c92027982b9809e61272027985a4809e613b6027983d2809e6060e056a812fc2ae404bf0055012fc0b8404bf02e3012fc002c04bf007f012fc0eac04bf06a1012fc082404bf0147012fc04dc04bf0259012fc0eb404bf01f9012fc021c04bf0285012fc1c8404bf02cf012fc07ec04bf008d012fc022c04bf0083012fc021404bf0231012fc1d6c04bf0393012fc08e404bf0237012fc14fc04bf025f013cc1a1404f30127013cc069404f30aab013cc033404f30279013fc09fc051b08cb0146c2344051b0aa30146c186c051b06570146c0774051b086b054a409fe0116027f8043809fe16ca027f85838006a04f3075b013cc0e4c04f3053f013cc08e404f30237013cc2ae404f30649013cc025c04f3009b013cc027404f308f501434006e113e001b82078006e00360496812fc07ec04bf02e3012fc07e404bf075b012fc0e4c04bf0237012fc2ae404bf02c1012fc005c04bf0503012fc291c04bf0b13012fc242c157d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41f035940afe024a02bf811c80afe075a02bf802a80afe021602bf854f80afe034e02bf834a80afe157202bf817180afe00fe02bf81d580afe0eb602bf816080afe169a02bf84dd80afe01c602bf81e080afe106e02bf81d080afe0aae02bf835980afe0836064c8153c0494054f02050153c0e44054f038d0153c14c4054f05390153c09a4054f08cb0153c0a34054f06b30153c26b4054f07df05d540a36059e028d818080a3606060a70813cc0b3c04f3008b013cc022404f30085013cc0b8c04f30ab9013cc0b0404f30bad013cc2c4c04b1026981c8809a60a6202698085809a6034e02698092809a604d2027983ef809e6106a027985d5809e601c603a08134c0e4404d3038d0134c14e404d3) (ReplayFast.packedGroup 2 0x137c015404df02390137c07e404df03ad0137c042c04df01a50137c1d6c04df03930137c081404df06950137c04dc04df05390137c0f1c04df03ab0137c185404df01250137c067c04df02e30137c2ae404df03c90137c280c04df0a8b0137c2b9c04df03a10137c09bc05a3))))
def a7 : List (Nat × Nat) := [(13,0xaa811e02f013c07c037010007c014004), (114,0x6af2e807141c20c0057024410007902080f803e01d), (155,0x1e20e106a033c18a0ac054827c138091), (282,0x35798d0ba05540e285041e20e106803001760ae04c01e408203e01800b403e01d), (300,0x554094030008203e01c00c005202400e8064014004), (303,0xff07883841a00cf06282c0152084), (308,0xed665c09d04d825c128070835019e0ae05602a013e091042020009e04502080f8070030), (309,0x3c41c20cf06282a4132091), (311,0x1abccba5540e284b81c20c005b02b813e099048810407c03001680a003a004), (316,0x2aa05041bc0c0050027c11c04502080f807003001680a403a019), (319,0x155028205e027811407c03c01c00c005a029010007c03a004), (326,0xaa80c0040019408a04101f00c005a029), (339,0x3579970ba013a09b04b82500e106a033c1800ae054027c122084040013c08a04101f00e006002d), (349,0x18d0ba011c067830015c0ac027810407c03000f8074032004), (351,0x1abccba6352aa07141c20c004f824410004101f00e006002f0168074032004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b8086805ae00aa016b80a1805ae1572016b8171805ae00fe016b81d5805ae03f2016b811c805ae046e016b8340805ae0342016b80b580bc60d0a02f1809380bc610a602f180d280bc6091602f1806680bc6145a027e80d0c1a040343023900d0c0eb40343005500d0c07140343014300d0c25a40343010d00d0c067c0343060f00d0c022c0343008700d0c020c0343008500d0c0eac0343020500d0c0b8c034301f900d0c08dc03430ab900d0c0e44034302f100d0c049c0343085300d0c29fc034301a500d0c14340343048b00d0c22bc0343034f00d0c084c034301a10179c24f405e7032705ee40bc60d0202f1816780bc6038a02f1808680bc6028602f1834280bc6058202f1856080bc6162602f1840a80bc615e202f1829980bc60bb602f1844680bc6026a02f181018117a05170ab90145c0b8c0517007f0145c0214051700550145c067c051706a10145c2454051706810145c07ac051701250497409be021a026f802a809be0286026f8171809be058e026f8165809be059a026f8279809be0942026f8113809be03d6026f8242809be0a1a026f80ee809be0d0a026f81cf809be062605fc80afc015402bf014300afc2ae402bf02e300afc01fc02bf03ad00afc067c02bf01f900afc08e402bf015f0137c05a404df06810137c049404df07650137c24bc04df0a830137c079c04df01eb05de405a60472016981d6805a600aa016980e2805a60286016984b4805a6021a016980cf805a60c1e0169855c805a605c60169803f805a601ee01698043805a60756016980fc805a603460169829c805a602d2026f8342809be024e026f8429809be14fe026f83b1809be17a6026f8245809be0426026f820d809be0b1e026f8516809be1236026f83ba82b7202d3023900b4c015402d301c500b4c050c02d3096900b4c043402d3060f00b4c021c02d302e300b4c07e402d3023700b4c2ae402d301f500b4c086402d30b3500b4c087402d300cd00b4c05a4130d0219859980fd202d301f500b4c05a404330b6705e24068e010e01a380cf8068e047201a3811b8068e04d601a3812f8068e0d0a01a380668068e166a01a3859980fd202bf03ad00afc07e402bf023900afc015402bf039100afc0e3402bf053900afc057c03470695009b4057e00aa015f811c8057e075a015f81358057e0d0a015f81608057e033e015f80a18057e021a015f83078057e04be015f80e28057e0756015f81718057e03f2015f811b8057e1572015f83408057e0226015f80118057e0a6a015f856a8057e16a6015f840a82b4a022700850089c121c02270b650089c0bbc127900e581d680396001600e581028039603f200e583ad80396072600e5811c8039600aa00e580728044e0d020113834a8044e026e011384718044e00aa0113811c8044e03f2011380058044e040a011381d68044e01ca011383408044e0d2a0113809b8044e024a011380858044e153e011380d38044e05c20113855c8044e05c60113803f8044e0122011380478044e011a011380448044e0756011381188044e046e011381538044e04de011380898057e1196015f84688057e1546015f80ee8057e0a4e015f80d18057e112606568089c09bc022702370089c0b840227000b0089c0eac022703ad0089c2ae4022702e30089c01fc022700890089c02340227008f0089c0244022700e50089c1a04022706950089c0494022702390089c01540227010b0089c2a7c022701f90089c0814022701370089c0a9c022701a70089c03bc0227008b0089c067c0227075b0089c0e4c022702790089c0a34022706850089c0694022702d90089c0b7c0227053f0089c2a2c0227015f0089c1e5402270a930089c07cc02270113010cc216c043302190145c03ac0517051d0145c193c0517003f0145c0e14051706cf0145c19240517028b0178c246411e900eb807580bc601ce02f1840980bc607420556816fc0eb405bf010b016fc069c05bf0695016fc049405bf07df016fc1ba405bf05a3054640b66059e02d983ce80b66057e02d9816880b660c9202d982ed80b6600a605948168c18540bfd02bf807180afe074206b28137c08dc04df02e10137c002c04df03ab0137c0eb404df0ab90137c0b8c04df007f0137c022404df008d0137c023c04df00910137c039404df06810137c1a5404df01250137c08e404df00550137c042c04df0a9f0137c07e404df02050137c04dc04df02a70137c069c04df019f0137c1d6c04df03930137c14e404df038d0137c0f1c04df026f015fc232c057f08d1015fc0afc05a306850168c2a6405a30aa10168c0f2405a307df0168c1ba405a305a3054640afe00aa02bf811c80afe03f202bf810280afe0d2a02bf809b80afe046e02bf855c80afe058202bf815f80b4603ba02d181cf80b460f6602d183de81b32057f01f5015fc0e6c057f0695015fc0494057f0055015fc067c057f0231015fc08dc057f0bb1015fc1054057f0657015fc0ec4057f01a3015fc1ef4073d026f83ad809be0726026f802a809be0472026f80fc809be040a026f81d6809be0d02026f834a809be026e026f829c809be078e026f811b809be0756026f855c809be05c6026f803f809be0112026f8046809be011e026f8048809be024a026f8085809be153e026f8153809be034e026f807b809be0116026f8042809be0ae2026f813780afe054202bf832480afe058602bf827880afe0bb602bf800380afe175a02bf84e080afe013602bf804e80afe083602bf82c780afe0ce602bf802980afe0d6e02bf84c780afe0d0a02bf82ab80afe080602bf817d80afe034a02bf81d080afe0af603da8137c1d6c04df03930137c015404df02390137c07e404df02050137c0eb404df06950137c04dc04df05390137c0f1c04df038d0137c08dc04df03ab0137c2ae404df02e30137c01fc04df00890137c023404df008f0137c024404df01250137c042c04df0a9f0137c0a9c04df01a70137c067c04df02bf0137c1a1404df026f0168c1f7c05a306e90168c168c1519) (ReplayFast.packedGroup 3 0x60f00b4c0b8402d30ab900b4c0b8c02d3007f00b4c020c02d303ab00b4c081402d3023700b4c05a402d7039100b5c0e3402d7066b00b5c09ac02d7025f00b5c1a1402d702c100b5c044c02d7002300b5c2b5402d7062900b5c24f416ad015f81708057e0756015f80728057e0516015f855c8057e05c6015f803f8057e0116015f81d68057e0016015f80af805ae1196016b838f805ae04de016b833e80e1a02bf03ad00afc039402bf010d00afc0b8402bf0ab900afc0b8c02bf007f00afc002c02bf020500afc015402bf019f00afc07e402bf023700afc057c02d7016b0178c049405e301a70178c2a0c05e302790342405ae05c2016b8005805ae040a016b8072805ae02be016b8100805ae075a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c500b5c050c02d7096900b5c067c02d701dd00b5c23ec02d706d500b5c201c02d7051900b5c195c02d701b500b5c23bc02d7085900b5c0d740bc9016981d6805a6047201698092805a60d2a016983f7805a61506016985d480d3200cf000b0033c057c00cf006700b4c08e402d303ad00b4c039402d3010d00b4c015402d3019f00b4c050c02d3) (ReplayFast.packedGroup 0 0xb5c08e402d7))))
def a8 : List (Nat × Nat) := [(51,0x6af2e8155038a0e1060024410007902080f803e01d), (114,0x357974038a0e106002b812208003c810407c01d), (117,0x197438a0fe03c81dc0b4037), (137,0x6af2aa05041fc04f02280f807802000f8074034014), (175,0x357974038a0e1060024410007902080f806001d), (180,0xe283901c20d006002bc15809f04e0244108031), (181,0x1ac038a13a07e83c41c20cf057827813809101f00f006402a), (208,0xd5e65c2e8155038a141070830015e09e048810407c03801800b405201d), (209,0x1974ba05540e285041e20e106782c015209c048821009e03e01e00e004001f), (268,0x5d02aa0504138098042013c08a03c01c008003e00f), (325,0x2e803841800af048820009e04101f00e003a013), (351,0xd5e0fe037819009e02f), (360,0x55409701b809e03e01780b4052004), (364,0x6af32e955038a12e09604a01fc079032013c07c03001780b405201d), (367,0xe283841a00c005b82b815809f04e0264122084)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3580f6800d607220035802a800d604720035827b800d60292003580cf800d603c200358329800d6178e00358340800d605aa00358094800d603f2003583ad800d607260035855c800d60d0a00358160800d6166a0035801a8039e01ea00e781e08039e068600e780b98039e02b200e7829f8039e148200e784988039e042e00e780f38039e0f1600e7832e8039e031604088072c04a401cb01490072c067c01cb04b30072c1c6c11cd00d9834280366046e00d980438036604320b348021c0154008702390021c019c008704f70021c05240087019f0021c0784008706530021c2f1c008706810021c0b5400870b970021c04a40087000b0021c0b8c008702e10021c08c400870ab90021c0204008700870021c022c0087008d0021c0394008708cb0021c010c01b30ab7006cc22cc01b301ed006cc196c01b3071f006cc0e1c01b3067d006cc0b1c01b302cb006cc13cc01b306f1006cc128401b3042f006cc089c01b301eb006cc098c01b3084f006cc24cc01b304ed006cc0db412c1004381718010e05c20043855c8010e0102004380728010e11a2004380438010e0106004380428010e00aa0043811c8010e09ee004380a48010e033e004380f08010e0ca6004385e38010e0d020043816a8010e172e004380948010e03f2004383428010e049e0043802180366072a00d980af803660c3600d981dd8036603da00d980da80366019a0b348021c1a14008709390021c03bc0087008f0021c0234008700870021c020c008706810021c05240087019f0021c08e4008701e10021c194c008701290021c13dc008702370021c0e44008705350021c14c400870043006cc080401b300d90073c1e6401cf00e70140c07b4050306f10140c196c0503067d0140c0e1c0e3d00e781678039e011600e780448039e025200e782298039e08ae00e7845b8039e03d600e780f38039e043a00e782508039e093a00e7802e82caa01b30129006cc24741711004381a18010e071a004383428010e0d02004381158010e03de0043829c8010e067a0043848f8010e1246004380ac8010e0742004382998010e01ce0043840a8010e148e004386058010e0dc2004383278010e0f9e004382de8010e008600d9806c80da201cb008f0072c023401cb008b0072c022401cb00870072c015401cb02390072c13dc01cb01490072c067c01cb01e10072c194c01cb0bc70072c1a0401cb02d50072c2e5c01cb01290072c0b8c01cb02e10072c1d6c01cb0ab90072c039405030ab70140c22cc050301ed0140c06d4050300a70140c09bc050302770140c14e40503005f0140c08a4050302f10140c1814050302f30140c274405030281017bc0db417f102f3811b80bce019a027e8178c0b3c05e302370178c192405e305db0178c169405e302a90178c106c05e3058f0178c0c1c05e30423024f409de0726027781c6809de078e0277845f809de15ce02778247809de079202778027809de0782027780ac82cb204df02390137c067c04df01290137c2adc04df01b50137c052404df01e10137c194c04df08b30137c07b404df033f0137c03f404df0a9d0137c13b404df097b0137c0c8404df04970137c11cc04df01f30137c1b9407e100a780948029e00aa00a780cf8029e029200a7811c8029e03c200a783298029e172e00a7827b8029e178e00a7855b8029e116600a780f68029e05aa00a781028029e05c600a780fc8029e046e00a781c88029e071a00a782988029e02a600a7829c8029e00be00a781148029e0ce200a784d68029e068600a780ac80dea00bf02cf002fc113c00bf044d002fc089c00bf0223002fc184c00bf049f002fc128c00bf000502bf400ee071a003b829c800ee0a62003b8496800ee0ae2003b807b800ee011a003b8045800ee0112003b8042800ee046e003b802f800ee04fe003b8302800ee007600a78053809be000a026f8028809be004204fe80dac0524036b019f00dac0784036b065300dac04a4036b04f700dac21d41269015380948054e00aa015380cf8054e02920153811c8054e03c2015383298054e172e0153827b8054e178e0153855b8054e11660153819f8054e05aa0153855c8054e09da015386008054e111e015380f58054e06420153847c8054e14920153838b8054e12ca015382398054e09aa015381f48054e0852015381a18054e07e2015381968054a01cb05710072c021c01cb00830072c021401cb00550072c08e401cb04f70072c052401cb019f0072c078401cb06530072c2f1c01cb06810072c04a401cb02e30072c07e401cb02e10072c2ae401cb06850072c0394036b015f00dac07b4036b0b3500dac0874036b047b00dac1144036b021b00dac085c036b05d900dac2b6c0bc1015f80418057e010a015f82298057e08ae015f80f58057e03ce0b7e8072c015401cb02390072c13dc01cb01490072c067c01cb01e10072c194c01cb0bc70072c1a0401cb00850072c020c01cb06850072c093c01cb092d0072c19f401cb03870072c023401cb02d50072c2e5c01cb01290072c0b8401cb0ab90072c0e4401cb05350072c14c401cb03430072c039402bf027700afc14cc02bf015900afc0cdc02e500e581a180396071a00e5834280396125a00e582b8803960d0200e580f080396025200e5811c8039609ee00e580a480396033e00e5811b8039603de00e5829c80396067a00e5848f80396124600e580ac803960f3200e5829980396111e00e5852380396045200e5821580396095200e582478039600a20b268033c002c00cf02050033c015400cf019f0033c0b8c00cf01f90033c0b8400cf02390033c2ae400cf03ab0033c0eb400cf007f0033c024400cf00e50033c050c00cf010d0033c071400cf060f0033c25a400cf028b0033c057c00cf01690033c1a0400cf006700dac232c036b08d100dac1c7c036b038700dac19f4036b02c700dac0b2c036b02cd00dac05ac036b039f00dac0c4c036b03cb00dac0b04036b068500dac049c036b026b00dac1d8c036b066b00dac0e440719) (ReplayFast.packedGroup 3 0x75b0021c0e4c008702390021c08dc00870ab90021c1a04008709c50021c20cc00870b710021c1a3c008700770021c0664008703a10021c0e44008703c70021c155c008703950021c106c008706bd0021c19140087061b0021c21a4008700430033c051c00cf088f0033c077400cf028f0033c0c4c00cf07b30033c1f440ae5004384ad8010e04ba0538801ac002c006b0205001ac0154006b019f001ac1d6c006b0393001ac08e4006b0067001ac0524006b04f7001ac0784006b0b97001ac0b54006b0653001ac2f1c006b0681001ac010c006b08e3001ac18e4006b0063001ac0cf4006b0391001ac0654006b00e5001ac00d401cf00fd0073c13b401cf03210073c11cc01cf03f10073c0c7c0dc9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910073c1a1401cf03c70073c155c01cf01270073c09ac01cf041b0073c14e401cf061b0073c0b3c01cf086b0073c2a6401cf01dd0073c0a3c01cf03130073c2ecc01cf07bf02b94019e04720067802a8019e024a0067834a8019e034e006780858019e153e09768021c0b04008700ef0021c020c008700550021c067c008702e30021c0b840087) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2e30021c1d6c008703930021c08e4008702370021c0154008700670021c1a04008709c50021c20cc00870b710021c1a3c008700430073c01dc01cf01990073c0e8401cf) (ReplayFast.packedGroup 0 0x8700f30021c022c0087))))))
def a9 : List (Nat × Nat) := [(26,0xd5e5d00e2838412208003c810407c01d), (29,0x6af31a1740aa81c50a083f815c0a804001e409e03e01e00e006002d010007c03a00e), (33,0xba01c50a0838419e0ae04882000f204101f80c005a01d), (47,0xaa812c09404001e20ee06802c007803801800b405201d), (51,0xe2838419e0ae04f824408203f), (83,0x65c2aa071426c12e09604a01c20c104c824408203e01c00c005a01d), (108,0x1974ba05540e28504138098042017809e03e01e00e004001f), (114,0x3c41c20c506082a412208e), (169,0x32e07141c20c105602a4138099048810407c030), (175,0x1974ba01c50a083401600a004f027013009104700f0070020), (218,0xff07883841a80ce062830415c091), (311,0x197438a11e078838419c0c105702a413c09904880f804001f), (315,0x1978cba5f92aa071425c0fe06a03381820ae01f00c005a00e), (376,0x65d0e284b02500e403c80f007003001680a403a005), (377,0x32e955038a14107f013c07c03c01c00c005a029010007c03a004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7581c8801d603f200758118801d6071e007581c5801d604720075802a801d600ea021580938085604d60215837d808560786021583ce80856042a0317833c80c5e070e0317817b80c5e034a031780ca80c5e0e3e031782c580c5e0ab6031784c080c5e0c36031782ab80c5e04360317843580c5e0a4e0aa2817bc07b405ef00430390408560eb6021581c98085600160215810280856006a021583f48085605c20215855c8085605c60215803f808560112021581c480856078e021581c78085600aa0215811c80856075a021581358085607860215837d808560f3a0215804680856010e021581d580856071a021581c88085603f202158118808560d420215803c808560026021581e08085600860215839080856034a0215806680856172a0215824b808560042021580f9808561022021580ca8085601c6021582d880856042a02f781e480bde0c9202f7813a8106a01c702390071c08dc01c700e3017bc0afc05ef009503bc4085603e60215840880856075a021583908085607560215800980856024e021580fa808560602021581c68085607220215802a80856033e021583ad8085607260215811c80856157202158383808560b62021583ee808560b7602158029808560792021581e88085603fe021585058085606560215819d8085614a20215826b808560296021581bb808560f760215843580856042a02f781f580bde06be02f784348064a032b02e100cac2ae4032b02e300cac01fc032b008d00cac022c032b008900cac0eac032b023700cac0a3405b1007581d5801d605c20075855c801d605c60075803f801d6011a007583ad801d6072600758005801d6040a0075801a801d60fd2007581c4801d6078e00758180801d6010a007581c6801d607220075802a801d6033e007580fc801d6071e007581c5801d600ea019580a380656032a02f7837c80bde0ba202f7833c80bde01ea02f7814780bde070e02f7838f80bda060302c90180c0b2c0a1502f781d680bde075602f7811c80bde04c602f785a680bde04be02808147c08dc051f0ab90147c1924051f04f10147c001c051f02a90147c1adc051f06270147c0bec0c550281811c80a06046e028180c180a06012a02be8131c0eac04c701e30131c191404c708ab0131c2d3404c7041b0131c163c0d450195802a80656028e01958170806561572019581718065600fe0195807b80656011a0195804380656075a019581d580656071a019581c880656033e019583ad806560726019581c78065607160195811c80656046e019583508065600f20195800980656078201958378806560cf6019580ca8098e07720263838f8098e04ba0263812f8098e019a026385ca8098e092e026380128098e0042026380678098e07920263819c8098e04c60281820780a060c920281804d80a0608360281834d80a060aae0281813a80a060af603a08131c0e3404c7075b0131c0f0404c703ab0131c004c04c7008d0131c021c04c703910131c0e4c04c70ab90131c2b9404c7001d0131c12a404c708130131c038404e9025d80f182c02032b02e100cac2ae4032b02e300cac01fc032b008d00cac0eac032b001300cac1bc4032b038d00cac1d6c032b03ad00cac01e4032b03c100cac1a84032b005500cac051c032b020100cac021c032b039100cac067c032b039300cac08e4032b01ef00cac16d4032b002f00cac097c032b00cd00cac2e54032b06c100cac0094032b002100cac0f24032b0ae300cac204c032b04a900cac038404e9007583ad801d60726007581c4801d6078e00758102801d60fd200758170801d6157200758171801d600fe00758046801d6011600758044801d6010a007581d5801d6071a007581c8801d603f2007581c7801d607160075811b801d60df6007581e1801d6160a007583ce801d60cf60075803a806560df2019582e8806560cf20195858980656070e0195807a806560e3e019581468065604b2019582c8806561376019583248065609e2019583db806560c3a0aee807ac0af415d500758170801d6157200758171801d600fe007581d6801d60756007581c6801d60722007583ad801d600f2007581e0801d601ea007580cc801d604ea0075803a8065608360648807ac0eac01eb0013007ac0b8401eb0ab9007ac0b8c01eb007f007ac023c01eb008d007ac021c01eb03ad007ac0e3401eb0391007ac1d6c01eb0393007ac0e3c01eb038b007ac0f2401eb0039007ac012c01eb05b1007ac02ac0275007581c6801d60eb60075855c801d605c6007581d5801d6075a00758170801d600fe0075803c801d6078200758009801d60d4200758043801d60722007581c9801d6019a00758179801d6172a0075838f801d6004a007581dc801d60b6a007582f6801d610260075813a80f220087008d0021c022c008705170021c10ec008706450021c22ac00870a0b0021c23b4117900358005800d600aa003580cf800d60eb6003581c9800d604720035801a8010e041600438021801d602920075827b801d60252007580f0801d605aa00758329801d6178e007584e2801d610660075819b801d6068601728021c082c008702050021c01540087019f0021c08c40087075b0021c0e4c008702390021c2ae4008703ad0021c039c008700670021c1a04008709c50021c20cc00870b710021c1a3c008700750021c01dc008701990021c0cac008703a10021c0e44008705570021c0e540087041b0021c1af4008706450021c186c008708690021c1c840087086b0021c010c01eb0209007ac060401eb08e3007ac1a1401eb0339007ac223c01eb02c1007ac077401eb028f007ac1ecc01eb03b7007ac0db401eb0989007ac064c01eb07ff007ac26d401eb0151007ac053401eb08f101f54010e075a004380738010e05c6004381708010e157200438021801f201cf020b0073c015401cf019f0073c1d6c01cf02390073c050c01cf010d0073c071401cf037f0073c10cc01cf060f0073c25a401cf09870073c222401cf08850073c069c1325) (ReplayFast.packedGroup 3 0x215841a8085607820215855780f22032b003500cac1d6c032b039300cac0e3c032b005500cac08e4032b01f900cac002c032b020500cac0eb4032b007500cac1a54032b013700cac0f0c032b06fb00cac0494032b010b00cac2a7c032b01a700cac0e24032b03c700cac1fa4032b02e100cac2ae4032b02e300cac01fc032b008f00cac0234032b008900cac0e34032b039100cac067c032b023100cac08dc032b01ef00cac0654042b0279010ac070c042b0835010ac2e74042b0a8101e4401d6075600758170801d6157200758171801d600fe00758046801d60eb6007581c9801d6001600758102801d6006a007583f4801d60712007581e3801d6060200758044801d6010a007581d6801d6071a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75b018bc0e4c062f07e9018bc0e3c062f0055018bc08e4062f01f9018bc0eb4062f0695018bc04dc062f03c3018bc2ae4062f07b5018bc0494062f02e1018bc0b8c062f007f018bc03bc062f03ab018bc0e24062f038d018bc0e44062f019f018bc2a24062f03c9018bc083c062f025702b9408560712021581c680856040a021581c9808561706) (ReplayFast.packedGroup 0 0x62f))))
def a10 : List (Nat × Nat) := [(26,0x6af2e807141c209104001e408201d), (33,0x65d0e2850410a06601f00f006002f01680a404800e), (58,0x35787141c20c0057027812208003c810407c01d), (113,0x357955438a0fe06401bc09e02f), (115,0x7141c20cf057824408203f), (122,0x65d0e285040780380100074032013), (202,0x357955038a0e106002b812208003c810407c01d), (266,0xcbc5d109704b02500ff06a034019e0ae054028013e09104200f806002d), (302,0xcba5540e2847810a04f01f008003e01d), (305,0x32e955038a0c0042820008203e01800bc03a019), (320,0x35787141fc09e037813c05e01e), (327,0x65d0e2847018007902080f806002d00e8064028005), (379,0xcba1c50a0833c12208f03300f807803001780b4052024), (384,0x25c04f01f00c005e023), (395,0x5d10e283f81c20c005b02b815809f04c024410007902080f803a019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf9028140496071a012581c880496019a012581608049605c6012583ad8049607260125811c80496046e0125855c804960226012585ab804960046012581e48049615e603c08007c0154001f00750007c050c001f02e10007c2ae4001f02e30007c01fc001f00f70007c03cc001f00ef0007c022c001f00890007c0eb4001f00350007c002c001f02050007c067c001f01f90007c1d6c001f03930007c0e3c001f02390007c049c001f000f0092c0494026b0695009ac1d94026b092f009ac04dc026b01e7009ac07ac026b03c3009ac1edc026b0613009ac088c026b022705374049e0472012781d68049e00aa012780a18049e038a012784b48049e021a012781d58049e0712012781c68049e0722012780cf8049e05c2012783ad8049e0726012781c78049e046e01278093804d610a60135853f804d604d6013583b1804d617a601358245804d61236013584ca804d617ca01358582804d60836013582c5804d60ce60135848c804d60c6a013580ee804d6073e05568007c08e4001f03ad0007c0154001f00750007c050c001f01c50007c25a4001f019f0007c0434001f060f0007c0b84001f0ab90007c0b8c001f007f0007c022c001f00890007c0eac001f00350007c0e24001f038d0007c0e44001f000b0007c0814001f075b0007c0e4c001f038f0007c0e2c001f01950007c0f0c001f0b050007c0bc4001f067b0007c069c001f000f009ac1744026b03b9009ac1a84026b071f01794003e05c2000f81718003e0472000f81d68003e00aa000f80a18003e038a000f84b48003e1572000f803f8003e0112000f80458003e0712000f81c68003e0722000f83ad8003e0726000f81c78003e0786000f81788003e040a000f85828003e0df6000f80868003e040e000f80488003e010e000f80418003e010a000f81d58003e0716000f811b8003e0582000f807a8003e1626000f85888003e0e3e000f81c38003e0cf2000f80668003e03b2000f84468003e02c6000f809a8003e0782000f822f8003e0046000f83628003e0f1a000f82d98003e0a8a000f81018003e00e2000f81bc8003e05f2000f800780a3e003207fc80ecc0b0403b3075b00ecc0e4c03b3038f00ecc0f0c03b302e100ecc2ae403b302e300ecc01fc03b300ef00ecc0eac03b3038900ecc0e3403b3039100ecc0f2403b30bc500ecc095c03b3042905874069e00aa01a780e28069e028601a780cf8069e157201a780ec8069e11ee01a782108069e044e01a781118069e0c2601a783db8069e03d601a780f381db2032b023900cac0154032b007500cac050c032b019f00cac0eb4032b010d00cac183c032b02e100cac2ae4032b02e300cac01fc032b009100cac021c032b03ab00cac00d4032b038900cac0e34032b039100cac002c032b023100cac1d6c032b039300cac0e3c032b038b00cac08dc032b025f00cac0654034f05d100d3c1a84034f0afb00d3c0334034f049500d3c2d94034f00af00d3c1c7c034f09c300d3c2e44034f03b900d3c0f24034f067b00d3c2bcc10950195802a806560472019580cf80656075a019580a180656021a019583078065604be0195804880656010e0195804280656071a019581c880656040a019581718065603f201958170806560eb6019581c980656071e019581c5806561572019581608065601ea0195814780656032a01a7838f8069e070e01a780d380c0e0cf20303816380c0e05960303816680c0e0b1a030382af80c0e02d6030382fe80c0e0626039e80d3c0b04034f023900d3c0eb4034f005500d3c050c034f01c500d3c25a4034f010d00d3c183c034f03ab00d3c0b8c034f075b00d3c0e4c034f0ab900d3c2bec034f050300d3c1224034f048700d3c1424034f03c900d3c07ac034f021b00d3c28ec034f0af300d3c104c034f0a9b0237406560472019581d68065600aa019580a180656038a019584b480656021a019583078065601060195804280656071a019583ad806561572019580ca8069e034e0303857980c0e02560303820980c0e07820303822f80c0e07de0303828880c0e10b20303809f80eca034f092d00d3c08e4034f005500d3c050c034f03ad00d3c0434034f060f00d3c0714034f096900d3c21e4034f02e300d3c07e4034f075b00d3c0e4c034f038f00d3c0e2c034f0ab900d3c11fc034f03c900d3c10a4034f05e500d3c04b4034f071900d3c07a4034f082100d3c2bf4034f01e700d3c1224034f01eb03b64065607560195817180656046e0195855c8065615f60112803ac0b8400eb0ab9003ac0b8c00eb007f003ac023c00eb008d003ac022400eb03ad003ac00d400eb0389003ac002c00eb0205003ac015400eb019f003ac07e400eb0231003ac1d6c00eb0393003ac0e3c00eb0239003ac07bc00eb07e9003ac01d4032b012500cac1a54032b010b00cac04dc032b0a9f00cac1bec032b019500d3c07d4034f089100d3c0b7c034f0a8101e440656032a01a7801a8069e0eb601a781c98069e071e01a7802a8069e047201a780fc8069e001601a781028069e075a01a7803a8069e0d2a01a7809b8069e078601a780d380c0e024a030381c580c0e07560303817080c0e15720303817180c0e00fe0303804680c0e0fd2030381c480c0e078e0303818080c0e0cf60303804280c0e071a030381c880c0e04620303818180c5e0772031784e180c5e0e3e031782c580c5e13020317855180c5e043605268181c1d6c060700550181c067c060703ad0181c0b8406070ab90181c0b8c0607007f0181c02240607008b0181c0234060703930181c0814060707e90181c0494060706950181c08e4060701f90181c04dc0607010b0181c2a7c060702150181c0e24060703c70181c0e3c060703c30181c1bec0607079d0181c069c060703ab0181c0c04060700910181c02140607038d0181c0e44060702370181c0b04060700f50181c0a3c06070b130181c0c5c060707df0181c1ba4060703c10181c07dc060706c30181c15740607004f0181c0de406070303018dc2ba41011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12783e98049e0bca012780ff8049e025a012780978049e0e320127842c8049e03d2012780c38049e024e01358278804d60a4601358410804d603d6013580f381db2024f01e90093c10a4024f02e30093c0b84024f02370093c2ae4024f01f70093c2614024f01eb0093c263c024f06b70093c0bec024f02ef0093c03ac024f03db0093c0c4400d90125811c80496075a0125802a804960286012580e28049612d201258086804960c1e01258042804960756012581c68049605c6012583ad804961572012580928049e024e01358579804d608260135854d804d6078201358011804d61692013584db828ea024f00870093c0eac024f038d0093c0e44024f075b0093c0e4c024f03c90093c2f14024f) (ReplayFast.packedGroup 2 0x127855c8049e05c2012781718049e071a012781c88049e00fe0127807a8049e05820127802a8049e0472012781d68049e0286012780e28049e12d2012780868049e10f2012780478049e0106012780428049e03f2012783ad8049e0726012781c78049e0716012781e48049e08fe))))
def a11 : List (Nat × Nat) := [(7,0x1abc38a0e1060024410007902080f806001d), (58,0x1abc38a0e106002b812208003c810407c01d), (146,0xd5e5f90e285041fc0d006002bc1580a904c024408203e01c007c03a019), (147,0x2fc87141fc0c005b02bc15209e04c024410808003c810407c02d011007803a019), (211,0x2580ff070833c18a0c0057824410004101e00c005a029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1781718005e00fe0017806a8005e010e001781d68005e032e001781d58005e03f2001783408005e001e001785928005e050a0017834b8005e0e42001785f68005e07e60017839e8005e13a6001785eb8005e02120017823a8005e0a7a001782e680ec2001f06810007c0ca4001f00550007c051c001f03ad0007c0eac001f02e30007c08e4001f0ab90007c0e44001f05310007c08ec001f00790007c13d4001f05870007c03e4001f0a570007c0d04001f0a370007c13a410b1000b83ad8002e0726000b811c8002e00aa000b801a8002e0712000b80078002e0416000b80058005e0292001780948005e03c20017816a8005e0c86001785ba8005e066e001781a1805ca0017000f0005c00d4001703890005c0e34001703910005c0e540017000b000bc0814002f0055000bc067c002f02e3000bc0fec002f056d000bc0b84002f0231000bc1d6c002f0393000bc0e3c002f0ab9000bc0eb4002f00e7000bc019c002f07e9000bc0f1c002f0643000bc2dd4002f0b71000bc01f4002f0077000bc0664002f03a1000bc020c002f0089000bc022c002f00ef000bc1a2c002f0557000bc106c002f06bd000bc1914002f064d000bc186c002f0869000bc005c015f06fb0057c0f0c015f084d0057c2ab4015f00530057c096c015f08450057c0774015f03b70057c017c015f09fd025c4005e00aa001783ad8005e0726001780738005e00ce001785b88005e0742001782ab8005e08360017835e8005e10d20017830d8005e0c8a001780cf8005e03f2001781c78005e07160017811c8005e046e0017855c8005e028e001781358005e111e001785b78005e0df2001780ee8005e0baa001781898005e0f66001783e8815ca001f00350007c0e24001f038d0007c0e44001f000b0007c0154001f019f0007c0b8c001f02e10007c1d6c001f03930007c08e4001f0ab90007c003c002f0149000bc13dc002f0129000bc0784002f0b97000bc0b54002f08d5000bc194c002f03c7000bc0204002f0bc7000bc021c002f008d000bc03bc002f0075000bc2e6c002f08bf000bc005c015f08b90057c07b4015f09510057c09dc015f048f0057c013c015f03c10057c0d0c015f037b0057c0564015f03c90057c1604015f026f0057c2a74015f0c010057c1a2c015f07390057c23e4015f05d703a34005e0eb6001781c98005e071e001781c58005e07120017811c8005e05aa001781e38005e11aa001780468005e172e001781c68005e07220017802a8005e00ea0017845f8005e08020017833d8005e0116001780448005e010e0017827b8005e0292001780cf8005e03c2001783298005e178e001781718005e05c20017855c8005e015e001781e18005e05e20017800b803b60ba200ed81dc803b60c0a00ed838f803b6135600ed80668199a002f02e1000bc0b8c002f0055000bc0524002f019f000bc08e4002f01e1000bc194c002f02d5000bc2354002f0089000bc022c002f0389000bc0e34002f0391000bc1d6c002f0393000bc0e3c002f03c3000bc0bc4002f0205000bc1bec002f03c7000bc0234002f0b97000bc01d4002f08bf000bc1004002f008f000bc020c002f0085000bc13dc002f0bc7000bc04a4002f038b000bc2ae4002f02c1000bc03d4002f0b13000bc2c44002f071f000bc0e1c002f0679000bc093c002f03c1000bc0d0c002f00170076c0cdc01db015900b94005e071e001781e18005e0712001781e38005e0792001784878005e0072001782ee8005e002e00ed80768193a015f03930057c0f1c015f008d0057c0e34015f03910057c01d4015f08bf0057c1004015f02390057c04a4015f01e10057c2e6c015f008f0057c021c015f01490057c0e3c015f038b0057c07bc015f02010057c0cf4015f00e50057c07b4015f09510057c09dc015f048f0057c013c015f00510057c0f04015f03430057c05cc015f01590057c0f24015f00410057c02bc024b05d10092c26ac024b00cd009d402be010600af811b802be01ea00af838f802be070e00af833c802be002e0af6803ac052400eb019f003ac08e400eb01e1003ac194c00eb0129003ac13dc00eb091d003ac21d41269000f801a8003e0712000f81c68003e0722000f80058003e040a000f802a8003e033e000f81718003e03f2000f81708003e0462000f83ad8003e0726000f81c78003e0716000f811c8003e046e000f855c8003e0756000f81d68003e00fe000f80438003e0122000f803a8003e0286000f80868003e038a000f83078003e12d2000f8007802be11ae00af80b4802be04d600af812f802be024a00af82e8802be0d4200af8066802be024e00af85b2802be092a00af838f802be138600af8057804ae0772012b85c8804ae0cf6012b81e4804ae15e6084a8093c0eb4024f038d0093c0e44024f075b0093c0e4c024f02390093c008c024f03c10093c2c34024f0af901e44049600aa0125811c80496033e012581d68049600ea012580a180496021a012583078049600160125810280496006a012583ad804960726012581c780496001e0125846b8049604be012581358049603f2012580e28049612d2012580b48049605c20125855c8049605c60125803f804960122012581c480496071a012581c8804960716012581608049601ea012580928049e024e012b838f804ae070e012b833c804ae058e012b8165804ae059a012b82c6804ae0abe012b80b5804ae0796012b818980e7a024f00550093c08e4024f019f0093c0eb4024f01430093c0434024f060f0093c097c024f026b0093c0714024f09690093c0b84024f0ab90093c0b8c024f007f0093c03dc024f00ef0093c0214024f03ab0093c0e34024f03910093c1d6c024f02370093c24b4024f01270095c2bcc025703390095c04ac026b0413009ac0f04026b045f009ac29bc026b0485009ac0fbc026b059b009ac088c026b01b3009ac0774026b0859009ac266c026b013f009ac1cac026b03b3009ac1a4c026b0649009ac025c026b009d009ac05dc026b0711009ac257c0535) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x63b003ec08a400fb0b4d003ec1b3c00fb02a9003ec025c00fb050f0148401de072200778194801de00aa007780a3801de00160077811c801de006a0077829a801de00ee007d819c801f6101e007d84f7801f61032007d838c801f6036e007d809e81faa00ef02e1003bc2ae400ef02e3003bc01fc00ef03ad003bc0eac00ef0533003bc01f400ef07d3003b402a6119a00a982b781c7a00fb0615003ec2d3400fb00a905af401de010600778042801de05c60077811c801de046e0077855c801de070600778154801de013600778015801de0a1e0562801ac0ca4006b0147001ac13d4006b0587001ac1cac006b0719001ac2164006b01af001ac04c40fd90017802a8005e028e001781708005e1572) (ReplayFast.packedGroup 2 0x3bc002c00ef0017003bc015400ef03ad003bc065c00ef0741003bc048400ef0685003bc08e400ef0147003bc042c00ef060f003bc0b8400ef0ab9003bc0b8c00ef007f003bc023400ef0083003bc0eac00ef0237003bc0e4400ef0531003bc0c0400ef067d003bc0e1c00ef00a9003bc01dc00fb0377003ec0dd400fb))))
def a12 : List (Nat × Nat) := [(5,0x35787141c209104001e408201d), (7,0xcb85d00e285041800ae05682a413c09102080f806001d), (11,0x174038a0e006002b815a0a904f024410007902080f806001d), (26,0x78839018a0bb05682a4122084), (58,0xe283fc1e20e1067030415c091), (59,0x1abccb85d00e2830015c0ad054824410007902080f806001d), (84,0xd5e5d02bf15542300e003c80e0040019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x197003ec0eac00fb01f9003ec1d6c00fb0393003ec08e400fb0237003ec04a400fb053f003ec1f4c00fb0077003ec118400fb01eb003ec242400fb0523003ec086c00fb02fb003ec0bbc00fb0849003ec1e4c00fb0563003ec14ac00fb0553003ec1e7c00fb0557003ec1d9c00fb03b7003ec0e7c00fb06d303fc4007e00aa001f80a38007e05c2001f855c8007e05c6001f803f8007e01de001f806a8007e010e001f81d68007e032e001f81d58007e03f2001f81188007e0472001f811b8007e0d02001f85928007e0d2e001f85f68007e17ae001f84e98007e0ae6001f820d8007e1596001f84688007e0eba001f82ab8007e0d0a001f85b28007e0c5e001f851b8007e1216001f824b8007e0d36001f84348007e0d5a001f82db8007e05ea001f81cf8007e08d2001f811181b52000f03ad0003c08e4000f00550003c0e44000f05310003c007c000f0007003ec048415650007811c8001e00aa000780a38001e075a000780cb8001e0216000783078001e0756000781708001e1572000781718001e00fe000780468001e06020007833e8001e070e000781c88001e0106000780428001e0016000780fc8001e046e000783428001e0582000780548001e13760007829a8001e00fa000782998001e02ca0007819c8001e11860007833b8001e02d2000782788001e000e016b8154805ae1212016b85c9805ae05f6079280b4c0b0402d302e100b4c2ae402d302e300b4c01fc02d300f300b4c023402d3008300b4c021402d303ab00b4c0fec02d30b4d00b4c0e1402d300e100b4c037c02d309bd00b4c18b402d3020300b4c02f402d3079300b4c2fdc02d303bf00b4c1bd402d304b500b4c0d1c02d3055700b4c177c073d007d8342801f605c2007d855c801f605c6007d803f801f60106007d8042801f60016007d80fc801f60472007d811b801f60fa6007d803e805a609e201698003805a605520169804d805a6121201698287805a605f60562803ec2ae400fb0685003ec0b8c00fb07d3003ec0b8400fb000b003ec01fc00fb0083003ec0eac00fb008d003ec0c0400fb067d003ec0e1c00fb00a9003ec015400fb0147003ec035400fb0085003ec0eb400fb0197003ec07e400fb0239003ec08dc00fb0b4d003ec01dc00fb0461003ec07ac00fb0909003ec148c00fb02fb003ec0bbc00fb0793003ec1fd40ac5007780f3801de0e56007783f3801de03d20750800fc0e44003f0531000fc005c003f0055000fc051c003f02e1000fc2ae4003f02e3000fc01fc003f008b000fc021c003f0083000fc0214003f03ad000fc065c003f03ab000fc002c003f01f9000fc08c4003f0239000fc1a04003f023b000fc004c003f0077000fc1a14003f0341000fc28dc003f00fd000fc21a4003f0bcd000fc01f4003f0721000fc223c003f03f3000fc07ac003f001f00b4c14cc02d3032b00b4c04fc02d3034d00b4c041c02d3018d00b4c062c02d3071900b4c0fbc02d304e700b4c1ea402d3085900b4c0cd402d3016700b4c166408ed013f802a804fe028e013f850b804fe0366013f80fe804fe08ba013f8113817aa027b0055009ec051c027b0ab9009ec16ec027b05bf009ec07fc027b0051009ec111c027b0471009ec0ecc027b0331009ec0cd4027b01b3009ec041c114d001f81d68007e10d2001f81d58007e05c2001f855c8007e05c6001f803f8007e011a001f81808007e0cfa001f81c38007e0d02001f83508007e0e3e001f80098007e01de001f80458007e010e001f80428007e03f2001f811c8007e046e001f81158007e0276001f83678007e0586001f82788007e0bb6001f82d28007e0136001f804e8007e0a0e001f84858007e00a6001f81138007e0d7e001f83538007e003e013d8111804f61092013d8377804f607ba04aa809dc004c02770ab9009dc0b8c0277007f009dc021c02770135009dc02ac02770b95009dc008400350135855c804d60b76013582df804d60082013580288103a00fb03ab003ec0b8400fb0ab9003ec0b8c00fb007f003ec023400fb0301003ec19f400fb0387003ec1a0400fb06a1003ec1c7c00fb00ef003ec035400fb03ad003ec07e400fb0231003ec08e400fb0237003ec078c00fb0517003ec10ec00fb0a2b003ec1b7400fb0223003ec07fc00fb099b003ec1fc400fb0b51003ec2f7c00fb09cd003ec24940a5d007781d5801de0a6200778340801de0026007781d6801de03f20077811c801de046e0077855c801de0576007782da801de09e200778154801de013600778485801de0a1e0562800bc0154002f0147000bc0b84002f0ab9000bc0b8c002f007f000bc0354002f03ad000bc065c002f000b000bc08c4002f0239000bc005c00ef010b003bc1d0400ef060f003bc048400ef0685003bc01dc00fb00f5003ec01f4026b012b009ac04a4026b0127009ac18ec026b04fd009ac06e4026b0823009ac070c08ed012b81d5804ae13d2012b8468804ae0e3e012b83b3804ae16ba03868094c0b8402530ab90094c0b8c0253007f0094c020c025300ed0094c0244025300850094c1d6c025300f900924049e0652012780a38049e0672012784078049e13de0127840c8049e0e32012780db8049e027a07ea8092c14c4024b03c10092c0b8c024b03930092c2ae4024b053f0092c2074024b0aff0092c103c024b00270092c1ac40a4500f98170803e6157200f98171803e600fe00f98041803e601da00f9806a803e6075a00f981d5803e6015e0b4c8076c08dc01db06490076c0aa401db050f02be402be01c200af8055802be01be00af8052802be0fc200af805e81c0a00fb0017003ec015400fb03ad003ec065c00fb0741003ec048400fb0685003ec08e400fb0147003ec042c00fb060f003ec0ca400fb02e1003ec2ae400fb02e3003ec01fc00fb00f7003ec035400fb03ab003ec08dc00fb05e7003ec00d400fb021f003ec0dd400fb063b003ec05e400fb06bd003ec200c00fb0a2d003ec08a400fb01c3003ec234400fb057d003ec185c00fb0a6d003ec2d34050d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10b003ec183c00fb02e1003ec2ae400fb02e3003ec01fc00fb00d5003ec022c00fb0083003ec021400fb01f9003ec0fec00fb0237003ec1a1400fb02c1003ec03d400fb00ed003ec04ac00fb00f9003ec01f402d3033900b4c04a402d30b9300b4c178402d3062d00b4c24ec02d3038500b4c2c4c02d301fd0407404a605820129805e804a6017e012982be804a6077e01298141804a60d7a012982b9804a60aae012980d9804a610d2012982f7804a60daa039e803ec002c00fb0685003ec001c00fb0ab9003ec0b8400fb02e3003ec01fc00fb00d5003ec03d400fb012b003ec03e400fb092d003ec020c00fb00ed003ec0eb400fb001f003ec042c00fb0395003ec015400fb0147003ec021400fb) (ReplayFast.packedGroup 2 0xfb02e1003ec2ae400fb02e3003ec01fc00fb00d5003ec03d400fb012b007c4001e075a000780058001e04720007802a8001e000e007d800f801f600fa0169809082aca00fb0239003ec015400fb0147003ec0eb400fb0197003ec002c00fb0007003ec007c00fb))))
def a13 : List (Nat × Nat) := [(3,0xd5e5d00e2830015c0a904882000f204101f00c005a01d), (11,0xd5e5d00e2830015c0ad054824410007902080f806001d), (15,0x1974ba01c5070030015c0a904f024410007902080f806001d), (59,0x5d008c031415209c04c024411203801b8088040004), (62,0xd5e65d2e807141c00c004001e408203e01800bc03a019), (87,0x32e87142c00e006782000f206f02780bc03a019), (118,0x65d0e284601c00790208074032005), (124,0x65d2aa07141c00c004001e408203e01800bc03a019), (146,0x1978aa813a08e03001740b6057010407c0300170074032004), (147,0x3c41c80b705682a4122084), (148,0xdda65d0e284701e20e0068033c1600ae05481e40b202e016808003a019), (149,0x3579974ba05550e285801c00c00400080032012), (154,0xaa80c004001b808203e01e00e006e03001780b401c004), (157,0x155019e0c0040013c08203e01c00dc06002f016807c03a004), (158,0x15501c80d406283001700b2054824411a08804202000dc04101f00f007003001780b401c004), (159,0x4b01dc0d006482e015209102080bc05a00c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17382ab805ce06ea017380ba805ce14da017381cf805ce10d20173825e80e820283005500a0c05140283000300a0c001c028302e100a0c2ae4028302e300a0c01fc028300ef00a0c02240283008300a0c0214028303ad00a0c065c028303ab00a0c002c028301f900a0c1d6c0283039300a0c08e40283068500a0c005c028302c100a0c03b4028300f900a0c042c028303c700a0c14c40283060f00a0c14e40283095b00a0c0374028301f700a0c05ac0283053f00a0c05cc028302a500a0c00ec0283002700a0c0e14028300b900a0c0f040283011700a0c2e4c028305e100a0c0d140283016500a0c118c028301e700a0c0bd402830bf700a0c06440283046100a0c11a40283014100c3c088c08b90173802a805ce028a01738170805ce15720173812c805ce0b22017381d9805ce03fa0173852e805ce09ea0173801580f0202d7068500b5c0b0402d702e100b5c2ae402d702e300b5c01fc02d7008300b5c021402d701f900b5c1f4c02d7003b004b40376058200dd817180376157200dd8291803760a1200dd80f5803760ae600dd8230803760afa00dd80f38143a012f0685004bc24b4012f0591004bc1d440fcd003b80fc800ee046e003b825b800ee0052003b8177800ee0ac6003b82a981bfa000700070001c0b8400070ab90001c0b8c0007007f0001c02440007008f0001c0234000700890001c0eac000702370001c0e440007038d0001c14c4000705390001c0c040007067d0001c0e1c00070003001dc025c0077053b001dc00ec01bb0c29006ec1c7c01bb0867006ec1a8401bb055b006ec25e401bb0681006ec1a8c01bb0121006ec2eac01bb09ad006ec05941115003b81c8800ee071a003b804b800ee0a76003b8001800ee000e003b829c800ee0a62003b8170800ee1572003b8171800ee00fe003b8045800ee0112003b802a800ee075a003b80cb800ee0756003b8005800ee046e003b8115800ee007600dd834080376024200dd8016803760bb600dd8305803760c3e00dd83068037602ca088a8016c14ec005b05390016c0a34005b02e10016c2ae4005b02e30016c01fc005b00890016c0b3c005b079d0016c0354005b008d0016c022c005b02d10016c02ac005b00df0016c0294005b06f50016c2734005b0be70016c1844005b00c30016c0314005b09d50016c0b94005b06cb0016c0374005b030b0016c0c44005b04ab0016c0f2c005b002d0309400ee046e003b81c8800ee071a003b829d800ee0a72003b8146800ee05c2003b855c800ee05c6003b803f800ee0112003b8298800ee059e003b83ce800ee011e003b8046800ee0116003b8043800ee010a003b81d6800ee0756003b811d800ee00f2003b8009800ee02ba003b801d805ae085a016b819d805ae0656016b80b3805ae02a2016b8278805ae0bb6016b82d2805ae0c16016b80fb805ae0406016b8029805ae044e016b80ff805ae0c8e016b82ca805ae13fe016b80e88053a02a3008d00a8c0b4402a300ab013f4025e0006009781d58025e05c20097855c8025e05c60097803f8025e011a009781c88025e0a62009781808025e0cfa009781c38025e000e009781d68025e0016009781188025e00aa009780a58025e0d020097804b805460d42071e80a5c05140297010b00a5c04841499009780a28025e0722009781c68025e0a72009782988025e01ee009780478025e011a009780448025e010e009780428025e075a009780cb8025e0756009780fc8025e04720097811b8025e0d020097811d8025e0026009780b58025e03c6009783678025e012e014b804d8052e0c16014b804e8052e0e42014b85a88052e03fe014b83068052e0b06014b81f98052e092e014b819d8052e0656014b80848052e0e5a014b80f98052e02a2014b80a5805ce13ae017380b3805ce045e0173815f805ce0936029280b5c051402d7053100b5c0eb402d7019700b5c0eac02d701f900b5c08dc02d7004900b5c0cec02d7032b00b5c04e402d7072100b5c0fcc02d701eb00b5c041402d703b300b5c008402d70b9500b5c122402d702c505a8404e6068a013980a2804e60632013985b9804e6037a0a5a8024c14c4009300130024c0e34009305390024c26b40093060d0024c14cc009300ab0024c142c0093001b0024c0adc0ee5000381d58000e05c20003855c8000e05c60003803f8000e011a000381c88000e0a62000381808000e0cfa000381c38000e000e000381c68000e0a72000380458000e0112000380418000e010a000380058000e046e000383428000e0582000380548000e003e00038001801260c2a004985a6801260e020049806f8012602d2004982c880126168a0049828580126009201398589804e60a760139809c8005a000706850001c0b8400070ab90001c0b8c0007007f0001c0214000701f90001c000c02d7038300b5c0aac02d70b9300b5c242402d702fb03c9404e604720139802a804e6028a013981d6804e6032e01398085804e60c1e01398170804e6157201398171804e600fe01398046804e6011201398042804e6075601398005804e6046e0139830a804e6169a01398380804e601be013980b4804e603ce013982c8804e608c2013980f5804e60a46013980fb804e6004e0139809c814d202d3008900b4c020c02d302e100b4c143c02d309a9037a404e602ca013981a2804e6046e013985fb804e604060139809c805a60a160169838c805a6105a016980ff805a6022e016980d4805a6031e016983f180afa003f038d000fc14e4003f0531000fc1834003f0533000fc142c003f0b4504884005e00aa001780a28005e0d0a001781d68005e032e001781718005e03f20017811c8005e1572001783408005e08ea001785658005e0eae001782038005e1182001783a18005e03d6001780848005e020a001782918005e12420017801080eca000f03ad0003c002c000f075b0003c0e4c000f02390003c0154000f00170003c001c003f053b000fc0e34003f03c7000fc0e44003f001f00b4c01f402d3068500b4c04841565) (ReplayFast.packedGroup 3 0x1d8207800760ae6001d800e82b7202e702e100b9c2ae402e702e300b9c01fc02e7008b00b9c022402e7008300b9c021402e7075b00b9c0e4c02e702c100b9c03b402e700f900b9c0f1c02e7053900b9c14ec02e702cf00b9c2c4c04b10141800180506000e01418170805061572014181718050600fe0141807b8050601aa0141804380506010a0141802a80506075a014180cb805060756014180058050603f2014181188050604720141811b80506028a014180a0805ce029601738340805ce164a01738142805ce0d2e017385b2805ce0e42017385ff805ce0042017381f9805ce17ae017384e9805ce021201738082805ce0ae60173829e805ce16060173820d805ce07620173804e805ce097e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd50055c0eb4015703ab0055c08c4015700e10055c02ac01bf00df00c3c0294030f07e100c3c2734030f04c500c3c1d74030f00c302b94007605c2001d855c8007605c6001d803f8007601aa001d8043800760756001d80fc800760462001d811b800760d02001d8592800760d2e001d85b280076092e001d85ff800760042001d85eb8007613a6) (ReplayFast.packedGroup 0 0x15702e10055c2ae4015702e30055c01fc0157))))
def a14 : List (Nat × Nat) := [(1,0x6af32e174038a0c0057024410007902080f806001d), (3,0x6af2e807141800ae054824410007902080f806001d), (11,0x1740aa81c508e03801800ae056827813009102080f806001d), (14,0x32e9740aa81c5070030015009e04001e408203e018007401c004), (15,0x31a155025c12808e046016c0ae054013c07c03c018008003a019), (22,0x1abcbf0554070033c1800ac05402000f2070027811408203e01800bc03a004), (29,0xd5e1c508e038015c05602400f005c02000e806c02800b), (36,0xc6855409b04b825011e06782d815c0a8027811407c038018008003e004), (75,0x1740aa811804e02600700370148080014004), (85,0x32e87141c00c004001e40de04101f00c005e01d), (110,0x197438a11c08c03801a00b004882380f20480208074034019), (156,0x1c507c03c41760b805902b4122085), (160,0xd5e5d02aa07141800ae056824410007902080f806001d), (165,0x1e20cf056827c132091), (168,0x2aa050419e04f02280f807803801800bc05a029010007c03a004), (180,0x6af0a083800f206a03301140820300148074032008), (181,0x1abcba05540e283801800ae04c02000f204802080f806e02e0148074036004), (185,0x1974aa81c5070030015c0ac05402000f204101f00c003a019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7811b8001e0456000780a38001e000e00db80fd8036e021600db83078036e005a00db81e28036e00fa00db81508036e0d9e00db83248036e058600db81558036e013a00db82ed8036e138200db82d28036e0afa00db82578036e131e00db80298036e01b604aa803ec0e3400fb0391003ec0b8400fb0ab9003ec01fc00fb00ef003ec023400fb03ab003ec1d6c00fb0393003ec08dc00fb0615003ec16ec00fb05bf003ec24dc00fb0135003ec07fc00fb0203003ec013c00fb0051003ec014c00fb03c9003ec0f0400fb03b3003ec1f8400fb0339003ec059400fb032b003ec046c00fb0847003ec053c00fb0bf7003ec191c00fb022f003ec0cc400fb06e1003ec1fdc00fb09ef003ec272400fb01cf01d0400b6071a002d81c8800b60156002d8170800b61572002d8171800b600fe002d806a800b6010a002d81d5800b60462002d811c800b6046e002d802a800b60652002d8016801f60c92007d8161801f60556007d804d801f60836007d82be801f60b42007d83ae801f6095e007d82ab801f60c5e007d81cf801f60b7e007d810181e12005b00550016c051c005b03ab0016c1d6c005b02390016c2ae4005b06150016c16ec005b05bf0016c07fc005b02030016c0074005b08470016c0cbc09c1001d81c6800760726001d801a80076024e001d81e0800760792001d802b800760082040e8003c0154000f01470003c0eb4000f01970003c0eac000f075b0003c0e4c000f038f0003c0e2c000f02390003c2ae4000f04750003c1744000f08250003c2304000f04070003c115c000f0b250003c004c000f01010003c03ec000f05bb0003c125c000f0a2d0003c0ac40709000381708000e1572000381718000e00fe0003806a8000e010a000381d68000e0756000380058000e04620003811c8000e046e0003802a8000e000e0003800180076072a001d800e800b613d2002d8465800b611a2002d8322800b60ece002d8390800b6005a007d83a4801f600de007d8342801f600fa00e1839a80386154600e1806b803860d0200e1809080386022a00e182e1803860cfa00e181c3803860e3e00e1815c80386057a00e0808ac0b84022b0ab9008ac0b8c022b007f008ac0354022b0b6104ea40386032e00e1824480386090e00e182848038603d600e1810d80386076e00e183dd803860376046e806fc07dc01bf02bd006fc112401bf071f006fc07cc01bf0387006fc2b5c0cf900d781d58035e046e00d7855c8035e17ae00d785f9815ca00fb0197003ec07e400fb0145003ec052c00fb03f3003ec1a0400fb0109003ec2f5c0b89006f806a801be01ea012a8016c2344005b06450016c232c005b000b0016c27a4005b03950016c0b84005b0ab90016c0b8c005b007f0016c0234005b00850016c0154005b03ad0016c065c005b03ab0016c08e4005b03010016c01f4005b067d0016c1a14005b03870016c1c7c005b02b90016c0af4005b06a10016c2454005b09810016c1424005b07a10016c1a04005b01eb0016c086c005b03b70016c0e7c005b01210016c1eec005b01bb0237400760006001d80038007605c2001d855c8007605c6001d803f800760116001d8044800760016001d83ad800760726001d811b800760282001d80b9800760d0a001d801680076078e001d829c800760a76001d816780076051a001d800e801be0c92006f8154801be0bb6006f82d2801be0836006f82c7801be093e006f8183801be01ae0402800ec08dc003b0007000ec1d6c003b0393000ec000c003b0141000ec002c003b0173000ec1a14003b002d000ec0f1c003b0539000ec14ec003b028d000ec0b3c003b0531000ec0b84003b0ab9000ec0b8c003b007f000ec03dc003b00ef000ec0354003b008f000ec022c003b0089000ec0214003b0055000ec0eb4003b0197000ec0eac003b0239000ec007400df010b0037c048400df0a9f0037c01bc01bf033b006fc045401bf09e5006fc292c01bf0a73006fc05b401bf0165006fc0f0401bf0511006fc103c01bf03b3006fc196401bf0323006fc115401bf00ff006fc0a1c01bf03b1006fc0a0c01bf0a6d01cd401be0242006f80fd801be059e006f8496801be05c6006f80fc801be05c2006f802a801be0456006f855c801be0a7e006f83b5801be0072006f8152801be03d2006f8002801be1626006f8583801be144a006f853c801be081a006f8309801be0942006f816b801be05ba006f8162801be0c66006f810b801be041e006f8183801be0fb6006f8424801be127e006f81f1812aa007302cf001cc24b4007302e3001cc2ae40073040f001cc00fc00730505001cc079c007302af001cc11540073006f001cc17d4007301eb001cc0b5c00730311001cc263c00730613001cc12840073030701f0400760756001d83ad800760726001d84fb80072005b02e10016c2ae4005b02e30016c01fc005b00f70016c03bc005b00d50016c0234005b00850016c0eb4005b03ab0016c002c005b02310016c1d6c005b03930016c0e3c005b02390016c08dc005b00550016c02ac005b002d001cc1924007302c3001cc0aac0073009b001cc02740073041b001cc15f4007305a1001cc1d74007306b7001cc12bc00730557001cc03040073062f001cc034c007307f1001cc086c0073039f001cc154c007305bf001cc1c2400730595001cc014c00730309001cc01640073053b001cc14b40073070f001cc0e3400730039006fc0e8401bf03c1006fc0f2401bf01d7006fc059c01bf07250263400b60016002d8055800b605c2002d855c800b605c6002d803f800b6011a002d8042800b6075a002d81d5800b60eb6002d81c9800b6071e002d811c800b6046e002d802a800b60456002d830a800b6005a00df800e8037e021600df80908037e153e00df82dd8037e0b7e00df806f803860a5a00e183ee80386007200e1820780386070a00e181e480386056a00e1815b8038614b200e180f88122201bf05bf006fc0e3401bf0393006fc04d401bf004f006fc0f2401bf03c1006fc059413c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe1802b8038600b600e180ff803860b0200e1810180386078200e181e4803860b1200e1808b80386141600e183a7812c201b703ab006dc2ae401b702e3006dc01fc01b7008d006dc1f7401b70389006dc0e3401b70391006dc021c01b703ad006dc1d6c01b70393006dc0e3c01b70237006dc2c9401b70079006dc004c01b70261006dc2d9401b703c1006dc16fc01b701f7006dc008401b70025006dc080c01b70aed006dc103c01b70345006dc192401b70a1901e24001e0016000781c48001e071a000781c88001e01f2000780558001e05c20007855c8001e05c60007803f8001e0116000780438001e010a0007802a8001e075a000780cb8001e03f2000783ad8001e0726000781c78001e0472) (ReplayFast.packedGroup 2 0x386047200e181d680386021600e1802a80386032e00e180a2803860c1e00e183ad80386072600e181c480386078e00e181d580386157200e1803f80386011a00e181c780386078600e183ee80386071a00e181c8803860c2a00e1820780386070a00e18380803860b7600e182df8038603d2))))
def a15 : List (Nat × Nat) := [(1,0x357974038a0c0057024410007902080f806001d), (3,0x1abcba25540e2830015209804882000f204101f00c005e01d), (14,0xcbc5f92aa03c41c80c505682a412208401780ac04e004), (22,0x2fc955038a0e006002b415209104202000f204101f00c005e01d), (28,0x155026c12c09404701a00b6050024411c066032010407c03801b80c005a02900f0074014004), (55,0xd5e65d2e8155438a141070030010003c01c008003a019), (62,0x6af2fc955038a0f107003001600a904f8210100079037010407c03c01800bc05a004), (107,0x358197438a16006002000c204101680a403e01d), (109,0x5d12bf155038a0e0060026010006e02080f807003001780a403e01d), (111,0x2e8155426c0de05b028013e08e01f00e006e01b), (112,0x5d12aa07141800ae05682a013e09104001b808203e01e00e0060004), (138,0x7023578300100079030814009e04502080f806001d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1180a3800460402001181d580046011a0011818080046010a001181d680046032e001180f78004600ba00118254800460022006d81e9801b6131e006d80f5801b60012006d8230801b60ae6006d80f3801b6017e0626802ec2ae400bb02e1002ec0b8c00bb007f002ec03d400bb02c1002ec020c00bb0085002ec08dc00bb0ae9002ec0f3c00bb03d5002ec0f4c00bb05bd002ec263c00bb005b002ec00240ae5000d8170800361572000d81718003600fe000d8041800360eb6000d81c980036071e000d81c5800360756000d8046800360602000d833d8003600ae000d80558003601aa000d81d6800360462000d8285800360b7e000d831780036001a005d800880176015a005d802e801b60b9e006d83ae801b6139a006d8262801b601860572802ec0b8400bb0ab9002ec0b8c00bb007f002ec022c00bb0083002ec021400bb03ab002ec08dc00bb02c1002ec03d400bb09db002ec0f3c00bb03d5002ec16f400bb005b002ec15cc00bb0a3502be4016e01de005b80418016e017e005b84c58016e0e12005b80358136200b30055002cc051c00b30197002cc0b8c00b30239002cc2ae400b30825002cc1d5c00b308c1002cc07ac00b30457002cc245400b301e7002cc040400b3071f002cc28e400b3050f01dc4015e0546005780768015e0772071e8020c08e4008300550020c051c008303ad0020c065c0083000b0020c07e40083002d0020c11d40083010f0020c183c008303290020c1d6c008303930020c0e3c0083038b0020c0eac008302e10020c2ae4008302e30020c01fc0083008d0020c0c040083067b0020c016c008302030020c1e1400830041002bc106c00af058b002bc15f400af0557002bc1c7c00af039f002bc0ee400af00c5002bc02f40d69004181948010600aa00418101801060f0a004181d58010605c20041855c8010605c60041803f80106011a0041818080106071a004181c880106011e00418005801060eb6004181c98010604720041835e801060c9a0041801a80106024e004181e0801060792004181698010600ae0041802c801060082005d80088017600ba006d82b2801b600da00d381868034e01d203e48020c1d6c008303930020c0f240083038d0020c0f04008302d30020c0e44008300ab0020c0eac008302e10020c2ae4008302e30020c01fc0083008d0020c0c04008300f30020c16ec00830a210020c22a4008300410069c0e7c01a707e10069c21ec01a7030f04644016e0472005b802a8016e028e005b81d68016e032e005b80058016e03f2005b80168016e08ea005b80878016e0c1e005b81c68016e0722005b81ca8016e0156005b81d58016e05c2005b855c8016e05c6005b803f8016e011a005b81808016e01aa005b81188016e0b7e005b83178016e001a005b80568016e0d2e005b802d8034e06ee00d381ba8034e124a0a38802dc1d6c00b70393002dc0e3c00b7038b002dc19ec00b7038d002dc024400b702e3002dc08e400b70055002dc2ae400b70035002dc049c00b703c1002dc19b400b70831002dc0f2400b702d3002dc1c7c00b7030f002dc01c400b70b4f01dc400b61182073c8003c002c000f00030003c0e24000f038d0003c0e44000f075b0003c0e4c000f03c70003c02ac000f02e10003c2ae4000f02e30003c01fc000f008d0003c022c000f00890003c0eac000f038f0003c08dc000f00070016c00b400b703c3002dc016c01a703c50069c1bec01a7028d0069c0b4401a7079d0069c192401a705db0069c014c0b29005b83ad8016e0726005b81c78016e0786005b81c48016e071a005b81c88016e1572005b81718016e00fe005b80448016e00aa005b81d68016e032e005b80fc8016e046e005b80a28016e0296005b802d8034e03c600d383058034e0e4200d380ff8034e0b0200d381f98034e079200d380848034e0e5a00d384eb828b200b70055002dc0eb400b7014b002dc051400b7075b002dc0e4c00b70389002dc0f1c00b703ab002dc2ae400b7007f002dc023400b7038f002dc0f0c00b707dd002dc0e3400b70391002dc08e400b70615002dc303400b7040f002dc1c0400b705bb002dc16fc00b703c1002dc016c01a701ff0069c160401a702030069c0d1401a705890069c0f2401a704830069c282c01a707210069c275c0709002d81c4800b6071a002d81c8800b60156002d8170800b61572002d8171800b600fe002d8077800b601aa002d8046800b60116002d8042800b600aa002d81d6800b6032e002d81d5800b60462002d83ad800b60726002d81c7800b60472002d811b800b6028e002d81a0800b6146e002d807e800b6049a002d8434800b60e42002d80168034e08c200d381e28034e03d600d3809f8034e01b600d383248034e058600d3804d8034e013a00d382ed8034e083600d382c78034e0afa00d382d08034e0eba00d3835b8034e00a600d382018034e01a600f9838481fc201b70ab9006dc01fc01b7008d006dc0eac01b70615006dc16fc01b70937006dc014401b70053006dc0ecc01b7010705054001e0016000783ad8001e0726000780018001e0712000781e38001e071a000781c88001e01f2000781c78001e0716000781d58001e05c20007855c8001e05c60007803f8001e011a000781808001e0cf6000780558001e0116000780448001e046e0007820c8001e0772000780038036e078600db806d803ee0cf200fb807d8045e078a011781688045e0c92011783058045e0bb60117802e8286201f7075b007dc0e4c01f7038f007dc0f0c01f70389007dc0e3401f70391007dc0f1c01f700ab007dc0b8401f70ab9007dc0b8c01f7007f007dc035401f70089007dc021401f70055007dc0eb401f70197007dc0eac01f70231007dc08e401f70237007dc051401f700e1007dc192401f702c3007dc0aac01f702a9007dc0ab401f7009b007dc106c01f7057d007dc168401f7075d007dc12bc01f7049f007dc155c01f7062f007dc088c01f7039f007dc16fc01f706d5007dc0d2c01f70203007dc1b8c10d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3410008c28dc002300fd0008c04840023024d0008c21a4002307210008c0fcc002301eb0008c24540023071f0008c0e1c002306790008c2c94002300790008c004c00230bcd0008c125c00230b950008c0f04002305bb0008c16fc0023088f0008c07cc002301f70008c07fc002302030008c2f44002304470008c1fb40023034d0008c0cc40023032d0008c0cd4002301af0008c062c002308a50008c055c002308590008c074c00230599023b400360402000d83ad800360726000d81c7800360716000d81d58003605c2000d855c8003605c6000d803f80036011a000d8180800360cf6000d81c480036071a000d81c8800360106000d804280036075a000d80058003603f2000d802a8003603de000d802b800360082000d81e28003600b2000d823a80036021e000d80fd80036001a001180278004600a200118029800460022005d81dc801760e3e005d815c80176057a005d81738017605d6005d8176801760b16005d848a801761302005d82848017612fe005d835e8017603d6005d810d80176047e005d8110801760ac208588008c02ac002303ab0008c0b8400230ab90008c0b8c0023007f0008c0234002303010008c03bc002300d50008c020c002300850008c08dc002302c10008c03d400230011002ec15f400bb00bd002ec1e7c00bb0a35002ec1c2c00bb062d002ec199400bb09a1002ec0f3400bb02ef0172400461572001181708004605c60011803f8004601ea001181608004600aa) (ReplayFast.packedGroup 2 0x6c002c001b03890006c0e34001b03910006c02ac001b03ab0006c0b84001b0ab90006c0b8c001b007f0006c0234001b03010006c021c001b00850006c0154001b03ad0006c065c001b01f90006c08c4001b075b0006c0e4c001b038f0006c0e2c001b02390006c051c001b000d0008c2acc0023))))
def a16 : List (Nat × Nat) := [(3,0x357955038a0c0057024410007902080f806001d), (6,0xd5e5d12aa87141800a904882000f204101f00c005e01d), (22,0x68033c18a0b005682a4140091), (43,0x1974b505550e284601c009803c810403a005), (45,0xa084981000790248114050027010006402e006), (109,0xcba5540e28320180091046821010006e02080f807803801800bc05a004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11818280046006a001180938004607960011829a8004605a605328006c1a14001b02c10006c020c001b00850006c0b8c001b01f90006c2ae4001b03830006c0aac001b02a90006c1adc001b0baf0006c0bec0f25000781608001e01e6000780778001e0106000780428001e0016000781708001e046e0007802a8001e1572000780ff8001e0012000784908001e000e000d8148800360986000d84c5800360562000d802d8003605ea000d803580036008e04dc8004c06cc14cd000780ff8001e07f6000780058001e077e000782ab8001e05820007811c8001e00aa000780cb8001e005a000781718001e15720007820f8001e0a1200078003800260dea00098022800260e120009820780026005207928003c0154000f01970003c0894000f0a450003c0e7c000f01bd0003c0d2c000f03ef0003c13bc000f08590003c0444000f01b103f64000e05c20003855c8000e05c60003803f8000e01aa000380468000e0112000381d58000e0016000381188000e0eb6000381c98000e071e0003811c8000e046e000380f78000e0006000781c48001e071a000781e38001e0722000781808001e01560007800380026001a000981e1800260fba0009802b8002603ea0009800880026078a000980048013e0b16004f82be8013e007a004f82df8013e117a004f80288013e1352004f804a8013e013a0a1e801ec0eb4007b03ab001ec18bc007b00ad03ae4002605c6000983ad800260726000981c780026078a000981c480026071a000981c880026075a000981708002615720009803f800260df6000981e1800260112000983ce8002605ee00098005800260156000981d580026011a000983ee800260602000980778002601aa0009804580026010a0009811b800260c9a00098324800260c620009801e80026009e000980288002600a6000983f08002610f60009806b8002605da000981748002606160009818680026079a000981e9800260a02000981728002609be000980048016601860632801ec0e24007b038d001ec0e44007b0649001ec1d6c007b0393001ec0e3c007b06fb001ec0f14007b03c3001ec0154007b0197001ec2ae4007b0845001ec1c1c007b04a1001ec15cc007b00ad001ec07ac007b05ab001ec274c007b01e7001ec22ec007b0121022a400460016001181c8800460156001181d58004605c20011855c8004605c60011803f80046011a001181808004601aa001180438004600aa001181d680046032e001180fc800460eb6001181c980046071e001181c580046028a001180a5800460022003d8101800f6007a005982c5801660afa0059838f80166070e0059833c80166164a0059803c8016600260059824b8016617ae005983e58016613a6005981e08016603e6005980ff8016616f2005982c4801660e42005985188016607e60059807f820ba007b0055001ec0eb4007b014b001ec0514007b0395001ec0eac007b02e1001ec2ae4007b02e3001ec01fc007b008d001ec0c04007b00f3001ec0354007b0085001ec065c007b000b001ec07e4007b075b001ec0e4c007b038f001ec0e2c007b06bd001ec1914007b064d001ec1d8c007b0869001ec1c84007b0103001ec0fcc007b04e5001ec07ac007b03b7001ec195c007b0915001ec1c7c007b0387001ec19e4007b0013001ec2f5c007b0701002e40046015600118170800461572001181718004600fe001180798004601aa0011804680046075a001181d580046046200118383800460a16001183178004600260011805680046007a00118344800460082001184e98004200af075b002bc0e4c00af038f002bc003400af03c3002bc0e2c00af03ab002bc0b8400af0ab9002bc0b8c00af007f002bc023400af0301002bc19ec00af0389002bc0e3400af0391002bc022400af000b002bc015c00b303c5002cc1bec00b3079d002cc0164018b00530062c1f84018b00c50069c0ee401a7071f0069c0b9c01a702eb0069c0bb401a7058b04bf4031601de00c5804280316046e00c583da80316017a00c583cf803160ae600c583858165200b3075b002cc0e4c00b3038f002cc0f0c00b30389002cc0e3400b30391002cc02ac00b302e1002cc2ae400b302e3002cc01fc00b300d5002cc023400b3008b002cc0eb400b303ab002cc08c400b30845002cc1c1c00b3062f002cc02b400b30041002cc15cc00b307b5002cc274c0b9d005780058015e05c20057855c8015e05c60057803f8015e0106005783ad8015e0726005781c78015e0716005781d58015e011a005781808015e0cf60057802b80166010a0059802a80166075a005980cb80166040a005980a28016600b200c5810180316018a00d382e78034e077200d3838f8034e057200d3815e8034e122a00d383d08034e03d600d383c780902018b00ab0062c0eac018b02e10062c2ae4018b02e30062c01fc018b008d0062c1f74018b03010062c03cc018b00ef0062c0354018b00850062c08dc018b00f50062c1ed4018b0b450062c0f34018b00c50069c15f401a700bd0069c28d401a7070b0069c199401a700b30069c0bbc05c900c5855c8031605c600c585a28031607ae00c5816080316075a00c581d580316073600c5835e803160c9a00c58318803160ae600c581d88031610d200c582848031600da00c583bb8031600ba00c5817f803160bf200c5826d80316005603de8036c02f400db00c30036c1d9c0949005d81fd80176077e005d83bb801760fc2005d843380176148a005d8301801760e96005d80d681b5200b300ab002cc0b8400b30ab9002cc0b8c00b3007f002cc03cc00b300d5002cc023400b303ad002cc0eac00b30231002cc1c1c00b3050b002cc18bc00b300ad002cc00f400b30041002cc004400b307b5002cc274c0b9d004183ae815f2002303950008c0fec002302310008c2ae40023039b0008c1af40023064d0008c15cc002303b10008c21a40023020f0008c2494002303bf0008c1ddc002307e10008c219c00230a450008c180c0023074b0008c06b40da9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x550003c0eb4000f01970003c00b4000f01f90003c11d4000f010b0003c183c000f06850003c0354000f008d0003c020c000f00850003c001c0023050f0008c02f4002301e70008c1784002307f50008c11840023093b0008c124c002301eb0008c07fc002305230008c1fb4002300270008c06c400230035029a4001e07560007811b8001e0016000781708001e1572000781718001e00fe000781c88001e071a000781c48001e001a0007830a8001e04720007802a8001e075a000780cb8001e005a000780fc8001e08ea000780858001e0c1e000780fd8001e0d0a000781608001e011a000781fd8001e077e000783bb8001e000e0011843380046092600118114800460d460011831d80046062a) (ReplayFast.packedGroup 2 0x1181608004601e60011804180046010a001181fd800460406001185a2800460f0a00118207800460766001183168004609ea0011805e800460f260011829a80046077e001182fb80046073e05568003c0eac000f02370003c002c000f02e10003c2ae4000f02e30003c01fc000f03910003c0e34000f03890003c0034000f06150003c08e4000f))))
def a17 : List (Nat × Nat) := [(1,0x1abc38a0c0057024410007902080f806001d), (3,0x3581abccb85540e283301800b005682a413009104001e408203e01780a805001d), (4,0xf106482a414c091), (6,0xd5e5d00a08380130079022810403a005), (8,0x3579970aa814107883801600ad052024410808003c80f007002b0100074032004), (30,0xd621c50b003e0180080030808003a00f), (32,0x6b10b003e01c008002f014004001d), (54,0x358197438a16006002000f2061026808003a019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e90028c08e400a303ad0028c065c00a3002d0028c0eac00a301f90028c08dc00a306850028c11d400a300a90028c233400a3010b0028c0e1c00a306650028c011400a3067d0028c0bbc00a300c30028c28c400a305c30028c02d416f5000780018001e00ca000781048001e05c20007855c8001e05c60007803f8001e01ee0007806a8001e010e000780428001e00aa000781d68001e032e000781d58001e0016000780fc8001e0462000783ad8001e0726000781c78001e04720007811b8001e125a0007800380146072a005180288015e11c6005781e18015e0a720057833e8015e070e0057802b8016e0296005b83408016e164a005b81428016e0026005b824b8016e172a005b834b8016e0e42005b80108016e1216005b85f68016e149a005b81f98016e019e005b85eb8016e0206005b80848016e020a005b81e48016e00b2005b829e8016e124a005b85818016e0676005b820d8016e0c2e005b81d88016e014a005b804e8016e097e005b85e68016e0aae005b81ba8016e04da005b83868016e10d2005b825e80e8200af0003002bc019400af075b002bc0e4c00af038f002bc014400af03c3002bc238c00af0007002bc082400af02e1002bc2ae400af02e3002bc01fc00af00ef002bc035400af0083002bc021400af03ad002bc0eac00af000b002bc08dc00af01ef002bc1a1400af000d002bc0b0400af0057002dc143c00b700bd002dc079c00b7070b002dc18b400b70665002dc2cfc00b702ef002dc016400b70617002dc0b9400b7009f025640166072a0059835e8016616860059808480eda00af03ab002bc08dc00af000b002bc0b8400af0ab9002bc0b8c00af007f002bc000c00af0065002bc1d6c00af0393002bc0e3c00af0051002bc0f0c00af000d002bc185400af03ad002bc035400af0007002bc1a1400af00af002bc0b0400af065f002bc238c00af0395002bc082400af00f3002bc023400af0083002bc021400af0055002bc065c00af01f9002bc15f400af06bd002bc191400af0631002bc186c00af0869002bc1c8400af0bed002bc217400af07ef002bc00a400af03b7002bc015c00b301ff002cc164c00b30493002cc064c00b30b45002cc26cc00b3040f002cc0ecc00b301e5002cc18b400b30185002cc134400b30217002cc216c00b30361023e4015e0016005782be8015e0c8a005783908015e0c36005783188015e0d7a005783ad8015e0726005781c78015e0786005783428015e05c6005780fc8015e046e0057802a8015e15720057802b801660bc2005985d78016603e6005980f380166105e0b42802bc0b0400af0509002bc14dc00af00b9002bc1e4c00af03bd002bc12d400af002b002bc05f400af0641002bc0f0400af0a7b002bc09c400af01bd052d40146000e005180018014600c600518170801461572005181718014600fe005180778014601aa0051804380146075a005181d5801460016005180fc801460462005183ad801460726005181c78014604720051802a80146009e005181e2801460c72005180288015e1566005781a08015e01fa005780908015e0d02005785928015e0026005782d98015e092e005785ca8015e179a0057834b8015e0782005784858015e17da005785eb8015e00a60057820d8015e0aa6005782a08015e0d5a005782ab8015e0b6e005782608015e10b6005783328015e073e005781168015e039a0057810d814a200a706990029c02ec0ae5005183ad801460726005181c78014600c60051800580146009e005181e28014605c20051855c8014605c60051803f8014601aa005180468014601060051804280146075a005181d58014603f20051811b8014600aa0051834280146001a00518057801460c2a005180288014e0a1e0053805e8014e0bc20053849d8014e168a005382498014e03fe005380048014e00520053828b8014e0fde0053823a81c8a00a302c10028c1d6c00a303930028c0e3c00a303c50028c082400a30ab90028c0b8c00a3007f0028c021400a300550028c0eb400a301970028c0eac00a301f90028c15f400a306bd0028c18c400a308690028c2fb400a307ef0028c00a400a3027b0028c2ddc00a301b30028c07ac00a306d50028c1adc00a300c7013e4013e0412004f81708013e1572004f81718013e00fe004f806a8013e0756004f81188013e0472004f811b8013e00aa004f83e68013e008e004f82e68013e132a004f832b8013e0afa004f830b8013e0b42004f81d88013e0082004f8059814f2008f02390023c0eb4008f00550023c065c008f002d0023c0b84008f0ab90023c0b8c008f007f0023c0354008f03ab0023c07e4008f02310023c08dc008f04750023c042c008f00450023c2654008f06570023c00a4008f057d0023c185c008f05a10023c0924008f00b3002040116032e004581ba801160202004580d9801160012004584348011608c20045832a801160e5a004580988216200530ab90014c0b8c0053007f0014c0354005303ab0014c08e4005302370014c2654005306570014c15f4005306170014c28d4005303b10014c02cc0a79000780018001e00ca000781048001e05c20007855c8001e05c60007803f8001e01de000780438001e075a000781d58001e0016000781188001e04720007811b8001e00aa000781c88001e1052000781c68001e0cbe000781948001e0712000783e68001e000e002981a0800a6146e0029807e800a61056002980a5800a609d200298111800a60d020029842c800a61336002985a5800a60b0e05348003c0e44000f038d0003c0e24000f02390003c0eb4000f00550003c065c000f002d0003c0ca4000f02e10003c2ae4000f02e30003c01fc000f00ef0003c0354000f00830003c0eac000f000b0003c07e4000f02370003c07bc000f06850003c11d4000f02c10003c042c000f060f0003c0034000f00110003c001c0053057d0014c28d40053050f0014c02f4005309a10014c02c4005300b30014c1c2c0053062d0014c1844005302e50014c027c0959) (ReplayFast.packedGroup 3 0x3c3002dc1a1c00b7077b002dc234400b70b25002dc2f5c00a5005780328015e00c6005781708015e1572005781718015e00fe005780058015e0eb6005781c98015e071e0057802b8016e009e005b81e28016e00de0684802bc0f0c00af006f039b40146000e0051800180146041200518170801461572005181718014600fe005180778014601aa00518043801460106005181d6801460756005180058014604620051811c80146046e0051802a8014607220051841480146071a0051832f801460652005183e6801460712005180288015e06820057851b8015e01fa005784158015e0296005782748015e0446005783408015e10b2005784cd8015e0026005785a88015e0b66005782c3814d200a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x781c78001e04720007802a8001e00c6000780038013e00a2004f802b8013e009e005b81e28016e0e62005b84718016e11a2005b85598016e0242005b83468016e164a005b85eb8014a009f00650027c0b84009f0ab90027c0b8c009f007f0027c0354009f03ad0027c0eac009f075b0027c0e4c009f038f0027c0154009f004f002dc052c00b7) (ReplayFast.packedGroup 1 0x1e0006000781708001e1572000781718001e00fe0007806a8001e075a000781d58001e0016000783ad8001e0726))))
def a18 : List (Nat × Nat) := [(3,0x1abc38a0c0057024410007902080f805e01d), (20,0x32e87141c00cc064030010004101f00e003a019), (34,0x1c5078833c1920b005682a412208e), (35,0x197438a0e006603001600ad054826012208003c810407c01d), (41,0x1ac0cba1c50b002000f206102f013c098020), (44,0x6b032e871419e0b0056824411004c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780488001e0106000780428001e0756000780fc8001e00220007829c8001e000e004d844b8013616d2004d8357801360a66004d804b8013605a6004d85a280136004e00708003c0e44000f038d0003c0e24000f06850003c15c4000f02370003c2d6c000f0b67000340046040a0011800180046046e001180058004605c20011855c8004605c60011803f800460722001181c680046071200118006800460d0a001184968004600aa001181d680046032e0011811c800460002001180a180046038a0011831d80046021a0011830780046012200118100800460652001185668004616360011858e80046008a001185b5800460022004d8299801360fde004d83648013605a6004d81a68013600e2004d810980136004e0b4e8001c0e440007038d0001c0e24000706850001c0b04000702370001c002c000702e10001c2ae4000702e30001c01fc0007000d0001c00040007008b0001c0224000700850001c000c009b053b0026c0134009f05390027c0b3c009f0b13012c401360722004d81c6801360712004d83428013600aa004d81d680136032e004d811c801360286004d80e2801360c76004d8086801360c1e004d8103801360756004d817180136046e004d855c8013610f2004d85dc801360076004d85b4801360d5e004d8299801360a22004d857f8103a00770391001dc0e3400770389001dc1a14007702c1001dc021c00770083001dc0b8c00770239001dc08dc00770ab9001dc2d6400770681001dc2b540077002300894000e046e000380058000e05c20003855c8000e05c60003803f8000e0722000381c68000e0712000380068000e0d0a0003802a8000e075a000380cb8000e0472000380008000e0286000380e28000e0c76000380868000e0c1e000381038000e0122000380418000e010a000381d58000e03f20003858a8000e176e00038001800ee0a72003b8003800ee112e003b85b4800ee0d5e003b8299800ee012e003b8169800ee168a003b8013801c2000f03910003c0e34000f03890003c1a14000f02c10003c021c000f00830003c0b8c000f02390003c08dc000f0ab90003c2d64000f06810003c2b64000f002300894001607f6000581df80016086a00058495800160eee00058433800160aae000581c6800160712000581d6800160756000581718001603f20005811c80016046e0005855c80016083e0005804c8001607f2000585ef800160af2000585b480016172205328001c0e44000700550001c050c000701970001c04340007060f0001c0b8400070ab90001c0b8c0007007f0001c0244000703290001c2b3400070b1b0001c2c74000700110001c14cc000702d30001c2bfc000700710001c009c081d00018170800061572000181718000600fe0001806a80006075a000181d5800060016000183ad8000607260001800180006000e000181e3800060a62000181c480006072200018000800160e66000584688001600de0005835e800160c360005834280016177600058090800160d02000585928001617ae00528000c001c000305310000c0e440003075b0000c0e4c000303c70000c0e24000300030000c0824000302e10000c2ae4000302e30000c01fc000300f70000c03bc000300d50000c021c000300550000c0eb4000301970000c0eac0003000b0000c07e4000302310000c08e4000302370000c0004000b0005001dc238c00770ab3001dc0d0400770a37001dc03f400770121001dc21a400770681001dc2c9400770285001dc2d9400770697001dc242c00770bed001dc2f5c00770053001dc106c007706d1001dc1ab40077003d001dc155c007700a5001dc1c2c007706eb001dc2f340077039f001dc223c0077070d001dc075c074100058298800160722000583ad800160726000581e380016071200058170800161572000581718001600fe0005807b8001601aa0005804380016010a0005802a80016075a000580cb800160756000580fc8001604720005811b8001602960005834080016164a000581428001616ca0005834b800160e42000580108001617da000585268001607e6000585eb8001602060005808480016020a0005802c800160a7a000585818001608360005830b8001607620005804e80016097e000582ab8001606ea000580ba80016051200058434800160e260005825e80e82000300070000c14c4000303910000c1d6c000303930000c0f1c000303890000c000c000302090000c0b8400030ab90000c0b8c0003007f0000c020c000300850000c0154000303ad0000c065c0003000b0000c07e4000303fb0000c08e4000302370000c1a14000300010002c14e4000b004f0002c14ec000b01290002c1784000b0baf0002c079c000b093b0002c07a4000b0005001dc148c00770021001dc1a040077010b001dc1fbc0077060f001dc110c08c1000183ad8000607260001800380006078e000181c4800060d0a0001816080006046e000180058000605c20001855c8000605c60001803f80006001a000182b8800060006000180778000601aa0001804180006010a000181d5800060076000183c3800060a1e0001805e80006009a0001800080146127e00518385801460bc2005183328014613360051823480146167e005180608014605ea0574801dc1d6c00770393001dc001c007703c7001dc0e2400770685001dc0b0400770237001dc002c007702e1001dc2ae4007702e3001dc01fc0077000d001dc14c400770391001dc0e5400770003001dc03bc00770083001dc0214007703ad001dc0eac007701f9001dc15f400770537001dc18c40077061b001dc2fb40077085d001dc1fbc00770657001dc0edc0077020d001dc14240077016b001dc14fc00770051001dc178400770baf001dc013400770591001dc11a4007702f5001d4014603ee005180fc801460172005183c980146077a00518015801460232005181e08014602ca04108027c0824009f00550027c0eb4009f01970027c07e4009f02390027c00b4009f00470027c1fbc08e9) (ReplayFast.packedGroup 4 0x1181c880046071a001181c480046075a001180cb800460472001180a180046038a0011831d80046021a0011830780046010a001181d58004603f20011811b80046040a001180a580046149a001183408004607e6001185f4800460206001180f58004617b600118082800460e5a0011810080046000e001181c18004600460011829a800460bca001183978004602660011851f80046088a0011842c80046036e040a8003c1a04000f00870003c0214000f01f90003c0fd4000f03b30003c0084000f04890003c1984000f02c505ef4000e0722000381c68000e0712000384968000e0cfa000381c38000e00aa000381d68000e032e0003811c8000e0002000380a18000e038a0003831d8000e021a000383078000e040e000381708000e1572000381718000e00fe000380418000e010a000381d58000e00160003811b8000e0d0a000380068000e0006000785be8001e000e0011829d800460cd600118008800ee112e003b85b4800ee0d5e003b8299800ee0b36003b83a2800ee1226003b858f82c8a002303910008c0e34002303890008c1a14002305710008c08dc00230b5b0008c2d9c00750007802a8001e075a000780cb8001e0472000780008001e0286000780e28001e0c76000780868001e0c1e000781c88001e071a000780018001e16fa0007811b8001e0016000781708001e1572000781718001e00fe000781c48001e001a000783428001e040e))
def a19 : List (Nat × Nat) := [(0,0xd5e1c506002b812208003c810407c01d), (1,0x3579970aa81c5060026012208003c810407c01d), (2,0x1abcc685540e285041fc0f807203801800b005782100c004d02080f803a004), (3,0x3579740aa81410700278114084027811407c03c0100074018004), (8,0x6af32e155038a14107c03c41c00c005782b413209101f00f004001d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4783078011e038a0047831d8011e0016004780018011e0046004785b48011e112e004781708011e1572004781718011e00fe004780778011e0122004780478011e0462004783ad8011e0726004781c78011e046e0047843c8011e02de004780278011e00760047854d8011e008e005181c480146078a005181c6801460792005181e08014605a600518026801460fde0051839f8014615520051828880146023e0051823b8014610de0051836a801460382005181ad8014604460051842c801460fae005180158014601d60051828d8014608d20051820780146114606488026c0b84009b0ab90026c0b8c009b007f0026c0354009b03ab0026c08c4009b02390026c08dc009b09950026c00a4009b06570026c15f4009b06170026c1684009b00410026c02cc04910047811c8011e00aa004780008011e0286004781d68011e032e004780868011e0c1e004780e28011e0c76004780058011e0006004780118011e112e0047801d8011e1536004781188011e10f2004780b78011e009e004785b48011e125a004781708011e1572004781718011e00fe004780778011e0106004780428011e0eb6004781c98011e046e004783428011e001a004781608011e0052004783f78011e15520047823b8011e0daa004780e08011e0446004784db8011e008e004d81e4801360a66004d829d801360782004d8288801360056004d8207801360f26062c8023c1a14008f02c10023c002c008f01f90023c0b84008f02390023c0154008f0ab90023c01dc008f076d0023c07ac008f06b70023c0bec008f07930023c03ac08d1003b8011800ee0472003b802a800ee0286003b81d6800ee032e003b8086800ee0c1e003b80e2800ee0c76003b843c800ee02de003b8118800ee008e003b8554800ee0ede04768011c0154004703ad0011c065c004702390011c050c004701c50011c18ec0047010d0011c0b8400470ab90011c0b8c0047007f0011c022c004701f90011c1d6c004703930011c0e3c004704750011c0fcc0047015f0011c115c004701eb0011c079c00470023001dc0f0c0077003b0026c0f14009b08d70026c1edc009b06130026c088c009b02270537400ee075a003b8086800ee03f2003b855c800ee00aa003b80cb800ee0286003b81f9800ee08ea003b811c800ee038a003b831d800ee05c2003b8171800ee00fe003b806a800ee0756003b8118800ee046e003b8084800ee176a003b83a1800ee0426003b830d800ee0052003b82be800ee0c2e003b82d0800ee0082003b805980922004702e10011c2ae4004702e30011c01fc004700d50011c0154004703ad0011c065c004703ab0011c08c4004702390011c08dc004708250011c2e64004701010011c084c0047061b0011c00a40047057d0011c185c004705a10011c0104004700b301244000e00aa000381d68000e032e0003811c8000e0002000380a18000e038a0003831d8000e021a000383078000e05c20003855c8000e05c60003803f8000e01de0003806a8000e0122000380448000e0106000380428000e0756000380058000e03f20003811b8000e0722000381c68000e0712000380018008e13d2002384688008e1852002380088008e0046003b8090800ee0296003b844b800ee16d2003b83ac800ee1566003b8497800ee0916003b83b2800ee0ec2003b8457800ee0a76003b829a800ee0a66003b80b7800ee0cd6003b829c800ee03d6003b8490800ee1332003b80f3800ee03d2003b8503800ee122a003b84ee800ee01e204308011c0e440047038d0011c0e24004708cb0011c0b8400470ab90011c0b8c0047007f0011c0354004700910011c07e4004702310011c1a04004706a10011c03240047071f0011c0e1c0047067d0011c0b2c004702cd0011c170c004708ef0011c2754004708810011c2f84004701630011c029400470b91029940046071a001181c48004613d2001180868004600aa001180a180046032e001180fc8004605c20011855c800460d0a0011816080046015200118466800460a1e001181c3800460cca001180f3800460cfa001181778004601820011822b800460b860011823a800460a56001185b480046097605328001c0e440007038d0001c0154000703ad0001c065c000702390001c0004000701430001c07140007063b0001c04340007060f0001c0b8400070ab90001c0b8c0007007f0001c02240007000b0001c07e4000702310001c000c002300110011c14ec00470023001dc048400770b69001dc2acc0077092f001dc1d9400770761001dc22bc00770533001dc19ac00770539001dc079c00770325001dc1414007701ff022f4008e0722002381c68008e15720023802a8008e0462002381718008e0016002381708008e00fe002380008008e0006002380088008e0a76002381d68008e038a002380868008e0286002380458008e0112002380cb8008e03f2002381f98008e03d600238011800ee0cd6003b829c800ee0c26003b8167800ee044e003b8250800ee14de003b8101800ee0446003b822f800ee03fe04a28011c0eb40047010d0011c07e4004701970011c050c004703f30011c0e440047038d0011c0e24004706810011c08e4004701c50011c18ec0047060f0011c03dc004700d50011c021c004700850011c0eac004702370011c0d04004700fd0011c00ec004706cf0011c0e0c0047009b0011c02740047090b0011c008c009b05350026c1794009b0be10026c2fac009b012f0026c2164009b02250026c013400a3004f0028c248400a3034d0028c00f41799004f80d98013e09f2004f836a811da009b05630026c0a74009b057b0202400ee01fa003b81a0800ee03d6003b81c8800ee071a003b81c4800ee0d02003b8086800ee010e003b814f800ee0472003b811b800ee07ea003b8003800ee179a003b80f4800ee020e003b81a6800ee0076004d851e814ca00770391001dc0e3400770389001dc24b40077067d001dc0e1c007703f5001dc006c00770a63001dc2f3c0077083b001dc2f840a69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c10028c001400a3020d0028c1f4400a300bf0028c013400a304390028c079c09c9000583428001605820005811b80016001600058170800161572000581718001600fe0005800680016008e0005811c8001600aa00058000800160286000581d680016032e00058086800160c1e000580e2800160c7600058001800160046000585b480016112e0005804180016010a000583ad8001601ba000580028014607820051801380146005600518207801460f26062c8002c0b84000b0ab90002c0b8c000b007f0002c03bc000b00d50002c0eac000b02310002c0e34000b05330002c14e4000b02570002c15cc000b006d00024011e04720047802a8011e0002004780a18011e075a004780cb8011e021a) (ReplayFast.packedGroup 2 0x15e05a6005781708015e01da005784ce8015e01ba005780138103a00a302390028c015400a300010028c050c00a303ad0028c065c00a3010d0028c183c00a301c50028c18ec00a3000b0028c000c00a300230028c1fcc00a302e10028c2ae400a302e30028c01fc00a300ef0028c020c00a302370028c1a1400a3))))
def a20 : List (Nat × Nat) := [(1,0xd5e65c0e2830012208003c810407c01d), (2,0xd5e5d02aa07141fc0c004c0244100079024010407c01d), (8,0x1abcc685550b004601c80e0067830015e0980488210100079027811408201d), (17,0x65d0e283801800af04f026012208003c810407c01d), (29,0xcba1c5070030015e0ad054826012208003c810407c01d), (35,0x357955038a0c0054826012208003c810407c01d), (38,0x32e87141c00cc064030013008003c810407c01d), (39,0x3f81f00f107703801a00c906002c0152091), (40,0x6af2e8155038a0c0056826012208003c810407c01d), (43,0x65d2aa071426c11c08c03801a00b6058024411c079024010407c03b01b80a403a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5782e78015e145e0057835c8015e0f2200578059824920057000b0015c0004005700030015c2ae4005700550015c0b84005702e30015c01fc005700d50015c011c005700230015c0eb4005701970015c08e4005701430015c07140057063b0015c04340057060f0015c08dc005701750015c2174005709870015c05bc0057020d0015c00ec0057075b0015c0e4c0057038f0015c0014005700510015c0f0c00570b690015c0e24005703c90015c225c005703ab0015c020c005700110015c0f04005700ef0015c0214005700dd0015c095c005707d30015c00ac00af0631002bc15cc00af006d02b1400ee0eb6003b81c9800ee0472003b802a800ee0002003b80a1800ee075a003b80cb800ee021a003b8307800ee038a003b831d800ee0016003b8001800ee1572003b8170800ee05c6003b803f800ee01aa003b8023800ee0046003b85b4800ee000a003b8028800ee0712003b81e4800ee112e003b811b800ee0756003b8041800ee0022003b81e0800ee01de003b8048800ee011e003b8118800ee071e003b81c5800ee10f2003b801d8015e1536005780b78015e009e005780268015e0e7e005785548015e023e0057823b8015e10de0057836a8015e0382005781ad8015e04460057842c8015e0fae0057815e8015e00560057838f8015e01d6005783288015e08d2005781648015e0f260057833d80ee200a3006f03424011e075a004780868011e0286004781d58011e008e00518090801460916005183b0800fa008f00470028c0eb400a301970028c08e400a301430028c071400a3063b0028c043400a301f90028c08c400a303f30028c014400af0057002dc0db400b70107002dc063400b70a6f002dc18dc0889005780288015e075a005780868015e03f2005780cb8015e0286005781f98015e0472005780e28015e0c76005783078015e07560057801f8015e147a0a3e8028c0eb400a3010d0028c07e400a301970028c050c00a303f30028c011c00a302390028c071400a3063b0028c183c00a302310028c08dc00a308790028c0d0400a300fd0028c014400af0aa9002bc05dc00af0beb002bc041c00af018b002bc063400af0189002bc133c00af0719002bc0fbc00af012d002bc216400af045f002bc1da400af0365002bc0cc400af0333002bc0cd400af046b002bc11dc00af01d5002bc145400af0669002bc11b400af0459002bc0d4410b50051811c801460286005181d680146032e00518086801460c1e005180e2801460c760051843c801460756005180fc8014604620051811b80146007e005182218014602ea005180d98014609f200518027801460646005181938014610c60051836a8014603a6005184378014608ca005182368014602fa085a8023c0eb4008f01970023c08e4008f01430023c0714008f063b0023c0434008f060f0023c0eac008f01f90023c052c008f0a4d0023c2fa4008f03f30023c040c008f072d0023c2f54008f003f0023c28f4147d003f8118800fe0472003f811b800fe132a003f832b800fe0afa003f82d0800fe0082003f831f800fe0166003f829e80ec2000b00030002c0154000b03ad0002c065c000b02390002c0004000b01430002c0714000b063b0002c0434000b060f0002c0b84000b0ab90002c0b8c000b007f0002c022c000b00890002c002c000b02310002c1d6c000b03930002c0e3c000b02370002c008c000b08970002c2da4000b00470002c0144000b00570002c1fbc000b01770002c2174000b09870002c05bc000b0005001fc0e24007f03c5001fc0f0c007f06fb001fc0e34007f03c9001fc017c007f02f1001fc0f04007f0477001fc1444007f06d5001fc103c007f0223001fc00fc094500058005800160002000580018001600460005802a80016075a000580cb800160472000580a180016038a0005831d80016021a0005830780016046e0005802b8001602ee0005842e80016130e000580b7800160fde0005802880016008e00058170800161572000581718001600fe000580778001601160005804180016010a000583ad800160726000581c7800160d0a000580028016e0582005b82618016e0fa2005b805f8016e0f6a005b816d8016e0872005b82968016e1626093a802bc014400af0047002bc08e400af0055002bc000400af0143002bc0eb400af0197002bc043400af060f002bc071400af063b002bc002c00af0003002bc008c00af0b69002bc225c00af02e1002bc2ae400af02e3002bc01fc00af0091002bc023c00af008b002bc022400af0083002bc021400af075b002bc0e4c00af038f002bc08dc00af004d002bc083400af0175002bc217400af0987002bc05bc00af0005002bc0e2400af03c5002bc0f0c00af08d7002bc0e3400af03c9002bc0bc400af03c1002bc009c00af0057002d40146008e00518005801460002005180018014600460051802a80146075a005180cb801460472005180a180146038a0051831d80146021a005183078014604620051811b80146162a005183f98014600a2005d81b680176037e005d82aa801760212005d83a68017602ee005d8275801760c46005d822280176023a005d808f8017608ee005d81ac8017606b6005d83378017608fa085a8028c08e400a300550028c000400a301430028c0eb400a301970028c043400a3060f0028c071400a3063b0028c002c00a300030028c008c00a308970028c1d6c00a30051002ec0e2400bb038d002ec0f0400bb0393002ec2da400bb03c9002ec011c00bb038f002ec0f0c00bb07f3002ec0b8400bb0ab9002ec0b8c00bb007f002ec03dc00bb0091002ec023c00bb0083002ec021400bb03ab002ec08dc00bb004d002ec083400bb0175002ec015c00bb005b002ec009c00bb06cf002ec192400bb009b002ec027400bb071101254016e05a6005b828f8016e113a005b81848016e0406005b822f8016e03fe005b83d88016e0ca2005b81d08016e0496005b80748016e083e05688013c0b4c004f0027002dc00ac00b7040f002dc03ac0a35) (ReplayFast.packedGroup 3 0x3c90015c00ec005703c30015c00ac00b7020f002dc0db400b707ef002dc05dc00b7085d002dc261c00b7016f002dc015c00b705cf002dc1a0c00b7073b002dc16b400b700b7054b4015e07560057855c8015e0f6a0057812b815ca009b01c50026c065c009b01bf0026c1554009b01090026c13ac009b04450026c11dc009b03590026c0d6c009b066f0026c11f410b5002b855c800ae00aa002b8005800ae05c2002b8171800ae00fe002b806a800ae0002002b8001800ae008e002b8002800ae0046002b81ca800ae075a002b80cb800ae0472002b80a1800ae038a002b831d800ae021a002b8307800ae0756002b8118800ae046e002b8026800ae02ea002b842e800ae130e002b80b7800ae0056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3930000c0e3c000302390000c08dc000300550000c2ae4000303ab0000c0eb40003007f0000c065c000300830000c023c000300d50000c03bc000300f70000c0004000701430001c0434000701c50001c183c0007063b0001c000c000b00470002c008c000b00050008c07ec002308970008c2da4002300110015c0f04005700510015c0e240057) (ReplayFast.packedGroup 0 0x3000b0000c0b8c000302e10000c1d6c0003))))
def a21 : List (Nat × Nat) := [(0,0x6af0e2830012208003c810407c01d), (19,0xcba5540e284d81fc0b603c80f807603801b8074036004), (31,0x197438a160070033019008003c813c04001d), (38,0xfe07c03c41c80e006f03601a80cf06683201800af05682a012c091), (40,0xd5e65d2e8155438a141070030013008001e00e004001d), (43,0x197438a17807f030015008003c813008203c01b80c0052019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21800080086003200218019800860eb6002181c980086071e002181c580086125a0021833d8008600aa002180a48008605c6002181708008604720021811b8008615720021801f8008606ea0021821d80086033a002180ba8008600b600218342800860772002181c48008611aa002181e3800860026002182e8800860246002183948008612e200218259800860e860021845f800860786002181e28008605e202d08009c0e340027008d0009c021c002703930009c08dc00270b250009c004c00430b650010c125c004305b30010c07dc004300210012c009400bb01f3002ec033c00bb03c1002ec0f2400bb0343002ec251400bb0337002ec0cac00bb0159002ec252c00bb01ff002ec053400bb085b002ec072412a1005b802a8016e033a005b821d8016e041a005b80418016e010a005b80058016e0002005b800c8016e0066005b80a48016e05c2005b83ad8016e0726005b811c8016e1572005b81608016e01da005b801d8016e0246005b83948016e11c2005b82298016e0966005b806e8016e0e86005b80f38016e03d6005b84718016e09c6005b84838016e05f60792801dc10ec007702e3001dc07e40077075b001dc0e4c00770ab9001dc27dc00770047001dc23540075004783408011e164a00d8801dc08e400770237001dc05d400770375001dc023400770085001dc0b8c0077075b001dc0e4c0077038f001dc015400770ab9001dc0e24007703c7001dc00ec008f08bf0023c09dc008f048f0023c251c008f0b450023c1f74081d003b8160800ee033a003b8045800ee0112003b8041800ee010a003b80ed800ee10ca003b827c800ee1202003b8588800ee0df6003b858980f12006700550019c0524006702e30019c0b84006702310019c1d6c006703930019c0e3c0067038b0019c08e4006702370019c08ac00670ab90019c08f4006709bf0019c2394006709d10019c0044006700810019c0214006700d50019c03bc006700f30019c1a5c006700310019c0ec400670033001dc0e6c0077020f001dc0ddc007709cb001dc106c0077057d001dc155c007703a1001dc255c007709cf001dc077c0d21003381d8800ce0d2e003380fc800ce046e00338516800ce0cae00338011800ce0afa00338020800ce0a7a00338160800ce0df200338051800ce014200338122800ce085600338300800ce094e0033801281ab2006302370018c08e40063023d0018c10ec006301750018c0dd4006307210018c0154006301490018c21a4006309530018c05c411b50023811b8008e0cae002381d88008e0afa002380208008e1346053c800cc00040033000b000cc0b8c003302e1000cc08dc00330ab9000cc0e440033038d000cc2f0400330531000cc0e2400330081000cc1a140033000d000cc021400330083000cc023400330023000cc00c4003309e9000cc02a4003308cd000cc0e1c003305e1000cc19f4003302c7000cc0b34003305c3000cc0c04003303ff000cc26fc00330251000cc2cf4003300190295400c6001600318000800c60722003185e0800c60a6200318171800c605c20031855c800c60102003181c6800c6071200318342800c6046e00318006800c6004600318046800c601060031802a800c602920031811c800c603de003182b8800c6125a0031833e800c6070e00318018800ce041e003381b6800ce033600338019800ee137e003b8091800ee12ea003b8310800ee11c2003b830a800ee0e36003b821e800ee03ce003b84ad800ee13ea003b828780a62006705710019c0e440067038d0019c0e24006706850019c08dc00670ab90019c1a040067042b0019c00140067002b0019c27440067095d0019c0a54006700cb014b400c6001600318000800c60722003185e0800c60a6200318171800c605c20031855c800c60102003181c6800c6071200318342800c6046e00318006800c600460031802a800c60292003180fc800c6047200318018800ce137e00338091800ce0066003b810f800ee06ea003b80bc800ee02f6003b81aa800ee06ae003b8264800ee0076004780ad8011e171a004781b58011e170e0047815f82532007702c1001dc0e4400770531001dc0e3400770535001dc259c007709bb029d400ce137e00338171800ce05c20033855c800ce0002003385e0800ce01020033806a800ce011a00338041800ce046e00338005800ce071a003381c4800ce001a00338342800ce07f60033811c800ce00aa00338019800ee033a003b801d8011e0e52004784cb8011e12de0047810e8011e10c2096c801dc01540077019d001dc084400770123001dc052400770ab9001dc22b4007708b1001dc084c007708c5001dc02f40077099f001dc2efc007705e1001dc087400770161001dc07cc089500338298800ce0c2a00338091800ce071a003381c4800ce0d0a0033802a800ce029200338470800ce080e003380f3800ce0e5200338287800ce077e00338462800ce12e6003382ab800ce069a0033820b800ce0742003383a1827d2006305710018c0e440063038d0018c0e24006306850018c0b04006300830018c02140063000d0018c0b8c006301f90018c2ae4006306810018c10ac006300050018c00ac006309590018c14240063090b0018c00cc0063079302f0400ae0722002b81c6800ae0712002b8340800ae0106002b8042800ae0d0a002b814f800ae00aa002b855c800ae16c6002b85ad800ae16a2002b85e7800ae066e002b8362800ae124605348011c020c004700850011c0e440047038d0011c0e24004702e30011c08e4004702370011c015400470ab90011c08f4004709bf0011c1a04004700110011c0014004701ed0011c10ac004709e90011c23340047050f0011c1784004706a90011c00c4004709a5029140046032e0011811c80046046e0011810e800460006001181bb8004602ee001184348258a0007096b0001c0dd4000500058043800160722000582d980016165605348001c21a4000702390001c08dc0007021d0001c25ac0007043b0001c05d41105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x792802dc08e400b70237002dc05dc00b70055002dc066c00b70517002dc0ddc00b7008d002dc022c00b70089002dc052400b702e3002dc07e400b7075b002dc0e4c00b7038f002dc2ae400b70233002dc011c00b709f7002dc0f1400b70389002dc235400b70277002dc076c00b70865002dc21cc00b7005f01e140086010e002180058008600020021800c800860066002181ca8008605c6002181708008604720021811b800861572002180108016e137e005b846c8016e1002005b81dd8016e12b2005b82be8016e0132005b80128016e0486005b81238016e11a6005b821581702004b00830012c0214004b02c10012c02f4004b062d059f4008601aa0021804680086011600218044800860016) (ReplayFast.packedGroup 1 0x16e01da005b802d801760246005d83948017611c2005d83f78017608a6005d80f38017603d6005d8271801760a46005d84838017605f6))))
def a22 : List (Nat × Nat) := [(1,0x7141e20cf06602440be04e), (2,0x32e050418205e01f00c005e02000f807403200e), (8,0x38a0f106782440be04e), (9,0x32f1974bf257e2aa07142820e4070035019c0c102780f8078030017808003e01d), (12,0x1abccb81c5057026012208003c810407c01d), (16,0x6af2aa07142820cc057026012208003c810407c01d), (17,0x197438a16008e03e01c00cc06402000bc04801e008003a014), (18,0x155038a14103c818409a03c01c008003a019), (21,0x1abccb8141070030413c098048817c09e04502080f803a012), (24,0x38a0cf0648304122041), (25,0xcba5540e2838019e0c1057026012208003c810407c01d), (29,0x1974aa81c50a0838019c0c906082b813c098048813c08203e01c0074032004), (35,0x1974ba05540e285041c009e04e026010804f01f00f0070020), (45,0x6af32e955038a14108e04601c00d0067033418a0c105802b813009104202000f204f02080f80780380100074032014)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1558 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1558 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1558 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1558 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1558 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1558 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1558 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1558 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1558 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1558 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1558 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1558 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1558 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1558 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1558 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1558 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1558 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1558 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1558 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1558 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1558 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1558 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1558 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1558 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1558 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1558 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1558 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1558 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1558 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1558 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1558 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1558 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1558 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1558 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1558 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1558 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1558 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1558 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1558 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1558 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1558 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1558 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1558 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1558 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1558 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1558 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1558 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1558 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1558 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1558 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1558 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1558 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1558 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1558 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1558 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1558 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1558 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1558 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1558 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1558 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1558 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1558 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1558 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1558 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1558 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1558 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1558 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1558 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1558 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1558 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1558 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1558 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1558 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1558 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1558 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1558 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1558 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1558 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1558 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1558 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1558 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1558 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1558 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1558 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1558 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1558 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1558 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1558 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1558 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1558 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1558 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1558 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1558 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1558 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1558 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1558 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1558 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1558 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1558 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1558 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1558 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1558 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1558 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1558 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1558 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1558 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1558 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1558 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1558 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1558 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1558 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1558 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1558 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1558 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1558 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1558 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1558 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1558 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1558 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1558 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1558 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1558 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1558 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1558 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1558 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1558 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1558 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1558 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1558 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1558 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1558 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1558 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1558 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1558 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1558 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1558 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1558 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1558 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1558 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1558 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1558 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1558 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1558 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1558 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1558 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1558 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1558 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1558 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1558 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1558 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1558 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1558 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1558 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1558 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1558 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1558 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1558 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1558 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1558 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1558 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1558 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1558 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1558 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1558 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1558 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1558 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1558 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1558 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1558 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1558 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1558 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1558 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1558 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1558 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1558 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1558 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 6, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1558 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11270) : outRef i%2≠0 → outRef i/2<1558 ∧ newAt (outRef i/2)=i := by
  by_cases he0_88 : i<5632
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
      · by_cases he0_11 : i<704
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
          · by_cases he5_8 : i<512
            · by_cases he5_6 : i<384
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
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · by_cases he9_10 : i<640
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
                · have h := routePg10 ⟨i-640,by omega⟩
                  rw [show 640+(i-640)=i by omega] at h
                  exact h
        · by_cases he11_16 : i<1024
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
            · by_cases he13_14 : i<896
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
          · by_cases he16_19 : i<1216
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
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
              · by_cases he20_21 : i<1344
                · have h := routePg20 ⟨i-1280,by omega⟩
                  rw [show 1280+(i-1280)=i by omega] at h
                  exact h
                · have h := routePg21 ⟨i-1344,by omega⟩
                  rw [show 1344+(i-1344)=i by omega] at h
                  exact h
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
          · by_cases he27_30 : i<1920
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
        · by_cases he33_38 : i<2432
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
              · by_cases he36_37 : i<2368
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
          · by_cases he38_41 : i<2624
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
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
              · by_cases he47_48 : i<3072
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
          · by_cases he49_52 : i<3328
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
            · by_cases he52_53 : i<3392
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
        · by_cases he55_60 : i<3840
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
          · by_cases he60_63 : i<4032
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
            · by_cases he63_64 : i<4096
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
      · by_cases he66_77 : i<4928
        · by_cases he66_71 : i<4544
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
          · by_cases he71_74 : i<4736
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
        · by_cases he77_82 : i<5248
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
          · by_cases he82_85 : i<5440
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
  · by_cases he88_132 : i<8448
    · by_cases he88_110 : i<7040
      · by_cases he88_99 : i<6336
        · by_cases he88_93 : i<5952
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
          · by_cases he93_96 : i<6144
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
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · by_cases he97_98 : i<6272
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
        · by_cases he99_104 : i<6656
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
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
          · by_cases he104_107 : i<6848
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
            · by_cases he107_108 : i<6912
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
      · by_cases he110_121 : i<7744
        · by_cases he110_115 : i<7360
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
          · by_cases he115_118 : i<7552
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
          · by_cases he126_129 : i<8256
            · by_cases he126_127 : i<8128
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
    · by_cases he132_154 : i<9856
      · by_cases he132_143 : i<9152
        · by_cases he132_137 : i<8768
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
          · by_cases he137_140 : i<8960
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
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
        · by_cases he143_148 : i<9472
          · by_cases he143_145 : i<9280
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
          · by_cases he148_151 : i<9664
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
      · by_cases he154_165 : i<10560
        · by_cases he154_159 : i<10176
          · by_cases he154_156 : i<9984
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
          · by_cases he159_162 : i<10368
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
        · by_cases he165_171 : i<10944
          · by_cases he165_168 : i<10752
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
          · by_cases he171_174 : i<11136
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
            · by_cases he174_175 : i<11200
              · have h := routePg174 ⟨i-11136,by omega⟩
                rw [show 11136+(i-11136)=i by omega] at h
                exact h
              · by_cases he175_176 : i<11264
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11270 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11270 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11270 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11270 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11270 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11270 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11270 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11270 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11270 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11270 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11270 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11270 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11270 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11270 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11270 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11270 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11270 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11270 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11270 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11270 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11270 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11270 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11270 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11270 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 22, newAt (1536+i.val)<11270 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1558) : newAt i<11270 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
