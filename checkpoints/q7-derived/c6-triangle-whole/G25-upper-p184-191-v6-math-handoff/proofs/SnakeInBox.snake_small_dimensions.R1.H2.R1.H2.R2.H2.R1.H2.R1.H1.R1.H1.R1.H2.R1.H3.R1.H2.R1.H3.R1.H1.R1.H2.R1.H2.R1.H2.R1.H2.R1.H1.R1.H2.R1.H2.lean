import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3dd4fb63ddd58d625d57f5c897213c654793bed6983c2546728a9159291958522a129921653aa21d545b21fea9eaa46a6e516aaaeaa42a7fa9b43984bcc396aa3ea7e0c311800872a6a330c385a9a4a74299c20910c059e16b8362167059116401e70d68359112443510d034d0d20306 else (if page < 2 then 0x6bdd2c6abfaae5ab32ac2aa96a97a9d4f303d04f433d11b8aaa34e133884e12315c8e123408d66dc48cb6a1c8ce6b82ae4ab2ea741608584162c5c717185c16de5b70ab8c45668544546849a11114da106a85a0d0c3c1910641a1a685018c6832ad3ab26abfaacaaa1aa52a83a9c4f74 else 0x9a5e7079c2213984de1369c0a0ad804a66b804600f998200e997e46f961a4478f724e784863d58f8dff98f5a23765b597bac36ae9ab42aa971b2b13aba2afa7139c51ac4ab0bab9eaa75ab96be70b1cfdabfeae6ab36a98aa1ea766f6949452a1b9b52a9b9d524d4ac6e853bf6be53cc)) else (if page < 4 then 0x172845a0e90317065690aa42e90fa432910a86ea1da936891a27a82f9e6a76aa686a409b9e6efa5c25c392fe4b492f6962a6469a7a4c692f850e13fa505a276899a3268c5a2f973d9ec677d9f3678659a96725a69dfa5ae9e1e8075e1977693ad62d592563758ba6cd9dea6b89ade730 else (if page < 5 then 0x1b5c6d61b446d01b3c6ce1b246c41af46ba1ae06b51ac46ad1aac6a81a3c68b19e4675196c659195c64719085fc17705d3174594ba471a017709db2765dd757575d2c7471d147429ce572e5c737175c40703dbde6be9ab3635573257795c852d13094b2119244b4f4b3894cde2a1c9fe else 0xe7038d05f81620776b56ad4eb4b74e5d36721db116adda7669d1a69699975b5d617565d5575258195ea50c1427508941b50313ed4fa93dd4da133c4ccd31f48a922347d51f247b11e9427509442250883abce7b39dce623978e4f38f4e2d2d7cb592c88b1e2c5cb0b2bb89661b646d8))) else (if page < 9 then (if page < 7 then 0xa2f286f9d0e86e926e6d9a17649a9b627fb923a6d09fea3a7a17e64098fe7e298de10983cdfdf7dd9f507cbdf237c91f1575b53086ac9306464118e449da216881a1f6abccdb7130a832a149f9686da196860e0c5c9cc4d4a9566327c573127d9125577511842709e7258492f248091f else (if page < 8 then 0x7349c457111bfc6b71d0d743006b69f9d8d7611d90a39db505e35dbd76b6b52ad16b44ad06b40acfeb3eacf6b3caceeb3876ac03f61b016e0eb880c922e20e974a899922a9a0a5bcf923db295e8e3d0134039560a94e710a906674a8e293ca4eea37a8aea278eba939a4e2937a795f0a else 0x815e2608676852a138339877a03b97ea7c5a13e246891e17e7e400a7ad416b99af262a5b5800002c28a551321246bd1cc0ad25f122dadfab8830039894cfb506b139e22686c36b0d09a6c0d8824e693c7ad1db963cd56aa0044faf41c8917243965350d537348b978a72adc226da1cf4)) else (if page < 11 then (if page < 10 then 0xf7d4165bc69897e490e2928c9a60f5015232e27aa9b8e6de9f260eca2322124ad02925d2e69aa4167f77a069cc4aa476b373099e1e6c9815c1017407c8378620c54010202b95c6042b61e987c13584f314e156255904cb154c2379ed43b10f443d99d1a89d80f21df97f29bb892676f else 0x1e293c93a2119d4701a63699119e6e5097a91c9f6787a5cf14c410c9ad393239b100aa0f283f959169b272fa7bd9cc89486e650c7053097c759ab511c0986b7e05be4114a4b96e0c24461f8364a129f9673a0dc96e053e4734dade4dd52306da978c59554376a01c7a6b01be36fb6890) else (if page < 12 then 0x1bd49b1306cc803875f643ce96473cdc17776a9d481b4c63517fcad09a6543348b50cb01fd4c415414c3149c5740e9c9a561925f15a4451e12812ae1a5c18558e4748529168f754a84572fcf3cad290c825f661d6fd5188461c2dc1b71a6c4c9dca90b788986e0889e3ced19c036dcc7 else 0xa5465de7051ce66de8489227025106617787e518b76dd43f47048df5172420415d94a3738419aa76a17b370e67d02d441854a0fed593944b62e1b804a591340604f3d3ce58a5624661711d5cc65271b9352c667b12c44d23e34f9b4aa877a21305960d9a13e61802111e7dac269cd82a)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x7de0f65a439d549f1019272ee63658a5da406bc493120544f3df28aa9e5009222344d5a8c408b4fc08f13e19f0647689441401b974068f8562b18aa6b4c6dd3ae4b6c2c31be22d91c9d6b64ebd23c907b41f0e2677425ba964a57f75a048f4a51c1c0855bb49ea44c1237d54fa770f71 else (if page < 15 then 0x74e9d3b3ac1c8b69f5c8f01dc9004e84551069094256755a149fe1802ea8fe053029d95e1de9802c8f974770b5a2bbd4296c5a72678e1e39788091e78eddc85a284d8613985b61c178254e66e41618259618c54ca7366fc20192c344b9c7656a9b566c5147b4f1638d3e457835bd07b3 else 0x5669c101fa05de6d9819447295222651478862552673beb486b3aa264ffdcea91648e617404b901f929304702503d510163d88f8e3eb8dc410043fc20f90e92ea168510096ed0fa5625379d2b17b9e6ba5a944947ad08c110666b9266d62865d16996df617f570d96765999e71ca5d8c)) else (if page < 18 then (if page < 17 then 0x621a99498a24be00d1f079e75e1e7c029aa998a6aaa6d9d5f757a9de9e625c0a71aa2343f43c3ad528b898a479a1f9908620956485dad5e35cb17234b541df221d4667bac86053298a954b0861a7b59e596913fd58295251afc8dd70695a05621587562d59c06d482c4a45d53754611b else 0x6d955a87406b361b8eb3500d92c0a3e800a934c45e65ad5161e7621b5ded4b287b1b574e8c0af73814b392a25bb9f7a76b02c46da4e9482f73296517b151997869eb87b965dda62a69b6c85b1ba7764b87c1668b6d024417b559c874c929e78a1e227b75eb59289ef87bb27647b3e588) else (if page < 19 then 0x58c8bef46a8f3f3ca82e008b014b207058802cdd2d9f75b4e6d3d55c17ad0c61b6dfed7278dd39c60f907391b847b126bf0f359f508fe93633744060f54f796c5d9cb67059bba2720dea23d9bf9ec59736718685a3f0f721265b455931e25997442454795b3567d5947df5b197c44fc3 else 0x79184aba54ddba3bb08bf9c560dd2351f934a91a1d62819d762495f472f031a1e508096e602ea58860e9a2a176d7b2893655d8b92267cbb071c9d67127d0e41b887836c8c48a541276c5281aba51d5abc6aec45d5805ed418945419351ede74ad7625e25c1e4c495f0a0d4188592d1a9))) else (if page < 23 then (if page < 21 then 0xa0929671d2a394568e78d12082210b8809e675661b9b548ae7c246ca92ddd41729dca89a4decb4a1c48d024d39c3709a518475a8565400c93dc15159b70f8253d5b631489c9255a808d629a2162da055d6d288e923a06be26547cf7af8f986b90a4e67c926a6c042cf5229b0d5ca8a3d else (if page < 22 then 0x1438556157c3760178f733b79ed91551496288d5ed66a19a74105ca64a20dee7bfc0a26e910fc3e20f873f455995928062787246a5dd0196660dc937929fdba5608033e295213e2572e6d6c6c11b0855e5d8d59e26a0f6e0c606ed627cde19210e241211d4d751dd496619987924e9c9 else 0x1564de6523406703acf342df5d655535d4e655a1eb92040fc9335ed33c695eb1454de80f9189b4e615575531d7b547524f03f5513554d4ec55514b730f67f9655551b52d4f173f594c66e7d8675a0599f554939169618936228fa162e588f9c65ec331b8b9930240e324a8b87147c572)) else (if page < 25 then (if page < 24 then 0x23707b89136478963e58e39187813aed5031f2c7cd6af64a16ae4ea9126d39b1c1c4bd1edc7d514f87ce1ed07b6753d8003ef47d06af88941f187c01f506d2762c19b07883a667656bd6d680805b91f01774c17b30316e5140cba026f5ea6145807c627577037380684264d9f24ac0ee else 0x1aa554501565fea089fba265a185acdeb3975426ca65e47bf0c80df83b34dc6368580f187061d60114e04f4460137e5502400cdf69a8985192a4696544885689907807bce5b822a87851ec07b102a66d36ec998f1245e121e486f3763e591654414d125db4c23688eb9ca07971f28dc5) else (if page < 26 then 0x66987c17bf161e58f878e1e9e455031638c11947bd7a786de538955802050666758073541c59f7c4d96512588a29ad16e803093ee01c88931e207bb1de5ea0532400b1ee46f658f487a1e88df369640a67bc980e01f5efb1415a6169687b223607aa381805f231997a69815ae1a0a7b6 else 0xad5cdf73700dff02e0dfd37f986d38046a338015ec027c98b046061b3704e0337e87d693584869b69788)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4f247cb1ebd3cba3a87ca1e1561a53e144623747f051047f612497616c588cf53e47d721fc8d552f6b4022b077d124c4571c9c67e5cf0edfad0184b6d10c4e18794471edc7b9014d45f1256b40220559222ec9971fc400001c47cf15787c31ec07ae6cd8dfb3c51eb91ed400138280dc else (if page < 2 then 0x2276b403d3eb4059f8073ad00072ad02b40ad02b40ad004f9ad02b4013eab40ad02b40ad02b40ad02b40ad02b40ad02b401872b40ad02b40ad007d8ad004911efab401c5c7c2ad02b40ad007dc143539521f48fbad02b40ad02b401ec57244f15ab4ad02b40ad02b40ad007b4ad02b40 else 0xad02b40ad02b40ad02b404f22b40147ab40ad013caad02b40ad02b40ad013c62272b40ad02b40ad01992ad02b40ad02b40120eb4045c6b40ad02b40ad02b40ad01867ad0057aad0058fad02b40ad02b40ad02b40ad02b40ad02b40ad00787ad02b40ad014fbad02b40ad02b40ad02b40)) else (if page < 4 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40231048a223c48cad000ef else (if page < 5 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40))) else (if page < 9 then (if page < 7 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else (if page < 8 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40)) else (if page < 11 then (if page < 10 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40) else (if page < 12 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else (if page < 15 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40)) else (if page < 18 then (if page < 17 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40) else (if page < 19 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40))) else (if page < 23 then (if page < 21 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else (if page < 22 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40)) else (if page < 25 then (if page < 24 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40) else (if page < 26 then 0xad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40 else 0x2b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40ad02b40)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x50018004101f00f007003001050018008002080f807803801050018008002080f0070030010608204082031c1040810407f8204101f80c70408203f01cc0810407e039fe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02f9b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016810388104063c4082031008f102080c405304062029008f102080c405b0406202d008f102080c405f0406202f008cbc23f2f08ecbc2230407e031017cb42532d08ecb42332d088eb01680ac017ac05e02d015de02d015802e5211d948467480a404e009ce037017809f7017809c00f1d088db00f8074037f00e806c01719088d701b807c02f5c06e01900bee01900b801e8804401e00da204f008803e780bc03e00f9e02f007802e780bc02200f9e01f008803ef00f804401f3c02200f003cf008803c0177804401e00b9a02d00e80366807402200db403a011006da01d006802fa011006802e480a4032009,0xbb70b530aef0a8b0a5c0a2d09fe09cf09a009720944091608e808ba088c082807c407600731070306d506a70679064b061d05ef05d905c305ad057f05690553053d052704f904cb049e048804720444041603e903d303a5037903630335030702da02ac027e0250022201f401c60199016b013d011000e200b40087005a002e0000) else (if page < 2 then (0x7103681ac09be40e2069014d8429f610a0d8425f61096d8423f6108ed84223fc0be04f00fff02f815c03ffc0be05b00fff030817c03ffc0c205f027d74237840ba04d00efd02e816c03b740b604d00ef902c8124033c40c2051008f10288134023c40a204f008f1030814409f4409e049008f1028813c0934409e04d008f1028813c09b4f0a0d3c25f4f088d380dc05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a0076781bc09e00fcf02f813c01f9e04f025803f3c0de051027e7817c0a204fa685076813408a00dda05d02681168813408a00dda0510268116e814409a0459a04b022803768134096045b604f026812f48164092045920470228027140ca045002e2815408a005c5032815408b8a055026811714092045002e28154092045a084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020,0xa830a550a270a1109fb09e509cf09b909a3098d095f0931090308d508a7089108630835080707d907ab077d074f072106f306c5069706690653063d062705c3055f04fb04cc049d046e043f041003fa03cc039e03700342031402e602b8028a025c022e01ff01d001a101720143011400fe00e800d200bc00a60090007a00640000) else (0xb105782b41537e0bb05782afac1760af055dd82bc15608bbb05682ac1175e0ad055822eec15e0ad055f482c4152089e7057829c10fce0b7057829edc15e0a7043db82a414e087e705782a414f5e0a9053821edc15e0a9053f08304142099e1060828413fc20a104f82668413e09b04bed82ec13e09bbb04f826c1174209f04c825f5c16e09f04beb827c12e087b704f826412f9e0af04f823e040e2061020c081e40e2041bf8586fe141bf84befe11ffe077037817efa171be8506f614bfe07b035816ff81f40f605bbc85c6f2161bc8506f211ffe07702b80dff81e40ee037fe07903b815ff81e40ee067b8853ee2141b884bee211db88466e2111e206f0368147f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881b409a02dfa0710368137e81b40d602d,0xa0409d509a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004ca04b4049e0488045a0444042e041803ea03bc03a60390037a03640336030802da02ac02960280026a0254023e022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x23c01f1a00d8b005c480261400b0107883841830107c83841830107c83c41830107e83841830107e83c41830107e83c41c30107e83e41c30107e83e41e3f60eb06d82eff41f60eb05dfc83dc1ce0b7f1077833c15ffa0f107682b7c41da0eb066fe83c41da0ebf10748324153e20e907382a7c41d20e7064f0837c19e09ff90708364133c20d90648267e41b20d704cf883841a20c9f1070834419be20e1068833fb41ba0cd062f6834419a0c5eb067832c1179e0cd065822f5c19e0c9063f2831410a045d5062821408bca0d506281175419a0c5022ea832418a04580030417c0bc05c02c01410106082c4083820b10508106020c105f81070417e0a1020df82dc15e09fbf05d82bc13f7e0bb05b827efc1760b7057e082fc17609fc105f82ec15f820bf05d82dfe817c0bc05d82c815403afa05e02ec1640aa04d00eaec1660ab04ddf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7883041620a9f106082c415fe20b105782a7041620af054f882c415e0ad,0xc5a0c450c300c1b0c060bf10bc10b910b610b310b010ad10aa10a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c052504f504c6049604670438040903da03ab037c034d031e02c80272024301ed0197014100eb00bc008d005e002f0000) else (if page < 5 then (0xfc07c02400f80780087f02400fc0730087f03c012007e0380043f01e009003e01c0021f00f004801e00e0010f004801cc0e0010fe07002400fc0600087803801200700300043f819c09003f0138021e00ce04801c009c010fe06602400fc04c0087803301200700260043f819009003f0120021e00c804801c0090010ce064024009c04800866032012004c0240043f817409003f00e8021e00ba04801c0074010fe05702400fc02e0087802b81200700170043f815009003f00a0021f00a804801e0050010f005402400e00280087f02400fc0230086602400980230087f026012007e00c0043f812007e00980427812001e00980426012001800980433c18a0c10278114083c506271408901040fe81f7ec0f7ee077f1038f781bfb40dbd606be9034f28197840c3be05fdd02eec8167540aba2051cd026e5812efc07f72039b3019d880c6bc05f5602ba9014d3809e9404b3e01f9d00ecd806e5c02f2a015,0xb000ab70a7b0a3209e909a00964091b08d20889084007f707ae0765071c06d3068a064105f805af0566051d04d4048b044f041303ca038e0352031602cd02b702a1028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x12c05600b9601b005c501280162805400b6007ed4757e8072ddd86d9fe07c03c00fc0780387f03c00fc0730387f03c01c007e0380183f81e00ce03f01c009dfc0ce06601f809c04cfe07803200fc0700247c03c01900780380123f819c0c803f0138091e00ce06401c009c048fe07c02e80fc07801d7f03c017407e03800ebe01e00ba03c01c0075e00ba03981c0075fc0e005d01f80c003af006602d80e004c01b7f02e816c07e01d00dbf81f00ae03f01e005dfc0f005701f80e002efe07002b80fc06001778038015c07003000bbf81980ae03f013005dfc0ba05701f807402ef005d02b80e003a0177802d815c07001b00bbf81e00ac03f01c0059e00ba05601c007402cf005b02b00e00360167f02b815807e01700b3f81f00a803f01e0051fc0f005401f80e0028fe05d02a00fc03a0147802e815007001d00a3f816c0a803f00d8051e00b605401c006c028ba05b00e806c023f005701c005c023ba05600e8058023ae05600b8058023fe07802780fc07000f7f02e813c07e01d007bc017409e03800e803dfc0ae04f01f805c01ef005702780e002e00f7802b013c070016007bc015009e03800a003d7409e01d008c03dfc0f804c01f80f0018fe07802600fc07000c7f02e813007e01d0063c017409803800e8031fc0b604c01f806c018fe05702600fc02e00c7f02a013007e0140063c017407001d004ff81f809003f01f0021fc0f804801f80f0010,0x106d104c102b100a0fe90fd80fc00fa80f900f470f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310bf50bac0b630b1a0ad10a880a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a064105f805bc05800544050804bf0476042d03e4039b0352030902cd0284023b01f201a90160011700ce009200490000)))) else (if page < 9 then (if page < 7 then (0x3f41820bdfd05e82eef41760adc105e82efe4172099f905c82a7e41820b9c105c8267041720a9f905c82dee416e099b905b82a7041720b7a504afa82e6e414b660a5bb05b82ceb41520a5ab047822e6c11a08b97047821f1414a085c504a82171411a085c504482162c10b0e085fa07903afb03580afd81ac097b40d602bee067013e9033809f2811404bd40ca045da065022e90328117d816c0977c0b601bf605f02dd7023805ef815c02f5408a015ea055022dd02a8116c815408b0407a01df204101cc101c8066080e4053040720379402bd4073c80579012f5019da029012e6023e806402b9804f6013b804ea013,0x77e075c073a071806f606d406b20690066e064c062a060805e605c405af059a05850570054e052c050a04e804c604a404820460043e0429041403f303d203b10390036f034e032d030c02eb02ca02a90288026702460225020401e301c201a10180015f013e011d00fc00e900d500c200af009b007b006800490036002400120000) else (if page < 8 then (0x3961c0c1c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804ceac72d07501aba01c5c1d406aaa808a0420028009a20cba0c802476907f03e00fc078ed20fc07c01f00f1dac1f0078e28338181c5060013b8803aed60fe03f76b07e01f39f1c5f581a27571a1f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c004bf02000fe07a03b013c07d1c02280f004001d00d00162007102680bc040011007003280080038810407c03c01c008002300070830417c0bc0580267b81760b0057829811dfc0fc07803841bc0dc06803001410007e83e81f20dc05df883841820be05e02c0133c507283378a0e5064d0018008002080f8060020a0030010004101e00e005e020e28334193e80c105d82dc148094b002000c205e02e01400416003081780b80580280082e008003881b00d00500187e83e41ebda0eb055fd83b41d7ee0e7053fb83bc1cfda0e5062f4839418bd60e7eb072f383975418a095f506a8317741aa0c5d906a83176c1afc80d4066032018a084,0xc560c240bf20bc00b8e0b5c0b2a0af80ab90a870a480a0909e409c1099e09880963093e0926090e08f608de08c608ae0896087e0866084e083607f707b80761070a06a6063505de0595052504db04850462043f03e803840361031802c1026a021301f101cf01ad018b016901470125011000fb00e600c400a20080005e00490000) else (0x3a01700a90530290111e00c005882b0150090ec06e034019a0ca0464001f20f607a0360171f20f607a03a01b00b8a501a80b404c025802b7817c09f04d025811db00b804c82581280888003841bc0d80680282000f107703a01a00b08003e41e80e806c02e30014209e04e0260121c00a104f0270130090ec05e02b41540a4046714192085aa801f008803c009d00e077804001e40e807103380dfc41ca0b705782a7c41d60bb05802b4149c505b80ded8120036008554017807c01e0048003f41f40f40668314179d58e0617004001c40d805002280c005fdc0be05802bc13608be2819409bd00dda06a0330193811ac7c41c80d4068833c18a084b4c09800c6b02781300970437702f815e0aa053023aaa002800c004de06702f816e0b1055828013e09a04850018007102080f8078038010554042802800d7004001c40dc04f02680c005b7004001c40dc06b02680c0023c009003501980c80600085700f806002e81680a804c9701b807c030017808ebc07e030017c0ba0560275f810007f03981b807dd58e0617007202000e206e028012406002deac70307201c40da066016eec357f5638183900fe06f032013f761b0c0be04f00fde010007d03c817c0ae037e4071036819805a022009002800c004a0030010007f02080f006e020a581c80d4066032008abe07202d01580a80128d81c80b405602a004b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836c1b0c1ac056d60687067013b961c5c1cc066,0x1196114d110410bb107110280fde0f950f4c0f020eb80e6e0e250ddc0d930d700d310d190cc20c860c3d0c1a0beb0bac0b550ad50a8c0a690a2a0a1209bc0997095b091208e0086307ff07cd0769070506af0658060e05b7056d04e00487046f041603d70380030402a00256020c01c20190015e012c00fa00c80096006400320000))) else (if page < 11 then (if page < 10 then (0x8e00f004001d00d0064019ac019c0ae02700baf008003c81d80aa04501c4001fa0e106f036019e0cde2833410b28038819c06e0300148092000e106f03401920c104cc7009a03c01000740340148e017007801f00e80500191c01e008003a01a00880168207a02f01700b604a00d4001e20e506783141610007c83d01b00c9054fc83c41dc0ec06082a7c41dc0ec0740384161780af05682a411808b8003f41f40f906682efb817c0af05502a411d7803e81e40c2049014c600b004100e80640117a03e01ec0d405a01d7602ec15e0ad054fe83e41d00d8060ff03e01ee0e605b6a02701300950427e03e01ea0e406a6002000e206e028012408203e01e00a63c07f02780f804001f00d0046c008003881840bc04d010007630069024811407002000c80525804101680a804801d008c60092038010006402c014bc02000f207402f815c0711c03e818408a02000e8016300370100064028011003c700b803c010007402800bbf02000fe07a03b01b807d2e03700f806002f013003a5803c01800b40540240064a00d003801800a4048008bc02000f207603a01a00714c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a00744006002000880380180088003f41e20ee06783341611002800c004001100700323803c01000740340140064700b803c010007402800c8003f41e80eb05d82b6000fd07a03c41d60bbe105c026412c0940447082f813e09a04b023a000e106f03701a00a08003841bc0dc06c0343801800a104e0260121fc0ef075039819c0ae,0x144813f113b2135b130412e1128a123311dc1185112e10d7108d10430ffa0fb10f680f1e0ed50e8b0e410df70dbb0d7f0d430d070ccb0c4e0bea0b860b220acb0a740a1d09c6096f091808c1086a081307bc0765070e06b70660060905b2055b050404ad045603ff03a8035102fa02a3024c020201b8016f012600dc009200490000) else (0x2aa044009e049018008003a011e806ed03e81b40cc02de283c013c070026012003d8d8ba20ec05d80b8058028bf45d107602ec15e02c0146b032e8714098048d5c1c502601231a03b017602e01600a3b51abc0e206f032013eaa004fe41920b00548290133e80c505e02e0164099042ef02ec16e09f04d026411dda8d5e07d03881b40cd9701d80a901d00b8059d00dda023e7c6edc680ec05d82a405c02cf9078838419e0af054d54027804401e004aa8110028013c08a030010004401941036017008202f016808003a00cf605d82e016e0a604f80dbe41e20ee07603a01c20cfed46af03501980c9f20f107703a01c20cf0587883941760af056cd816c03e01c00dc04c013e806ed03f81bc0c804fed46af011c400a0030010004401c005e046af009f0235781cfb51c0e3c05e02780f804001f00b0046fc08003f81cc09e03eec06282f015a0aa042eb102d01580a97c04001f40e804d02280f001b0007c83841bc0dc0680267811abc0fe05f02a013e2004f018008002200c0045f810007f039817807d1c01e008003a01a00a0044017fa0f907403841b00b8d5c1c5042eae0e281975885801a8080030815009e04d01000775883500fe05f02a013f1b02d815c03601771407201935703300997e015802cbf00a80146ae067013b2e02e80758d016c036c680ae01768606401238b03901c00640306b0067033009c04ce046af02d01580a9c08d5e0d702d0152000fd07a03841b60bb,0x10c2105c10100fb90f600f070ec80e960e4a0dfe0de60d9d0d470cf10ca50c590c340c1c0bd00b870b480ad50a640a0e09b80979092308e708900844081f07c807a3077e0766070206b8066f063d05d90582053604df0495043103e803c3039e031e02d20293026e0249022401ff01da01b50190016b0146010700c80089004a0000)) else (if page < 12 then (0x11c03e813404001d00a00463807d02680b404001d00a4a00ce04901800a40480198f01fc09e02f010007c0357c04001f40d805500efa02f01640a904c82175783800fe05f02a007fe41ae0bb05b827c06dc08d5e06102f815003f2c01800b405401d002f3f07f03f00fc07ce7e0fe07801f80e1d041e00900380042e9027812001e0085d204c0240030010ba409e04c00780319a0bb05782b41535541fc0ae03f00baaa83f815007e014703011eb12aa04781a805e02a00f804001f00e80380098008003f81d80dc05e02080f80780380186002000dc04101f00f007003001780a801d8008003881b80d805002080f80780380186002000dc04101f00c005e026010003a000fe07103381780a003e01800bc01d40078030010007403401400880380190007f02e010406e0300100074034014bf02000fe07d035817809e03ee284041f20e106f037019a0a0bf01fc0f2071037017807c0379701b806e03001780a403e00e88013c092030014808002200eb802000e206e0280124082029fe057027812004101f80425806c02280f006002d002e3407b02f81700b204b00da2004f02480c005e02000c8047a01bb40fe06f03200befc08003f81c40ce05e01f00df5883c00e1fa0f907403841920b8d6206a03301935881fc0be05400ff57358eb1011eb1009fc839c16e0b00548293811a1c19c07f02f81531a02b8150037013e362e882b8150037013d540138034014009afc09000865d07883841a204e02463406082c405c02cd620e00305540148044014009b802000e206e0338124060011d5e0e003f817c0a804fb802000fe071036013c060011e046af03f817c0a801fc680cd05d80b8058028e406402d01580a804c0240114024004eac70303f81c40de064,0x141113ba1363130c12b5126b122211d6118d114110f710b81079103a0ffb0fbc0f7d0f410f020ec30eab0e110d870cfd0c730bf60b790afd0a800a1c09b8095408f0088c082807d2077b072206be0672060e05e905a0056e052f051704ff04e7049e0452041303c703880363031702d802b30274021001c40160011400c8004c0000) else (0xd6065d0e283301910007083781b80c906282835707140abac0cba1c5032eb032e87140e2051027eb032e87142e011004001c40dc050017808003a01100775638185c01c808003c81c40dc04d018004620050018007402200e0046b032e871400bf40be05d82a813403ad6065d0e282171b17e416c0ae02080ff58197438a061028813e3805c010007403400cd6065d0e2815680080030810407c03801800778a0c0028803e3005801c0080032014003eb109701ec0ee06e03200f806002f0076b103f81bc0c802fd601c5042819757071400bac0cba1c506add82c015a0aa052023358858010006102a013c09204501000778a10007c83c01aa0b805455402780bc01e0049601b007803001680a40197004001c40dc06502280c2c008003081780aa0450107c839c17c0b705902a406dabc2e00fe04001c40d805002280c005f8d016c0ae02080ff7601840be054027f5638185c010007d03881b80a0030014ca00ca04501c00c0052026940114070030014809800bbb00fe05f02a007f7601840be05400fff02d815c09e02080ff1b02d815c07f02080ffa01cc0b805b02c015c0a90524400e2049018008003201100776a35781fc0e206f0326af07f01c40de064017eaf07f01c40de064027f3e38a81fc0de02f8003e41e80f006c032018a0b8054504100071037012408a030010004401db80bc03e01800bc04c02000f805801d8007f038819c0bc05002080f8060020a082000e206e030817809a0450180083000f2071037014008203e01e00a7f81e40d805c02080b403e01d008cb80dc04f01f00dc05e029008d54088013c08a030010004401f1c01e007c03a014008802ff41dc0eb06782ec15a08bbf01fc0fa07102d813c07d2801b80c005202400c801e5806c01800b404801d008f803300e005a02b0150099e00c803801a80cc0640245f00fe07d03a01c40d603c,0x156c152d14d614b1147f1433137f12f2129b1269122011ee11a21156110c10da107610460fef0f6f0f300efe0ed90ea70e5e0dde0d870d480cf10c9a0c430bed0b6d0b2e0aef0a6f0a1809c10982094308fa08ae084b07e7079b074f070306c4065305d5055904dc045e03ee037f031b02b5025e020801b1015a010300ad00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0xc505c02c01520a6042fd03c81840bc04f02680b4041fa0f907b03a0183c0c1e0070fd07883b81d00d005871409a005e0607203501980c9c80c505602a014b7c0b805b82c81600a9052021c06dcfc2020e106081f80f955008a01d008803400d10024810405a01d008803b5707142e2076038819c09e030013008003a0110075c0100079038813c092030017d0018007d03881040700300104001fa0f4075832c179f20f107703b01d00c1057f56381955025c06e03200f806e0300178038009dac1fc0fc06001b80bc04101f00dc060011d5e11e07003500a804f01f008003e0160076b032e87141cbd58e0655409701b80c804101f00bc05200e00265c05f827c07402efe07c83d4180011c004001840aa050022810407c0300107883b81d80e8072035019e0c505802131b17441dc0cf05f02a813e02e01460020009e04101f00f007002000f804f5884780ac05402780f804001f00e803bab1abc1e007f037819009f97438a16007002000bc0550105000f206102080f807803001063405b027808203fc680ae04f010407f5541e00cc0380132e802400215541fc09e03f007ae8026003155415c0980170063b5169c0b405602a55507f02600fc018aaa0fe07001f80c15541fc0cc03f0132e8027803dfc0fc07c8300023740b4e022ba45a90115d22d3827804401ebb04f826c10c084e106a830413fe20e106082ec15209f8003041760b8058028013fac40e710027813406002000e804401d7004001e40e206e02800c0053bb038a05a02b4b80dc03e01800bc05201f003c001c20d5067831414004f8003c41dc0ec06483141611e01f008003e0130076ae0e2814409e011d5c1c50b802000e206e036013c061ab838a0d5a0030008203e01e00dc060020,0x140813bf135d132112fc12b312901251121511a51159110d10b6100f0fab0f470efd0ea70e0d0d800cf30cc10c270be80bac0b2f0ab20a3f09c2094208e90883081f07e007a10762073d06fe06d9069a065b061c05dd059e0579053d051804f304b404780449040003a90391032d02c90297023301dc0185013b00fc008900640000) else (if page < 15 then (0x15541f00f003c01c39f83e01e007803855507802780e001eaaa0f007001c00c15541fc0c803f01235783800e60609701c80dc06401f00dc06002f016804801c004bf02000fe07d03701900bc05401f00dc044012d5c1c50b802000f2071037014009e030016cb80fe04f01f00c005e02a0075d0016809402400a0035b017807c03801b809804001f009df80560240082031c680ae04801040637809402000f206701b80c0053760b005782b414808cc003f81c40dc050024811408203000e80672f87141200410106b106002000fe06e03201780a804101e00dc061da8aaa1c506af7031417c0bb05802bc15a03ade06782f81760a004f8264109e00ae04801c003e00f0027e03e41e00c102080c004155415c0a801700a2e915541e00980380062aa82a013002800c6362aa83c015c0700176b02aa83f819c07e02777033c18a0bb05b82c015e0adaf04f823c1099e09f0478213b817c0af05682a411c084afc5550096782bc11e0848a04302135885f810007f03701900bc05401f00de3c06102f010407c01f00b003b5885f81c80d403f81e40c8054027810407dac42fc0e406a02000fe079032015009e03ed6217e06a02000fe07903701900bc05401f7e836c17c0bb059027c0757004001c40d604f02680c2000f907a03841920a9a703380dc05e027813408c00ec0040014008203e018008002200e0045f810007f03d01ac0bc04f01f4b80ce04f01f00c005e0290076c20e28353e81dc0ec075833c19a0aafe07e03e41e00410180080023d00dda07103501a40537e8ba20ac05400975783800d406603201831b174415c0a802080c72e871419c0cc064013b8a0fe06702840fc04ecb80b302080fc05fda8d5e07203881b40cc02dfd07c82ec1700b205202530010007f03b01b80bc04101f00c0041978c6a0fa05f02a814a03abc02000f20760328114071ac0cba5540e2830010004101c00c003a011,0x15d515961557151814d9149a146813d0133812ab124711fb118b114c110d10a910600fd60f970efd0ecb0e680e050daf0d590d1a0cce0c8f0c430bf70b940b650b360ae00abb0a8c0a6a09ea098608f9086c07df0789073206e80684060705a3053f051a04c40461041503d6038a033e02f202a80269021001ba013d00e4008d0000) else (0xbf00a8048010406397438a0e502acb80dc04101f00bc04c01f008dd204e026012001500865d0e2839419c04ecba1c5067013800b8d01820b204b00d805c028b802000e206502781140617008c02000e204f02481140700300178080032014c6c0fe07802d815c07002080fc05fd80b005682a81197007f033815c08003881bc0a004501873e0e281a80cdda8e826afcba1c507c01c40d406903301338b1ac0cba1c507271415c085026012005d97438a0f003801a80cdfa0e106f034019209f04ceae0e281840a2011b505550480048021c0c1c808003f81c80e206402f014009e03e017804401dd0023c07202f015007c037010007c03a00e0027563819ac0cba1c50b802000e204f01800a6aa0338108079038815c09e04902080bc0090005002080f807003000e804401c00880030817809a04502080f805a02901070232e87142c008003e81840bc0500104001c40dc050026810407c0380168083000fe07103581780a004101f00c00418007f03c81b80bc04101e00dc0417c08e02000fa051026811404001dbe047010007d036013404001d0064001840aa05002280f004001d0064001c40d004d01e00c005a029008d0410007d03c812408a0300148093e81e409204502080f806001d00cdf810007f038815c09e03e01bdfc10007d036013404001d0066b10a081f40f205c02c0104071c80c005a02a010007403400cbe05b82c815209904380da5806c02680c005a02900edc00f20710370140082029f1067830417c0af0550213c41d60be05d82dc15e0a9bc02000fe07902c015406f10028010405a01d008803b7819e0bb05b828013e084b001e40c205e02481040232c03e813406002d01480338a0f605d82e016e0af054c600be05701b8080032014f605b82bc13e08701b5e00f20760388194083740b604f010407e037d5e0fe030817c0a804ffd06682b41540a404678030015c0a804800c6f807d03c81b00b8041be01f40f206c02d8107e81820bb05b82a80831c03e813403a019008f3f07f03e00fc078,0x173416f516c3165f161315d41595153c14e5144013cd1391131312e112bc1256121711cd1181112b10ec10ad0ff90f5f0ed20e450dc80d4b0ccb0c4e0bd10b610af00a7f0a0f099f092e08bf085b07f70791073006da0683062c05d60580052904d2047c042503ce0377032002d7028d024401f801af0166011c00d20089003f0000))) else (if page < 18 then (if page < 17 then (0x1d5cd0e17e06702000fe03ee106e835819bcc0e406682ec1600ad0527c83681b2099d5e07203501980c802200500180090007883a01a80cf06282c0109e20ef07202bfb81c80be05782a414e08e0427203781a00cf065031815e084e106f835019fd40e405b82a414fe20e406783341760ad054f883bc1c80cfeae072ed47410397e83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea0730392580f0066027012007003600f006002d01255408801c40c2030014808003e01100676839ffe83e81e80ec07082f3f41cc0e405d82c015a0a49600f006002d01180740232e01f00c005e02300f80465007903880e0060029011cb80e204f01f00bc046011e2835c17c0b805b82c814c036ec05f02ec1640ad055029011603acbc5f906282bc1560a702280e806d8d8ba20af0538104073dacb4c0e1067830413c04e02080e6fd17442580ac054013407803001544006002000b8044018007b802000fe071032814005e011bf02000fe07a03c81c407c037017f2033c1820bb05782b41092e037013c06e03001780a80238d02820b605702a010806e02780f8070030cbc63605d02b813c04101fdc010007903881b809e0490184b80dc04f01f00c005e02a008c001f20f607403630415a0a9020c001c20c105d82e016009ffe078038015c08103f010405dc507802d812005102780dae00fe06702b8100071036014008a030e283c01c0090038014409e010cba1c5078014409e011e0465d0e281680ad8d838a0f006a82b8120041018e3605702400e2041018dfa05602400e2041018ff03c015809003f01040638d815c0ac048010406355023805b02280f004001d00c80500220068003881b80a004d01e00c005a024008eaf0b803e010007103701b409a030014f6a37683c00e1da8d5e0f00387141f40be05d82bc13408b,0x14d11478144913f313c4135112ed12be125b11f811c9118d1137110810f010cb109c106d103e101c0ffa0f6f0eef0ed70e8e0e380de10d8a0d330cdc0c780c080b950b490ad60a630a0c09a8093708e1087d07f00797073306cf06920663060c05a9055204d40470042403e5037f033302e70291024501b8013b00bb008900570000) else (0xcba1c506a833809d7e8ba20ac0540104063ac40f207103501a7589740aab1e01f00bc04001f0098047b51abcba0555ed455503501980c80220050018009abc1f007103501a40cc029fd07c83b01d00c9060c801a80cc06401100400140060027141fc0fc06d03041760b704d61026810406002000e805002200ed5060827c130060020fc83541820a902080c25806b02080c005a02400e80478a0e406082ec1600af056823b2f18d41f40be05e02c813403acba1c507f03380de02fe283801a80c105b828013e0990476b00e283381980c80276b00b8033019008003c81c40dc04f01800b6d4024009e02f009003c00997438a085032f6a32e871419c06f017eb032e87142000e106a033c182099e106f830413fe80e406a03301900c505e02e0165e20e5068033818a0b0057554027807c01e004d625d22aa8240021ac42e008003c81c40dc06402800c005b2c03881340780300168090023ac41fc0710378192000f907883a81c80be05b82bc06dc80cf05d82c015e09f0426362e8839019e0be047021005c02c0146f035017c0bb050027c11c084d406782f81760a004f8212000f1072035019e0c506082a41090007e83841a80cf0648314141fa0f907083781b40cf066fe83e41c80af05682a6aa03901bc0d4068033c18a0af042013aaa03b81c80de06a034019e0c5047021009dda8aaa1c506d035bf41f20e106a033c19a099fd07c83c41a80d00678314160084f105f02dc15e0aa054eb032e87141dc0de068033c11c04ec005f02dc14009f04cf202dc15e0ab05382139f83f81f80f00408107b41c541e007203874109b03c016c0ae03800f806e029ee07202f81760b00578238109dc0e406082f815e0a904702139019e0c105f02bc152084d406782f816e0a004f8212000e106a033c1920c104cf2033c17c0bb05802bc109c80cf06082f815e0ad0427e83b41cc0ade406782f815e0aa05302139019e0be05782a814c09f,0x162815e9159d155e153914e214b0143d13e4139b132b12c71258120f11c6116210fe1098104c0fdb0f8f0f020ea90e770e2b0db80d890d190cc30c840c450bc50b610b220ab10a5b09db0978092208b1084d07f707ae072e06a10662060c059c055304e00497044e040203c3035002ed028a023401de0187013100db00ac00560000)) else (if page < 19 then (0x31b17e41820bb053025806d40040010407c03c01800800337e018204101600a3811abc1c005f02a007f5783f80be054027807eaa011402e00a004dd02aa801e20045018008002200e002d8010006102f016009e020008f6a357853819c06e03201780a8050027812401d6a01c0090030013c05e00f00276a376840418207c03c01c80e1fa0f407603a01cc0dc06c03541760b80597c82e409dfa0bd0277030b802000fe07903901c40d406402800c2e9030414209000f0060021550047da8aaa0900086c032417009904b025010fd041fc0e003f01834385801f00cc04001840bc0500100076000fd07a03c01c80dc06602f01590007d03c81b00b804101f00c004197438a0cc06401975881fc0be054027f7039017c0bb05802bc13e084d5c1c5067830417c0af054c7007802000e804c019c507e03e41e00cf060810620030017808003e0110060022000f107703941a00c5ba009e04e016c037740138098040017008203e01800800190005c02080f8070030010007402800cc680b60540278138098048020008203e01c00c0041c5040813b9f83f81f80f804081077683f81f80e004081077683f81e00e00408106000fd07c83c41d20bb8003f41e80da066032c17808a8003f41f20e106c82ef7683f81f00e004081078a10007e83c41c80d40678324161fc0f807803901c008103201079f83f81f00f00408107d817c0bb05c02581200360087142000fd078838419c0cd060eb105b01fc0f206402f015008203c01b80c00410006102f013406001d008803b8a0f906703301900990276b832018e0be05c02dc1640a701b7702f81760b705802bc11c084c705b02a014f7e8ba20ac05402000f207103081340780300067c83c01d00d80608104061c502700c70415c09002080c75883e41820af054829012008802080c7141700b705802bc1520858003f81dc0e4070833c18a0a004f023810804ee407083501a20cf062821344197438a10007e83c41dc0cd05e02c01000790308178070020,0x16e21689162515e6159a154e150f14ea1493142f1395132f12c9123f121d11fb116e111510fd10cb107510360fb60f450ed50e960e570df40d9b0d510cfa0c960c4c0c0d0b8d0b100a690a4609fa09ae0962091808b4086a081e07ad074a06fe069b0637059d053a04e30473041003e1034702f102ce0292021201bc012400ce0000) else (0x3941900c506082c01520980480212000e206e02680c005a020008803b5707141980c8aaa1c507f033019007ed6065c06082bc08203f016007ee803f81980c806082bc13807e01f8047c41dc0ea07403901a00cc05802b38a0f9075039017c0b805b82c815e08af006603200e005102780478a0d5042de010007d03c81d80e2038014e5d066032018a055022e082bc10a04101fe082f81760b2055027813808a020e081fc08203fcbc5f90e2830417c0af04f80e806dabcba057e2aa81a80cc0648e046807803a010007803a014006002b58858018a0c105c02000fe061027808003a011aa816106702100dc05e028013c08a03001000475881fc0de064027d380dc05e02781280920450070027901a80cf066832c17c0b704200db3c1940bb057826811808b8003f41e80e606e0314179c507d02f81780bb059022c075fa0e4070835019e0c506082801091c02e00f004001d009f141f20f0070833819a030aa8111062815408a03c01c008003a0198c015c08e03801000640291c02d812c08201d00cf141f20e106703340bfd58d5e073d805002680f006002d014808002200e9401e40ce03701800a40491c01e00b404001d0098046000fa079026810406002d0100074023ac038a0ce042813a000a004d02080f8070030010007402200eed60f0076037018207802080c2000fe078839418a0b00576af07f03f00f806f03200bf381980c102701335885f81a808003f81e40c805e02a00f805fc20ce066030409c04ce106803381980c102701328204d022810406002000e805002200ed406082f81760b705782a413208402080dbc419e0c105f02bc14c084c6c1c504f013805c01e00865d0e284b81fc0ce01f00c005e0260077141f40c105d82dc1350007883901c20d4062830415e0a90426b032e87141fc0f006701bf901820bb05802bc15a09f04200ebb818a0c105d82bc15a03aed465d0e281fc0f6066032015b1b17441dc0c506082ec07402e01672036c1820bc05d82e016e09a04b00e806dfa0f9075036018a0c105c65d0e285f81fc080037017807c037002e362fc87141ae0c105f02ec14c036bf45d10608104058028,0x188a181a17aa1778172c16c6164615d61558150214df147b142f13f31383135412e11288120a117010d6109710260fb60f600f090ea50e350deb0d940d140cbd0c730c290c040b880b310ada0a5d0a1e0994092e08d7087e084207b5076c07160698060e05b8055f04df0495041703be034e02f80292021f0195013f00bf004c0000)))) else (if page < 23 then (if page < 21 then (0x4001fa0f906c035c16f0007c839c1ae0c9d5c5540e2830009e04101f00f006002000c8046000fd07c839c1c20ad05482531a03f41f20e404801040630007883b01a00c506082beaa04400a004f02280c004e02000e804401d2e03f813c07c03001780a400f7e0aa811006082700a0041008803801a009e807172aa044419c07f02f014009e03e01800bc01c004e284001f80f907883901c20d40660304108041f107503901700b705802a41490007c83d01ce0b7054e3605702a01200410188046000fd07c83c41c80d40688314182084ba455507002400c00108003f41c20de068033c19a099ba055507e03c00f8070d5e5d02aa83800c1da8ba05550700183c41dc0e706803301600ac054c001f20e4070835019e0c505002135785c01f00cc06402000e206e028013c082030014e5d0e285041f00e0040014009e048018008003a0110076b12e804b813c06e03200dc06002f00700135885c0100071032013c09a030016f0235785800f206102f014008202000ef141e00d50380130091c507d03ac17c0bc05d8268117c50270127c41c80e106f035019e0c1047013808355022206e02f010407c030017808003e0110024001fc0dc06702f010407c03c01b80c0041f20f106783141820a902080c2000f907883b81c80cd06082a7c81840bc050024810407c03c0180083b51abcbf017006082000e206e028012408a0410187141f20f0067833409dbb0ba055408f03901a80c102f010407c01f0075d02aa83e01c00780306b10e283c019c0cd03c0180061da8d5e55409701b80c803e01800bc05a00e00263605b02b813c04101ff141820b705782a411dda8d5e5d22aa82600318d8bf21c509703501820be05d82c80dc03e01b00c005e00ee2827c09dab838a07102880472e87141c007102880478a09f04201380214104001c40dc05002481140700300100064029c5030813809a03e00e8047b81c80c105f02bc15209f0424041f20c102080c0041fc0f007002400fc0600288136fc046015009c04c0240070016f1072833c18a0c105f8106aa04d825c12805b01b808a03e01c00dc06002f014e860e283380aa04e94019408a03801800a4011c507803380fe06f02700bf2e871419c0650275fa0540260082039c6c5d109b02d815003e01c00c805e016,0x1a1319c9198c18f2188e183517de175116ed166015ac151414b11467140e1390134412e012941255121611b31142109b0fe70f5a0ee70e670e1d0db90d960d190c7f0bf50b920b2e0ab20a0b09c1092708db087507db078f074506f90638061505d6058a054d04b5045e03fb03b1034e02e8029201eb01ac015500fe00bf00800000) else (if page < 22 then (0x6362fc871423c0e406082f81780bb054817807c036010007c01d974c6c5f92aa071425c0d406082f817606e01f00c005e02d0076362fc84b81a80c105f02ec0dc03e01b00c005e00e960470078030016809004001d00a002efd1744aa812808c02b015003801800800320140050013f81e80dc05e02080f807803801800832e871426c0b602d00f8070037011807f3c18a0bb05b82c015e0a904265d2aa071425c06e01f00dc06002f016803b2e87141e006f02780be6c0b601f00e006e02300b65c06783141600af0548210074036d6065d0e283c01c20d006782f81760b704081079f83c01c80e106a034019e0be05d82dc10204182021cba1c5078834419e060eac70332e85c01980c804001c40dc0640278104060029bf45d105602a00fa079026810406002d00ef203781ba0cf066831818a0af04275638198d0aa812e05b02b80dc06401f00c001c004eac1c5078033019007f037813e5807b03580f006002d0126af078038018007f03901c40da06402a014009e04101f00c0041abc1c00c003f81c80e206403001500a004f02080f8060020d621c508083f81e20e5060024008203e0105fa2aa83c015009002080c7d81820bb05b829806d5f806e01f00b8028009bc0d406082ec14009f0470212000e106f034019a0a004ce082f01760b205782a813403acba1c5066032000bfc0f8078038010207e020f4107c03800f0060cf064830017c0bb05b82bc1580a604c82401099e0c905b82bc13208e043fc03dc1e00e907203238a0f9078033018009004001c00c204c02080f8060020008f0235783c018008003f81900c2050027810407c0300106af0b803f81e008003f01b00a004f02280c35783c018008003f81b40c806102f014009e04101f00c00418d816c0a802080e6000fd07c83ac1bc0d0067832009df20cc04801840a2010d620f906602400c20510086362fc84b81a80c105f02ec16e06e01f00d806002f0077c83ac1a80cf06482f81760b704f82100758d8ba20f107202ec16e0ae04801040630007d03081780a003c0100074034014ed65d20a003f81f00c004e024008202f0105f805402601200098c01e40920380100064028011cb81c507f03f41f20ae042810407f00071037013c09a03c01800b404801d8003e41e80c90548267811b64d606870e284001fa0f907883900c205d00eeb032e87142200500278104060029010007402200eaaa1c507803540e155438a0fe07803900fc070aaa1c507802140e10207f020c802040fe041dd810007e83e41b40d405b82678a0fd07c83841be0d4,0x1d2f1c611b931aec1a6e19ba193e18be185b17ce1782172b16b8161e158415701524147013e3137312cc1266120f114110800ff30f9a0f510f050ea20e4b0de80da90d530d140c7d0c270bde0b1f0a6b09de091d08de086d082407cb0717068d060d0590050304c4046003ed03700326027f01d801990140010100df00b0004a0000) else (0x32f1974bf25540e284b81fc0d4067030415c03e01800b401d55025812808003c41dc0d005800f007003001680a403babc1fc06f032013c05f55023c05e02780f806e02000f802800955038a0be05d82dc15a08400f8074036004cba1c507f017c09e01fe046af2e8155028207902280f806e02f010007c03a019ba0555039f5638185c01c808003e81e40e206a033013c061abcba055507801c3441974ba217006402a0100071037013c083a80cf05d82bc14009f04c823a000fd07c83901a80cd05c02dc152099eac7032aa04b80dc06401f00c005e02900f80138a0be05e02ec16e0aa04d7141f20e406782f81760b805b82bc14c084cbc5f907203501a00cf06482bc13208e042010407e01fcbc5f907203501a00cf06482f815e0990470210074036e046b032e8714282080030813c07c02000f803a5807102680c005a02900ec001840bc05002680f004001d00c80332e035019e0b6050021008203fd5e17007f033019008003f01c409e04501800b7b5197438a17007e03e010007102780c3ab1c0ccba170066032010007d038819009e030ed60e106f034014007c03c7c83c01aa0c102080c3ab1c0caa812c09401c40de03c01c00c005a029eac7032aa04b80dc06401f00c005e02d00f8013e41e00e106a03401820a002080c358197438a17007e03e0100071037013c061c0cd6065d0e285f82e00fe07c02000e204f01f00c3b59ac0cba1c50b803f01f008003881b809e030f907803501820be05d82dc13e04101d00d8061da8cba1c507f03e01e00e006082000f204f02080c0033c506f835017c0bc05d82e016fc507f03801aa0c104c017c09e041e283f81f20f0072035019e0c906081040619702fc0c104202000fe06e02f010407c03c01d00e006c030eac70331b17e438a17e072030417608404001fc0f206e032018407c01fd6265d0e285f82c00e006a02000fe07903701900bc03e0106340e285041a80c105d82b815009e04201b809e04101f00e0061c507f03c019c0ae03801bc09f97438a17e07f03f01e00e404001c00dc04f01f76b07f03e018006e02f0104078037e283f81f00f007203841a80cf0660280102041cba1c50b803e01aa08003881b809e030d6065d0e285c01f80c004001c40dc04101c00c005b55438a08502601238a0f0070033c15c09f04e020408203ffe078038015c070030010407fac0cba1c50a083f8100071037018409e03001065e2fc82e815c04101fe3605702780fe04101ff142000fd07a03c01c80d505e02b39019e0b705802bc13e084aa814102f013c08a03e01e008003e01d00d702357858010006102f014009e02000e806781197438a16004001840a004f0100066aa030010006e027810407c0300178074032004d5c1c508e04600780380100074032013cba1c50a0835010006102f015009004101e00e003e01d00ce362fc84b81a80c105f02ec0dc03e01800bc05201f0076340e284b81a80c105f02ec1700b205702a00dc04101f00c005e00e,0x21ea2129207520291fa91f1c1ed01e1c1df71d5d1d1e1c911c2e1bb01b161abf1a34198018cc183217db175e16f8165e15de154414eb14a21408136e12fe127111ca113010990fe50f810f100e850dc40cdc0c1b0b4d0ae90a4f09dc094408c4081d07de076006fd0663061705cb055a0504047703ea036a02d00250018f00db0000))) else (if page < 25 then (if page < 24 then (0xba05550e283c00a204f008e5d2aa87141e00e006002000e004101f00c003a011e106002dc15e09f04ce7831416e0af05682a4133e20cf06282dc15e0a904ff141820b705782a413fabc38a17007f027810007e038819009e04c02080a403d55022005002781140600290100074023da8d5e5d22aa827803d97438a0f006a83040f00410186af32e97e0aa81c506082000e204f026010407201d008e5d0e283f41e00c104c81e009c04c02080f803a011aaa1c5067030409c04cfd070835019e0c906082672e87141fa0e1067830413204e0266af32e9740aaa1c506782f813206000f6af32e9748aaa1c50a083f418009904001c40c004c018008003c01100776a357997438a17004001c40dc05002600c005bda8d5e65d2aa87141fa0c004c82000e206002080f803a018008e78300100071030813c09204502080f802200eed46af2aa8714180080030810407c03000e8047b51abccba5540e283f41c20c005f02e013208003f01e00e204100e80465c07102780f806002f013003b2e955038a0c004001c40c204101f00740239e0c004001840a004f026810407c03000e80475707142020fe07e83e81e00c004001c00c204101f00c003a011ed455507801c3b59c08d606af32e87141fa0f007083781800a004c820009e04101f00f358197438a10007e83c41dc0bc05802000f206102f0130070020ed665d0e283f41900c105c01e00c204e01f007402397438a0ce06081380997e0aa811006082700a004f0228104060011d6065d2aa071422004f02080c003a011e046af32e955038a080030813c08203000e804757155038a11007e826409e04100e8046e915541e00900380042e815541fc0f803f01e2e8155400b10018009c040011006001ee8155401722041ed617807f03e010007403400df2e871419c0c802774006002000fe07202f015008203e01b807c03a00e00274035783000fe07d03701900bc05402080f8071c507e83c41c80e106a034019e0bb05802138a0fa05f02ec15409f04302132e871425006a01c00c0052024002f02376997438a160070020009e02000cf6b357997438a17e07f03f01c00c906002000c805e02a010407c038d6265d2aa071423c0d406603200bc03e010007c03a00ef204902080c005a02900e80668204d022810406002d0148074029c506f033c1760b7056827c134084e046ed358197438a141070020009e03e010007c01dc08d5e55408f01780a804f01f008003e01900700138a0fe057027810a04101fe5e31a84001fa0ee07083581a80d0067832418a0be05d823807597438a160070033019008003c813c04001dba055408c027013003801b80a404000a0024b809e03e01800bc047974aa81c508f021409e03e010007c03b97438a14101e00e004001d00c804f2e955038a14107f013c07c03c01c00c005a029010007c03a004,0x2064200b1f641f1b1ec51e6f1e251d711cf11ca51c3f1b8b1ae41a981a4219cf194f186717cd16ff166815ce14e6148213f5135e1290125e117610a810010fb50f280ea80e0e0d8e0d420cf60cd10c7a0c550c400bda0b9b0ae70a4d09c2095e08eb086b079006dc067a0609059804f1044a03f303250298020b01c1014100ce0000) else (0xe2835412004c0240042e008003c81c40ce05002780c2fc17402820a804e010406e03000c8044014004d6065d0e284001f20f107083781a80a0fd07c83841bc0d806802df3c18a0b705782b4152086ed465d0e28504100079038813c0700300100064029fa0cd05682a815208ce7c555e7c5a7e826af07801c2000f9078833c18a0b0054eaf07f038019c0c506082bc102070020eb032e974038a110070018009e0410180074023550220050027811406002000e806402200abf45d12aa03c41c20d406803141820af042020008203e0180077589974aa81c5072035410808003f81780a804f01f00dc04001fb002000c2055027811404001de046b032e87142c00fe070020009e02000f8076e887142800f106002dc15e09f0400104079c50b003801aa080030817809e0480208074021ac438a16004282000c2054027810403a010bf45d10a003c41c80d4068033c18a0c0057821010204101f00f3b59abc1fc0f0070030010007103201500a004f02080f806174438a17007203801800be047021010007103001040700300177022d405040a804f022810407c01f00e8068021c08d6065d0e2838018008002080f806001ded665d0e283c01c20ce06082800f00410186b10e285801fa0f906082e0100061028013c041ac41f00e0040014009e04502080f806001dd6065d07e83e41c80b005682a7b51ac0cba1c507803801800ae04001b808203ed6065d0e283c41c20de06082675885042000fd07c83141820b804001fc0dc06102f010407c010e283e41e00e106a03381820a002080c357174038a11004f027009e04101800a40230007e83e41e20e006703141820af0486ae31a071416c0ae05401b809e03e01800a404001d008c001fa0f107703901a80c506082b4109ac0cba1c508003f41e20e1067030413fc507f030013208102080c4023bb038a14102780f806002f01000740237e038a0fe07e83c01c80c005b827c13208102080f806002f00e8046fc07141fc0fd07803901c00c005b826410204101f00c005e01d008ff02780fc04f008803c009ac0cba1c508003f41f20e106f033c16e0a98003e41c80e1067831413e099027eb032e87141e00c004f8264102041d6065d0e2830009e04101f00c005201d008803b841820be04f826411c084e7e14107e03c0100051026811404001d008e5d0e283f01f00f004001e00e80480100074028011cba1c507883041700b605782a413e078d6065d0e283c41820af054827f58197438a0f106082bc09c0418803040a0030010007402200f002eb032e974438a110060813c08203000e804401dac0cba1c506082dc1600af0277141e00e0028813c023cfc1fc0fc06001f80f0011d6065d0e2833c17c0b005782b7811ac0cba1c50b0038010004f0100074023c50b003f81f80f0070030010007002080dc03a011d6216007e0380100050027811404001d,0x20b4206a20061f6c1eec1e961e401d991d501d381d201cee1c971c171b7d1af01a22195418f0185617c9173116a415d61515144713ad1320129311f9116c1106106c10060f380eba0e2d0daf0cfb0c7d0bfd0b990b190a3e0963090d0880080f079c070206ac061f057804f80492042c03bb032102bb0271021801b2012500800000)) else (if page < 26 then (0x65d0e283f81e20d006082bc102041cba11007f030415c07e027810406001d008c001fa0f907883901a80cf06282ec15e084f105f02dc1640af054826411e08401b7141820be05d82dc1640ae04f826406d974aa81c5088021409e0300100074023550180080028010406002900e804758197438a0f1077038419e0be04f8266e8155013c09802800f007003000e8044009ac0cba1c507883841820be05d82dc15c09f04a55408e03781800be05b827c10807f02080e005a01d00c804401dac0bf211007f039018009e03f010407e03000e8047841a80cf05f02ec13e09904265d2e8155013007f027810407c03800f8074024011d6265d0e285f81c80d5067030417608404001fc09e04101f00c358997438a0f106a83381820a904001fc09e030d625d008f035013c07f02a00f804001d0070013b587141e20e10678304082039018008b8a0f1072038419e0c10428107589974ba0141060826009c04101f007402200e0026b10e285042000f1072034019e0c10548200082030ba00e106a0304176084027804401fe20e407083501a20c50425f808c02a013809802c0106fc05041c20c906082a009a041018007402200ebf20ee067810407403601880473c18a0be05b82c015e0a9d6217e0bc02000fe07d03c81d809e04501f00e2aa04780fe04f01f00dc04001f00e8044009978bf20e406782c013e08401d00bb589974bf25d02aa05f825c11e07f03901a80bb04f020009e04101f00c003a01100700135887141fc0fc072035018008002080f8060011d60554088033019004f02280c004001d008e5c2aa85041c20d406002a013e08402080f806001d008d5408f044018004101f00c005a01f00e8047c41c80d406783141760ad05482641098d02820e106a033c1760a804f826410806e02780f8070030bf014106002a013809802080f806001e008802800c004ed66b032e83f81f80c0040010407c03000e8046220be05e02ec164041016809003a014008f141820bb05c02dc15209f04c80db2e98d8bf21c509703f81a80ce05d813c07c03601800bc0239742c20fe06a033813e050027810407c03601800a003a011cb817e060821010007f03c817809e04101f00c005e01dcba1c5042813009174813c02f011004802200f0024001e20e406a033c18a0c105682135885041f80e004001fc0f204101e6340a0830417605e01f00e806002f010007c03a00e00278839019e0c105d82bc109abc2820fe07e03e00fc064030814408203e00f807401dac038a0d5026012358071410a04c0245f80a083901c00d406782ec16e09f042010407c0300178074023ac038a085028813c0235f819e080027810407c03701800bc05a01d008c101d8076fd1744aa811d05602a0070030010006402800a0027f03f01e00c00408104023cfccba1c507f03c41a00cf05802040e0041cba1c506a8130091ac0ba21c507883841820af02080c78a0b7057827c0820310087c83c41dc0e4070834019a0b0,0x21b7214420b7202c1faf1f311eb11e3e1dbe1d311c971bc91b221abf1a18194a18b0181617961732168b15e41571151b14c2142813c2136c12d2124511d210b6101c0f8f0edb0e4e0dd10d100c5c0bc20b370ac60a0509440890085107eb077a0707065305fd0549050a04cb03fd03b1031702f6024f01f9016c012d00ba00630000) else (0xd6217e0bc02d812008003f81f40f204f02280f8070010d625d12aa03c41c80c0057827c10007f03e810407c03000eeb132e87142fc17c08e039017c0bb05782000fe07d032013c07c03c01000775803f81e20e4060020008203000ed041fc0ac054013c08203e018007c03a01200800135805041fc0f1072038419e0af04f81f808203000eff03f41e20e4060020008203000eeb132e87142fc10007e835417608003f813c07dfc0f1072038018004101800775807142c00fe07e038010007e0278104021fc0f1072030015c0410180077f41dc0e406f03501a00cf05f02ec16e09f04200e806dda8bf45d12aa04b82000f107703501a00c504201c80dc06402780f806002f007001358197438a17c0bc047023008003e81e407802000e8064029d58e065fa2e8955025c0f105881b80c804f02080f806002f00270235804001c20c004001fc0f804101f00c005e01d0086b032e87142fc16007f03901c008003f81f409e03e0100077b59abc2f00fe07c0380180080037010406e01de0465d070030010004101f00c003bfc0f10208074023c508003f41c20db05f02f017609ad5c1c5088013c060029010007402200e8003f81fa0f9078839018a0c105d82a7c41dc0be05d82bc15a03a,0xe580da40ce30bee0b7b0ad60a2f09bf092508c2083507d2072106120551048303cf030e0274020101c5015400d400560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1688 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11095 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000040000000010001a2000000000080204100000000010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11096 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11096 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11096 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11096 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11096 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11096 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11096 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11096 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11096 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11096 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11096 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11096 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11096 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11096 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11096 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11096 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11096 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11096 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11096 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11096 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11096 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11096 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11096 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11096 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11096 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11096 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 24, refAt (1664+i.val)<11096 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1688) : refAt i<11096 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11096, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1688) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11096, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1688
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d80ef800f60a96003d822d800f6081a003d8205800f60e2e003d818d800f600f6003d807c800f6006e003d82c8800f615c2003d82a8800f61282003d81f4800f603d6003d81ef800f615ba003d83dc80982006f0c8f001bc0f8c006f0241001bc2ebc006f0ae3001bc1484006f064f0130400d6045a003581e5800d6079e003581e9800d60dae003581f2800d6088e0035829e800d607c2003584eb800d6175e00358542800d60b4e003581d8800d6075e00358560800d60486003581c9800d60482003580dc800d6036a003581f3800d615c6003583ae800d607aa003581e8800d600da003581d6800d6159e00358047800d61a2608748002c323c000b03e30002c0f9c000b0baf0002c2b8c000b075d0002c3424000b06b90002c0f2c000b03cf0002c1024000b03d30002c165c000b03c90002c31b4000b03d50002c0f44000b03cd0002c090c000b02070002c346c000b0d1f0002c0714000b01010002c08fc000b0a870002c0f84000b053d0002c111c000b06530002c19ac000b086d0002c1cec000b05c70002c086c000b0005001ac1794006b0067001ac1044006b035d001ac00d4006f0935001bc2954006f036d001bc11a4006f0b61001bc14c4006f0b5f001bc19fc006f087d001bc245c15b5003585d7800d615c600358647800d607c6003583ae800d607aa003581e8800d6079a00358684800d607ce0035868d800d61a3e00358080800d60b8e0035810d800d6000a003582f2800d60d72003581e5800d6079e003581e9800d6150e003581f0800d60a7a00358223800d60cd600358329800d6038a0035811b800d60b2e003581e4800d618da00358644800d6030200358206800d6030a00358205800d6047e00358204800d6048600358103800d619f600358140800d6001600358126800d608d2003585cc800d6116202668005c0f3c001703d30005c19ac0017073b0005c194c0017086d0005c2ebc00170ae30005c1d7400170a5f0005c2d7c0cfd000585d7800161a120005835c800160796000581e78001607a6000586478001607c6000585438001607c20005829e80016088e000583378001615c6000583ae8001607aa000581e880016038a0005811b800160b2e000581e48001618da0005864480016030a00058205800160636000580c080016081a0005838b8001607ae000581ec800160fca000584ad80016047e000584338001608460005820480016079a0005819080016040e0005867880016049a000583fc8001600160005849a8001605060005801e8001608aa0005801080016006e0005802180016191a00058002800d60f3600358324800d60aea003582fd815f20043066f0010c0904004305fd0010c15d4000300010010c00d4004300450010c130400430af90010c0084087900018000801060c120041825880106087a004182628010600820af8801ec0f8c007b066b001ec194c007b0867001ec115c007b08bd001ec17c4007b017b001ec2a8c007b085b001ec19fc007b01e5001ec076c0e39000b86848002e175e000b85718002e191e000b81f18002e0eba000b81ea8002e07a2000b81e68002e040e000b81f08002e0a7a000b82238002e0d72000b81e58002e079e000b81e98002e10ce000b86788002e0ff2000b81268002e0cd6000b839d8002e0ca6000b84368002e0cc6000b833c8002e0cde000b82058002e0636000b82068002e0e2e000b84ad8002e038a000b81eb8002e07b2000b82048002e0486000b81908002e06fa000b867d8002e0502000b85cc8002e04ce000b82ba8002e0752000b85c68002e0016003d81c1800f60a06003d80dd800f601ba003d8437800f60922003d801b800f60086003d8646800f61076003d817b800f603f6003d801e805460422015181e280546125a015182a7805461106015180a8805be02de036381b181346137204d180b58134609a2092082e3c323c0b8f03e302e3c2ebc0b8f0d0902e3c1ae40b8f03cb02e3c0f3c0b8f03d302e3c04040b8f0a8702e3c0f840b8f053d02e3c111c0b8f066b02e3c19bc0b8f065302e3c346c0b8f03e702e3c347c0b8f01c502e3c08dc0b8f059702e3c0f240b8f0c6d02e3c32240b8f018102e3c06140b8f024b02e3c0f940b8f0ae302e3c1d740b8f03d502e3c0f440b8f03cd02e3c090c0b8f032102e3c314c0b8f0d2502e3c349c0bc90101868f804061a36010186478040607c6010181f38040610ce010185d78040615c6010183ae804061a120101835c804060796010181e7804060812010181e98040607aa010181e880406079a010181218040604820101819080406040e01018691804061a520101822380406118a0101829e8040607c2010181ef804060b8e0101810d8040600d201018037804061a0201018208804060bca010182068040617f6010185fb8040618b2010182f1804060ff2010185018040608160101838b80406010e01018042804060116010180468040615f20101857b804060b720101808082e820b8f0d2302e3c34a40b8f044702e3c14f40b8f03df02e3c0f840b8f0baf02e3c2b8c0b8f0c8f02e3c0f8c0b8f075d02e3c0f540b8f03d102e3c0f340b8f0d0902e3c23140b8f05a302e3c347c0b8f0d1b02e3c0f9c0b8f086702e3c0f940b8f06b902e3c0f2c0b8f03cf02e3c10240b8f03d302e3c090c0b8f024102e3c0c840b8f03ad02e3c02240b8f008b02e3c04bc0b8f014502e3c34b40b8f05e502e3c2dd40b8f0b8502e3c2c3c0b8f05c7031bc1cec0c6f0029031bc34bc0c6f040b031bc0c6c0c6f0d31031bc06040c6f0745031bc0ee40c6f0455031bc08340c6f063705bc434c6175e0d318571834c6191e0d3181f1834c60eba0d3181ea834c607a20d31835c834c608160d31818d834c601160d3181e5834c6079e0d3181e9834c61a4e0d31838b82e821a5f03e70697c1cec1a5f04470697c14f41a5f03e50697c2ebc1a5f06b90697c2b8c1a5f075d0697c0f541a5f02430697c09041a5f01850697c156c1a5f03b90697c2bc41a5f03e90697c20fc1a5d) (ReplayFast.packedGroup 4 0x830d090020c2ebc008302730020c2b8c00830c8f0020c0f8c0083075d0020c0f54008306b90020c0f2c0083040f0020c0f840083095b0020c14f4008303cf0020c0f4c008306630020c19e40083066b0020c19bc008306530020c0014008303d70020c0f64008303d10020c0f34008302430020c0904008302450020c24dc00830a1d0020c2914008305bb0020c1794008305750020c25e4008304530020c03840083003d0020c010400870a150021c28f400870ca30021c102c008707cb020640106175e0041835c801060796004181e78010607a6004181eb8010607b2004181908010615c600418140801060d820041807c80106193603a4801ec0f2c007b03cf001ec0f4c007b0241001ec090c007b0245001ec2914007b0575001ec24dc007b0867001ec19ac007b0653001ec2ebc007b0ae3001ec1d74007b03d5001ec0f44007b01ed001ec30cc007b08b3001ec1034007b07cb020540016191e000585d78001615c6000581f1800160eba00058684800160d72000581e580016079e000582048001607a6000581ea8001607a2000581e680016048600058120800160642000581f28001607ce00058002800f6045a003d81d8800f6075e003d80da800f6072a003d81c9800f60dae003d83fe800f6088e003d8462800f60a7a003d81f0800f6150a003d84eb800f60a3e003d83ad800f60822003d801a800f6081e))
def a0 : List (Nat × Nat) := [(0,0x2aa047009204501e00e006e03001680a404802000e8064028004), (2,0x1fc0f1060010406001d), (5,0xd605f90e284001fa0e4070834019e0af04c810407e01f), (16,0x6b032e955038a11c03e80f007003701800b40520240100074032014), (26,0xba25540e283f81e20e5060010406002f), (27,0x35885801a80cc06402000c2054027810403a010), (30,0x358174438a0fd078839019e0c1030817808203e), (32,0x1ac01fc0f1072038019e0ae03f010406001d), (1687,0xd621c50bf05e01e20ee07083001760af054821010007f03e810407c010), (1688,0x14107f02b015006a027810407c03000f8074024010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d1003bc0f3400ef0321003bc081c00ef0cf9003bc1e9400ef0a69003bc228400ef07f9003bc082c00ef0359003bc2be407e1004385d78010e0d72004381e58010e079e004381e98010e07ae004381ec8010e07c2004383f28010e04fa004386478010e07c6004383318010e0cde004385718010e0eba004382048010e06f2004381ea8010e0cc2004383e98010e0636004380538095a00830baf0020c2b8c00830c8f0020c0f8c0083075d0020c0f54008303d10020c0f3400830d090020c0944008306a30020c1ae4008303cb0020c0f3c008303d30020c0f5c008303d90020c0f84008307e50020c256c0083053d0020c09f40083024b0020c198c0083066f0020c194c008304090020c0014008303790020c165c008303c90020c31b40083040f0020c0104008701f50021c010c00ef026f003bc234400ef08d5003bc040400ef00770063c0544018f05e50063c2dd4018f00fb0063c102c018f016f0063c0134018f00c700c0c2e44030304a700c0c1294030307d300c0c09ac030305e300c0c080c0303020500c0c10440303091f00c0c0dc4030309890475405be0b82016f8581805be033204108063c0134018f00c700b7c129c02df04a500b7c1c9c02df002b00b7c0cb40d61015180fa805460ca6015180af80546119a015186188054618f209348080c2ebc02030ae30080c323c020303e30080c1d74020303d50080c3424020306b90080c0f2c0203040f0080c0f3c020303d30080c19ac020306530080c1024020302070080c086c020306690080c0194020305bb0080c0d7402030cf70080c133c19d9007785d7801de15c600778647801de07c6007783ae801de07aa00778684801de0d72007781e5801de081e007781e8801de079a00778128801de0d4600778125801de079e007781e9801de0cde00778021801de04de0077846a801de07c200778468801de048600778335801de0ca600778020801de19a6007781eb801de07b2007783f2801de12b60077813e801de0cc600778002801de081200778190801de00ee010182f28040616ea0101807d8040608160101818d8040601020101804480406011e010183e9804061606010180cc8104201f703cb007dc0f3c01f703d3007dc323c01f703e3007dc198c01f7066f007dc194c01f70baf007dc2b8c01f7075d007dc102401f70379007dc0f5401f703d1007dc083c01f70981007dc2dfc01f7004d007dc1f4c014f0aff0053c0664082100778002801de03ea00778647801de07c6007785d7801de1a120077835c801de0796007781e7801de07a600778329801de15c6007783ae801de0812007781ea801de07a2007781e6801de048200778190801de040e0077834d801de02be00778466801de186200778205801de18f200778243801de187e00778141801de063600778140801de044e00778126801de0ff200778040801de0f6e007781a3801de12760077809d801de0a6605748021c0014008700410021c07d400870c8f0021c0f8c00870baf0021c3424008706b90021c0f2c008703cf0021c0f4c0087066b0021c194c00870ae30021c1d74008703d50021c0f44008703cd0021c090c008702410021c0c84008702070021c0914008708b30021c233c00870ca30021c24dc00870a1d0021c29140087040b0021c0934008707f90021c1034008705bb0021c15d400870b9704be40106175e0041857180106191e004181f1801060eba004181ea801061a120041835c801060796004182078010607a2004181e68010604a2004183518010607c2004184ad801060a7a0041813e801060496004181e78010607a6004181eb8010607b200418329801060cc6004181fc801060cf200418335801060cde004180028010608460041820480106048600418139801060082004381378010e11a20043846a8010e0cce004383c78010e00860077811f801de125200778499801de00ee00a785318029e125e00a781cf8029e152200a782698029e0df600a782468029e044a00a7842c8029e074600a781cb8029e01ee0d168021c2ebc00870d090021c1ae4008703cb0021c0f3c008703d30021c0f5c008703d90021c323c008703e30021c198c008702730021c01040087026f0021c1e3c008706670021c2b8c0087075d0021c0f540087040f0021c0f44008703cd0021c0944008706a30021c092c0087066f0021c2354008703e10021c23440087053d0021c19e4008700050021c1024008702410021c0c84008700430053c086c014f06690053c0194014f05bb0053c0d74014f0cf70053c0934014f0b0b0053c03ec014f096d0053c02fc014f05750053c029c16ad004385d78010e15c6004386478010e07c6004383ae8010e07aa004386848010e0d72004381e58010e081e004381e88010e079a004381288010e0d46004381258010e079e004381e98010e0cde004380208010e04de0043846a8010e07c2004384688010e04e60043829e8010e0ca6004380028010e08120043802180406081601018022804060636010180ce804060cc2010185ad8179200870baf0021c3424008706b90021c0f2c008703cf0021c0f4c008703d70021c0f6400870c8f0021c0f8c008706630021c09cc008700410021c09bc0087078f0021c199c00870ae30021c1d74008703d50021c103c008703d10021c0f34008702510021c1a8c0087024b0021c19bc008708d50021c0f840087095b0021c194c008700050021c083c008700430080c260402030d1d0080c03dc16fd004585d78011615c6004586478011607c6004583ae8011607aa004581e580116081e004581e7801160812004581e98011607a2004582058011606360045833080116011e004584cc801160b360afa8021c0014008701ed0021c342400870baf0021c0f840087095b0021c14f4008706b90021c0f2c008703cf0021c0f4c008703d70021c0f6400870c8f0021c2b8c008703e30021c1d74008704090021c0f54008703d10021c090c0087020f0021c340c008709810021c0a0400870b7f0021c03dc1495) (ReplayFast.packedGroup 3 0x77803b8031e081600c780638040605060101807d8040605020101850a80406117a010180bd8040613ca0101822682b0a01f704db007dc1bf40ae900c786848031e175e00c781398031e0d7200c781e58031e079e00c781e98031e07ae00c781ec8031e191e00c781f18031e048600c7811b8031e000a00c786338031e042600c785718031e0eba00c781ea8031e081200c784c58031e030e00c781ed8031e06f200c780f68031e186e00c781408031e120200c785e38031e0cfe00c783d58031e0466068a803bc323c00ef0baf003bc2b8c00ef03e3003bc1d7400ef06b9003bc0f2c00ef03cf003bc102400ef03d5003bc104400ef035d003bc21cc00ef03d3003bc19ac00ef0893003bc19bc00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4384398010e1296004382f28010e16ea004384498010e03fe004381098010e0486004384c58010e193a004381f08010e12b60043829e8010e06f2004381eb8010e07b20043811b8010e040e004386338010e04e60043862d8010e01e20043807c8010e01e60043807a8010e026200438021801de00e600778033801de0822007781b3801de06ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43835c8010e0796004381e78010e07a6004380028010e0082004386098010e15c6004383ae8010e07aa004381e88010e079a004382048010e0cd6004380cd8010e030e) (ReplayFast.packedGroup 0 0x4386478010e07c6004385d78010e1a12))))))
def a1 : List (Nat × Nat) := [(32,0x6b007f03c41c80ae03f010406001d), (33,0x6b007f03c41c80e003f010406001d), (34,0x2e883f81a80ce06082f815c0a804001b80c204101f00c003a00e), (83,0x18d8bf21c508f03901820bc05d82a40bc03e01b008003e00e), (125,0x358197438a17803e81e40c205e02780b4052020), (168,0x39f9ac0cba1c507f03c41c20ce060827c102041), (183,0x6362fc84b81a80c105d81b807c03001780a403e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d10078c0f3401e3069b0078c179401e30b750018400ee03ea003b8647800ee07c6003b85d7800ee0d72003b81e5800ee079e003b81e9800ee0cd6003b8329800ee15c6003b83ae800ee07aa003b81e8800ee079a003b8121800ee0482003b8190800ee040e003b8122800ee0086003b8467800ee1946003b8522800ee0816003b82f1800ee0ff2003b8206800ee0aea003b85cb825f200730baf001cc2b8c00730c8f001cc0f8c0073075d001cc0f5400730d09001cc1ae4007303cb001cc103c00730041001cc2a1400730005001cc278c007303cf001cc0f4c00730663001cc19e40073066f001cc194c007303d7001cc0f6400730409001cc0f44007303cd001cc0c84007300f1001cc100c007308dd001cc162c007300f5001cc17940073001b001cc00c40073040b001cc0c6c0073016f001cc023c01010031800d800c613c600318647800c6175e00318571800c607c6003183ae800c60d72003181e5800c6079e00318204800c607aa003181e8800c6041e003184c0800c60202003185c3800c60eda0031825a800c600760031801c800c6005e00318208800c603320afa8017c00c4005f002f047640406175e010185428040613c6010186478040615c6010181f1804060eba010181e7804060812010181bc8040607aa0101819080406011e010180268040601020101818c8029a01eb0baf007ac342401eb06b9007ac0f2c01eb03cf007ac0f4c01eb0c8f007ac0f8c01eb0ae3007ac1d7401eb03d5007ac103c01eb00f1007ac237401eb03d7007ac100c01eb0041007ac2a1401eb0005007ac278c01eb0679007ac19bc01eb0653007ac102401eb03d1007ac0f3401eb0321007ac082401eb019d007ac03d40203040b0080c0c6c020300810080c023c020300910080c051402030b870080c21fc020306a30080c040402630a610098c1f5c026300450098c0c0c026303070098c2e0c026301ff0098c2804026305e30098c257c11b5010181908040615c6010185d780406191e010181f1804060eba010181ea8040607a2010182058040606360101804080406011e010181e580406079e010181e980406081e0101846e8040607ae010181ec80406084601018325804060daa010180228101a01eb0005007ac323c01eb0baf007ac2b8c01eb03e3007ac1d7401eb0d09007ac1ae401eb03cb007ac0f3c01eb0409007ac067401eb0209007ac010401eb0a85007ac278c01eb03d3007ac19bc01eb0653007ac0f5401eb03d1007ac0f3401eb0321007ac083c01eb036f007ac062401eb0981007ac03d4020306990080c257c0203031d0080c25f402030b830080c023c02030b870080c03dc020306a303eb403d6175e00f58684803d60d7200f581e5803d6079e00f581e9803d6191e00f581f1803d60cc600f58020803d607ae00f581ec803d60b1600f58542803d6000a00f584f1803d60cde00f58329803d615c600f583ae803d6081200f581ea803d607a200f581e6803d6064200f580f6803d601ea010185c3804060d460101807b8040614c2010184ad804060fae010183338040607be0101818080406060a0a9e807bc0f3c01ef03d3007bc192c15f900f58002803d603da00f585d7803d6008200f58542803d613c600f58684803d60d7200f581e5803d6079e00f581e9803d607ae00f581ec803d6084600f5811b803d6191e00f581f1803d6064200f58571803d6011e00f580a1803d601ee00f58040803d60a7200f58687803d6063e00f581ef825a201e30baf0078c2b8c01e30c8f0078c0f8c01e3075d0078c0f5401e30d090078c1ae401e303cb0078c103c01e300050078c010401e309e30078c0f3c01e303d30078c198c01e306790078c19ac01e3066f0078c194c01e303d70078c0f6401e303d10078c0f3401e302430078c090401e302450078c287401e30a450078c179401e305750078c17cc01e300430078c102c01e300f50078c328c01e301a90078403d6175e00f58542803d6064200f58571803d6191e00f581f1803d60eba00f581ea803d607a200f5835c803d6081600f5818d803d6010200f580a2803d60a5600f58432803d6011e00f58046803d6079600f581e7803d607a600f581eb803d607b200f58211803d6079a00f58120803d6081a00f5841d803d60f9600f5801d803d6080e00f58530803d6086200f5808982d1a01e30baf0078c2a1401e300050078c278c01e303210078c2b8c01e3031b0078c020401e301450078c14ac01e3013b0078c03e401e3008f0078c021c01e30d090078c1ae401e303cb0078c0f3c01e303d30078c0f5c01e303d90078c323c01e303e30078c1d7401e304090078c0f5401e302410078c07b401e301f10078c031c01e304530078c2c0c01e3010f0078c044c01e309ab0078c1bcc01e307150078c1f040f9100c7810f8031e175e00c7835c8031e079600c781e78031e07a600c781eb8031e15c600c786478031e07c600c783ae8031e07aa00c781e88031e079a00c781208031e14c200c784ad8031e12aa00c783e080f7a008703e30021c0f4c008702410021c090c008702450021c2914008705750021c087c008703db0021c0fbc0087066b0021c194c008704450021c219c00870baf0021c2b8c0087075d0021c10240087036f0021c0624008708250021c22cc008701d70021c295c008701a90021c1b34008709f30021c0e740087039b0021c1c1400870785031640106191e004181f180106175e00418684801060d72004181e580106079e004181e9801060cd6004183298010615c6004183ae801060812004180028010606f2004181ea8010607a2004181e6801060486004181038010607c2004184ad801060082004380c38010e193a004380cd8010e10e6004383ab8010e1296004382f28010e008600c780fa8031e19a600c784ca8031e077600c7867f8031e14ea00c782368031e0de200c782678031e18c200c780338031e082200c781d38031e00ee00c782668031e19020a6a803bc07d400ef091f003bc076400ef067f003bc074c10b1) (ReplayFast.packedGroup 3 0xf58571803d6010200f58047803d6010a00f58043803d603ea00f58647803d607c600f585d7803d60d7200f581e5803d6079e00f581e9803d60cd600f58329803d60eba00f58204803d607aa00f581e8803d6079a00f58103803d602be00f58466803d6090e00f58237803d6158e00f5861f803d6044e00f58112803d603fe00f582f1803d60ff200f584e4803d6127600f5825c803d609b200f5825a803d60fae05988078c2ebc01e30d090078c1ae401e303cb0078c0f3c01e303d30078c323c01e303e30078c2b8c01e3075d0078c0f5401e3040f0078c001401e300410078c278c01e30a850078c00e401e3003b0078c237401e303d70078c100c01e306790078c19bc01e306530078c102401e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b9001cc0f2c007303cf001cc0f4c0073066b001cc194c007303d7001cc2b8c0073075d001cc1024007303d5001cc0f44007303cd001cc090c00730321001cc103c00730039001dc334c0077003b0078c100c01e308dd0078c03c401eb040b007ac0c6c01eb0081007ac023c01eb0b87007ac1a8c01eb00f50098c17940263001b00b7403d60642) (ReplayFast.packedGroup 1 0x730baf001cc010400730a85001cc0014007309e3001cc323c007303e3001cc34240073))))
def a2 : List (Nat × Nat) := [(23,0x12006a03200dc05e0270110040014004), (24,0x7203501820a903f81b80c805e027810406002f00f8074020004), (28,0x35803f81e20e4057010406001d), (32,0x35803f81e20e403f010406001d), (33,0xd60635078839019e0c105702a408203a), (59,0x1ac0cba1c507e83c41da0e9072038419c0c1), (99,0x5550be05802380fc07c038010005e026810403a010), (123,0x31b17e4aa81c509703501820be05d81b809e03e01800bc05a004), (128,0x2fc84bc1c80c105481fc0bc041018007c03a00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa850022c278c008b08c50022c169c008b03d30022c090c008b02410022c2914008b05950022c011401ef08dd007bc281401ef07f5007bc2f0c01ef0453007bc2d1c01ef0097007bc16a40201004580fa80116088e0045829e801160b4a004586478011607c6004581908011615c60045866e8011619ae0080801dc2ebc00770ae3001dc323c007703e3001dc1d74007703d5001dc3424007706b9001dc0f2c0077040f001dc00e400770447001dc14f4007703e1001dc2a1400770005001dc278c007703d1001dc0f34007705a5001dc1a8c007708c5001dc168c007703cf001dc102400770243001dc090400770321001dc16440077003b0022c0914008b01150022c0394008b00f70022c102c008b031b0022c0204008b0af50022c021c008b00890022c03e4008b01450022c08ec008b0c5d0022c193c008b0c570022c0444008b08d50022c175c008b00450098c06740bc9011181e78044607a601118120804460782011184c280446040a011184cb8104201ef0039007bc164401ef0447007bc14f401ef03e1007bc2ebc01ef0ae3007bc323c01ef03e3007bc1d7401ef03d5007bc342401ef06b9007bc0f2c01ef040f007bc00ec01ef00e5007bc001401ef0241007bc090c01ef0245007bc2a1401ef09e3007bc0f4401ef03cd007bc231401ef03cf007bc0f4c01ef020f007bc338401ef0981007bc03dc022305e50088c006c0223010105bf403de175e00f7835c803de15c600f78647803de07c600f783ae803de07aa00f781e8803de041e00f784c0803de022a00f78542803de13c600f781e5803de079e00f78204803de048200f78190803de033a00f78088803de010e00f78046803de011e00f780a2803de01ee01318254804c60782013182f6804c6047601318102804c60422066c8088c0dbc02230baf0088c2a14022309e30088c323c02230ae30088c0f8c0223075d0088c1ae4022303cb0088c0f3c022304090088c0f54022303d10088c0f34022303210088c25f4022300810088c178c022303190088c32bc0821003b801c800ee0b22003b85d7800ee088e003b829e800ee07c2003b8542800ee000a003b84f1800ee15c6003b8647800ee07c6003b83ae800ee07aa003b81e8800ee079a003b8684800ee118a003b835c800ee0796003b81e7800ee0812003b81e9800ee0486003b8120800ee0642003b8511800ee148a003b82f2800ee01ce003b801d8044608160111818d80446010201118043804460112011180478044601f2011180a2804460c8a0111802080446160a011182f18044606e2011180868044608a60111825e80446013a011181ef804460cb2011185978044603da0111861e80fa2021b05d70086c05bc021b009d032c401060b4e0041822380106048600418120801060366004180d880106129e00418560801060cb20b64801dc00e400770447001dc14f4007703e1001dc164400770baf001dc2b8c00770c8f001dc0f8c0077075d001dc0f54007703d1001dc0f3400770d09001dc288c007705e5001dc039c00770005001dc278c007708c5001dc169c007706b9001dc0f2c007703cf001dc1024007703d3001dc083c00770981001dc00ec008300410086c2374021b0a050086c1fd4021b0b470086c114c0201004180c4801060b22004185d780106150a004184f180106088e0041829e80106191e004181f180106048600418120801060642004185718010610ce0041851e8010607d2004183608010619420041807c80106028a004180f680106124e0041824b801060c8a004184a78269a00770baf001dc2a14007709e3001dc111c0077053d001dc169c007703cf001dc0f4c00770ae3001dc1d74007703d5001dc090c00770241001dc06dc007701b3001dc06c4007708e5001dc253c00770ac1001dc0fa400770659001dc2d1c007701430598400e6000a00398647800e6175e00398571800e607c6003983ae800e61a120039835c800e60796003981e7800e60812003981e9800e607aa003981e8800e6079a00398121800e60ca600398337800e60cd600398020800e613c600398542800e60072003b80c3800ee1826003b80cd800ee10e6003b8449800ee0eae003b84a5800ee03fe003b82f2800ee01e2003b801d8043603ea09948078c2ebc01e306b90078c2b8c01e30c8f0078c0f8c01e3075d0078c0f5401e303d10078c0c8401e3040b0078c0c6c01e300810078c022401e306890693400ee191e003b81f1800ee175e003b8684800ee0d72003b81e5800ee079e003b81e9800ee000a003b801c800ee1826003b8571800ee0eba003b81ea800ee07a2003b81e6800ee0812003b8335800ee0336003b80c3800ee10e6003b84a5800ee0bca003b85ba800ee1126003b80ff800ee0426003b8121800ee1316003b864e800ee0082003b8542800ee13c6003b8329800ee06f2003b81eb800ee07b2003b8211800ee007600f1807a803c6011200f180a2803c6172600f1807880436014e010d8255804360a7a010d80f680436186e010d809480fa201eb0c8f007ac2ebc01eb0ae3007ac0f8c01eb075d007ac1ae401eb03cb007ac0f3c01eb0409007ac066c01eb03d5007ac0f4401eb03cd007ac0c8401eb097d007ac020401eb05e3007ac0c6401eb099f0208403c607ae00f181ec803c6084600f1807c803c6028a00f185c9803c61a1e00f181ef814f20077036f001dc323c00770baf001dc2b8c007703e3001dc1d74007703cf001dc10240077019b001dc21cc007703d3001dc19ac00770187001dc224c007701ff001dc252c00770c9d001dc304c00770a85001dc278c00770679001dc194c00770379001dc0f5c007703d9001dc0f5400770321001dc081c0077010d001dc04440077054f001dc1c540077003b0078c06bc01e304670078c03c401eb0081007ac0c6401eb099f0208403c60cf200f181eb803c6028a00f185ad803c610fe0420801dc323c007703e3001dc199c00770321001dc2b8c007701ed001dc07c4007703df001dc0fa4007706fd001dc28e40ae9) (ReplayFast.packedGroup 3 0x659007bc026401ef05a90086401160076004585d78011615c6004586478011607c6004583ae8011607aa00458684801160d72004581e580116081e0045801c80116088e0045829e8011607c20045854280116000a004584f18011607a2004581e680116118a004581e7801160812004581e98011604860045812080116041e0045834d801161302004582f280116008a00f78122803de19c200f785ba803de003600f7808082dfa008b0baf0022c2b8c008b0c8f0022c0f8c008b075d0022c0f54008b03d10022c0f34008b0d090022c0014008b003b0022c1ae4008b03cb0022c0f3c008b04090022c1a6c008b05e50022c083c008b09810022c103c008b00390022c111c008b053d0022c0f84008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf784f1803de15c600f785d7803de150a00f7818d803de010200f78047803de011200f78647803de07c600f783ae803de07aa00f781e8803de079a00f78462803de0d7200f781e5803de079e00f78204803de07a600f78121803de048200f78511803de0bca00f78020803de01ee010d80ff8043608a6010d83fa8043610da0a42807bc05bc01ef) (ReplayFast.packedGroup 0 0x3de0642))))
def a3 : List (Nat × Nat) := [(28,0x1ac01fc0f1072010406001d), (29,0x7f03c41c80e0057010406001d), (32,0x3589974aa81c509703540fe03e01800bc05201f), (34,0x7f03c41c80ae054810406001d), (120,0xfe05602a010004f02080f806001f00e804001c004), (122,0xa003501820af054821010004101f00c003a010), (123,0x6b107883901c20c103f813808203001780a403a010), (136,0x6362fc87142fc11c07f03e81820bb04001b80bc03e01e008003a005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4585718011607c6004583ae801160d72004581e580116079e00458204801160336004580c3801160426004581e9801160dae00458223801160a7a004583fe801160486004581c980116072a00458120801160372004581168011607aa00458190801161446004584cd801160fee004582d48011603be0045839d80116133a004583d3801160dbe0045848a8011610820045848e80fa200730baf001cc3424007306b9001cc0f2c007303cf001cc0f4c00730c8f001cc0f8c00730019001cc1b5c00730447001cc14f4007303e1001cc2a1400730005001cc278c00730ae3001cc1d74007303d5001cc0f44007303cd001cc1694007306a3001cc2314007305a7001cc168c007303b1001cc0ebc00730ac1001cc08b40073038f001cc0e3400730243001cc090400730321001cc103c00730659001cc00e4008b02450022c2354008b04810022c011401ef040b007bc0c6c01ef06d5007bc023c0101004586478011607c60045812080116048600458122801160726004581ca80116031200458272801161192004582718011604420c44801cc08b400730baf001cc1ae4007303cb001cc0f3c007303d3001cc323c007303e3001cc1b5c00730659001cc278c00730ae3001cc1d74007303d5001cc0f44007303cd001cc2314007305a7001cc111c007303b1001cc0ebc00730ac1001cc1ff400730241001cc090c007301b5001cc102400730a23001cc1fdc007305e5001cc283c007305a9001cc114c00730b9b001cc0134007306dd057d40066191e001985d78006615c6001981f1800660eba00198684800660d72001981e580066079e0019820480066000a001981bc8006607a6001981ea8006607a2001981e68006604860019819080066040e0019801c80066088e00198462800660a7a001981f08006613c6001985428006600320045810980116030e004580cd8011610e6004583ab80116131600458022803de0b2200f780fa803de077600f782f1803de0ff200f7818e803de12fa00f78043803de010a00f78044803de011600f78046803de028a00f7807b80606021a018180a18060608160181838b8060616fa0181857c80606038e018180e48060615820af680a1c07d402870c8f00a1c2ebc02870ae300a1c0f8c0287075d00a1c1ae4028703cb00a1c0f3c0287040900a1c0f4c028703d500a1c0f44028703cd00a1c090c0287069b00a1c265402870b8502f2403de191e00f785d7803de15c600f781f1803de0eba00f781e5803de079e00f78204803de07a600f781ea803de07a200f78121803de148a00f782ca803de007600f78630803de09ee00f78231803de19b607108022c0064008b02130022c0014008b0baf0022c2b8c008b0c8f0022c0f8c008b075d0022c0f54008b02430022c3424008b06b90022c0f2c008b03cf0022c1024008b08730022c262c008b019b0022c061c008b07570022c00e4008b04470022c14f4008b03e10022c2a14008b09e30022c168c008b03d10022c0f34008b02410022c0c84008b0045007bc102c01ef0717007bc0c6c01ef0081007bc023401ef00f9007bc051401ef00f700a1c039402870c5d00a1c31540287094b00a1c179402870d3100a1c2b540e4500f78109803de175e00f78542803de13c600f7835c803de079600f781e7803de07a600f78571803de0eba00f781ea803de048200f78511803de133600f78522803de01ce00f783e5803de178600f7865383272008b08730022c323c008b0baf0022c2b8c008b03e30022c1d74008b06b90022c0f2c008b03cf0022c1024008b019b0022c061c008b0a850022c278c008b03d50022c0f44008b03cd0022c2314008b03d30022c090c008b02410022c011401ef0245007bc039401ef0ce1007bc03dc028705e500a1c06040287008900a1c050c030b0b8500c2c07fc1125018181b780606175e0181835c8060615c6018186478060607c6018183ae8060607aa01818121806060642018180408060601ea0181841f81bfa02870c8f00a1c2ebc02870ae300a1c0f8c0287075d00a1c0f3c0287040900a1c0de4028703d500a1c09040287008900a1c03e40287073500a1c029c0287064500a1c00940d8d00f781b7803de10e600f78647803de175e00f78571803de07c600f783ae803de079e00f78204803de033600f781e9803de048600f78120803de064200f7850b803de13c200f785fa803de09ee00f78231803de11a600f7860b803de13d2091c8022c21cc008b0c8f0022c2ebc008b0ae30022c0f8c008b075d0022c1ae4008b03cb0022c0f3c008b04090022c066c008b01870022c084c008b0a850022c278c008b03d50022c0f44008b03cd0022c2314008b03d30022c090c008b02410022c288c008b099b0022c2914008b00e70022c00ec008b0045007bc098c01ef07f5007bc2f0c01ef0463007bc025c01ef0893007bc03d401ef01ff007bc02240bad0045864780116175e004585718011607c6004583ae801160d72004581e580116079e00458204801160336004580c380116088e0045829e8011607a6004581218011604820045819080116193a0045851e8011619960045827b8011608c6004584698011607d20045822a8011613d2091c801dc090c00770241001dc06dc00770c9d047f40066175e0019801c80066088e0019829e8006607c20019854280066000a001984f18006615c6001986478006607c6001983ae8006607aa001981e880066079a0019868480066118a0019835c800660796001981e7800660812001981e98006604860019812080066064200198207800660076001980228006608160019818d8006601020019804780066028a0019807b80066048a0019808a8006614e200198086800660032014382f28050e0036016e800cc0f2c0033040f000cc06740033015f000cc233400330131000cc07fc0033001900a1c10dc116d013181e5804c6081e013181e7804c607a6013184cc804c60b360afa8086c0904021b02430086c0914021b0baf0086c2a14021b09e30086c06dc19c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5835c800160796000581e7800160812000581e98001607aa000581e880016079a0005819080016000a0019800c800e6045a003981d8800e6075e0039836b800e60ffa00398560800e6088e00398462800e60a7a003981f0800e613c600398542800e60072004580cd801160a960045820680116008a00f584eb803d6129a00f5807a803de081600f7818d803de010200f785c0803de028a00f782f2803de0e6e09e0807ac323c01eb03e3007ac2ebc01eb06b9007ac0f2c01eb03cf007ac0f4c01eb07fd007ac1b5c01eb0045007ac253401eb022d007ac275c01eb0a85007ac278c01eb0243007ac090401eb01b9007ac06d401eb045b007ac03d401ef0455007bc05140e6d0045864780116175e) (ReplayFast.packedGroup 2 0x330c8f000cc0f8c00330baf000cc3424003306b9000cc0f2c003303cf000cc0f4c0033066b000cc090c00330005000cc085400330653000cc21d40033023f000cc243400330321000cc2b8c00330283000cc347400330d15000cc153405010005864780016175e000585718001607c6000583ae800161a12))))
def a4 : List (Nat × Nat) := [(2,0xfe078810406001d), (12,0x6b00be05e02c011c08c03f81f80f107703a019e07e0208074032014), (29,0x65d0e283c41c80d506082ec15e04e), (134,0x358997438a17e07203541820bb03f813c082030), (152,0x31b174438a12e07f035019c0c105f02ec15c0a803700f806000e), (161,0xaa811e07883901c20d406082bc15204f02080f803a010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf800c8037e000a00df810a8037e15c600df83ae8037e1a1200df835c8037e079600df81e78037e081200df81ea8037e048600df81908037e01be00e5803e80396083200e5810c80396107e00e58208803960dfe0af0806fc2ebc01bf0061006fc111c01bf053d006fc0f8401bf0a85006fc323c01bf03e3006fc0f9c01bf0019006fc001401bf090d006fc085401bf0ae3006fc1d7401bf0d09006fc1ae401bf03cb006fc0f3c01bf0409006fc0f4c01bf0243006fc090401bf012f006fc051401bf00df0072c164401cb0ae10072c156c01cb03e90072c039401eb04f7007ac118c01eb09ed007ac234c01eb09e9039840396175e00e5854280396088e00e5829e8039607ce00e580ef803960d7200e581e580396079e00e581e9803961a5e00e581ef8039603d600e5869082e9201bf0145006fc03e401bf0baf006fc111c01bf053d006fc0f8401bf0a85006fc2b8c01bf0c8f006fc0f8c01bf075d006fc0f5401bf03d1006fc0f3401bf0d09006fc231401bf0019006fc084c01bf0005006fc243401bf0215006fc1ae401bf03cb006fc0f3c01bf0409006fc0f4c01bf0243006fc090401bf0321006fc039401bf0c5d006fc315401bf0cc5006fc2bc401bf05e5006fc115401bf0181006fc027401bf09d704c2401860032006186478018607c6006181f38018603be0061810980186000a0061848680186042a006185d78018615c6006183ae801861a120061835c801860796006181e7801860812006181e9801860b2e006181e48018618da0061811b8018607aa006181e880186079a0061812180186048200618190801860ca600618337801860cd60061833180186088a00618662801860e7600618444801861912006182f28018607720061810d80186033e006185ba80186041a0061841f8018608aa006183b48018600fa006180448018601220061807c80186028a00618022801860a72006180308037e122600df807a8037e10da00df85d28037e10de00df810e8037e01ee00df81ef8037e030200df83eb8037e0d4600df85798037e005600df806f804d6026a04ea80c0c022403030b0f00c0c00a416f100f785d7803de0d7200f781e5803de079e00f781e9803de07ae00f781ec803de15c600f784ad803de0fca00f7846381f4a01eb0321007ac323c01eb0baf007ac2b8c01eb03e3007ac1d7401eb0d09007ac1ae401eb03cb007ac0f3c01eb0409007ac006401eb0005007ac085401eb03e7007ac0f4c01eb066b007ac222401eb021b007ac08dc01eb0597007ac0f2401eb0c6d007ac090c01eb0653007ac111401eb0c89007ac0f5401eb01df007ac1cec01eb03b9007ac20fc01eb007d007ac051401eb090d007ac19bc01eb0663007ac0f4401eb03cd007ac084c01eb0cc5007ac179401eb019f007ac115401eb0089007ac011401eb0539007ac219401eb012f007ac03e401eb0679007ac0f5c01eb03d9007ac343c01eb0c5b007ac14f401eb0421007ac343401eb08a301ef40186175e00618684801860d72006181e580186079e006181e980186191e006181f1801860cde006183318018608aa006180228018615c6006183ae8018607aa0061800c80186000a0061810a801860812006180ef801860cd60061839d8018607720061841f80186121a006185ba80186041a006183b48018607a2006181e68018602ca0061839c8018603f6006185bc8018612b6006183eb801860d4600618185801860bb200618030803d618b600f58094803d60ab603e88022c323c008b03e30022c0014008b090d0022c2ebc008b0d090022c1ae4008b03cb0022c0f3c008b03d30022c2dd4008b03d70022c0f64008b0ae30022c0f84008b027d0022c256c008b07e50022c231c0fa50019800280066042a001985d7800661a120019835c800660796001981e78006607a60019857180066191e001981f1800660eba001981ea8006604860019848580066081e001980238006600320045836b80116159e09ac800cc001400330215000cc2ebc00330ae3000cc323c003303e3000cc1d74003303d5000cc203400330d09000cc1ae4003303cb000cc0f3c00330409000cc1c4c0033035b000cc11640033040f000cc011c0033090b000cc0f9c0033090d000cc090400330321000cc2a8400330867000cc216400330455000cc075400330319000cc0064008b04470022c14f4008b03e10022c2a14008b04190022c04bc008b01450022c011401eb04e3007ac153401eb01dd007ac0fa401eb03df007ac04a41991004585d780116003200458223801160a7a004581f080116150a004586848011615c6004586478011607c6004583ae8011607aa0045835c801160796004581e7801160812004580028011615420045822a80116121600458190801160832004580978011601f20045820780116121a0045808a8011607ce0045838980116101a0045843480116042a004581e98011607ae004581ec80116048600458120801160b2200458686801161552004586348011603ce0c00800cc2ebc00330d09000cc2b8c00330c8f000cc0f8c0033075d000cc0f54003306b9000cc0f2c003303cf000cc102400330005000cc2a8400330455000cc0c6400330713000cc08540033080d000cc0d6c00330459000cc2164003301d5000cc242c003303e7000cc219c00330869000cc103c00330047000cc2434003303d3000cc0f5c003303d9000cc0f44003303cd000cc090c00330321000cc081c00330653000cc19ac00330679000cc198c0033067f000cc21d400330445000cc32e400330b7b000cc08fc003306f7000cc178c003307f9000cc0eac00330087000cc0214003300f9000cc04bc0033013b000cc0514003300190022c00e4008b054d0022c011401eb03df007ac345407d10045818c80116175e0045835c801160796004581e78011607a6004581eb8011607b200458571801160a7a004583f2801160a5e004585d3801160f86027e801cc0f5c007303d9001cc108c00730ae3001cc2e7c0073058b001cc2e740a79) (ReplayFast.packedGroup 3 0x6181e68018600c200df82238037e0a7a00df81f08037e01be00e580348039600de00e5820880396190605e4806fc2ebc01bf0061006fc111c01bf053d006fc0f8401bf0a85006fc2b8c01bf0c8f006fc0f8c01bf075d006fc0f5401bf03d1006fc0f3401bf0d09006fc231401bf0019006fc0f9c01bf01df006fc001401bf090d006fc085401bf06b9006fc0f2c01bf03cf006fc102401bf03d3006fc090c01bf0241006fc0c8401bf00df0072c23f401cb040b0072c1d1401cb0d010072c0c6c01cb04550072c068c01cb007d0072c179401cb01450072c2dd401cb01810072c027401cb09d704c24037e175e00df80308037e088e00df829e8037e07c200df85428037e191e00df81f18037e07ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d30030c0f5400c303d10030c090c00c302410030c0f9c00c301df0030c018401bf01b9006fc1b5c01bf04e9006fc152c01bf073b006fc2b3c01bf08fd006fc0ee401bf021b006fc137401bf0165006fc05e40e710061800c80186000a006185d7801861a120061835c8018607960061857180186191e006181f1801860eba006181ea8018607a2) (ReplayFast.packedGroup 1 0x30c006400c300050030c085400c30c8f0030c2ebc00c30ae30030c0f8c00c3075d0030c342400c306b90030c0f2c00c303cf0030c102400c3))))
def a5 : List (Nat × Nat) := [(12,0xfe07882b808201d), (28,0xcba1c50bf05801fc0fc070032418008003f81900a804f02080f8070019), (34,0x4781fc0f103f015008203e01b807c03a004), (48,0xfe078830008201d), (192,0x2aa05040bc04f02280f8078037010007c03a004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d9004ac0c84012b0ae3004ac0c64012b007d004ac0514012b0539004ac2194012b06c5004ac108c012b0663004ac2ebc012b075d004ac0f54012b0215004ac204c012b080d004ac1be4012b0805004ac2ca4012b0c43004ac14bc164d00798002801e6191e007981f1801e607ca0079833c801e607ae007981ec801e6064200798571801e606320079803e801e6028a0079829c801e610ca00798362801e6103200798331801e607ce00798120801e60e0200798022801e600c200798659801e600ea0079805d801e60a5e007984d8801e60df20079830f815d200eb0ae3003ac1c1c00eb0b27003ac08e400eb06d1003ac0dd400eb01e9003ac24ac08f1006181eb8018607b20061829c8018610ca00618362801860632006186478018607c6006181908018615c60061829e80186179600618297801860f6a006182d880186131a0af48022c323c008b03e30022c0014008b03e50022c2064008b03d70022c0f64008b06630022c19e4008b0bfd0022c31441881001986478006607c6001980028006607ca0019840c8006607ae001981ec800660cf2001985718006607c2001982f48006600b6001982b7800660e02001982ee80066002e06748002c2ebc000b0ae30002c323c000b03e30002c1d74000b03d50002c0f44000b02430002c0904000b0d090002c1ae4000b03cb0002c0f3c000b03d30002c1024000b0005000cc08540033090d000cc0064008b00610022c01e4008b00750022c0de4008b019b0022c0114012b022d004ac0ec4012b03af004ac06d4012b01b9004ac1b5c012b07fd004ac152c012b0447004ac23f4012b053d004ac116c012b09ff004ac0f84012b0455004ac0ecc012b09d7004ac2534012b0591004ac1cdc012b0147001b40116191e004585d78011615c6004581f1801160eba00458684801160d72004581e580116079e00458204801160032004580308011603360045800280116042a004581ea8011607a2004581218011610e6004584c78011611fa004581b780116008a009582088025613c2009581ae802561452009580b1802560322009584838025619f2009584228025606aa04408022c0114012b0447004ac14f4012b03e1004ac2ebc012b0ae3004ac323c012b03e3004ac1d74012b03d5004ac0f44012b03cd004ac3424012b08c5004ac0014012b06b9004ac0064012b0243004ac0f2c012b03cf004ac1024012b0061004ac21cc012b098f004ac23f4012b0075004ac01e4012b090d004ac0f4c012b0241004ac025401e704f70079c118c01e709ed0079c0d4c01e7034d0079c234c01e709e90079c242401e7094d0079c03dc01e703e90079c050401e701470079c050c17150095802280256088e0095829e8025607c2009585d78025615c6009586478025607c6009583ae8025607aa009581e880256079a0095868480256118a00958002802560d720095800c802560486009581e580256079e009582048025600c20095843980256131e0095847e8025603360095803a8025600f20095848680256042a009581e9802561296009582f28025616ea0095804a803ce03ea00f384ca803ce04460c5e804ac323c012b03e3004ac0014012b090d004ac2ebc012b0d09004ac1ae4012b03cb004ac0f3c012b03d3004ac2b8c012b075d004ac0f54012b03d1004ac0f34012b0409004ac0064012b0061004ac066c012b0873004ac0854012b094b004ac1794012b0b75004ac224c012b01ff004ac0114012b0447004ac14f4012b03e1004ac1694012b06a3004ac090c012b098f004ac23f4012b0241004ac0914012b0075004ac01e4012b0591004ac025401e700f50079c03cc025b012d009ac0504026b06c3009ac03dc026b0335009ac0ce4026b0bad009ac07c4026b0c37009ac28ec026b0aa70600403de0b4e00f78223803de08420736804ac169c012b0447004ac2ebc012b06b9004ac0f2c012b03cf004ac0f4c012b03d7004ac0f64012b0c8f004ac0f8c012b0243004ac0904012b0ae3004ac1bd4012b009d004ac026c012b0095007bc31fc01ef0421007bc1cdc01ef0141007bc1b6401ef002503634011600c2004585d78011615c6004586478011607c6004583ae8011607aa004581e880116000a00458684801160d720045800c801160486004581e580116079e004582048011610e6004584c78011611fa004581b78011603360045810a8011607a600458329801160cd60045860a80116112600458022803de082200f781ae803de02c600f784cf803de032200f78422803de06aa04408022c011401ef0c8f007bc0f8c01ef0005007bc243401ef0baf007bc342401ef06b9007bc0f2c01ef03cf007bc0f4c01ef0ae3007bc1d7401ef03d5007bc0f4401ef03cd007bc006401ef0243007bc102401ef0061007bc21cc01ef098f007bc23f401ef0c15007bc179401ef0b75007bc066c01ef0215007bc19ac01ef0893007bc07fc01ef0c85007bc19e401ef066f007bc090401ef0245007bc01d401ef0079007bc0f5c01ef00df007bc039401ef05d9007bc1a8c01ef00f5007bc03cc01ef0141007bc343c01ef087f007bc0f7c01ef0421007bc07b401ef0c37007bc12ac01ef012901f4403d6175e00f58571803d60d1200f58252803d60fae00f5801482de201cb0b750072c198c01cb06530072c0f5c01cb03d90072c316c01cb00f30072c1b6401cb04a50072c009401cb002b040b4037e16ea00df83318037e0cde00df81eb8037e07b200df817a8037e0a7a00df83f28037e137a00df862d8037e01e607d28022c323c008b03e30022c0014008b090d0022c2ebc008b0d090022c1ae4008b03cb0022c0f3c008b03d30022c2b8c008b075d0022c0f54008b03d10022c0f34008b00190022c090c008b04090022c0184008b08730022c263c008b08fd0022c3054008b05e50022c2dd4008b019b0022c0854008b066b0022c224c008b01ff0022c3214008b06630022c19bc008b03790022c01d4008b00790022c0f84008b053d0022c316c008b00f30022c0114014d) (ReplayFast.packedGroup 3 0x37d005cc0c8401730ae3005cc0c640173007d005cc02cc01730c8f005cc0f8c017303e7005cc0f9401730243005cc2bd401730b27005cc08ec017306d1005cc07a4017303b5005cc114401730851005cc089c017303f7005cc08cc01730009005cc26c4017300b90256401e6191e007981f1801e60fc2007981ee801e6063200798190801e615c60079803e801e6010600798090801e6003200798002801e607ca0079833c801e607ae007981ec801e6028a0079829c801e610ca00798362801e61032007985d7801e60eba0079804a801e60e020079803c803ce081200f381e7803ce0a1a00f381e5803ce002e00f3833a82db2012b0005004ac323c012b03e3004ac0f94012b0679004ac0f5c012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1981ea8006607a2001981e68006606420019803e8006601060019809080066028a0019800c801860a7200618432801860d8a0061803c8018614ca00618417801860e020061820480186008a00618030803ce045600f38659803ce017200f38076803ce017600f38297803ce136200f38547803ce0df200f382ba803ce17be00f3831581d2a0173) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1981f18006608ae001980028006607ca0019840c800660fc2001981ee8006607ae001981ec800660cc60019833c800660cd6001981f380066175e00198571800660eba) (ReplayFast.packedGroup 0 0x19818c80066191e))))))
def a6 : List (Nat × Nat) := [(2,0x7f03c408201d), (12,0x35819741fc0e406002b810004101f00dc03a011), (34,0xd6065d2aa83f81c00c005702000dc04101f00c003a011), (58,0x76b07f03f41c20c005d82a410007f037017808203e01e00dc060011), (74,0xd6065d07f03901800ae05482000fe04101f00dc06201d), (92,0x1dacd6068707f03f41c20c005d82000fe06e02f014008203e01b80c003a011), (111,0xed46b032e87141fc0e0040013c07c037010007c03a00e), (114,0xe046b032e87141fc0e0040013c07c037010007c03a00e), (122,0x2d404780bc04f02080f806e01f00e804001c004), (123,0x1ac42fc0e404001fc0c805e02a013c07c037)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53900a3c0484028f008f00a3c0224028f0aed00a3c0f5c028f03d900a3c198c028f067900a3c19bc028f03d500a3c0f44028f03cd00a3c2c24028f064b00a3c178c028f05cf00a3c126c028f036b00a3c0834028f014300a3c19dc028f04a100a3c127c028f033d00a3c0d04028f06f300a3c14bc028f070700a3c08e4028f018b00a3c154c028f020300a3c129c0bc9014385718050e075a014380a28050e07ae014381ec8050e07ca0143837c8050e0a5e014383838050e09520143819f8050e068a07dc80a0c323c028303e300a0c0f9402830ae300a0c0eb40283014500a0c14e4028303d700a0c0f640283066300a0c19e40283000500a0c342c028306f900a0c19dc02830b19056840146191e005181f180146000a005183f08014607ba005180228014600a2014185d78050615c6014183ae8050607aa014181e880506079a014181f280506075a0141804780506170e0141835180506028a0141809080506010e014181eb8050607b201418331805060cf2014181f380506048601418190805060632014180a08050e1772014383eb8050e0cee014381808050e060a014382a08050e0d92014385c18050e1392014381248050e18a2014382788050e1682014382f18050e044e014380e88050e02ba014386118050e0b8a03f680a0c323c028303e300a0c00140283005100a0c0f9402830ae300a0c0eb40283014500a0c14e40283086500a0c023c02830b8700a0c2bb4028303d700a0c0f640283066300a0c19e40283066f00a0c0c840283056d00a0c192c028306dd00a0c14bc02830c4b00a0c1dc402830b2700a0c0f7c028301e906884014607ae005181ec80146084600518331801460cf2005183378014607ca005185d78014615c60051829e8014612b600518402801460a5e00518325801460cee005182e6801460f8a054e8022c0f94008b0aed0022c0f5c008b03d90022c19e4008b066f0022c0904008b0baf0022c2b8c008b03e10022c17a4008b095b0022c0144008b06770022c192c008b03ad0022c173c008b008f0022c0484008b049b0022c2ac4008b04a10022c0d04008b033d02a74006607ae001981ec800660846001986478006607c6001983f08006607ba00198335800660cde001983298006607ce001981f280066000a001981218006600320045802280506047e014185438050612460141844c805061262014182f4805060da2014185408050612060141802e8050600c2014180a08050e0ab20143860f8050e055e014381598050e12560c7680a0c323c028303e300a0c0f94028305dd00a0c176c02830017060f4018607c6006183298018615020061839480186184a0061833f8018605a200618495813e2008b00190022c323c008b03e30022c1f84008b03dd0022c0f94008b00050022c2ebc008b0ae30022c1d74008b03d50022c0c84008b00610022c01140283021500a0c013c0283081300a0c20340283078b00a0c0b0c0283013500a0c05140283007d00a0c0c7c0283077d00a0c310c0d4d0135833c804d607ae013581ec804d6084601358635804d60a8e01358331804d60df201358297804d606b601358402804d60fc201358255804d6095201358594804d6188601358427804d607d2013581c8804d6024e013581f9804d6026e08168022c0184008b0c8f0022c0f8c008b00050022c0f94008b08190022c0f5c008b03d90022c198c008b06790022c19bc008b06530022c0f9c008b0baf0022c2b8c008b075d0022c0f54008b03210022c081c008b03ad0022c020c008b01210022c0514008b0bbf0022c14e4008b08650022c1b14008b0045009ac21b4026b0079009ac32cc026b0139009ac12a4026b013500a0c03cc0283001500a0c003c0283001100a0c005c0283040f00a0c1d240283074f00a0c0f2c02830cb500a0c1f44028306a900a0c0574179101398041804e607ae013981ec804e60cc6013981f3804e607ca01398120804e6017601398297804e60d2a0139837c804e60c3e0574809ac323c026b03e3009ac194c026b03e7009ac21b4026b03e5009ac19e4026b03d7009ac0f64026b0ae3009ac0eb4026b0145009ac14e4026b0865009ac1b14026b0083009ac2efc026b008d009ac2064026b066b009ac2ebc026b075d009ac0f54026b0321009ac1c1c026b04a9009ac08e4026b00f3009ac005c026b050d009ac103c026b0749009ac0f2c026b061b009ac1f14026b09df009ac1024026b012d01e4403ce047a00f38647803ce07c600f381f2803ce15c600f381d6803ce010600f385df803ce019200f3840c803ce0ca600f381eb803ce07ce00f385d7803ce0eba00f381ea803ce07a200f381e6803ce048200f3834a803ce01e6013582ba804d607ee0135818f804d6063a0135830f804d60efa0135845281d32025b03e70096c0f94025b00150096c005c025b040f0096c1474025b03cb0096c0d74025b03690096c1a94025b06a90096c2134025b02a50096c0684025b08b50096c2e54025b015b00c6403ce191e00f381f1803ce048200f38571803ce136200f3824a803ce0ce200f382ba803ce000600f384ea803ce066600f381a1803ce08ea00f3809c8135a00f30ae3003cc14f400f30bcb003cc14bc00f3061b003cc1f140a9d006186478018607c6006180028018607ca0061840c8018607ae006181ec801860cf2006185718018607c2006182f48018600b6006182b780186075a00618041801860242006185df801860bba0061800b819d200330c8f000cc0f8c00330005000cc0f9400330819000cc1f84003303dd000cc0f5c003303d9000cc19e40033066f000cc2ebc00330ae3000cc1d74003303d5000cc0f4400330321000cc0c64003300190030c2a1c00c308990030c0f8400c305e90030c0bd400c3053d0030c017400c304390030c15bc00c309bd0030c150400c300830030c023c00c30bbf0030c177400c308f50030c005c00c306130030c20c400c307730030c103400c304950030c1a5400c3040b0030c084400c301fd0030c31c40d55) (ReplayFast.packedGroup 3 0x5181ee80146008a005181f28014615da005185d78014615c6005183ae801460d72005181e580146079e00518204801460cd6005183298014607ae005181f38014607aa005181e880146079a00518121801460642005181d680146010e0051804480146011e0051809080146170e005183518014600a20147822a8051e0282014784818051e028e015b85dc8056e0fae015b833b8056e0602015b81828056e1392015b84a38056e093e015b82fc8056e09e2015b81138056e03fa015b81198056e0bca015b81fb8056e0342015b84e9811ea028f0c8f00a3c2ebc028f0ae300a3c0f8c028f075d00a3c1ae4028f03cb00a3c0f3c028f040900a3c1154028f035d00a3c0f94028f03ad00a3c0514028f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4230028c1f8400a303dd0028c0f9400a300050028c0f4400a303cd0028c0c8400a302070028c011400a30051004ac0854012b0813004ac2034012b078b004ac2014012b035b004ac04d4012b009500a3c0514028f045500a3c0eac028f0a9d00a3c0c74028f05a100a3c178c028f087b00a3c15ac0cfd005186478014607c600518002801460fc2) (ReplayFast.packedGroup 1 0xa30c8f0028c2ebc00a30ae30028c0f8c00a3075d0028c006400a306b90028c0f2c00a303cf0028c102400a303d50028c103c00a303d70028c0f6400a3))))
def a7 : List (Nat × Nat) := [(12,0xd6065d07f03901800ae02080f803a011), (34,0x73f358197438a0fe078030010007e02080f805e010), (40,0xd6065d07f03901800ae040010407c01d), (48,0x6b032e84001fc0fd07c83d01c20cf05481f8074036), (60,0x76a35795541e00c003f81900a8050027810407c030), (121,0x73f35819741fa0f0070830010007b037017808203e018007402200e), (150,0xc6c5a70e284b01ec0de06a03001760ae0548210078036018007402200f), (154,0x358197438a17e07f03c01c80bb05802b415208003f81c009e03e), (156,0xd6065d0e285041e00c004001fc0dc05f018008003a011), (160,0x35819741fc0e006002000fe06e02080f806001d), (161,0xcba1c5078030010007f03801b80a804101f00c0056027)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b818f8062e07d2018b83538062e0be2018b83968216a03130c8f00c4c0f8c031303e500c4c041c03130baf00c4c2b8c0313075d00c4c0f540313040f00c4c0f2c031303d700c4c0f640313000500c4c2064031303e700c4c09040313032100c4c021c0313012100c4c2c640313049f00c4c2f84031306b300c4c0c240313075f00c4c15d40313000900c4c02bc0921018781ae8061e0796018786478061e07c6018781f38061e0ca60187842e8061e0cd6018783a08061e12ba018783808061e19e6018783528061e063a0187828a8061e0886018783d68061e0d3e056680c2c2ebc030b0ae300c2c323c030b03e300c2c1d74030b03d500c2c103c030b03cb00c2c1434030b040900c2c0f5c030b03d900c2c19ac030b065300c2c0f9c030b03e500c2c1be4030b074900c2c0aa4030b070100c2c2ef4030b06a500c2c0c74030b02c900c2c339c0885015b810d8056e191e015b81f18056e02b6018582ee806160e020185818c8025202b70c8f00adc0f8c02b703e500adc19e402b703d700adc0f6402b703e100adc001402b705e900adc15bc02b7081900adc086c02b70baf00adc2b8c02b7075d00adc0f5402b7032100adc01ac02b7006500adc005c02b7009500adc23d402b706b700adc0f2c02b7066900adc2c5c02b7035d00adc051c02b7007b00adc0c7c02b70c0900adc1e0402b7072d00adc17c4114d014780418051e02420674804ac0f84012b053d004ac0014012b05e9004ac0f5c012b03d9004ac108c012b0c8f004ac0f8c012b03e5004ac2064012b03e7004ac1c04012b0bbd004ac33cc012b0219004ac0c7c012b031d004ac101c012b0c09004ac1e04012b0bd5004ac07a4012b06d1004ac0184050d001986478006607c6001981f38006607ca00198002800660486001985d78006615c60019800c8025607a60095828880256079e009583b2802560a1a009581e5802560d720095802880256047e00958543802561916009581f08025606fa0095804a8051e0296014780a48051e0216014780a38056e0eb2015b847a8056e14b2015b85db8056e10da015b82928056e0da2015b84958056e09f2015b84818056e13f6015b863b8056e09ce015b861a8176a028f0c8f00a3c0f8c028f03e500a3c042c028f0baf00a3c0f3c028f03cb00a3c1ae4028f00d500a3c0014028f0c8b00a3c08fc028f024300a3c0904028f032100a3c2b8c028f011500a3c10e4028f068100a3c0c6c028f031d00a3c143c028f051500a3c1ad4028f0c2b00a3c30a4028f06a900a3c051c02b7092300adc157c02b7042300adc195402b7068300adc2eec02b7071f00adc107c1481014783688051e039e014785338051e14fe014784308273a022b0017008ac020c022b008f008ac29cc0969009585438025607c2009585d780256079e009581e5802560d72009580028025619160095811f80256191e009581f18025607ca009581908025615c6009584028025610060095854580256185a009583418025614f60095803f802560d020095814880256063e009582878025605de00958614802561506009583688140200a3050d0028c323c00a303e30028c0f9400a30baf0028c0f3c00a303cb0028c1ae400a300170028c1d9400a300050028c090400a30ae30028c0eb400a300830028c023c00a301210028c1a5400a30b870028c1a9400a303c90028c0144012b0115004ac1db4012b05cf004ac0254028f00d500a3c20dc028f058900a3c1284028f061f00a3c29cc028f034100a3c0cf4028f09df02b94025615c6009586478025607c6009580028025607ca009585d7802560eca0095828680256079e009581e5802560d72009581d68025600a20095804780256170e009583528025607920095800b8025601060095834a802560112009581f3802560eba009581ea8025607a2009581e680256012a014782878051e028e015b85448056e151a015b839e8056e16da015b847b8056e0ae6015b83bd8056e0b6a015b864a8056e0342015b867381d32028f035d00a3c2b8c028f0c8f00a3c0f8c028f03e500a3c2ebc028f06b900a3c005c028f011500a3c173c028f020d00a3c0904028f03ad00a3c020c028f097100a3c0224028f03e700a3c2c24028f0a7300a3c1ad4028f00b500a3c0dac028f070700a3c08e4028f018b00a3c154c028f020300a3c14ec0d51009580028025615c6009586478025607c60095828680256175e009583b280256079e009581e5802560d72009581f280256075a0095861680256100a0095804780256002e00958028802560eda0095810880256022a009582e780256170e0095835280256079200958041802560d2a0095807c8025601120095804280256010e009581f3802560eba009581ea8025607a2009581e6802560486009581208025606420095818c802561922009582ce802560a2e009581ad8025606f60095802e80256092a009585398025603fa0095839e8025616da0095835d8025608ca0095847b80256160e009580e1802560f1a009580e0802560ef6009583a6802561806009580e88025602ba03b6802ec323c00bb03e3002ec0f9c00bb03e5002ec001400bb0321002ec302c00bb00b5002ec01d40db500518616801460abe0051800b8014601060051834a80146011e005181208014607c2005182f48014601aa005180858014617a60051830f8014614e60051847a815ca00330c8f000cc0f8c003303e7000cc0f9400330005000cc2ebc00330ae3000cc1d74003303d5000cc090c00330321000cc0f5c00330653000cc19bc0033066b000cc1f84003303d9000cc0f7400330423000cc006400a306b90028c0f2c00a303cf0028c103c00a304090028c014400bb023f002ec2a1c00bb0923002ec226400bb0931002ec0f8400bb05e9002ec24ac00bb039f002ec240c00bb086d002ec256c00bb07e5002ec0174012b0485004ac13e4012b0c77004ac192c012b02f3004ac2184012b067f004ac1154012b0a7d004ac139c012b0681004ac1004012b0257004ac023c0e41) (ReplayFast.packedGroup 3 0x7a100c4c127c03130c9700c4c128c0313000300c4c145c0313023300c4c0844031303f100c4c0d6c1085018781f08061e06ba018786478061e07c6018781f28061e000a018781908061e15c6018784018061e0d06018780c28061e01060187803d8061e063e018781778061e0d4e018782f88061e0e5a085a80c2c15fc030b069502b94056e0032015b810d8056e191e015b81f18056e07ca015b80028056e175e015b85718056e0eba015b81ea8056e0642015b81eb8056e0ca6015b83f08056e1032015b81ec8056e07ba015b80ad8061600d2018580378061600da0185858a806160c5e0185828680616081e01858204806160796018581ae80616030a018780c38062611ea018980c48062e00f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b82868062e00ca018b80368062e0c7e018b81ae8062e0d7a018b810d8062e1812018b83c08062e06fa018b83218062e152e018b842c8062e0e72018b834f8062e03c60a4680c4c042c031300d500c4c005c03130c8f00c4c0f8c0313024100c4c2b8c0313008300c4c023c0313012100c4c187c0313097100c4c29cc0313055700c4c1a540313) (ReplayFast.packedGroup 0 0x62e07a6))))
def a8 : List (Nat × Nat) := [(12,0x35803f81c80c0057010407c01d), (40,0xc680fe07203001760ae040010407c01d), (46,0x1dac1fc0c005d82a410007f037014408203e01b80c003a011), (74,0xe7e6b032e95501fc0c005f02000fc04101b00c003a011), (138,0x2aa05040dc050027811407c030017808003a011), (163,0x6b032e871428208003881b80a002f010007402200e), (173,0x1ac0cba0fe072030015c08002080c003a011), (194,0xd5c5540e2844009e030010007402200e), (195,0x2aa03f81800be05d82dc13e08003f01c0082036018007402200e), (196,0x35817e0aa814105f02ec1640a904001c409e04101800bc03a011), (197,0xe7e65c0e283f81c80c005d82b815208603c010407e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18780578061e0af2018781f78061e127a018783ed81aa202d3085f00b4c0f5402d30b6d00b4c1dec02d303cb00b4c0f3c02d3041100b4c102402d3019f068c402e6191e00b981f1802e60ca600b981f3802e6000a00b981f2802e60cf200b981eb802e607b200b98571802e6075a00b980a2802e60a7200b98432802e60d8a00b980a0802e610da00b9809c802e60cc600b9840c802e6010600b985df802e600f200b98659802e6047a00b985d7802e60eba00b98190802e6063200b983e1802e60172016985a6805a60812016981e7805a60796016985b6805a60d52016982e8805a602ba0169802381ad202b703d700adc0f6402b70c8f00adc0f8c02b703e500adc2b8c02b703ad00adc020c02b70bbf00adc001402b7081900adc19e402b7012100adc090402b703e100adc17a402b70ab100adc2f5c02b7056f00adc03fc02b7015b00b4c0c74008d015b81f08056e07ae015b81ec8056e191e015b81f18056e17b606ae807fc2b8c01ff071b05a84011e191e004781f18011e0482004785718011e06120047850d8011e0aea004780048011e015e093a800cc323c003303e3000cc0f9c003303e5000cc001400330baf000cc2b8c0033075d000cc0f5400330243000cc081c003300190023c086c008f015b0023c165c008f06b90023c16ec008f03c90023c0f2c008f0c6d0023c0f3c008f040f0023c19a4008f0b170023c0f4c008f0047007fc01b401ff0065007fc194c01ff066b007fc1f8401ff0aed007fc03fc02d30b1d00b4c240c15c900ff85d7803fe0d7200ff81e5803fe079e00ff81e9803fe191e00ff81f1803fe07ca00ff8002803fe04f600ff833b803fe07c200ff813e803fe10c600ff8335803fe0ca600ff81f3803fe15c600ff83ae803fe07aa00ff81e8803fe079a00ff8120803fe064200ff8103803fe02d200ff8673803fe0bc600ff83fc803fe063a00ff803d803fe024200ff850d803fe18e600ff824f803fe04ce00ff82ba803fe050200ff807f8061e154603f280b4c323c02d303e300b4c0f9c02d30baf00b4c1ae402d303cb00b4c0f3c02d303d300b4c19ac02d3074100b4c194c02d3085d00b4c1e7c02d3000500b4c09ec02d3035d00b4c0f9402d3032100b4c081c02d30ae300b4c09cc02d3048300b4c2c6402d3036b00b4c053c02d3056700b4c01ec02d3019100b4c1a7c02d3031b00b4c05a404ad015b800c8056e0436015b86478056e07c6015b81f38056e07ca015b80028056e0486015b81908056e15c6015b80278056e02b60187811f8061e150e018786458061e030e01a98410806a60a1a01a98162806a60bba01a98166806a607a601a985df806a6029201a98329806a60cd601a98016806a6059e01a98436806a6120601a98495806a615ce01a9827c806a6090a01a98318806a6058e01a98113806a6184201a98004806a6051201a9818481242030f000500c3c323c030f001900c3c013c030f015b00c3c322c030f023f00c3c086c030f03e300c3c0f9c030f03e500c3c090c030f032100c3c081c030f0ae300c3c0194030f001700c3c061c035303d300d4c14440353070d00d4c0f3c0353063f00d4c1af40353072d00d4c0f2c03530b1d00d4c062c0353092300d4c157c0353042300d4c1a0c0353052500d4c216c0353074100d4c339c0353015300d4c1ad40353048900d4c0c240353020500d4c055c03530c6f00d0c14940343065500d0c06140343002d00d0c14a407e1018b81be8062e0da2018b84958062e06da018b82f88062e08f2018b84308062e03c209ce80c3c323c030f03e300c3c0f94030f001700c3c0064030f006500c3c0014030f004f00c3c056c030f0c8b00c3c2a1c030f023f00c3c0f9c030f024300c3c2b8c030f03d700c3c194c030f066b00c3c1f84030f081900c3c0f64030f03dd00c3c108c030f092300c3c24c4030f06d100c3c240c030f006100c3c061c03170bbf00c5c2a3c0bb5018786478061e07c6018781f38061e000a018786458061e07ae018781ec8061e0846018784988061e150e0187811f8061e00ca018783688061e00c2018783298061e1502018780358061e175e018785718061e0eba018781038061e005a018780138061e030e018b858b8062e05a2018b81508062e18ee018b86108062e044a0cd080c3c0014030f0c8b00c3c0f5c030f03d900c3c108c030f093100c3c323c030f03e300c3c194c030f0a8100c3c2a1c030f023f00c3c086c030f03e700c3c0c84030f0ae300c3c2b9c030f092b00c3c18c4030f04f900c3c1214030f0c2100c3c0fdc030f022700c3c0a2c030f000900c3c0c240921004f810d8013e07c6004f81f38013e175e004f85718013e0eba004f81ea8013e042a004f80278061e10260187840a8061e101a018783b28061e0f16018781668061e0586018781ad8061e07a6018780348061e162a018783178061e06ba018783358061e10ba018785ca8061e06d20187837781a7a02b7001900adc086c02b70c8f00adc0f8c02b703e500adc001402b7032100adc2b8c02b7015b00c3c0f4c030f051100c3c0f3c030f050d00c3c18fc030f035d00c3c0f2c030f006d00c3c0194030f001700c3c0f84030f018700c5c31bc03170a8b00c5c23d40317010b00c5c06240317007b00c5c0c7c0317031b00c5c0c74031705db00c5c1abc031707ad00c540626048201898041806260c3e0189834a815ca030f0c8f00c3c0f8c030f03e500c3c056c030f03d300c3c1434030f001700c3c0064030f006500c3c01b4030f03cf00c3c0f2c030f063f00c3c1444030f035d00c3c1af4030f021b00c3c0c84030f0ae300c3c061c031300d500c4c042c03130cf300c4c14540313036900c4c06240343007b00d0c0c7c0343031d00d0c1ad4034307ad00d0c053c0343089d00d0c16dc0343019100d0c062c0343015d00d0c08e40343020d00d0c21ac034303dd00d0c157c0343023100d0c108c034307e700d0c148c0343067b00d0c0614034306e700d0c16340343050900d0c03bc0343057300d0c18f4098d) (ReplayFast.packedGroup 3 0x6790007c198c001f07e10007c2064001f0bbf0007c0f64001f03dd0007c056c001f05390007c01e4001f08650007c32cc001f06c50007c0504001f01390007c21b4001f09030007c12a4001f023b0007c03cc001f00150007c003c00230011005cc02e4030f016900c3c186c030f07c500c3c21dc030f084d00c3c061c0353040900d4c0aac0353029500d4c0a9c035303cf00d4c2c4403530bfb00d4c05fc1969018785718061e075a018780908061e191e018781f18061e000a018781f28061e10320187824f8061e0466018782508061e07ae018781ec8061e175e018783ae8061e07aa018781208061e040e018781be8061e10a2018783688061e07d2018783f18061e11e2018784158061e0012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x118571800460c22001180c28004610060011806a8004617e2001183d080046156200118119815c2001f0ae30007c0eb4001f01450007c0234001f00830007c0064001f02130007c0f6c001f0c8f0007c0f8c001f03e70007c0f94001f00050007c2ebc001f075d0007c090c001f03210007c081c001f03d70007c194c001f066f0007c19ac001f) (ReplayFast.packedGroup 0 0x4607c20011800280046191e001181f1800460482))))
def a9 : List (Nat × Nat) := [(7,0x1ac0cba0fe072030010004101f00c003a011), (8,0xc685540b804401fc0bb04001f809e04101800b803a011), (12,0x1ac01fc0e406002b808201d), (35,0x1ac0cba14104001c40dc06d028010407c0380180074032011), (39,0xd600fe078030015c04101f80e8062011), (127,0x76a32e87142e00fe07e03c01000710278104060011), (180,0x3579978aaa0fd07803901bc0d4068033c15e08403800e806c01e), (196,0x357071428208003881b809e030010007402200e), (197,0x8003f81fa0f907083141800bb05b827c06c011), (208,0x6ae2aa071411404f01e00c004001d00d005002200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d810c80176063e005d818d801760a1e005d817780176056a005d80cf8017602c60b608008c003c00230a870008c0f84002300050008c322c0023023f0008c006400230c8f0008c0f8c002303e70008c2ebc00230ae30008c1d74002302430008c0f5c002306530008c19ac002307e10008c0f64002303dd0008c108c002309230008c24c4002306d10008c2a04002309030008c004400bb08f5002ec0f2c00bb03cf002ec102400bb037d002ec24ac00bb0501002ec13e400bb085b002ec19fc00bb0a7d002ec06ec00bb0859002ec1b8410dd0011836880046000a001181eb8004607b200118211800461262001186478004607c6001183378004619160011854380046047e001181f38004607ca001181908004615c6001185df800460ab20011804180046183e001183408004600c200118157800460566001180cf82b9a001f00190007c084c001f0c8f0007c0f8c001f03e70007c0f94001f00050007c0904001f0ae30007c0eb4001f00830007c0484001f01450007c003c002303d30008c1444002303cf0008c0f2c00230011002ec14e400bb005d003ac2ffc00eb0075003cc041c00f307f1003cc162400f304a1003cc08cc00f3022f003cc04e400f30683003cc149400f3007900adc02e402b7071f00adc005402b700bb00adc1aa402b7070700adc12a402b7061b00adc1f1402b706d300adc08e402b7023b00adc1bcc02b708b500adc056c02bb015d00c3c03cc0a1d015d857180576075a015d80a280576191e015d81f18057607ca015d8083805760952015d811d805760e0e015d811c805760242015d82c4805760466015d819080576040e015d85d7805760f6a015d836d80576164e015d81be805760da2015d8428805760906015d82038057606ee015d81788057608ee015d80e58101202b703d300adc0f3c02b703cb00adc25cc02b70bb100adc2ed402b7008d00adc323c02b7032100adc296402b708f300adc32f402b7084d02b1404e6002201398647804e607c6013981f2804e615c6013981d6804e602420139803a804e60b1201398119804e60482013983f8804e607a6013981e7804e60796013984b9804e6176201398002804e617fe013985da804e6028a0139829c804e60a2201398046804e60426013981f3804e6048601398190804e6040e0139809c8056e002a015b805d8056e0d52015b830d8056e0f8a015b85578056e0da6015b843b8056e14b6015b84268056e03a2015b828b8056e0aba015b80b98056e06f6015b829b8056e196a015b80ae81d52027303cf009cc0f2c027308f5009cc323c027303e3009cc0f9402730ae3009cc0eb402730121009cc162402730233009cc001402730bff009cc041c027304a1009cc0904027307f1009cc020c02730213009cc0f9c02730baf009cc187c02730695009cc1c9402730495009cc1e8402730b1f009cc07e4027301fd009cc145c0273055d009cc15c402730173009cc0dec02730a9b009cc0c6c02730693009cc00cc02730465009cc0fa40273035f009cc0d8402730365009cc1a9c0273013900adc143c02b7019f00adc2d8402b7019700adc05b402b701e3042c404e615c6013981d6804e60122013981f2804e608ae013982a4804e60e7a013981e4804e60d4a013982ec804e615d601398559804e60406013982458296a00eb0c8f003ac0f8c00eb0005003ac0f9400eb03d3003ac0f3c00eb03cb003ac2ffc00eb0511003ac2b8c00eb03ad003ac051400eb0083003ac084c00eb03e7003ac2db400eb0a89003ac02e400eb0015003ac02f400eb00bb003ac1aa400eb0707003ac12a400eb0239003ac08ec00eb0075009cc03cc0a1d00758571801d6075a007580a2801d609520075811d801d6191e007581f1801d6000a00758546801d61512007581e9801d6079e007581e5801d616da007585e5801d607ca007585ff801d60a2200758190801d60db600758593801d60272007583bc801d600ea0cbc809cc323c027303e3009cc0f9c027303e5009cc001402730baf009cc2b8c02730bcd009cc2f3c027304df055a40176079e005d857180176075a005d804180176191e005d81f18017607ca005d8002801760482005d82bf801760c22005d834a80176030a005d864c80176192e005d821180176016e005d806a8017600ba0804805bc2b8c016f0c8f005bc0f8c016f0241005bc1844016f0971005bc155c016f0bf1005bc1e84016f01fd005bc000c016f0515005bc145c016f03f1005bc0dec09c1005d857180176075a005d804180176191e005d81f1801760482005d81f2801760c22005d84b880176079e005d81e580176028a005d80448017607ce005d819080176016a005d805b801760e0e005d8254801760472005d811d8017600ba01398287804e6033e01398079804e60d5201398587804e61976013985bb8145a01e7019f0079c1e5401e707390079c05e41745005d86478017607c6005d81f28017607ce005d805b80176000a005d86058017615c6005d81d6801760106005d8120801760c22005d84b880176079e005d81e5801760112005d804280176040e005d85d7801760632005d802e803ce198e00f3828a803ce0d5200f3865b803ce153600f385c4803ce0006052c8008c0f4c002303cf0008c0f2c00230c8f0008c144400230ae30008c0eb4002301210008c0234002300830008c021c002303e30008c0f9c0023085f0008c084c002303e50008c0014002303210008c0f84002300110079c2ed401e70bff0079c1d6401e70bb10079c25cc01e70a8b0079c23d401e705250079c1cec01e700790079c296401e700b90079c02f401e70c270079c127c01e706d30079c32f401e702330079c137401e705630079c084401e709b70079c1dac098500b98647802e607c600b98571802e60d2a00b983d0802e61a0a00b982c28146200f30ae3003cc0eb400f30121003cc03e400f30c8f003cc0f8c00f303e7003cc0f9400f30241003cc2f3c00f30573003cc2f6400f300bd003cc02ec00f304a1003cc028412dd) (ReplayFast.packedGroup 3 0x798543801e60022007981e9801e6191e00798288801e600ba00798002801e619160079811f801e607c6007981f2801e6048200798190801e615c6007982af801e6126200798491801e60da200798495801e60a020079803a801e609ee00798231801e613da0079865f801e610b600798041801e614fe007983408143a00eb0c8f003ac0f8c00eb03e5003ac035400eb03cf003ac0f9c00eb0321003ac2b8c00eb00b7003ac020c00eb0439003ac1a0400eb0219003ac0c6c00eb050f003ac145400eb019f003ac058c16c1005d81e78017607c2005d86478017607c6005d81f38017607ca005d8002801760642005d8571801761006005d8292801760d0e005d805b801760106005d803f801760d02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x321002ec2ebc00bb0ae3002ec017400eb00d5003ac052400eb0079003ac108c00eb0523003ac1a0c00eb0525003ac29ec00eb073b003ac02dc00eb0075003fc0a4c00ff0083003fc249400ff0439003fc1a0400ff086d003fc240c00ff031b003fc143c00ff0a5f003fc0adc00ff019f003fc058c00ff09fb003fc1cfc15750079800c801e6001e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11002ec0f4c00bb03cf002ec323c00bb0511002ec001400bb000f002ec322c00bb0a87002ec08fc00bb03e3002ec0f9c00bb0019002ec217c00bb03e5002ec090c00bb) (ReplayFast.packedGroup 0 0xbb))))))
def a10 : List (Nat × Nat) := [(7,0xd600fe072030010004101f00c003a011), (8,0xd6065d07f039018004101f00c003a011), (46,0xd6055407f039018004101f00c003a011), (91,0x2fc15502200bb05782100a004f02080c003a011), (92,0x35718d02200bb028013c082030017007402200e), (121,0x1c507d03d81760b7057827c108036)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19009cc19ac0273073b009cc0f5c027303d9009cc001402730819009cc194c02730011009cc086c0273085f009cc084c02730243009cc0c8402730ae3009cc01ec02730121009cc2c640273013900b9c056c02e7015d00b9c21b402e7090300b9c346402e706a900b9c05a402e703e900b9c31dc02e701e90495405a60cd6016981f3805a607ca016985d7805a615c6016983ae805a607aa01698415805a60f52016982ba805a6086a08b880aec313c14b5015b85718056e0e360b3e809cc0484027300f9009cc01740273000f009cc01fc0273006f009cc01a4027303d7009cc0f6402730c8f009cc0f8c0273066b009cc194c02730011009cc086c027303e7009cc00640273085f009cc0f9402730005009cc2ebc02730ae3009cc1d74027303d5009cc0f44027303cd009cc090c0273053d009cc2fbc027300ff009cc30140273085d009cc240c1a31005d80078017600fe005d80378017600d2005d81eb8017607b2005d86478017607c6005d8335801760022005d8637801760436005d800c8017607ce005d800280176175e005d8571801760eba005d81ea801760642005d85b68017600ba0139803d804e604320139818f804e6107e013985b081df200bb03e3002ec0f9c00bb0653002ec1dec00bb085d002ec2f2c00bb06f9002ec0f5c00bb03d9002ec19ac00bb03e5002ec0f5400bb03d1002ec0f3400bb0243002ec021c00bb0085002ec03e400bb012f002ec04ec00bb005d009cc301402730903009cc2fec02730169009cc1d34027303df009cc0c241a29007f81eb801fe07b2007f8647801fe07c6007f8335801fe0022007f8637801fe10a6007f8007801fe0436007f800c801fe07ce007f8002801fe0642007f8571801fe07c2007f8545801fe11ea007f81e5801fe012a007f803d801fe00fe01398041833a2012b03cb004ac2ebc012b0ae3004ac1d74012b03d5004ac0864012b0319004ac0c7c012b083f004ac1044012b0b6101f6401fe191e007f81f1801fe07ca007f81eb801fe07b2007f833c801fe07c2007f82b7801fe0a7a007f8002801fe1032007f8335801fe0ca6007f81f3801fe175e007f8571801fe0eba007f81ea801fe07a2007f81e6801fe0482007f8190801fe00f6007f8043801fe010a007f807c801fe0242007f8602801fe1562007f8250801fe19ce007f8513801fe0612007f8262801fe0aea007f8004801fe015e04908008c003c0023021b0008c323c002303e30008c0f9c002300190008c217c002303e50008c001400230baf0008c2b8c0023075d0008c004400ff0511003fc102400ff066b003fc206400ff0701003fc2efc00ff03cf003fc1cec00ff0cf3003fc0c4400ff003f003fc145400ff073f003fc137400ff0517003fc0844098500118007800460436001186478004607c6001181f38004600320011842f8004607ca001180028004604860011812080046064200118571800460022007f8034801fe00de007f803f8025607a6009581e7802560a1e009581e5802560d52009580a680256012a013981a4804e609ee01398231804e619260139865f804e619e601398041804e6007e0139828a804e600f60139826e804e618ea01398188804e60422013982618145a012b03cb004ac323c012b03e3004ac0f9c012b085f004ac0f94012b0321004ac2b8c012b0075004ac0334012b00d1004ac197c012b0c0b004ac3264012b086d004ac2fec012b06b5004ac0c74012b007b004ac021c012b0ceb004ac145c012b0173004ac2e54012b0881004ac05ac0d3d007f8007801fe0022007f8037801fe00d2007f810d801fe191e007f81f1801fe07ce007f800c801fe10be007f81f2801fe000a007f85d7801fe15c6007f83ae801fe07aa007f8335801fe1032007f8380801fe177e007f8679801fe00ea007f810c801fe0622007f8189801fe063e007f8077801fe0822007f802e801fe00fe009581f4802560d4e009585b08025606fa0095841f802561136009580b5802560d520095834f82d8a00ff035d003fc046400ff00ef003fc323c00ff03e3003fc0f9c00ff0019003fc19ac00ff073b003fc194c00ff000f003fc086c00ff085f003fc084c00ff03e5003fc001400ff0baf003fc2b8c00ff075d003fc0f5400ff0243003fc14f400ff00ff003fc301400ff037d003fc21b400ff0903003fc32c400ff0d19003fc22e40d51005d83f08017607ba005d8335801760ca6005d81f38017607ca005d8121801760df2005d83be80176180a005d83538017603d2005d8436801761206005d8495831da0023000f0008c086c00230c8f0008c0f8c002303e70008c00640023085f0008c084c002303e50008c090400230ae30008c004400bb03d3002ec0f3c00bb005d003fc035400ff0cf3003fc145400ff0075003fc13dc00ff0463003fc195c00ff0cbf003fc046400ff0525003cc0f8400f3056f003cc127c00f30b53003cc08cc0ab900758679801d60a2a00758647801d607c6007581f3801d607ca00758190801d615c60075839d801d6016e0075839f801d609ba00758041801d6007e0075828b801d604220075803d801d6000e00758188812ca00bb03e1002ec323c00bb03e3002ec0f9c00bb03e5002ec001400bb0321002ec2b8c00bb0803002ec149400bb0687002ec1cec00bb00b7002ec33cc00bb0083002ec00fc00bb02b5002ec01ec00bb073f002ec137400bb0311002ec0afc00bb0211026140046001e0011810d80046191e001181f1800460fc2001183808004607ba0011818c80252001f0c8f0007c0f8c001f03e70007c0f94001f00050007c090c001f03210007c081c001f0ae30007c003c0023023f0008c2a1c00230c8b0008c0f8400230011002ec0f4c00bb0511002ec0f3c00bb03cb002ec017400eb0c6f003ac2a2c00eb0759003ac23d400eb0923003ac052c00eb0525003ac1b4400eb06ad003ac140400eb086d003ac240c00eb092b003ac22bc00eb0c77003ac27ec00eb050f003ac1ca400eb0681003ac145400eb0cbd003ac020c1871) (ReplayFast.packedGroup 3 0x1398090804e616320139824f804e617c20139835a804e60612013983af804e60aea01398004804e6015e0490802ec003c00bb007f002ec01bc00bb0069002ec0f5c00bb03d9002ec323c00bb03e3002ec19ac00bb0653002ec004400bb021b002ec006400bb03e7002ec2ebc00bb0ae3002ec1d7400bb03d5002ec017402730219009cc0c7c0273013900b9c0fa402e706a700b9c2d8402e7037d00b9c20fc02e7089b00b9c05ac02e706a900b9c1a7c16c50139818e804e60432013981ae804e607a2013981e6804e611ea013985f7804e6144e0139841f804e6116a013980aa8064200bb007f002ec323c00bb03e3002ec0f9400bb005d009cc041c0273000f009cc01bc02730069009cc0f9c0273))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41100b9c0f2c02e706a900b9c217402e708b500b9c04e402e7007b00b9c0c7402e70aad00b9c1ad402e7073f00b9c137402e7015500b9c145c02e7021100b9c11cc02e7000700b9c08140f5d01398647804e607c6013981f2804e6000a013981eb804e607b2013985b6804e6020e0139840c804e607ce01398120804e6064201398571804e6010e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x66b002ec1cec00bb0653002ec004400bb000f002ec086c00bb085f002ec2ebc00bb0ae3002ec1d7400bb03d5002ec0c8400bb007f002ec01a400bb006f002ec017402e7) (ReplayFast.packedGroup 0 0xbb0c8f002ec0f8c00bb03e7002ec006400bb))))))
def a11 : List (Nat × Nat) := [(7,0x6b007f039018004101f00c003a011), (8,0xd6055407f039018008002080c003a011), (46,0x1ac0cba0fe072030017608002080c003a011), (58,0xbf0554077030017c0bb057821010005002080c003a011), (60,0x6af31a05c01fc0cc06402ec15208003f01c40c8050027811406002e), (74,0x7692e887141fc0e406782f81760af04201f8082039), (156,0x1ac0cba5d02aa85041fc0c005f02000fe041018007803a011), (173,0x1dacd6065d0e285c01fc0fc07802000e206e0278104060011), (174,0x6af2aa87142e00e4070030017c08e04202000e206002080e006002e), (180,0x6b032e974438a170072030017c08e04001e40e206e028010406002e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe181bb8038602aa00e1823980386040a00e180ac8038602ae00e1834f8038610f200e180d08038608d600e181008038608e200e184ac8038602e20620803fc323c00ff03e3003fc1c7c00ff037d003fc08fc00ff0005003fc090400ff0321003fc2b8c00ff0923003fc249400ff055f003fc339c00ff06b5003fc0c2400ff04bb003fc1bac00ff080b003fc124c00ff03fb003fc08141a0d002381e58008e000a002386458008e06fa002385438008e07c20023829e8008e047e002386478008e07c6002381f38008e07ca002381218008e0482002381908008e040e002385d78008e15c6002382118008e1006002382af8008e12620023806a8008e1246002380e88008e1256002386118008e016e002383688008e09f20023835a8008e005a002380138008e0a02002381848008e138a0023825d8008e0dd6002384058008e0922002382828008e0a06002381138008e0046007f842d801fe139e007f84a9801fe1422007f81c5829e200bb0c8b002ec08fc00bb03e7002ec2ebc00bb03d7002ec194c00bb07e1002ec0f6400bb03dd002ec108c00bb0923002ec24c400bb06d1002ec21b400bb092b002ec140400bb04f9002ec216c00bb067f002ec29f400bb0729002ec216400bb048f023e40046001e0011800c800460426001186478004607c6001181f280046000a0011812180046064200118571800460022005d802e801fe07a6007f8288801fe079e007f81e5801fe176a007f85ff801fe16e2007f85d8801fe12e6007f8432801fe00fe00e182928038609ee00e182318038606a600e181a880386151200e1847a8038613f200e1856b8038600d200e1828780386014200e181f480386063e00e1803d80386010e00e1804680386024200e180d4816220143035d0050c1a9c0143036d0384401fe00ba007f81e9801fe079e007f81e5801fe191e007f8288801fe0022007f8007801fe0436007f81f1801fe07ce007f800c801fe10be007f8109801fe0e76007f809c801fe0a1e007f81ae801fe00fe00a18037802860d5200a1805080386043200e1818d80386063a00e1828a803860d6a00e1843880386029e01908050c0174014303d30050c0f3c014303cb0050c003c014300190050c086c014300110050c323c014305110050c084c014301390050c01fc0143006f0050c1aa40143050f0050c0f8c014303e70050c1cec014309730050c2ec401430b710050c0014014303e50050c2ffc01430bb50050c31bc014308530050c0c84014302070050c2ebc01430ae30050c01ec014300870050c020c0143008d0050c0484014300e10050c041c014305890050c1284014302330050c06a4014301870050c1a0c014300b90050c22340143085d0050c02ec014300a10081c040c02d7048300b5c28c402d7037700b5c159c02d70b6100b5c05ac0d3d010386478040e07c6010381f38040e0d060103842e8040e07ca010380838040e10be010380028040e0486010381208040e15c6010384818040e17f60103868c8040e0d6a0103838d8040e07d6010383af8040e0206057280c3c143c030f035d00c3c0f3c030f03cb00c3c0f8c030f08f500c3c061c035f03e900d7c1a9c035f05f100d7c1cb410b501a98119806a6064201a98571806a618fa01a983d4806a60ae201a984db806a6109a041a80c3c1284030f022f00c3c0d74030f021300c3c0f9c030f03e500c3c090c030f024100c3c0e1c030f038500c3c06cc030f01b100c3c0e24030f017300c3c1a9c030f036d00c3c2d84030f016d04b3405ce07d201738529805ce11ae05708070c0c8401c30ae30070c01ec01c300f90070c021401c300830070c021c01c3050f0070c0d7401c30c8f0070c0f8c01c300050070c0f9401c303cf0070c0f2c01c30bff0070c31bc01c302130070c0f9c01c30b6d0070c2a3401c300b90070c02ec01c300e100b9c1df402e706a700b9c17c402e7072d042d40386191e00e181f18038607ce00e185468038610ba00e185e58038610be00e185d78038615c600e183ae8038607aa00e181e880386079a00e1812180386017a00e183bc80386120600e185fd803861a3200e183a68038607be00e1818480386153200e182ff815ca017b0c8f005ec0f8c017b0ae3005ec0e94017b079d005ec03840ae5007f8287801fe191e007f81f1801fe07ce007f839d801fe18de007f8429801fe10be007f8190801fe15c6007f803f802f600f600bd810c802f6063e00bd818d802f607da00bd82ed802f610e20b60803fc0f3c00ff03cb003fc0f8400ff08f5003fc323c00ff03e3003fc1d6400ff0005003fc2a2c00ff050f003fc0f9400ff0bff003fc2ed400ff0c6f003fc0f9c00ff085f003fc084c00ff0243003fc2b8c00ff0083003fc048400ff00b9003fc02f400ff0c27003fc02ec00ff04a1003fc01fc02e7085d00b9c028402e70c0900b9c1ab402e70903068c404e6079e013981e5804e6176201398647804e607c601398002804e607ca013985ff804e6176a01398637804e610a60139810d804e607ce01398190804e6040e01398571804e608ae01398034804e606320139835f804e607c201398545804e600f6013983ac804e611ea01398041804e602420139805c804e6017a0139805d804e6094201398117804e600fe013981f6804e6014201398356804e619ce01398357804e618f6013981ba804e61812013980f4804e6125605268050c03e4014302410050c18640143096f0050c02840ae5007f8342801fe0466007f83b7801fe0f520570802ec004400bb000f002ec086c00bb0c8f002ec0f8c00bb03e7002ec006400bb085f002ec2ebc00bb0ae3002ec1d7400bb0321002ec0f5c00bb0653002ec19ac00bb03d9002ec1cec00bb005d003fc102400ff03cf003fc0f2c00ff08f5003fc0f8400ff0069003fc01bc00ff050f003fc1aa400ff0139003fc217400ff088d003fc01ec00ff031b003fc0c7400ff0515003fc1ad400ff073f003fc137400ff0155003fc145c00ff0211003fc11cc00ff0007003fc08140f5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f835f801fe1246007f8611801fe0796007f8368801fe0d6a007f8280801fe0612007f84e2801fe10b6007f825d801fe101605028011c323c004703e30011c115c0047000f0011c0044004700710011c001400470c8b0011c08fc0047021b0011c0f9c004700190011c217c004703e50011c090c004703210011c081c00470baf0011c2b8c0047073b0011c224c0047005d0011c0f4c004703cf0011c1afc004703cb0011c008c00ff0523003fc195400ff0683003fc1a1c00ff0b55003fc217400ff00b7003fc00b400ff0027003fc01fc01c306d10070c0384020704830081c1ad40207092b0081c240c020703090081c1214020704bb0081c089c020704b9021e403860caa00e182ac803860486) (ReplayFast.packedGroup 2 0x2380088008e150e002381f08008e0a7a002380078008e00e2002380028008e19160023811f8008e191e002381f18008e07ce002381f28008e0486002381208008e0642002385718008e08ae00238011801fe0a4a007f827b801fe08c6007f84f6801fe0cd6007f8211801fe197e007f81e9801fe0abe007f8498801fe005a007f8013801fe079e))))
def a12 : List (Nat × Nat) := [(8,0x6b007f039018008002080c003a011), (17,0x1ac0aa80fe072030017604101b80c003a011), (46,0x358197438a0fe07803901800bb0588204082011), (80,0x7f03e41800bb05b8290128011), (94,0xd5c16004001e40c205e028010403a011), (185,0xed66b035798d02e00f807603301900bb04001c40dc050027810406002e), (195,0x3581abcc685550b803f81d80e406002f81760af04f821010007803881b80a004101d00d8060011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b0008c179c0023052f0008c151c002305d50008c28fc002304a90008c04ac002307dd0008c04dc102d000f800c8003e191e000f81f18003e07ce000f81f28003e000a000f81218003e040e000f85d78003e001e0011810a8004600ae0011802d8004600a6001180128004600220061845d80186047e006185438018619160061861780186101e0061815a80186115a00618234801860bbe0061855f801860d1a0b248029c001400a7000f0029c016c00a706f90029c015c00a700530030c085400c300190030c323c00c303e30030c0f9c00c303e50030c2ebc00c30ae30030c1d7400c302430030c0c8400c305110030c102400c302db0030c0b5c00c302bd0030c0ac400c302850030c0f5c00c306790030c198c00c303cf0030c219400c30c070030c0f6400c3052f0030c0f2c00c306c50030c086c00c308030030c2db400c300230030c0b6400c30b270030c0c7c00c3050f0030c069400c30bf90030c3394053d002385d78008e14ee06a68008c003c0023005b0008c015c002300530008c085400230c8f0008c0f8c002303e70008c00640023085f0008c084c002300050008c2ebc00230ae30008c1d74002303d50008c0f44002302430008c0c84002300250008c1cec002300230008c0ee400230acd0008c2a2c002301650008c059c002307390008c2164002300110030c0f4c00c30ae90030c158c00c303cf0030c161400c304190030c08cc00c303cb0030c1d9c00c306bb0030c021c00c3013b0030c183400c300090030c1efc14b9001186478004607c6001181f280046000a001181f380046001e0011810a800460032001180128004611760011802d800460046001183bd80046002a001184448004604360011842f8004607ae001180088018607b2006186668018607960b6c8012c0854004b02430012c2ebc004b03530012c0d3c004b066b0012c1d84004b03d30012c0f3c0ecd002384ae8008e001e0023802d8008e00ae002380298008e042a002386478008e07c6002381f38008e00320023842f8008e0426002380028008e0486002381208008e0642002381038008e175e002385718008e0e76002384448008e1176002381dc8008e0436002380cf8008e02fa002381068008e0046002581e980096079e002582c2800960ae200258287800960796002583b3800960ffe0025818c800960d4a002583548009606f6002581ad8009602ca002580b38009600fa002581e4800960ec20025839c8009610b200258043800960122002581ab8009603f6002581cd80096032a0025810b8009600c60025856480096004a0061837a8018601360061827680186127e06048011c00640047000f0011c085400470c8f0011c0f8c004703e70011c22240047019f0011c086c0047085f0011c1cec004703b90011c22ec0047005b0011c015c004700530011c0f94004700050011c2b8c004703d70011c19bc004707e10011c0f64004705590011c0f74004708030011c17a4004700110011c0ab4004702bb0011c059c004704d50011c04d4004705df0011c08cc004708850011c0b4c004703df0011c00240f650011800280046001e0011802d800460df2001186478004607c6001181f2800460cc6001181eb8004607b2001183f08004607ba001182f4800460a5e00118635800460cf200118211800460a8e0011829f800461006001183378004600ae0011802980046042a001181908004617520011859380046052e0011814c80046188606a68007c323c001f03e30007c0f9c001f03e50007c0014001f0baf0007c2b8c001f075d0007c090c001f02070007c003c002300110011c08fc00470a870011c322c004703e10011c008c00c305110030c102400c302db0030c0f5c00c306530030c19ac00c303cf0030c052c00c301490030c0f6400c303cb0030c0b5400c302dd0030c23d400c3086d0030c240c00c306d10030c2efc00c3002d0030c009c00c300c50030c01c400c302d10030c018400ff0c77003fc089400ff01cf0668401c6191e007181f1801c60a2200718337801c607ca007181eb801c607b200718543801c607c2007185d7801c615c6007183ae801c60812007181e7801c607960071847a801c60ab20071833c801c6000a0071816d801c60ade0071840c801c60a7a00718038801fe0482007f8190801fe08ae007f83c8801fe1842007f8147801fe0612007f825d801fe0dd6007f8405801fe087a007f827f801fe102e007f817e801fe0f2e007f84e18030a004700110011c2a1c004703e10011c001400470c8b0011c08fc0047000f0011c086c00470c8f0011c0f8c004703e70011c00640047085f0011c2ebc00470023003fc31bc00ff0a8b003fc1d6400ff0923003fc052c00ff06d1003fc1ab400ff0501003fc21b400ff08a7003fc22bc00ff09f9003fc118c00ff0729003fc29f400ff073b003fc224c00ff047d003fc123c10b1002380088008e000a002386478008e07c6002381218008e0046007f803f803860a4a00e181a98038606a200e1833580386084600e181e9803860abe00e182878038601420922803fc008c00ff0005003fc004400ff0c8b003fc0df400ff000f003fc01c400ff0a87003fc08fc00ff021b003fc323c00ff03e3003fc0f9c00ff0019003fc217c00ff03e5003fc0c8400ff0ae3003fc1cec00ff0893003fc017400ff03d3003fc0f3c00ff050f003fc0f2c00ff035d003fc01fc01c304230070c1a1c01c300b70070c00b401c300e10081c2afc0207036d0081c2d840207089b0081c05b4020701970081c078c10b100e181f1803860d0600e1832a803860e7600e181be8038610be00e1812180386120600e18436803861a3200e186778038614be00e1828c8038613f600e1800480386039a00e1855c80386090a00e1839c80386044e00e180bc803860cca00e1810282d8a00ff03e7003fc1cec00ff0c8b003fc08fc00ff085f003fc157c00ff0931003fc248c00ff092b003fc1b4400ff036d003fc2d8400ff0a7f003fc140400ff0871003fc193410b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6181f2801860cf2006181eb8018607b200618312801860642006185718018606320061803d80186028a00618090801860cc6006185a0801860a5e0b26802bc0f2c00af03cf002bc0f4c00af0c8f002bc0f8c00af03e5002bc19dc00af04a1002bc0f5c00af03d9002bc2ebc00af0ae3002bc1d7400af0409002bc0f5400af0321002bc1f9400af0053002bc15d400af0bdd002bc132c0af1005381e58014e079e005381e98014e07ae005381ec8014e08460053821a8014e0e560053838c815e2002303210008c2b8c002303190008c01ec002301450008c2ebc002306b90008c0f2c002303cf0008c0f4c002303d70008c0f64002304230008c323c002303e30008c0f94002300050008c1be40023) (ReplayFast.packedGroup 2 0x31c0c8400c70baf0031c1ae400c703cb0031c0f3c00c703d30031c323c00c703e30031c0f9400c706770031c174400c70ae30031c1d7400c703d50031c0f4400c703cd0031c090400c702070031c178c00c707f90031c1d7c00c705750031c02c400c700af049d4018607c2006186478018607c6))))
def a13 : List (Nat × Nat) := [(7,0x1ac01fc0e4060010403a011), (8,0x7f0300100070032015008203e01b80c003a010), (17,0x31a03f81f20e40600104062011), (18,0x1ac038a0bb0578214082031), (41,0xe806362e885c01d80bb04001c40dc069027813406002e), (43,0xed46b02e885c01d80c004001c40dc04101f00c005c01d), (48,0x76b35819741fc0f806002000e204101f00dc06001d), (49,0x6b0060026010007f03881b808203e01c00c003a010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e5002bc0f4c00af0679002bc0f5c00af03d9002bc189400af0677002bc0f8400af03e7002bc19ac00af073b002bc194c00af085f002bc0f6c00af0243002bc0eb400af0141002bc048400af0903002bc05a400af03e9002bc0db400af0b61002bc21c400af083f002bc2dac00af0b5d00314014e191e005381f18014e07ca005385d78014e0d72005381e58014e079e005381e98014e0cf2005381eb8014e07b2005383128014e0cee005381f08014e15c6005383ae8014e0812005381ea8014e06420053818c8014e00d20053820c8014e00c6005380a08014e0ba2005380308014e0242005380a28014e06ee005380e78014e0466005382508014e0a72005383da8014e045e005384328014e0a4e005385908014e07be005382bc8014e0c76005383058205a00230c8f0008c2ebc00230ae30008c0f8c0023075d0008c003c002306b90008c0f2c002303cf0008c1024002300190008c0f54002303d10008c0f34002300110029c115400a7019f0029c0d7400a700570029c014c00cf006f0033c179400cf0067003fc086400ff031d003fc20fc00ff05e3003fc053c0321006785d78019e191e006781f18019e000a0067800c8019e15c6006783ae8019e001e0067835c8019e0796006781e78019e0812006781e98019e0ca6006783358019e00220067822a8019e07aa006781e88019e079a0067802b8019e00a6006780378019e0bca006780388019e07ce0067842e8019e07ca0067833c8019e07ae006781ec8019e00ce007f8312801fe033e007f839d801fe10be007f8109801fe0486007f8190801fe00f6007f8090801fe1632007f85a1801fe189e007f84818346200a70c8f0029c0f8c00a703e50029c2ebc00a7000f0029c1ae400a703cb0029c0f3c00a703d30029c19e400a703d70029c0f6400a700670029c189400a706770029c2b8c00a7075d0029c102400a700190029c004400a704550029c067c00a7066b0029c165c00a703c90029c31b400a708530029c084c00a703e70029c0f5400a703210029c0f8400a700950029c1f9400a7007b0029c048400a704a10029c127c00a702330029c014c00ff0575003fc2f7400ff05bd02bc4019e00ae006785d78019e001e006780088019e08aa0067835c8019e0796006781e78019e07a6006781eb8019e07b2006786478019e07c6006783318019e0cd6006783298019e15c6006783ae8019e08120067800c8019e07ca006780028019e07aa006781e88019e079a006781908019e0df20067813d8019e0a5e006780378019e0bca006780388019e04ee0067818f8019e00ce007a8038c0f9c00e3085d0038c067c00e308890038c1cec00e3085f0038c0db400e305f10038c2d8400e3085b0038c21c400e301590038c2e5408f90067809d8019e025e0067807c8019e010a006780438019e191e006781f18019e07ce006785d78019e0d72006781e58019e079e006781e98019e0ca60067842e8019e0df2006785718019e0eba006782048019e08aa006780cf8019e07ae006781ec8019e0cd60067842f8019e07aa006781e88019e079a006781218019e0642006781038019e00ce00718525801c604e200718481801c617f60071868c801c60bc6007183fc801c61a2a02788033c04ec00cf012f0033c021400cf00870033c323c00cf03e30033c0f9c00cf0baf0033c1ae400cf03cb0033c0f3c00cf03d30033c194c00cf085d0033c2b8c00cf075d0033c102400cf04550033c067c00cf066b0033c217c00cf03e50033c0f5400cf03d10033c0f3400cf03210033c081c00cf02210033c206c00cf0d190033c2fec00cf02790033c178c00cf07f9068a4015e191e005785d78015e15c6005781f18015e0eba005780078015e0d72005781e58015e079e005782048015e0032005780088015e08aa005780cf8015e07ce005781e98015e0cd60057839d8015e07ae005781ec8015e0cc60057833c8015e0ca60057842f8015e0426005781ed8015e07ca005780028015e07aa005781218015e075a005780908015e00ce0057833b8015e0c4a0057824f8015e02d2005781198015e00ae007181f0801c618a2007181f4801c61206007181b6801c616c200718438801c6107e007185b5801c616ba00628033c2b8c00cf03ad0033c051400cf0c8f0033c2ebc00cf03e30033c1d7400cf000f0033c1ae400cf03cb0033c0f3c00cf04090033c004400cf04550033c0d7400cf00190033c067c00cf03d50033c0f4400cf03cd0033c257400cf06a30033c0f4c00cf03d70033c0f6400cf04230033c198c00cf06790033c19ac00cf06530033c0f9c00cf085f0033c0f9400cf00050033c090c00cf02410033c1be400cf027b0033c179c00cf0c4b0033c14bc00cf05470033c21b400cf09030033c12a400cf0b290033c346400cf023b0033c0df400cf05e50033c237c00cf0205062640046191e001181f18004607ce0011800c80046175e00118007800460d72001181e580046079e001181e9800460cd60011839d8004607ae001181ec800460cf2001183298004615c6001183ae800460812001181098004607ca001180028004607aa001181e880046079a00118120800460642001181038004606320011803d80046010a001180908004600220067810d8019e00d200678033801c607c20071813d801c60bca007183f2801c60ade0071833b801c609420071858c801c6156200718627801c6046600718673801c600a6007182f1801c60ff200718262815d2002303210008c2b8c002303190008c01ec002301450008c04840023095d0008c15b400230baf0008c1ae4002303cb0008c0f3c002303d30008c0f5c002303d90008c323c002303e30008c198c002306790008c1d74002304090008c0f94002300050008c0f54002300110038c19dc00e306250038c128400e305d10038c08bc00e302330038c015c00e303e10038c314400e305390038c219400e300610038c018c00e303770038c073c00e305270038c2c8400e303df0038c15e400e3063b0038c14bc0ee1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3e30008c0f9c002300190008c2ebc0023000f0008c1ae4002303cb0008c0f3c002303d30008c19ac0023073b0008c0f5c002303d90008c198c0023066f0008c2b8c0023075d0008c10240023085f0008c084c002303e50008c0014002303d50008c0f44002303cd0008c0904002303210008c004400a702150029c331400a708890029c0ee400a705e50029c086c00a7019f0029c05f400a7083f0029c25dc00a706c90029c01f400a704550029c024400a700b30029c060400a70bb90029c2b3400a707d70029c015400a700590029c204400a706770029c1a8c00a705770029c177c00a7035b0029c194400a70af30029c08cc00a7024f0029c07f400a700dd0029c028c0959001186478004607c6001181f3800460032001185d780046001e0011835c800460796001181e78004607a600118335800460e76001181eb8004607b20011833c800460ca600118571800460eba00118204800460426001181f280046000a001181ea8004607a2001181e6800460642001180088014e12b6005385dc8014e07c20053833b8014e0c4a005380298015e08aa005780cf8015e00ae00618037801860bca006180388018607d20061818f8018602d200618090801ea00af0c8f002bc2ebc00af0ae3002bc0f8c00af075d002bc003c00af06b9002bc0f2c00af03cf002bc102400af0019002bc084c00af0011002bc256c00af0005002bc0f5400af03d1002bc0f3400af0bb9002bc014c00af0455002bc067c00af) (ReplayFast.packedGroup 0 0x8c323c0023))))
def a14 : List (Nat × Nat) := [(8,0x1ac01fc0e4060020008201d), (56,0x1c507c83c01c80d406002ec16e0af04f8240108036)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d50051c01d40147006102084019e00c6006780078019e088e0067829e8019e07c20067802a8019e00da006780378019e04360067800c8019e000a006782d78019e191e006781f18019e07ca0067806a8019e00b6006780838019e175e006785428019e0b4a006782d18019e07ce006785718019e0eba006781ea8019e07a2006781e68019e0482006780418019e0242006783f88019e093e006781198019e00ce00a381e58028e082200a381ae8028e00fa00a3839e8028e079200a383508028e00fe00a381f48028e0d4e00a382f88028e00c200a383968028e13da085a803fc127c00ff0233003fc230c00ff07a902bc401f6191e007d81f1801f607ca007d85d7801f615c6007d83ae801f607aa007d81e8801f60482007d8679801f60c22007d83d0815da00cf00830033c323c00cf03e30033c0f9c00cf085f0033c16bc00cf03e50033c035400cf005b0033c2ebc00cf0ae30033c1d7400cf03d50033c090400cf08f90033c1aa400cf0cf50033c15fc00cf06110033c155c00cf00750033c1a5400cf00030033c104400cf0c870033c318c00cf00710033c1ad400cf0ce705284018e001e006382238018e0a7a006381f08018e00aa006380368018e04360063800c8018e000a006382d78018e191e006381f18018e07ca0063806a8018e00b6006380838018e175e006385428018e15c6006383ae8018e07aa006381908018e0c5e006382078018e06ba006381e58018e11f2006386798018e0a2a0063802c8018e00f60063818f8018e063a006381f48018e0d6a006383538018e0da2006383218018e0f5a006381be8018e10b2006382fa8018e03c6006384e681ce200b300d5002cc016c00b30c8f002cc0f8c00b30241002cc2b8c00b30083002cc048400b30cf5002cc184400b30557002cc127c00b307a1002cc150c00b30003002cc08cc00b30517002cc0fc400b3035b002cc05dc10850055800780156003200558002801560b5e005586478015607c6005581f28015601aa0055802d80156088e0055829e8015607c20055808380156175e00558542801560b4e005581f38015615c6005583ae8015607aa005581e88015604820055819080156075a00558041801560242005583f880156093e005582508015604660055802a8016606220059818f801660636005981f4801660d4e0059802b8016600220059802c8018e11f2006381e58018e0aee006382088018e1012006382138018e163e0060802cc323c00b303e3002cc0f9c00b303e5002cc2ebc00b30ae3002cc1d7400b303d5002cc33d400b300b7002cc01840821005785718015e075a005780478015e002e005782e78015e10520057819e8015e068205aa802ac001400ab000f002ac16bc00ab0c8f002ac0f8c00ab03e5002ac035400ab005b002ac2ebc00ab0447002ac14f400ab03e1002ac2a1400ab0107002ac2b8c00ab03ad002ac048400ab049f002ac08cc00ab04a1002ac090400ab07f1002ac051400ab013b002ac021c00ab0019002ac0f9c00ab075d002ac0f5400ab0243002ac0c8400ab0055002bc004400af0057002cc23e400b303cb002cc104400b3019f002cc0d7400b30d2b002cc0f7c00b3037d002cc016400c703e90031c1b4400c7036d0031c018400c704f70031c118c00c709ed04654018606da006181be8018606ba006180cf8018607c6006185b0801861136006180b680186032e006180f18216200b30c8f002cc0f8c00b303e5002cc035400b3005b002cc2b8c00b303ad002cc048400b3049f002cc08cc00b30241002cc1fc400b30baf002cc1d7400b303d5002cc0f4400b30321002cc185c00b308c302bb4015e191e005781f18015e07ce005780078015e175e005782238015e0a7a005781f08015e150a005780028015e0b5e005781f28015e020e0057802d8015e01aa005785718015e075a005780908015e093e005781198015e0642005781208015e0fe2005782508015e00aa005780088015e10be005780a28015e011e005780448015e01060057800c8015e0eba005781ea8015e0486005785e88015e19e60057867a8015e0afe005783088015e016e005782c88015e0f42005782a18015e1362005782088015e0af2005786438015e033e005786618015e1982005784368015e12060d18802ac2b8c00ab0017002ac174c00ab05cf002ac0d0400ab033d02d540066000a001982d780066191e001981f18006607ca0019806a8006600b600198223800660a7a001981f080066020e001985d780066150a001981208006606420019857180066063200198034800660832001982e8800660242001980a28006604660019819b8006609420019811780066003200558353801560da2005581be8015600a600558367801560b22005580f48015610a2005584958015604760055841380156047203c28029c2ebc00a70a850029c25340eb5001985d780066088e0019829e8006607c2001985428006615c6001981908006608320019809780066063200198002800660b5e001986478006607c6001981f280066020e0019812080066164e001981f480066129a00198094813ea00230baf0008c2b8c00230c8f0008c0f8c0023075d0008c0f5400230011000cc103c003303cb047c400460106001186478004607c6001181f280046175e00118571800460eba001181ea800460482001186798004619ea0011808a800460c22001182ab80046081e001183d0800460a86001180fe8004600060011828b800460a2a001181f88004606f6001181ad8004602ee04648007c323c001f03e30007c0f9c001f00050007c2ebc001f0ae30007c1d74001f02430007c0064001f000f0008c165c002306b90008c0f24002303cb0008c31b4002303cf0008c0f4c002304090008c0f5c002306530008c19ac002303d90008c108c002300110029c08fc00a708990029c248c00a709310029c0df400a7039f0029c24ac00a7086d0029c240c00a705010029c13e400a7085b0029c19fc00a701bb0029c29f400a7086f0029c1b8410b1) (ReplayFast.packedGroup 3 0x4110058c2d840163035d0058c13dc016304630058c27b4119500a380078028e088e00a3829e8028e064200a385718028e175e00a381f08028e150a00a380028028e0b5e00a3802d8028e00ce00a3803d8028e063e00a381f48028e0d4e00a381be8028e0da200a3818e8028e043200a386478028e07c600a381f38028e00c600a3842f8028e00aa00a380378028e043600a3800c8028e07ca00a3806a8028e0eba00a381ea8028e048600a3847c8028e0d5200a3835a8028e029a00a38051802c613da00b181a9802c606a200b182b4802c610ba00b185b4802c6014200b180aa802c6155a00b18239802c6032604dc8051c323c014703e30051c0f9c0147085f0051c2ebc01470ae30051c1d740147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf002ac006400ab0005002ac16bc00ab005b002ac2ebc00ab0447002ac14f400ab03e1002ac2a1400ab0c8f002ac0f8c00ab03e7002ac2b8c00ab075d002ac0f5400ab0243002ac0c8400ab00550031c086c00c700630033c019c0147007b0051c08640147031f0051c0fa4014706a70051c1b440147037d0051c028c016303cb0058c20fc0163) (ReplayFast.packedGroup 0 0xab))))
def a15 : List (Nat × Nat) := [(7,0xd600fe072030008201d), (8,0x35899742820ec06002ec15c080037014008203e01800b803a011), (12,0x35883f81800bb02080dc03a011), (41,0x1ac418007f03701900a804f02080f006e030), (42,0x32e83f81c80c005d810403a011), (43,0x6b106002000dc06d034819009e04101f00c005e011), (44,0x1974bf05540a082f81760b205482000e206e027810403a011), (48,0xfd07c839019e0bb05b82bc10803a), (62,0x5d12aa04401d80c005d82bc10005002080c003a011), (63,0xd626362e885c017608003c81c40dc064028010406002e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5183ae8014607aa005181e880146079a00518121801460482005181908014600a20063835c8018e118a006381e58018e079e006381e98018e00c60069810a801a6102600698408801a610be006983ab801a60e8a0069810d801a603460069822a801a60bca0069820c801a601da006980a2801a6130a01808031c2ebc00c700510031c1ae400c703cb0031c001400c7000f0031c16bc00c70c8f0031c0f8c00c703e50031c111c00c7053d0031c0f8400c701070031c2a1400c70ae30031c1d7400c703d50031c0f4400c703cd0031c0c8400c7006d0031c103c00c700630034c086c00d300690042c01bc010b04550042c1794010b035d0042c0214014700930051c04840147007b0051c08640147031d0051c20fc014705e30051c053c0321009381ae8024e07c6009381f38024e175e009385718024e0eba009381ea8024e0796009382078024e10be009381e78024e07a6009382238024e0a7a009382d78024e0b4e009381f28024e0482009383f88024e00fe009381f48024e06da009380498028e069600a3827b8028e08c600a384f88028e15be00a380bd81b2a012703e30049c0f94012702410049c1fc40127053d0049c0f9c012702430049c01c4012700610049c06cc012701b10049c2d3c07bd008585d78021608aa008586478021607c6008581f38021615c6008583ae8021607aa0085835c802160796008582d78021600da008582078021610be008581e78021607a60085854280216088e0085829e802160b4e008581f28021607a2008581e68021606420085811080216019e008580658021601a60085863f80216194e008582c88021610ba008586738021600e20085868c802160bc6008581f48021607be0085818e802160dc6008581a380216024200858097802160276008583008021611f6008585b780216024a04ae8031c2ebc00c70ae30031c323c00c703e30031c1d7400c703d50031c014400c706b90031c0f2c00c7000f0031c001400c705af0031c111c00c7053d0031c0f8400c7006d0031c103c00c703cf0031c0f4c00c703d70031c0f6400c703e50031c041c00c70a850031c1a5c00c703e70031c090c00c702410031c0c8400c703ad0031c021c00c701210031c04ec00c701450031c1fc400c700a30031c127c00c7007f0031c0fa400c700850031c115400c7035d0031c067c00c7036d0031c34ac00c703df0031c0df400c700630049c01840127039f0049c13dc01270463046540216088e0085829e80216175e0085857180216191e008581f1802160eba008581ea80216150a008581f280216020e0085812080216075a00858090802160fe200858036802160d720085803f8021607d20085825080216045e008581ff802160276008580428024e010e009381e58024e081e009381e78024e07a6009381e88024e079a009384628024e0b4e009381f38024e0486009381908024e0632009380298024e0446009383678024e0652009381918024e064a009381938024e01360093804b8024e012600b182c8802c6127600b1825c802c60b9200b18653802c603fa00b181f8802c6087a00b18102802c613a200b1832e802c6037a00b180df802c60bc600b181c0802c607ea00b181bb802c60c0200b182d680f7a01470c8f0051c0f8c014703e50051c0904014700050051c003c014705af0051c2ebc014704470051c14f4014703e10051c2a1401470ae30051c0eb4014701210051c1fc4014701450051c04ec014700870051c1d74014703d50051c0144014706b90051c0f2c0147006d0051c103c014703cf0051c0f4c014703d10051c0f34014708c50051c041c014703e70051c0c84014700b50051c033c014700cb0051c1c1c014704a90051c329c014702390051c08ec014700a30058c1154016300f30058c0d740163019f0058c179401630d2b0058c2c3c016303df0058c08140163037d046f4028e000a00a382d78028e191e00a381f18028e07ca00a382238028e0a7a00a381f08028e020e00a385718028e175e00a385428028e075a00a380a28028e07ce00a3805a8028e095200a3811d8028e019e00a3835c8028e079600a381e78028e07a600a380658028e194e00a381208028e024200a383f88028e010e00a383ae8028e07aa00a380368028e081e00a381e88028e079a00a384628028e064200a380298028e130a00a381948028e064a00a380c08028e097200a382e48028e0bca00a381f88028e040a00a380d18200200db03e50036c041c00db0baf0036c2a1400db03e70036c090400db0ae30036c01b4014703ad0051c023c014701210051c0514014707f10051c019c0147065f0051c02d4014707070051c196c0951006785d78019e150a006785718019e00da006781d68019e0242006783f88019e011e006782d38019e088e006782278019e00ce00a382d58028e0f8a00a381a08028e0176076c8033c041c00cf0ae30033c2ebc00cf0a850033c01b400cf03ad0033c048400cf04a10033c023c00cf061b0033c0cf400cf00bb05e94018e020e006385718018e175e006385428018e075a006380908018e0942006381178018e0446006381c28018e0a4e0ad2802ac2ebc00ab0a85002ac169c00ab0241002ac111c00ab044f002ac1fc400ab006d002ac041c00ab0ae3002ac1d7400ab03d5002ac0f4400ab03cd002ac169400ab06a3002ac14f400ab0697002ac168c00ab0243002ac0fa400ab0b23002ac1ccc00ab0961002ac026c00ab0341002ac23540ed9005185d780146001e00518223801460a7a005181f080146150a00518002801460b5e005186478014607c6005181f38014607ca005181218014600b60051806a8014600320051802a8014607a6005181e7801460a1e005181e58014611f200518679801460a2a005181b48014600a20063842f8018e033e006380b18018e0f320063803a8018e08c6006381a98018e06a2006381a68018e08fe0063805082ada00a30baf0028c003c00a304470028c14f400a303e10028c2a1400a300510031c01b40a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x386798000e0a1a0003828a8000e10be000380018018e075a0063803d8018e08320063810d8018e00de006381888018e063a006382878018e0d520063835a8018e02c6006380a68018e17f20063821f8018e0a2e006381088018e000e006382618018e007e05568001c2ebc000703cb0001c1ae4000700d50001c016c00070a850001c323c000703e30001c090400070ae30001c020c000701210001c33d4000706110001c155c000705890001c150c000707a10001c07f4000700030031c08cc00c705170031c0fc400c7017f0031c05d40fd50051800280146001e005182d780146191e005181f18014607ca00518223801460a7a005181f080146020e005185d780146150a005181f38014615c6) (ReplayFast.packedGroup 2 0xe000a000385d78000e15c6000386478000e07c6000383ae8000e0486000381208000e0642000381f28000e07ce000380078000e088e000382d78000e0a7a000381f08000e150a000380288000e0a22000382048000e079e000381e58000e0d720003847c8000e00b60003806a8000e00da))))
def a16 : List (Nat × Nat) := [(1,0xfe072030008201d), (42,0x1ac4cba1c50bf05c025c0f807201fc0e2050027810406002f), (51,0x1ac419e0c003f81c40a004f022810406002f), (54,0x358871418007f038810406002f), (73,0xd625d10b803c01c80c005f02ec16e09f04001b80a004101d00d806002e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f0028c0d1c00a3041d0028c117400a305650028c1e2400a305f70028c1e1c00a304150215400ae0242002b8047800ae0106002b8043800ae07ae002b8337800ae0cf2002b82ba800ae07b2002b8313800ae0012002b806b800ae085a002b833a800ae128e0ca48007c323c001f03e30007c2914001f0a230007c000c001f00050007c2ebc001f0ae30007c1d74001f03d50007c0f44001f03cd0007c090c001f02410007c0c84001f06f90007c003c0057002b0028c1ae400a302590028c09b400a305e50028c097400a30bb90028c179c00a302750028c099400a303cb0028c0de400a303a90028c06c400a30b350028c0f3c00a302690028c09dc00a303d30028c112c00a306f50028c025c00a3031f0028c0f5c00a304530028c020400a303d90028c022400a3008f0028c108c00a305870028c16cc00a307d30028c05bc00a300a70129400ae191e002b81f1800ae148a002b8511800ae0006002b8002800ae005600518028801ee07a6007b81e7801ee0a1a007b81e5801ee0d52007b8009801ee00c6007b8188801ee0626007b818c801ee0636007b8287801ee12f6007b83d0801ee0a22007b80cc801ee06ba007b81bc832c200c703cb0031c323c00c703e30031c0c8400c702070031c2b8c00c700810031c26c400c707cd0031c020c00c705730031c125400c70b6d053740146005600518002801460df2005186478014607c600518522801461446005181ed801460006005185d78014615c6005183ae8014607aa005181e880146079a005181eb801460ca600518337801460fc2005182ba8014607de005181ec801460806005181ee80146166a005182118014618d6005182a0801460efa005182b080146063e005184d8801460ea60051865280a6a0057000f0015c323c005703e30015c291400570a230015c000c005700050015c0c8400570ae30015c00ac00a303d30028c144400a303cf0028c143400a303790028c0f2c00a306a90028c014400c7097d0031c020400c706b50031c086400c703110031c0c4c00c703190031c0c7c00c7031b0031c143c00c705150031c25ec00c701990031c0d7400c700070031c32c400c707ad0031c018c00f70a15003dc1d4400f7039f003dc01bc00f70a93016f401be15c6006f83a8801be073e006f85a5801be0486006f851a801be166a08ca8031c004c00c702410031c25c400c7077d0031c0fa400c702e30031c1dfc00c7055f0031c200c00c704630031c0f1400c705230031c19ec00c70bb30031c20e400c7051b0031c18d400c70623030e401460a1a005186478014607c60051851180146079e005181e5801460d520051800980146044200518002801460df20051800180146048200518571801460106005180478014612e20051842580146193e005183528014601ce005180748014601d600518348801460abe0051840280146080e005180288018e06260063818f8018e107a006384d08018e0efa006384df8268a00a30c8f0028c0f8c00a30a230028c0f3c00a303cb0028c1aa400a30ae30028c000c00a3050d0028c004c00a302410028c020c00a309710028c327c00a300e70028c001400a306f90028c03a400a300eb0028c1a4400a304070028c157c00a302290028c088400a30a450028c014400c7050f0031c01a400c70a070031c018c00df005b03be401a6028a00698047801a60026006983fd801a6093600698106801a6042200698565801a60f0a0069811c801a6047604b68031c039c00c706f90031c323c00c703e30031c03a400c700eb0031c1a4400c704070031c157c00c7012f0031c090400c702070031c2b8c00c7010f0031c044c00c7013f0031c13ec00c707030031c161c00c706030031c1a0c00c705730031c002400c700a90031c306c00c70be5049e40146191e005181f1801461446005181e7801460796005183548014615c600518001801460a1a00518009801460482005180418014612e20051864f8014601ce00518002801460df2005180748014601d60051834880146080e005182af801460452005180448014611ee005180a280146025e0051804880146011e005180458014604420051852280146040e005185d78014608ae005180288018e0efa006380f98018e1696006383a88018e168a0063802d8018e1256006381cf8018e02c20063816f8018e09ce09388028c323c00a303e30028c115c00a303cb0028c212c00a306a50028c0f2400a3073d0028c004c00a302410028c04a400a307030028c014400c704290031c283400c7077304bd4016e0486005b84b28016e03e6005b85a58016e128a005b859a8016e1556005b84958261a00a3013f0028c323c00a303e30028c115c00a300e90028c03ac00a306910028c1be400a302410028c13ec00a307030028c161c00a305b30028c15cc00a308950028c02a400a300ab0028c185412f5002b8002800ae0df2002b8647800ae07c6002b8522800ae1446002b81ed800ae0006002b85d7800ae15c6002b83ae800ae07aa002b81e8800ae079a002b8121800ae0482002b8190800ae07ae002b8329800ae0cd6002b8331800ae0fc2002b82ba800ae07de002b81ec800ae0806002b81fc800ae07ba002b850c800ae0012002b8054800ae0156002b859a800ae0846002b8401800ae080e002b83be800ae063e002b84a8800ae0102002b849d800ae07be002b8043800ae0612002b84b1800ae1396002b80f7800ae17ca002b8332800ae034e002b8146800ae0bc2002b8102800ae00560051868380ff2001f0c8f0007c0f8c001f0a450007c288c001f00030007c0014001f02430007c0904001f03210007c081c001f0baf0007c2b8c001f03e10007c09ec001f02cd0007c17a4001f02e90007c0a8c001f02e50007c200c001f03dd0007c004c001f03a90007c06c4001f0b350007c1464001f07e10007c0bbc001f0a190007c0f4c001f031f0007c0bac001f03cf0007c0204001f09b10007c0234001f0ccf0007c2684001f00ab0007c083c001f03170007c215c12f5) (ReplayFast.packedGroup 3 0x12f0028c048400a3008d0028c022c00a300050028c0f8400a3053d0028c101c00a3007b0028c1e0400a300510042c143c010b03670042c0664010b035d0042c0214012f0647004bc28b4012f0b01004bc083c12f5008581b380216191e008581f180216144200858120802160c4e0085808b802160f260085819d8021604720085830380216031e008584bd80216041a0638803dc016c00f7070f05a2401460846005181f0801460a7a00518203801460abe0051811480146191e005181f18014614460051835480146000600518121801460482005185718014616e60051835a8014602c200518028801ee0dda007b82f5801ee09e6007b8562801ee139608d88028c0bd400a309bd0028c04ec00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc970028c036400a302210028c2b8c00a303210028c020400a300890028c288c00a30baf0028c1d7400a303d50028c0f4400a303cd0028c00ac00a303d30028c0f3c00a303cb0028c1aa400a308f70028c023c00a3084b0028c1a9400a303c90028c1cf400a300030028c144400a300130028c020c00a302410028c25c400a30c9f0028c08a400a3) (ReplayFast.packedGroup 1 0x28c003c00a30c8f0028c0f8c00a30a210028c108c00a3055f0028c291400a300d70028c326400a3))))
def a17 : List (Nat × Nat) := [(7,0x1ac01fc0e405702000e004e02080f806001d), (21,0x6b032e974838a14107f027810007102400f8078030017808003a011), (40,0x1ac01fc0e405702000fc051027010407c03801800bc03a011), (45,0x38a0fe07c83c01c80e106f034019e0c105d8138082030), (49,0xbf00f006082000e0050024010407c038018007402200e), (52,0x2820c105d82dc10007f037010407c03601800bc03e011), (55,0x1c507f03e41e00e406783041780b80590138082030), (61,0x7141fc0f907803901c20de06a03401820bb03f0138082030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae3003dc1d7400f703d5003dc0f4400f703cd003dc0f5c00f7066f003dc198c00f707e1003dc206400f7002b003dc0f6400f703dd003dc03bc00f70803003dc31ac00f705e9003dc301400f70c49003dc167c00f70a6d003dc05840e99004b80028012e175e004b85718012e191e004b81f18012e0eba004b81ea8012e0642004b80408012e0106004b8025801ee0a1a007b83a4801ee177e03d28025c0c8400970ae30025c0204009700830025c323c009703e30025c0014009702410025c090c009702450025c2cac009700170025c30b40097055f0025c17a40097002b0025c0f4c009703cf0025c012c00f70063003dc1e8400f705bf04bd4012e191e004b81908012e15c6004b80408012e0106004b800b8012e0056004b82888012e07a6004b80478012e096a004b81068012e07c6004b86168012e0abe004b834a8012e0df2004b81208012e0486004b81228012e0442004b80688012e0d0e004b86058012e1926004b864c8012e0096007b83be801ee142a007b83a8801ee138e007b85a2801ee1256007b81cf801ee13de007b80af801ee09ce0b2c8025c323c009705110025c0c8400970ae30025c0204009701450025c04bc009703e30025c090400970baf0025c32a40097052f0025c0c8c009704fb0025c1e8c009702390025c2b2c103d002b8647800ae07c6002b81eb800ae177e002b8607800ae16da03d88007c0f6c001f00030007c0014001f0baf0007c2b8c001f0c8f0007c0f8c001f075d0007c0f54001f03d10007c0f34001f0a230007c2914001f000f0015c00ac009706b90025c1794009703cb0025c0f3c0097040f0025c0f4c009704090025c0f5c009706530025c19bc009706790025c198c009705750025c0fbc009703d90025c100c009706270025c2cd40097004b003dc0c6400f7031f003dc0c6c00f70455003dc0a0400f703e9003dc095400f70199003dc14f400f7095b003dc161c00f70453003dc040415f5004b85d78012e0d72004b81e58012e079e004b81e98012e07ae004b81ec8012e15c6004b86478012e07c6004b83ae8012e07aa004b81e88012e0482004b81908012e0102004b80908012e0096007b83e3801ee0c82007b84038260200970baf0025c2b8c00970c8f0025c0f8c0097075d0025c0f54009703d10025c0f340097008f0025c10b4009706a30025c021c009706b90025c0f2c009703cf0025c1024009702410025c0c84009700ad0025c02a4009700ab0025c251c009705550025c1f5c009709810025c114c02dd002b8007800ae191e002b81f1800ae148a002b8001800ae000a002b85d7800ae15c6002b83ae800ae07aa002b8190800ae0056004b810c8012e0622004b81898012e062a004b818c8012e063e004b818d8012e063a004b8025801ee09fa007b8286801ee081e007b828e801ee07a6007b8204801ee12f6007b81ae801ee07ae007b833c801ee0fc2007b82ba801ee06f2007b8037801ee07b2007b81ee801ee01ae007b8404801ee0f02007b81f4818a200970c8f0025c0f8c00970a230025c000c00970ae30025c012c00f7007b0042c0f4c010b05110042c0f3c010b050f0042c0de4010b03cb0042c25ec010b01990042c0d74010b06a90042c001c010b0cb10042c004c0929007b8647801ee07c6007b8522801ee07b6007b8001801ee000a007b85d7801ee15c6007b83ae801ee07aa007b81e8801ee0642007b81eb801ee0ca6007b833c801ee0aea007b81f7801ee07b2007b8201801ee0c4e007b850c801ee1012007b8211801ee166a007b84c0801ee07d2007b860c801ee0d6a007b829e801ee17ca04068025c323c009703e30025c291400970a230025c000c009700050025c2b8c009702210025c035c009700d90025c2884009705750025c325c00970c990025c108c009703d30025c1444009703cf0025c143c009703790025c0f2c009705150025c25ec009701990025c0d74009706a90025c1ad4009700070025c32c400970b390025c1eb40097007b0025c04240097004b0042c0fa4010b0a150042c1d44010b006f0042c2d9c0a0d004b839c8012e03f6004b85718012e191e004b81f18012e0482004b80098012e12e2004b84a18012e0642004b829e8012e11ea004b81e28012e12ea004b85d98012e0ff6004b830e8012e0096008582c380216064a04ee803dc157c00f703e1003dc1e0400f7053d003dc01ec080d0051800380146191e005181f18014606420051857180146010e005180468014609260051826180146040a0051810882d8a0057000f0015c323c005703e30015c291400570a230015c0f6c005700030015c001400570baf0015c2b8c0057075d0015c0f54005703210015c0204005700870015c022c0057008d0015c00ac00a304fd0028c143400a3040f0028c0f4c00a303cb0028c0f5c00a306530028c19bc00a305750028c0fbc00a306a90028c0f6400a300090028c035c00a30b350028c251c00a309b10028c118400a3073d0028c23d400a303c90028c0fa400a306a50028c213400a3084904bd400ae0642002b8571800ae0102002b8047800ae0112002b8041800ae001e002b8647800ae07c6002b8522800ae1446002b8001800ae175e002b83ae800ae07aa002b81e8800ae079a002b8103800ae0056005181e980146079e005181e5801460d52005180098014611ee00518425801460d4a005181e4801460e7a00518028802160f9a008585378125200a30ae30028c0c8400a300810028c022400a30c8f0028c0f8c00a30a230028c2ebc00a3075d0028c0f5400a303d10028c0f3400a30a450028c003c00a3002b0028c0f4c00a303cf0028c0f2c00a306a90028c23dc00a3008f0028c212c00a306a50028c0f2400a3073d0028c000c00a305110028c004c00a300830028c090400a309710028c327c00a301450028c048400a300870028c035c00a300510042c0424010b04290042c03a4010b00eb0042c191c010b05830042c0ca4010b03250042c183c010b04910042c10f4010b00070042c1a3c12f5) (ReplayFast.packedGroup 3 0xc8f0025c0f8c0097075d0025c0f540097004b003dc0c4400f70313003dc0c6400f7031f003dc0c6c00f7031d003dc01ec010b050d0042c103c010b07490042c0b0c010b02c10042c0f4c010b097b0042c2efc010b03790042c0664010b035d0658401ee0006007b8647801ee07c6007b8120801ee0486007b8122801ee000a007b8571801ee002e007b803d8021607a60085828880216079e008582878021606f2008581e58021612f6008580cc8021606ba0085835a80216196200858374802160f420085834a802160ae60085864c802161816008584018021602c20085861d80fa200f70017003dc001400f706f9003dc000c00f70c8f003dc0f8c00f70241003dc090c00f70245003dc2ebc00f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7b8647801ee07c6007b800b801ee028e007b85e9801ee0f9a007b83d0801ee07a6007b8019801ee079e097a8025c003c009700030025c001400970baf0025c2b8c0097) (ReplayFast.packedGroup 0 0x7b806a801ee0642007b8571801ee0102007b8090801ee0942007b8047801ee0106))))
def a18 : List (Nat × Nat) := [(7,0xd600fe07202b810004e02080f806001d), (21,0x35819742200f006081c009e041018007402200e), (37,0x1ac01fc0e405702000e004101f00c003a011), (40,0x50417c0bc05d82dc08202d0120074028011), (61,0x6b006082000e206e027810407c03801800bc03a011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7810058c046401630c7d0058c1a4c0163081d0058c1c2c12f500ad8647802b607c600ad8120802b6048600ad8122802b60a7a00ad8571802b6036e00ad8341802b60d3a00ad83ac802b611ce00ad859b802b613b20b0c8035c00c400d7000f0035c012c00d7010b0035c01ac015b00d50056c000c015b0c8f0056c0f8c015b02410056c090c015b02450056c278c015b03e10056c14f4015b00050056c2b8c015b03d70056c194c015b06790056c1f84015b0cfd0056c0f64015b03dd0056c03bc015b01190056c3014015b00a50056c02a4015b015f0056c30ec015b07810056c1b94015b0c7d0056c15d4015b072b02a7402a601aa00a98250802a607c200a983f2802a6084600a985d7802a615c600a983ae802a607aa00a981e8802a60d5200a984c0802a60e3200a9821982fca014b03d70052c0f64014b043505ee4013606ba004d81b38013607ba004d84f1801360436004d85d78013615c6004d81f1801360eba004d81ea80136167a004d8396801360f02004d842d8013618fa004d84c18013602a6004d8200801360732018c8025c000c009709e30025c0f84009700730025c086c009700050025c2ebc00970ae30025c323c009703e30025c1d74009703d50025c090c009703210025c200c009702cd0025c0bb400970a8b0025c0b6c009705230025c1a0c0097006b0025c0194009700170025c1fb4009703790025c146c009702a30025c0614009703670025c0d74009708970025c2cf40097002d0025c009c00970b390025c33dc009702ef0025c0a44009703090025c2a64009702e50025c15cc009700090025c1e0c009708e90025c1244009703c70025c2c6c009702270025c07bc0097015f033e400c6000600318007800c613c6003181f0800c600e60031810d800c607b600318002800c6175e00318571800c6191e003181f1800c60eba003181ea800c607a200318120800c6064200318511800c6148a00318416800c60d7a003185c7800c61456003181e9800c607ae00318329800c60cde0031833c800c60fc2003182ba800c607de003181ec800c60806003181ee800c600120031859a800c61006003183c0800c601ae0031800d800c6081e0031814e800c60bba003181e5800c608c200318677800c6092a00318016800c60232003180188012e0572004b84bd8012e16ee004b807e8012e0cca004b805780e82006300090018c2b8c006300d70018c12540063003f0018c0c84006309b50018c2304006305eb0018c0c5c00630be50018c23a40595001b806b8006e13c6001b81f08006e0a7a001b82a08006e0a8a001b81e68006e15c6001b80358006e0c4e001b86528006e0d52001b84fe8006e092a001b84c08006e023206928007c000c001f00050007c2ebc001f0ae30007c323c001f03e30007c1d74001f03d50007c0f44001f03cd0007c003c0037004b000dc1ae4003703cb000dc0f3c0037040f000dc0f4c00370409000dc2bb400370653000dc19bc00370679000dc198c00370379000dc00c4003700a5000dc086400370319000dc0c6c0037031d000dc11540037040b000dc178c00370199000dc32bc003705e5000dc006c009b0b750026c2a94009b004d005340296175e00a5835c80296079600a581e78029607a600a586478029607c600a5833b802960cc600a5833c802960cd600a583378029607ae00a580028029615c600a583ae8029607aa00a582078029615da00a5820480296048200a5812180296048a00a581e880296079a00a5819080296010200a5804780296024200a5858c80296170e00a5840e802960d4600a58052802a603fe00a9846a802a6003600a984b5802a6170600a98123802a60bca00a980ce83072014b03210052c2b8c014b00810052c0484014b04a10052c023c014b0b870052c0514014b00c90052c0f64014b0c8f0052c0f8c014b02410052c2f4c014b049b0052c0cf4014b03410052c153c014b03e10052c10a4014b06f30052c105c014b059f0052c2bd4014b00bf0052c0294015303330054c0bfc08e9003185d7800c60d72003181e5800c6079e003181e9800c607ae00318647800c607c600318002800c615da00318571800c60eba00318204800c6000600318120800c6048600318122800c607aa003181e8800c6079a0031837c800c604f6003185dc800c60b3e00318325800c601520031818c800c6063e0031818d800c608aa0031813b800c604a6003180cc800c6167a003180188179201530c8f0054c0f8c015303210054c2b8c015300810054c2bd40153008f0054c05140153049b0054c12d4015304ab0054c0d140153033f03ee4012e001e004b80018012e175e004b85718012e191e004b81f18012e0eba004b81ea8012e009600a9806a802a6010a00a9810c802a6062200a98189802a6063200a9818d802a6063a00a9804b802a60a1a00a98207802a60a3a00a98204802a6079600a9828a802a612f600a980cc802a606ba00a981bc802a60d6a00a98657802a6000e00a98658802a60d5200a9800a81252012f031b004bc0c64012f0313004bc0c44012f00d5004bc323c012f0017004bc025c015303d30054c1444015303cf0054c143c015303790054c25ec015301990054c0d7401530cb103d04025e02160097800b8025e06360097818c8025e0626009781888025e01aa009786478025e07c6009781208025e0486009781228025e175e009785718025e0eba009781908025e07ae009783298025e07b20097804b802a6108e00a98051802a6079600a984bd802a60d4a00a98003802a6152a00a981e4802a60b9600a985f5802a6060a073c8051c0f54014703e30051c0f3c01470cad02044025e00920097808f819d2010b00d50042c323c010b03e30042c0904010b02430042c0914010b0baf0042c2b8c010b075d0042c0f54010b03210042c0204010b00830042c0484010b07e90042c01ec010b050d0042c103c010b03d30042c1024010b03cb0042c194c010b066b0042c2c64010b0c650042c3354010b061f0042c26c40ae9) (ReplayFast.packedGroup 3 0x2d8117800b611de03ee8013c00c4004f000f0013c012c004f00d50013c000c004f0c8f0013c0f8c004f02410013c090c004f02450013c278c004f03e10013c01cc004f021b0013c0014004f03210013c2b8c004f00650013c042c004f006b0013c0f4c004f05110013c1c34004f03cf0013c18fc004f06bd0013c33dc004f03cb0013c1ad4004f03090013c02b4004f0b3d0013c02c4004f00b30013c00b4004f00270057c0464015f081d0057c1fbc015f05730057c0024015f00af0248402ce002e00b3834a802ce0b6a05728058c0f2c016300d50058c323c016303e30058c0904016302430058c0914016303e10058c0bd4016302070058c108c016309bd0058c23d40163055f0058c2f040163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2781f08009e07b6002780028009e175e002785718009e191e002781f18009e0eba002781ea8009e0486002781208009e040e002780188009e048a002780258009e01aa00278013800b60a1a002d8207800b60bba002d81e9800b61782002d81eb800b61326002d808c800b607b2002d840e800b60942002d807f800b6146e002d8058800b60466) (ReplayFast.packedGroup 0 0x9e0006002780078009e13c6))))
def a19 : List (Nat × Nat) := [(7,0x6b007f039015c08002080f806001d), (13,0x6af2fd03f818209e04001e40e2064026810407e0300178044018004), (19,0x6b007f039015c08002080c003a011), (38,0x72c38b97e42e00fe07e83c01a80c105d82dc13e080038814009e04101f80e806c030), (66,0x6b007f030415c080038813c08203e01c00c003a011), (75,0x6b007f0304100071027810407c03901800bc03a011), (81,0xcbc65d2fc84b81fc0d4067013c07c03a01b00c005e011), (82,0x1da8cba1c50b802000e206e028013c06002d), (84,0x6af0e285c01fc0c104f02000fc071037019009e04101800b003c011), (88,0x1abcbf00fe07c030415c08003f01c40dc04f02080c003a011), (89,0xd5c1c5088013c06002f0100074032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f002fc2a4c1755004d81908013615c6004d8040801360096004d804180136182204608009c323c002703e30009c288c00270baf0009c2b8c0027075d0009c0f540027000d0009c103c002703cb0009c1aa40027000f0009c1694002706a50009c23e40027050d0009c1024002703d30009c2914002700030009c111c0027053d0009c0f84002709e30009c0014002705af0009c090c002702410009c0c84002702210009c035c00270a1f0009c013400270bc30009c1f7c00270c870009c02040027086d0009c0224002701210009c05140027005b0009c0fa400270013002fc191c00bf005f0032c118400cb009b0032c16a40e5d005f80448017e0106005f86478017e07c6005f85228017e190e005f85e18017e1446005f84f18017e088e005f829e8017e0482005f85718017e12e2005f866f8017e19b2005f81918017e064a005f85f18017e0f6203de8009c23e4002704470009c14f4002703e10009c08d4002708bf0009c22a4002700990009c0274002701ff066f40036191e000d81f1800361446000d800180036001e000d8223800360a7a000d81f08003613c6000d8002800360b5e000d82d3800360b4a000d8120800360642000d857180036001a001381e98004e0a22001381e78004e06f2001381e58004e11f2001383528004e0d52001380098017e003e005f81de8017e0622005f81898017e0632005f818d8017e0a1e005f84bd8017e009a005f80cc8017e06ba005f865881e82009b031f0026c288c009b04470026c14f4009b05af0026c035c009b00d90026c1644009b083d0026c28bc1349001f80098007e0212001f84f18007e15c6001f80418007e011e001f80908007e12e2001f83238007e0dba001f803482b62001b00050006c16bc001b04470006c14f4001b03e10006c0424001b0c8f0006c0f8c001b0a230006c000c001b09e30006c0c84001b0ae30006c0034003f001f0026c0f2c009b08f90026c1aa4009b00130026c012c009b03110026c0c7c009b031b0026c0c74009b03e90026c25ec009b06b50026c1d44009b080905f44012e0642004b81038012e15c6004b80408012e0f9a004b80418012e14de0494800fc0014003f0003000fc168c003f05a5000fc111c003f053d000fc0f84003f09e3000fc0034003f001f0025c16bc009701090025c323c009703e30025c288c00970baf0025c2b8c0097075d0025c0f54009703d10025c0f34009703210025c0f3c009704090025c0de40097004b0026c0ef4009b02190026c0c64009b031f0026c1044009b03e90026c0664009b035d0026c01bc009b07f50026c2f0c009b0ca50026c0024009b03bf0026c01241449004b86478012e175e004b85718012e07c6004b83ae8012e079e004b82048012e07ae004b81ec8012e000a004b82d78012e088e004b829e8012e07c2004b80848012e1446004b84f18012e07aa004b81e88012e0482004b80908012e0c8e004b83208012e0942004b80138012e0466004b81178012e0062004b83498012e118609808018c111c0063053d0018c323c006303e30018c2b8c006303e90018c259400630a150018c1d44006308ef0018c243c00630bc50018c24ac0b21001f86478007e07c6001f85228007e1446001f85d78007e15c6001f83ae8007e07aa001f81e88007e079a001f81218007e0482001f80d98007e0362001f85f68007e190e001f85608007e063e001f8652826c2001b00050006c16bc001b04470006c14f4001b03e10006c0424001b0c8f0006c0f8c001b0a450006c288c001b00030006c278c001b05a70006c1694001b02410006c0c84001b0ae30006c035c001b0a1f0006c2f0c001b0c870006c0034003f03cb000fc23e4003f06a5000fc1aa4003f083d000fc004c003f0081000fc020c003f008f000fc0484003f0971000fc191c003f0b65000fc2d1c12f5000d843680036000a000d82d78003601b2000d806b800360442000d8223800360a7a000d81f0800360212000d86478003607c6000d8511800360006000d84f1800360d2e000d82d2800360b46000d85d78003615c6000d83ae8003607aa000d81e880036079a000d8121800360482000d819080036079e000d82048003606f2000d802d8003607d2000d818f800360102000d804380036011e000d8048800360242000d809780036028a000d832380036004e000d8016800360822000d80cc8003600d2000d855280036194a000d80068007e003e0031817c800c605f60031804d800c609da003184ee800c6127600318028800c6134e00318198800c601c600318209800c6130200318217800c6024e09ea8016c0424005b02410016c115c005b05c30016c20d4005b01290016c0cbc005b04fb0016c14d4005b04bf0016c0cac005b030f002f4009e011e002780418009e13c6002785d78009e15c6002783ae8009e07aa002781208009e0d52002780098009e12e2002785278009e00d204108007c000c001f00050007c2ebc001f0ae30007c323c001f03e30007c1d74001f03d50007c0f44001f03cd0007c090c001f02410007c0c84001f02070007c003c004f021b0013c278c004f03e10013c14f4004f00270016c165c005b06b90016c16ec005b027b0016c096c005b025f0016c09f4005b095b0016c0f24005b03cb0016c288c005b00650016c0de4005b08630016c31b4005b03cf0016c19a4005b02450016c0bcc005b03d30016c0d9c005b035d0016c194c005b066f0016c19ac005b07e10016c19dc005b0b390016c33dc005b0b3d0016c178c005b07f90016c0a04005b0b3b0016c057c005b002d0018c15d4006300310025c04740097011b0025c04cc0097013d0025c13c400970d150025c0814009706ed0025c2d8c0097043b0411400c604360031859e800c6079e003181e9800c607c600318511800c613c6003181f0800c6009a0b508016c192c005b010b0016c323c005b03e30016c0904005b06e50016c1f3c005b00db0016c0474005b011b0016c048c005b08170016c1364005b09c10016c027c0181) (ReplayFast.packedGroup 3 0x9db0019c16440067015f06244004e002e0013806a8004e175e001385718004e191e001381f18004e0eba001381ea8004e07a2001381208004e0642001380408004e0f9a001380418004e011e001380908004e022a001383d08004e17a6001382508004e11f20013801982602001b00030006c003c001b04470006c14f4001b03e10006c278c001b00050006c2ebc001b0ae30006c323c001b03e30006c1d74001b03d50006c288c001b000d0009c14340027040f0009c0f4c002704090009c0f2c002703790009c23e4002706a90009c004c00bf004d002fc086400bf0319002fc0c7c00bf031b002fc0c7400bf051d002fc0fa400bf0515002fc1ad400bf035d002fc285400bf0751002fc0e7c00bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338223800ce0a7a0033818f800ce07d2003385a5800ce063200338647800ce0066005f81e98017e0a22005f82878017e033a0b3c8019c0c6c0067031f0019c0c64006702190019c0014006705af0019c035400670c8f0019c0f8c006702410019c090c006702450019c111c0067053d0019c0f84006709e30019c2b8c00670bed0019c32ac0067) (ReplayFast.packedGroup 0 0xce000a))))
def a20 : List (Nat × Nat) := [(6,0xfe07202b810004e02080c003a011), (7,0x35803f81c80ae040010406001d), (9,0x6b106082000e206e027810407c03801800bc03a011), (15,0x75638198d0aa814106082ec15c08003f81c408a04101800bc03e011), (19,0x35897e4ba01c50a0830417609e04001fc0dc06402080c005e011), (22,0x6b10e285f82f013604001fc0f207101f00e006e02f), (24,0xd6265d07803b01d00c105d81e009c04101f00c003a011), (25,0x1ac41fc0c104f820009e04101c80c003a011), (37,0x2fc1550182080028010407c038018007402200e), (38,0x2fc1550182080028010407c038018007c03a011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51839e8014600e6005180ff8014608c2005180fb801460caa0051817c8014605f60051804e801460b720051844880146084600518635801461276005180288023e11c6008f81198023e0a2a008f81138023e0a1e008f82248023e0ec609ae8039c2b8c00e703210039c021c00e709b70039c0f2c00e7008d0039c213400e706a50039c0f2400e7073d0039c001c00e702210039c1be400e70c8f0039c0f8c00e70a230039c1aa400e700890039c020c00e70a450039c090c00e702410039c126400e7008f0039c01cc012304030048c144c01230a0b0048c161c012304a70048c12940123002904ba4023e011a008f86478023e07c6008f81208023e0642008f81038023e175e008f85718023e09ee008f864b8023e0156008f84d08023e062e08568039c22ac00e7088f0039c08a400e705150039c129400e7002902c7401ae191e006b81f1801ae1446006b81e5801ae0d52006b80cd801ae06f2006b8190801ae15c6006b8040801ae148a006b8121801ae0482006b80db801ae0d06006b80d8801ae0712006b8546801ae1492006b8211801ae05be006b8026801ae0abe006b8419801ae1112006b860d801ae035a0b128032c200c00cb08050032c2f2c00cb067b0032c195400cb06830032c18d400cb046105194017e191e005f81f18017e1446005f81e58017e0d52005f81908017e15c6005f80408017e148a005f80068017e0006005f80028017e175e005f81f08017e05d2005f85458017e05ca005f84018017e009a005f832a8017e0fb2005f82b98017e1292005f85098017e08c20cce802ac323c00ab03e3002ac291400ab03db002ac003400ab0003002ac001400ab03d7002ac194c00ab066b002ac19e400ab0575002ac0fbc00ab03d9002ac100c00ab073b002ac286400ab0423002ac2cd400ab085f002ac003c00ab0407002ac1dd400ab045f002ac1be400ab0865002ac2af400ab0957002ac16040ce5000f81eb8003e0806000f83358003e0ca6000f81218003e1206000f84368227a001b00030006c0014001b0baf0006c2b8c001b0c8f0006c0f8c001b075d0006c0f54001b03d10006c0f34001b02430006c003c001b04470006c14f4001b000d002ac1ae400ab03cb002ac0f3c00ab03d3002ac102400ab0379002ac015400bf0219002fc0c6400bf031f002fc0c6c00bf031d002fc115400bf03e9002fc2fb400bf040b002fc178c00bf035d002fc285400bf0751002fc0e7c00bf0b67002fc2a4c11950055803280156000a00558007801560b5e00558223801560a7a005581f080156175e0055857180156191e005581f1801560eba005581ea80156001a0055835c80156079600558207801560212005581e7801560812005581e9801560006005584f18015607a2005581e6801560642005580408015600be005580478015601220055807c8015602420055809780156028a005582f280156021a005580358015609420055802a801ce045e0073850a801ce0ea2007381b9801ce121e00738623801ce125605908035c067400d702410035c090c00d702450035c16bc00d701090035c0f3c00d703d30035c278c00d704470035c14f400d70baf0035c2b8c00d7075d0035c0f5400d700cf0035c032c00d700d30035c329c00d705910035c057c00d708cd0035c312400d70ac70035c00b400d701ff057d4019600060065864780196175e006585718019607c6006583ae80196001a0065835c801960796006581e7801960812006581bc8019607a6006581ea80196081e0065800780196088e0065829e80196000a006581e880196079a00658511801960bca0065802f8019604320065818c80196063e0065818d80196063a0065822a8019607d2006585f6801960816006582f18019606ba0065850a801960ea2006581cf8019616ce006585498019600de0918802fc001400bf05af002fc111c00bf053d002fc0f8400bf0109002fc323c00bf0baf002fc2b8c00bf03e3002fc1d7400bf06b9002fc0f2c00bf03cf002fc102400bf03d5002fc0f4400bf03cd002fc231400bf09e3002fc090c00bf0241002fc0c8400bf0081002fc021c00bf0089002fc022c00bf008f002fc024400bf0145002fc012400bf0453002fc026c00bf05a9002fc044400bf023b057a4012606f2004985d7801260d72004981e58012615c6004983ae8012607aa0049824d80126096a0049810880126041a0049800b8012608aa004984bf801260332004985b18012604060049810281272002f03cb000bc0f3c002f03d3000bc2ebc002f0ae3000bc1d74002f03d5000bc0f44002f0241000bc115c002f0a0d000bc2bbc1301000d800180036001e000d8223800360a7a000d81f08003613c6000d8002800360b5e000d85d78003615c6000d86478003607c6000d83ae8003607aa000d8120800360642000d810380036001a0017806a8005e002e0049828680126081e004981e9801260796004981eb8012611f2004981ec80126178200498041801260232004981de801260fe20049818d8012617d600498526825ea002f0005000bc16bc002f00d5000bc111c002f053d000bc0f84002f0107000bc000c002f09e3000bc1a5c002f0c8f000bc2b8c002f00170024c004c009303110024c0c4c009303190024c0c7c0093031b0024c0fa4009307510024c0dfc009300330024c012400bf005f0032c0f4c00cb05110032c0f3c00cb050f0032c25ec00cb01990032c0d7400cb0cb103d04017e000a005f82238017e0a7a005f82d78017e07c2005f84f18017e020e005f80098017e063e005f81f48017e1696005f818d8017e0632005f81888017e191e005f81f18017e0482005f81218017e048a005f85d78017e15c6005f83ae8017e0642005f81eb8017e07b2005f80518017e0796005f84bd8017e11f2005f854a82faa009300170024c0354009309e30024c2ebc00930ae30024c323c009303e30024c1d74009303d50024c0f44009302410024c012400bf011f002fc1e8400bf07f1002fc260400bf07d5002fc03b40d51) (ReplayFast.packedGroup 3 0x73828b801ce009a007384db801ce109a0073839e801ce0d4a03c88035c1be400d70c8f0035c0f8c00d70a230035c0f4c00d703cf0035c0f2c00d706a90035c0c8400d70ae30035c020400d701450035c022400d70a450035c08d400d7085f0035c10a400d704030035c144c00d709b30035c0b7c00d70a0b0035c31ac00d70b6d0035c0ea400d705870035c141c00d70b330035c1bd400d7046103e940146079e0051803580146191e005181f1801460642005185718014601020051804480146079600518511801460d5200518032801460336005181bc80146025e00518046801460116005180438014604860051812080146131e0051828b80146000e005184db80146109a00518352801460792))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5181e980146079e005181e5801460d5200518006801460006005182888014603360051804680146010e005180028014604860051802f8014600d6005184c78014600a2) (ReplayFast.packedGroup 0 0x5186478014607c60051851180146064200518571801460102005180908014600aa))))
def a21 : List (Nat × Nat) := [(6,0x3f81c80ae040010406001d), (7,0x358197438a0ee072038411c04e), (11,0x1744aa81c509b04b82500c1037010407c03801b80c005e00e), (36,0x5540e284d825c12808f030417606e02080f8070030017807c02000e), (40,0x35803f81c8080038013808203e01c00c003a011), (42,0x35819742e00fe072020009c04101f00c003a011), (50,0x76a2e8071423c0f007203040fe07002080f803e011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8f85458023e05ca008f84018023e100a008f81bc8023e06ba008f84448023e00de008f80d88023e0cf6008f832a8023e0ae6008f80d68023e05de008f86778023e08c2008f80048023e1116008f824a8023e05d6008f80778023e0c6600bc8046c0f84011b053d0046c323c011b03e30046c2914011b0a230046c0f6c011b000d0046c000c011b00050046c2ebc011b0ae30046c1d74011b03d50046c0f44011b03210046c0f4c011b04090046c0f5c011b06530046c19bc011b06630046c1f84011b05750046c0fbc011b03d90046c100c011b03dd0046c0024011b0b350046c108c011b08030046c217c011b08330046c1cec011b088f0046c1e04011b000f0046c101c011b09110046c1aa4011b08f50046c25e4011b0461048d4021e13c6008781f08021e13ce0087810d8021e07c6008785228021e1446008781218021e0482008781108021e00aa008781e98021e0a22008781e78021e0d7e008781bc8021e0796008781b38021e00d6008781748021e1516008781728021e10be0087839d8021e03620087859c822a200ab03d7002ac15d400ab03d9002ac035c1005005186478014607c60051851180146001a0051810980146000600518121801460642005185718014601020051804380146011a005180908014600aa005181e9801460a22005181e7801460796005183548014600a2008f80268023e00e6008f82c98023e0a2e008f84c78023e11c2008f842f8023e03fe008f84d882f9a00e709b70039c213400e7073d0039c1a940791005180398014600a2008f81908023e15c6008f80408023e0242008f802a8023e07a6008f81e78023e0796008f80068023e0006008f86478023e0a22008f80cd8023e07c6008f85228023e1446008f81218023e0442008f806b8023e01b2008f85108023e1932008f864b8023e0122008f842f8023e0e76008f84448023e011e009980d580266035a009984828296a01230a450048c100c012309a90048c0ea40a15008f82118023e191e008f82888023e0336008f81e98023e079e008f81908023e15c6008f80408023e028a008f80468023e0116008f81f18023e0486008f802f8023e1066008f84478023e1156008f82038023e0eea008f828b8023e0a2a008f81148023e10ca008f80038023e1692008f83248023e061a008f85998023e09ea04248039c014400e70c8f0039c0f8c00e70a230039c0c8400e70ae30039c020400e701210039c015400e703d30039c0f3c00e703cb0039c1aa400e7000d0039c000c00e705110039c066c00e70a450039c001400e702430039c0f8400e7006b0039c013400e70c6f0039c1d1c00e708f50039c1ddc00e707590039c217c00e705730039c252400e70b350039c263c00e705150039c1e0400e705170039c03f40f75006b81f0801ae0a7a006b8522801ae0486006b8110801ae01ae006b806c801ae1442006b864c801ae192e006b8211801ae11ea006b8203801ae00be006b8170801ae075202e6802fc21b41155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x983c08002601fa07ba8003c0144000f021b0003c000c000f000d0003c279c000f09e30003c323c000f00050003c021c000f03e30003c288c000f008d0003c1afc000f03cf0003c0f2c000f008f0003c2b8c000f00090003c1444000f00510003c000c000f000d0003c323c000f03e30003c288c000f021b0003c279c000f09e30003c0234000f03cf0003c0f2c000f06a90003c2b8c000f00050003c021c000f06bf0003c023c000f00090003c27dc000f0007001fc115c007f0243001fc0904007f0321001fc081c007f003f004cc087c013306f5004cc0414013309f5004cc33bc01330461004cc26ec013301b1004cc267c0a29003f81ae800fe0006003f81bc800fe191e003f81f1800fe1446003f8046800fe079e003f81e5800fe0d52003f81b3800fe07c2003f829e800fe148a003f8006800fe000a003f8121800fe0482003f8190800fe15c6003f82b9800fe1932003f8048800fe0846003f859c800fe111e003f8037800fe0abe003f8455800fe0a2a003f83c0800fe1206003f8203800fe0f7a003f82f7800fe10aa003f80778292a00130a230004c0f3c001303cb0004c1aa400130a450004c084c0013066f0004c15d400130c0d0004c118400130009001fc060c007f0593001fc1254007f0515001fc00fc16b1008f86478023e07c6008f85118023e0d52008f80018023e06ce008f81f08023e148a008f80068023e000a008f81218023e0482008f81908023e15c6008f816d8023e05d2) (ReplayFast.packedGroup 3 0x1d800e800a618160029840c800a619260029864c800a610060029829f800a612e2002981e9800a60a22002981f0800a610ca002981e7800a60796002985ff800a60012002982bd800a601da00298264800a6198e0029829d800a6166600298014800fe103e003f8101800fe0d8a003f84ba800fe06ba003f850481fca001307430004c057c001308cd05634001e001a000780018001e000a000786478001e07c6000781908001e1446000785228001e00a20007810d8001e13ce000784f18001e07c2000780438001e011a000781e78001e0d7e000781e58001e011e000780038002618de000983a3800260eee0009847a800260eb20009844380026111e0009859a800260ae60009828b800260a2a))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83000ac2ebc002b0ae3000ac323c002b03e3000ac1d74002b03d3000ac1024002b0653000ac19ac002b0bbf000ac00ac002b0c05000ac0024002b001503bd40076000a001d837c800760642001d8571800760102001d80a2800760116001d8044800760106001d810980076191e001d81f1800760482001d85d780076019a001d8068800760d0e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2981e7800a60796002985e0800a61512002985b6800a600e6002981ec800a612f6002982c9800a60a2e002981eb800a61872002984c881442002b06f9000ac03e4002b) (ReplayFast.packedGroup 0 0x1d86478007607c6001d812080076040e001d800e800a6002a))))))
def a22 : List (Nat × Nat) := [(3,0xd600fe072020009c04101c00c003a011), (4,0x3841a80c105d82bc13e084), (10,0x6b031a85041e00c105782000e004f02080c003a011), (14,0xd6014109604702200fe07803901820af04001c009e04101f00f0070030017008003a011), (42,0x3b51ac0cba1c50780144090011), (47,0xaa80e407083501a00cf06282bc10804e), (53,0x1ac0ba01c507f039015e07e038814409c011), (57,0xba05550960470078030016808003a011), (72,0xd601c5067030409c04c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1689 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1689 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1689 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1689 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1689 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1689 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1689 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1689 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1689 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1689 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1689 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1689 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1689 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1689 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1689 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1689 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1689 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1689 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1689 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1689 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1689 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1689 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1689 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1689 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1689 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1689 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1689 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1689 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1689 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1689 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1689 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1689 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1689 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1689 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1689 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1689 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1689 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1689 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1689 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1689 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1689 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1689 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1689 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1689 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1689 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1689 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1689 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1689 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1689 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1689 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1689 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1689 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1689 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1689 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1689 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1689 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1689 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1689 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1689 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1689 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1689 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1689 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1689 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1689 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1689 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1689 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1689 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1689 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1689 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1689 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1689 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1689 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1689 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1689 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1689 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1689 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1689 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1689 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1689 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1689 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1689 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1689 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1689 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1689 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1689 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1689 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1689 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1689 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1689 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1689 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1689 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1689 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1689 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1689 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1689 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1689 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1689 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1689 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1689 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1689 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1689 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1689 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1689 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1689 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1689 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1689 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1689 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1689 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1689 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1689 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1689 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1689 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1689 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1689 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1689 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1689 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1689 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1689 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1689 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1689 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1689 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1689 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1689 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1689 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1689 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1689 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1689 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1689 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1689 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1689 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1689 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1689 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1689 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1689 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1689 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1689 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1689 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1689 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1689 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1689 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1689 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1689 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1689 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1689 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1689 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1689 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1689 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1689 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1689 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1689 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1689 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1689 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1689 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1689 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1689 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1689 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1689 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1689 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1689 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1689 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1689 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1689 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1689 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1689 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1689 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1689 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1689 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1689 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1689 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1689 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1689 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1689 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1689 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11072) : outRef i%2≠0 → outRef i/2<1689 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
  · by_cases he0_43 : i<2752
    · by_cases he0_21 : i<1344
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
          · by_cases he15_18 : i<1152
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
            · by_cases he18_19 : i<1216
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
      · by_cases he21_32 : i<2048
        · by_cases he21_26 : i<1664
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
          · by_cases he26_29 : i<1856
            · by_cases he26_27 : i<1728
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
        · by_cases he32_37 : i<2368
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
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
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
            · by_cases he40_41 : i<2624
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
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
        · by_cases he43_48 : i<3072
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
        · by_cases he53_58 : i<3712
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
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
          · by_cases he58_61 : i<3904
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
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · by_cases he62_63 : i<4032
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
      · by_cases he64_75 : i<4800
        · by_cases he64_69 : i<4416
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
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
          · by_cases he69_72 : i<4608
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
        · by_cases he75_80 : i<5120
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
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
          · by_cases he80_83 : i<5312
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
            · by_cases he83_84 : i<5376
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
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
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
        · by_cases he96_101 : i<6464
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
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
          · by_cases he101_104 : i<6656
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
      · by_cases he107_118 : i<7552
        · by_cases he107_112 : i<7168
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
          · by_cases he112_115 : i<7360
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
        · by_cases he118_123 : i<7872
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
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
          · by_cases he123_126 : i<8064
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
    · by_cases he129_151 : i<9664
      · by_cases he129_140 : i<8960
        · by_cases he129_134 : i<8576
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
          · by_cases he134_137 : i<8768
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
          · by_cases he145_148 : i<9472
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
      · by_cases he151_162 : i<10368
        · by_cases he151_156 : i<9984
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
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
        · by_cases he162_167 : i<10688
          · by_cases he162_164 : i<10496
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11072 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11072 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11072 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11072 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11072 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11072 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11072 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11072 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11072 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11072 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11072 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11072 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11072 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11072 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11072 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11072 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11072 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11072 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11072 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11072 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11072 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11072 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11072 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11072 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11072 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11072 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 25, newAt (1664+i.val)<11072 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1689) : newAt i<11072 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
