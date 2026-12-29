import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8f7a3ce45dc40310084063d4035443583534350352434e3f68fae3cd07c4f9407b23c32a98ad52a023ea8f723cc2644ba98f6ccb70ff04000fec3fd2eacba32eb03432e9cba48f28986260c9940778987077098526101db0af43f40fb0539149052310041200fc43080c1011604501ae else (if page < 2 then 0x5615606151d51f560d581102440810323e98f1c35e561156953e23c607ed522900c16f05b950754054fc53e94f953da41436f4dc73738dbc4d80dc5907641390223fa8fbcb7e42f4b802ed90e22ec544d904a4078fe499b3e789964e0c99a3e7505445064118fe23ed8f7e4058fde3ec else 0x491d6354611194461d19090f978242610ab55e10a355cd75942995755dd242c9082417902e3fe8fc63e38f54eaf597e4363788df7378561f5b2a4359010ce133a55be3381691339d6c856e4b4c2d6d56f2d5168e2d556aa55b085320f956821055b35590845581d56756bc51d147854b)) else (if page < 4 then 0x903e4028fd63e78f654dc914a450913642f908e41a903a4018fd23e68f6244a516d45d51ad6cd517146a5b3146e5b3a44f9132428908a41990364008fce3e58f5e4384e413a14e453a05abd3a45ac577a912e44490b6421906240c8ffe3f28f923d64b156664b1966759a64375e6d22e else (if page < 5 then 0x7e8e1417ea5eb051e147e51d5ed151f1d9f4eb53b04ea9d2083a1b7c814e05f69b9a6d816205472d1cdd77edcf47be1c597c95ec86d8dec46bbda5476c1c527175a406d39c53713dc4e6645be36631b376b99af06ba1ae46b8d98666057ce5f46454914e451913a43490c242a909241b else 0x5ca38e8e423928e2622988a223388de3b0872e1d4874e1d6856a320834633e7f1632e7f31fc48cc235e7d79f668c5df6d7d7631c8d3231a7a422f68bb9e9b8bb5e9e8d69d48752dd478ba630f7125651593963e5941bfa6fe22c08af9b838c062ff6beda7354655188b0551767be2b8))) else (if page < 9 then (if page < 7 then 0x4f94f574f8cf564bb4f520588f4e247c91c051091a0d2030a0c081c306b4146047c11a921a2af53c583c60cd809601d7ec5fa17a05e5978f5e1577b5d9173d5bb16d85b3d6c35ac969759b958c54a54ea4b7519843a90af3ea4f5d3b3cdfc33b0bbe2d809a324b4866153840d0b581fd else (if page < 8 then 0x8e5a305771dd8a8b1e3477d3e20a7d020bd867e0b6763603c76119de80c19db66c1d7c6ce998965e96955d796945d757e543a178d5e24fa63e9577554317765d697572ee56c926896a9249d508541968f54156ac5a4168c043010d043917d45e4b46423d35c2ce908824b0f5c24854a6 else 0x2548b823a659d02234015243890f242490d241d35047bd0263148a6c5d5568b5e20054062155f601620750b619c4d5982f608a47b91ea47891d647491ce47291bc02d42dd44770ddfdd6eacb838c9a3218be493b480a2e824f4e7b3dcd3d339e12ab8d4639d8d4239c8ee60398b32399)) else (if page < 11 then (if page < 10 then 0x6a19a796e21a7f7fd5ff989a9aaf8b860fd83e637887699f45b9408809c0a8b0e724874e7cf3b4e500434ecd16b86454814f7d17e6ee59738b0d5c1920151a682dc4070d8027321dbaa57a818745a52c2794123c4a254954e010b2002496958a9b8c527179d451577d662918c2d3925d else 0x528038f309c03939e4e8639dcf173cc43c90f1c2850f3d3d14f7420c53294cd11c847b12692aa59612bd4ab52af11bc4f60db08ca7e1038e23a9cea75ddb966e55ffb89e1b9a89e627c6ac5aba80a5c7e81a1c820bd81a26f59bdc87de1f05b42269892e24d4fc1dd777582f55ad43da) else (if page < 12 then 0x2dc0aca4e589300e693bf8c41b9767d96473c9d48e0990b4005002fc0c00f8843250c8431d0cb3d1cf443d1897b25e891743350cc3d209182458f863d088f03745ffa0721abb70edccd0bc13146c49b2171556524a4d3d9267929b23801c73345a22533cd54094817d3ff93d55b754d5 else 0x257cb795b643380d3621e5f2127b5d0d29537bcbb30d3e4813c408c35178afc2370b280a4019c18c02985c882a502e52785d302a4850de5e7ecde0736bdd9221d9f0352cc08a01dc32904b648859d21e3101de4512f094c7fd9ff82b4567d46a956058095ac40a16c74d491f159e9591)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x457513e0eb8dd02e2470e42cd49e2aecdd24f148d24e34dca51608de82dcce27330adf05740c76b020c31640577279de187339f5f3624bb2143c95e41c86be50fcafd45d94b71a58227512537c40d90b623e451045108f811e432c3ce917c2d0d3a249a416a45b58af6e996147538a83 else (if page < 15 then 0x2715cfe6bb494518c4a6e35f0c5421b8ee23b8e02623858265f855b07ed046b7af964639ac498336cb526c593ba4f3d0e474959f98e814148d513d2865454c5d981d72d68acb1458914377a1e17dad4f502455fc5d2105e5ad095631fd0b945d4e383c60f841b6c3722e10bae0560f37 else 0x3adcec56ecd4488904cab2d759366b6004a629dad9629088e62a58a3610937605dd5046a8d4c3530626b77813c042752928134a6f23dd4b62b9cb423d7894b4ed53753c55bcf0f81492236c3bc1ab8f1688edbdb4de0e7a05c2393376614f4cd5b4f5a6c86d24d9fbb59ee2768b7949d)) else (if page < 18 then (if page < 17 then 0x4b6dcd34ef192178f806d01840ea1a7050252455fd1c350b04f2064e1b818504da543e5d48e7506e41892ba0b620c78f6f0ea8db02d9225e4e286c01ef58881fb9b716d7a0a9699cce42ae0eb545491547685ca37e5df634118b7d32cd4b5125c9383a892260608db441ccb1920a9b70 else 0x8cde1576a963408e5014120c21cc385deb64bd1d343669ce073015b48938a8e3324b6136107454310fe80bd13bb4f5d3c91a9d4aa7ab57118281b8a8ed94643dda20814bd750649527545a12de5d3c8f6458cbcf4cdc84e5128b414e757513b1093527b126649f5698156126c5ffe0ce) else (if page < 19 then 0x5a59d2437a60f65d8d6187ff079b3cf997837acbdc5dfa46d166567837ed288680c3ce0305cad25a176002398e03ae174e1c663bd72a231173ae25c7909e28896486c788d8997fba14a15f59418e3df676ec9cd48e455147c55ea07fc9eef8d0e15b659d90c7f1e32a815dece8cadfc8 else 0x50c1463013495b012c92a5f4c9a460a1d9b20a5a426b5817486c52ae002104700b8390422c5b10558da7270cec94e622f583f04c75f4973c459dcd957cc27d4ef99f75429b3088f0dd66e357797cc519b7d0df423ca43dc49593da5c4920051053cb89ecfe455652653cb8f704af0d7d))) else (if page < 23 then (if page < 21 then 0x8510e8a250515e2e203e16509d784df42e073b82ea73a5a9a11b08cc63618a024b9c8f63199a64e6cde72de91582e40af72ad91f74565cfd483956e4f0d1f2730cb8c33711f32a212a273fd7f003c44cc6344b6a4a7e1c17fa60f77321a8c668dd586e1d9d56e19c2f72b1cf23cfda07 else (if page < 22 then 0x1d5d6427880ad34ae94e449f045b332d06020292b268d125a1f418bc1f4893f73998d286adf1f534cb164e796de7fb0dcb2b58cc174518186afc32e8c501cb4e2dc8840be0a31f3055b15e9e345995f0d732d2ff00887981fc9d7177f107402b9f7a32794bb54ed5433a5065d2a70a6b else 0x458529949a93583680e2c092d9d67e18779780882110a44563c713598689e5c6c755f57ac996878d5e157c75ef25915f9627a20be4881ed772014bd206cadc48606b5457129a416129649414af65106864a79915452cabd3298aa95785c9a2a94b094df8cd245c8c6d2df16891ef8e65)) else (if page < 25 then (if page < 24 then 0x1a7869b1a6475658687f9613117334b077a457c56306345b21c821485e5d0841660bdd44fce0a1648a9806403bb0f88c9141fdeaf7bf5dd0365dc76675de038709f027d652052ee12973695e8a4f61f624a91f6f2c5d8f88289f277cf596278459ca21959146b85edf7889f46535cd5a else 0x50a4a052698ff94c291b3400c9c62f509e5341d3ea4c311bc280ca4d472554956413ee4c451c23549009403458d18545ee16a060f182457454fcfe1053846d2a9cb3226a4c742a88565055ca952ca4ad4414905320788082bd874c1cd04c111f06b760d173816e147a1e5d2c17ed55f9) else (if page < 26 then 0x453915521f504145411536d75149720517449047f1454515b384e27d3a91e9666842eb027905041388686918cc758000bd03018c962c8ec173b00bc12c54e6489538560acec816b991b376005a53a07411f3c54f170166c18b05ea31391ee313cd7a29a542747b23278a0227f8a05604 else 0x248e47a8d1d4654d1c346d16534657493468d1e34620bb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4544d9344b93a7737cdf02de868e452968b4af80d71e10cbc451cdac5ab8c7d217d1564999ce029f8aab3da917335c117b011c9362ba1c757c50acc5f217533f29b7f464d14d4550a7d51f8ae94538a663a19148452d1686ab5ce21c94c2d45c120736a57c936b51725cf84752fc5198 else (if page < 2 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91bd74536ba46f91be46f91be46f91be46f91be46f91bd16991bd13691be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f36ae46f91bd832362e46f91be46f91be46f91be46f91be46f91be46f91bc5f10004ab8 else 0x36be46f91be46f91be46f91be46f1cf246f91be46f1cde46f360a46f91be46f91be46f91be46f91be46f91be46f3c5646f91bc74d91bd29391be46f91be46f3178cdf91be46f91bcdf11ff646f91be46f91be46f2b1646f368a46f45aa46f45b646f91bc5e391be46f91be46f2c3246f)) else (if page < 4 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91bccb691be46f91be46f91be46f91be46f91be46f else (if page < 5 then 0x91be46f91be46f91be46f91be46f7e1646f91be46f91be46f91be46f45ba46f91be46f91be46f91be46f91be46f91bd15991be46f91be46f91be46f91be46f7e4646f91be46f91be46f45be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f5e3646f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f3c5246f91be46f))) else (if page < 9 then (if page < 7 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else (if page < 8 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f71be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f)) else (if page < 11 then (if page < 10 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91bc7cb91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91bd17191be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f) else (if page < 12 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else (if page < 15 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91bd16c91be46f91be46f91be46f91be46f)) else (if page < 18 then (if page < 17 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f) else (if page < 19 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f))) else (if page < 23 then (if page < 21 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else (if page < 22 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f)) else (if page < 25 then (if page < 24 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f) else (if page < 26 then 0x91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f91be46f else 0x246f91be46f91be46f91be46f91be46f91be46f91be46f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4b42332d088f103680c405bb405a025006e202d0128037680b405600dc405a02b012eb01680ac017ac07602d015f602d015802f580bc05a02bbc05a02b005f602f01680ae5211f94847652111ce037013801f380dc052027dc052027003c8421b8404201d00ce1010807c0330807c03a0198f84763e1198f8446f808403e017fc04201f00dc74233840ba02100edd00e805401b7404201d006c201d00a8036100e806c01bf80ec03e01b8403e01d00ddb01d807c037d807c03600bb603b00e806fb00f807403719088d9010806402f0807c032017ae03700f805f700f805c00f5c06e01900bee01900b801eb807c032017dc03e01900bfc032017003d1010804401344042011006d1008803c01b3c05e01f007cf00f804401f7807c02200f9a02d00e8036d00e803400b6807402200db403a00d005da011006802e900c802400b48044012005c8044012007,0xa5b0a450a2f0a0109d309a60978094b091d08ef08c208940867083a0824080e07f807ca079c076f0759072b06fd06d006ba06a4068e06600633061d05ef05c1059305660539050c04df04b1048404560429041303e503b8038a035d032f030202d402a7027b024d021f01f101c301950168013a010d00e000b300860059002c0000) else (if page < 2 then (0x67817c09e04bcf02f814409f7c0a204f007df028813c08f9e051027812ef814409e04ba204d02280366812c08a00da204d02580369611ba5843f5813c09600bd605b027812f881a40a2049b205102481168e10fae04f023801f3815c09e047a28487140ca045002e2815408a005c5032815408b8a0550268117140ca049022e28154092045ca055024811728134092045a084b7f80fc05e01ffe03f01b807ff80fc07601ffc07602f00fff01f80ec06ff80ec06e01f9d84be7612d9d84a67611f9d8476740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f0076032015006aec0f603b00ddd81ec07602bbb01d80ac0377607b01f80ee6e12d9b84a66e11fb703b80dc02f6e07701b809edc06e02700bdb81dc07e037b701f80dc02f6e03f01b809f880c405a029e203101780b65e12d97847e5e11d9784665a12996847e5a11d,0xa530a2409f509c70999096a093c090e08e008b2089c08860858082a07fc07ce07b8078a075c0746071706e806b9068a065b062c05fe05d005ba058c055e0530050304d504a80492047c04660450043a03d60372030e02df02b002810252023c0226021001e101b201830154012500f600c8009a0084006e00580042002c00160000) else (0x3f81c40de02ffe071037813f881b409a02dfa07103680b7881b40ca02de206d03580b6d214b8103c81c40d3c40d2049014f903881a4053e40e2069024f10348194053c40d2065024f903881a40cbc40d2067014f1034819c093e40e2069033d8427761097d8425b61094d8423f6108ed8423361088e102c8144043840be059028d7c28bfc0be04f00fff030817c03f840be04f00fff030817c09ffc0c205f02dd7428b5d090fd02e815403bf40c205d00efd030817409b840ba05500efd03081740ab840ba05b00efd03081740b7840ba05b026f902c8124033e40c205900cf90308164093e40b205500cf903081640ab840b205700cf903081640af840b2057024f10308144023c40a2049008f10308144093c40a204d008f1030814409bc40a204d024f1028813c023c40c2051027f1028813c093c40a204f026d380dc05e028013c09404600753819c06e02f014009e0460076781bc09e00f,0xace0aa00a720a440a1609e809ba09a409750947091908eb08bd088f08610833080507d707c107ab0795077f07690753073d072706f906cb06b506870659062b05fd05cf05b905a305750547051904eb04bd048f04610433040503d703a9037b034d031f02f102c3029502670239020b01dd01af01810153012500f70093002f0000))) else (if page < 4 then (0x17f094dfc23f7f08edfc2337f088ff03d81dc07f7d0bcdf42e37d0b0df42777d097df425b7d094df423f7d08edf42337d088dec2bbec0d605b01dff03d816c077fc0f606b01dff03d81ac0b7f40f605b01dfd03d81ac077f40f606b02dff03e81ec077fc0fa07b02dde42e3790b0de426f79097de425b79094de423f7908ede423379088ddc28bdc0ce05701bff03b819c06fe40ee05701bf903b819c06fe40ee06702bff03c81dc06ffc0f207702bff03c81dc0cf710b0dc429f7109ddc425f71096dc42537108fdc423b7108cdc4223c40d2051018f103681a40a3c40de051018f103781a40a3c40de06d028dbc28b0207f03881bf881bc09e02f,0x7d907c307ad07970781076b073d0727071106fb06e506cf06b906a3068d06770661064b0635060705d905ab057d054f052104f304c504970481046b0455043f0429041303fd03e703d103bb03a503770349031b02ed02bf029102630235021f020901f301dd01c701b1019b0185016f0159012b00fd00cf00a10073005d002e0000) else (if page < 5 then (0x1fe0bf057827ffc17e0b7057df82ec16e09ffa05f02f01760b2055026bec17609b01dfd82ec15603bbb055826c077f60bb055826ef41760ab01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bdb829c12e037b105782a4123d60bb05782aeec15e0ab045d882bc1520a7e705b82bc14f6e0af053821f9c1520a7043f382dc1520a7b705782a414fc20a104c82478414209d048f0828413a099e1050827c123c20a104f82777c13e09b047f0837414209ddb05d82741377609d04d822eec13e09d04dec826412e089b704f825c10f6e09f04c825ec415e091047e782bc13e08fcf057823c10f9e0af047822f3c15e091047e7827c12208faf04f824411f9a09d04682173413a091046ce824411a0859d0488234117620a9048822724152099044e482a4122089c904c824411352099048822724152089042e482441120858103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe141bf84eefe137bf84befe12d,0xb2d0afe0acf0aa00a4a0a1b09ec09bd098e095f090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b101820153012400f500c600b0009a0084006e00580042002c00160000) else (0x21400b0107e83e41c30107f83e41c30107f83f41c30107f83dc1bffe0fb06d82eff41f60db05dfe83ec1d60bbff07e83ec177fe0fd07d83affc1ee0d705bff83dc1ce0b7f907b839c16ffe0f907b82dffc1de0cf057fe83b41ca0cdf907483941530107083741a3fe0df067827ffc1be0db067ff83841be09fe106f833c13ffe0e106f833ffc1c20df06bfe837419a09dfd06e835413bfa0dd06a8337f41c20dd04ef0837419a09dfd070837419bfa0e106e8357f41ba0db066f08364192099f90708364193f20d906a8327841b20d504cf083641aa0c9e106c835c133f20e106c835f841a20c9048f0834419e091d10678324123c20d10678327841a20cf066f703781a00cf065031811dde0df067813fbc19e0cb027e8833c11e04fef068833c09fda0cd06282374419a0c5046f6834419a0c5ed066832c18bb60cf065822fac1b60cf065f5836c19a0cbd906483141139e0c9063821f941aa0c5022ea833418a045e506a833418baa0c90628117341920c5042f283341920c5,0xbd20bbd0b8d0b5d0b2d0afd0ace0a9f0a700a410a1209e309b409850956092708f808c90899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3a80e79012fa039cc04bd80dc0679405a025b404a005b4052025aa01d00ad500c80572015002f40320159601b005d600d005f80340173803c00fe009003c500a8016a00d002c500480178b1c0f8a0c4e2811202081ff03ffd81efe40f3ee077f503af781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702bea8157440a39604bc7023df80fec40635a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c68036240130e007,0x5ee05da05c705b405a1058105600540052004ff04de04bf04a0047f045f04410421040303e203c303a2038a0374035e03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xe7072fd836c197b20d704bea831412bb20d5062eb8357f417a09dfd05e82eef417609df905c82a7e41720b7b905b82a7d412bea0a5a504af2829410bca0a9052d4829410b3a095042ce826412b3608d045c582161c10bf40ea055fa075032f903a8157c81d40cbf40f2075f606b015fb03781af781b40d7bc0ce027d2067013f7034819f4819408bac0cfac0cb9c0cb6c09601bf605d02df702b805ef81640af5408a015ea055022dd02a8117a81640ab640aa045b6057b6055ae055a201900a804c02401140094406201500980480228012880c403201300900450027d01e80b7d01d80b7c80e4033e4072029f203901bf203700cf2037014f500af5012ca015ea03d,0x818080307e107bf079d077b076607440722070006de06bc069a06850670065b0639061705f505d305b1058f057a056505440523050204e104c0049f047e045d043c041b03fa03d903c503b1039d037c035b033a031902f802d702b6029502740260024c023801e1018a0133011200f200d100b0008f006f004f003b002700140000) else (0x10007f03d01d80dc03e01c00dc06402600b4001fc0f407603700f807803b015006b801a00c005802781380910470230041b80cd05e0274134085b781c80b405602a004a1a022009002800c004bc81d007803801900900297d03a00f007003201200525a07401e00e006402400a5c40e803c01c00c80480148f81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20a80145a82bf82700396a0afe09800c72c38183900c9b68d620d402a75639683a80d55501140840050012aa022810c00a00368832e8320091dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f3571a1f44197f4319771b17ef1a17e6fd174efc1746d315feaa02181080060025c416e07903a01c40dc05801f00dc06002f0155f810007f03e81b80bc03e01df702ec1600af053023bf81f80f007083781b80d006002837017209d04d02327407a01f00f007602a00d7f03c01de0ea073033b8a0e5066f141ca0c98f013c07c02000f806802d7004001c40d806102780c005fc506683263c05e01f008003e01a00b58010006102f01700a00209701b807c03001780a804d7803c81d80e807102c00e2c007903881840bc0580280082e008003881b00d00500187e83d41abfa0f5072fc83d41abf20f5072fe83e41ebca0c5052f6839418bd60e5,0xee90e5f0de20d650d1c0cd20c880c310bda0b830b2c0ad50aa30a710a3f0a0d09db09a909770945090608c708950870085a0844082e081807f307ce07b6079e0786076e0756073e0726070e06cf063705d3058a051a04de0487043e041b03f803a1033d031a02c3026c021501be015a010300e100bf009d007b0059003700150000))) else (if page < 11 then (if page < 10 then (0xd0058028012208e04468028012208e0460223401600a00488238119a00b00500244118088e106f03701b00d00504001c20de06c03401410007f83d81dc0de05f5c02c01520a60520223e01e00e90730390191f80f007683a81c80acf007683a81c80cc0564001fa0fa0760372000f9074035418a0b8e2832410bac41aa07f030817eaa007c02200f0024600c205701b8080032008e201840aa01f00e80663803b00f807403200ce80703bc02000f2074038819c06f0007d03a01ac0760300168092f008003c81c40ce05801bf2035019006e0290138048014004e282dc06f7003881ac0d005002780c005bc4059f1417603bbc02000fa07903b01a0071d58e06071036819808a02df506e028013a08cfd07a83301900c50424001fe0e106a834019e0c5e2819409bc08d63c406281175813c09804b821bb817c0b005782a811ddc0be05782a814c08eaa800a00300123806102a80ec03e01ddc05e028013a09a04677037819e0cd063023809d55010a00a0035c0100071037013c09a030016f803a01800b805702b01520a605200c3f41aa0bc05c02c8148099eac70303881bc0c802fb802000e206e03401340617c04001f40e806c02e00f2fc08003f81e80e206701f00de5807103280f006002d0154e0170088024010007802800c0049b01bc0ce03e01c00dc064016eac70303881bc0c804fdc05e02741320910465f010007d03d01c40ca03ceac71707281fc0e206f9601c40ca03b01780b7ab1c0c1c807903881a80d39a0c90520264118085eac70307201c40da066016de00fa07903881240330007d03d01d00e206e03601a0078030,0x1298124f120611bd1174112b10e11097104e10050fbc0f730f360eec0ec90e8a0e4b0df40daa0d600d480cf10c8e0c370bc80ba50b410b2b0b080ab10a580a1c09d3097c09590941091e08e208990850081e07d4078b07350703069f062205cc0580052904d2046e041703a8034402f802af0258020c01c20169012000c7007d0000) else (0x5f010007d03d01d00d803c8e017007801d00d00500195c03001740b405402600721804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00c00520260124b00d803c01800b40540249601b007802d01500900192c01e00c005a02a01200325006801c00c00520240044b00d803c01800b404800cbc02000f207403401600717804001e40ec07403400e220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c00c8c016007002000c8058029c20dc06b83401920a004fc7007802000e806802800c8e017007802000e806802900070837819a09d048fa03701b00d506202537017809d04d0250119b80a004e826812808c8003841bc0dc0680282020fc07c03c01c00c0dc05e028013a0940464041fc0f807803801810107f03f01f00f00607402e01520a60520223a01700b00548290111e80ec07403941880a4f006002c41580a80487803001620ae05602a3c01800b105702b01214a035013809804b0055180ac04e024011c00db80d0066832818808cec06e034019a0ca0464001f20f607a03a0171f20f607a03a01b00b8be02000fa07a0360173fc1f40f6077037817dfa0fa07a03b01b80bc8003f41f40f406e02f2f407e03d81a80b403af806c83581a80c804c7003641ac0d406402629405a027013009600abc02000f207603401625806c01800b405400c,0x141b13c4136d131612bf1268121111ba1163110c10b5105e10070fb00f590f020eab0e540dfd0da60d4f0cf80ca10c4a0bf30b9c0b450aee0a970a4009e90993093c08e5089b0852080907c00776072c06e30699064f060605bd0574052b04e20499044f040503bc0373032902e00296024d020401ba0170012700de0094004a0000)) else (if page < 12 then (0x23c06102b80f806e02000f806a3005802a80dc04001f00cde00f207603a01c40b00378c016006e02000e806402d1c01e008003a01a00c8032f008003c81d80aa04501c4001fa0e106f036019e0cde105e027413409404671419a0858003841b80d8067828009f28038819c06e0300148092f808003e81b00c205501e4600b0037010007c032008bc01fc0f207102480dc0332c01e00c005a02a00880165a04a015006801c00c005de409402a00d003801800b9481d80dc068033811804d3b03d01b80d806b02500aa5e07a03701b00d604a0154b40f406e03601ac09402ab881e80dc06c03581280557903a01b00d006502200925a07403601a00ca0440125c40e806c0340194088024bc81d80bc05802b811802d7103b01780b0057023005a5e07402e01600aa04400a5fc0f406e03601ac09402abe81e80dc06c03581280557d03a01b00d00650220092fa07402e01600aa04400a4640e805c02c01540880148e81d80dc068033811804d1f03a01b00d006502200923805c01d808003e01d00a5f80fe07d038813c07601ff907083781b80d00504600b001f00c804400fce0c905b82a4148088ee05f02bc1540a904770833417809d04d02463405a00f007003600abb01e00ee06602b00db7c13c09c04d822ba815c0ac055822b7c130097047f1019e04fb8033c100071036017c09e030bc02000f207603881940717804001e40e805701c005ee008003881b00d004f0184600c205701b80800320148c00dc04001900a004400f7c04001f40e805b01d80773c1920a604b0238110087bf01fc0f4076038817807d5e03f017c0b4056027007a3005801c006402c01400443809c02e008003c014006b401e00d206603201200517804001e40ec07402c00e2fc08003f81e80ec06e02f5f810007f03d01d80dc03e,0x14a6144213eb1394133d12e6128f123811ef11cc1175111e10c7107010190fc20f6b0f140ebd0e660e0f0db80d610d0a0cb30c5c0c050bae0b570b000aa90a5209fb09a4094d08f6089f084807ff07b5076c072306da06900646060a05ce059f057c051804c1046a041303bc0365030e02b80261020a01b3015c010500ae00570000) else (0x1c403f819c07003001780a802de80e206b01f00ec06002d012006bab1c0c38817e04001fc0e206402f47007602d010007403200b9600ec06002d0120074017fa0f4075837019a0bbd620f00385c0100071037019c0c20490186b103501980c97004001c40d0067030813c061ac40fe05f02a007f8808003e819406002d00dfa03600f8076030016809003e00beae6b1d62023d62013eac7030be02000fa07103301700770007d03601840aa05001e00800330006102f015c0a00370100064029c409b019c0ae03e0130066fd17442500ac05400dc06002600455408e00ec05a02b0100074034006afc0900084001fc0f407103380f806e03001480235883800c15500520110050026aa0538220084037017809e04d02280c00400110025c010007d03881940a004901875638181fc0e206f03255400c8044014009f9073833c1920b7057f101f20c905782a4133f40de06e036c1940bb04ff101f20c9054827413336033815c07c03801b80c804c01ff90708274132096e406002f81680ac0540270078025c20cf05d82bc13e09dbf02000fe07d037016c09e03eaa804f008803c009d58e0655409701b80c803e01800bc05a00e0024400a004f01800b4040011005c400a0030010004401c005ed4703d6205a02b0153e41ec0e806a83241717c04001f40e804d02280f001bc20de06e033c1920a004cc780c205b01f00ec04001f0074780c205b01f00ec04001f00b7f83841b80d80680283f41c20de06c0340141c408f01fc0b602000f806758835c0b4054c6c0b605700d805d97c190048d120ce0276890660132fc02a0051b6c1b405ac680b601b63405700bb5883581a805602a687067033009c04c,0x135512f11282120f11b81161111810f3108f105d0ff90fba0f630ef40edc0ec40eac0e390dc90d590d020c8f0c1c0bf70b7a0b550b160a6f0a0b09bf0980093708ed0897084d07dc07a0073106e80684064505ab054704f004d804a6045d03f903a3033f02db0292024901f201c00181015c0137011200ed00c800a3007e003f0000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x17c09602000fa06b01d80c005bc404001fc0f406701800bc05b7901800b405402000e8068019fc0fa07403881b009e03b00fce80fe06b01f00ec05a01a9601b006002d01200740230007d03d019406002d0155f00fe07d03a01c40d603cb002000c205502800740337e03f81d80e205b01d807ef007903a01c40c204901c4600b0037010007c032014bc02000fa07902c015c06f7e04001fc0f405701b807ef808003e81b00c205b01dc600b005701b8080032014f6077039c19e0c905b82a6f808003e81b00aa01dfd066828013a09a048c600c205501b807c0332c01800b405401d002d140a801c00c0054009f20e50548298111fa0e5066832415374813809000e0042e902601200180085d204f026003c018e106d82ec13a099fd06a82741340918003f41ca0cd04edf823c0bb05b82000fe07102780ec06e02000fdf02580bb04001f40e203b01800b40370007d03a01c40d603e01d80c005e00ef206e03380f806e03201800bc054016bc04a016e08003c819406e030014cb023803001680a804001d00d0046000fe07d03b01b00b804f01f00ee000fa07a03081540a003c0100066f812c04001f40e206f03580c005b7e04001fc0fa06b02f013c07d1802c015c06e029010006402310038818406002000880380117e04001fc0ec06e03580f80777e03f81e40e206e02f00f806ff40e206801d80dc05e02d014dfc10007d03d01b006002d0154001f40e805b01d808003a0149701c40d603e01d80c005e00e8003c81c40dc06501d80bc05b1c030816c07602000e80523c05e01d808003e0160074b0076030016809002200b9601c40d603b01800b40497c04001f40f206b01d80b6f008003e81e40ae03700cde010007f03c81d00d0037b802000e206e036012408a0309601b008a03c01800b400b7004001f40e206802780c005bb80cc05e02b014009d04a0240109b80bc050027413208cd6206102f815009fc407c8246aa071006002f016807c03a019,0x1679161515b1154d14eb1494143d13e71390133912e2128b123411dd1186112f10d8108210380fef0fa50f5b0f110ed50e990e5a0e1b0ddc0da00d640d270c8f0c110b940b180aa70a3609c6095608e50881081d07b9075506f1068f062b05c80564050104aa045303fc03a5034e02f702a0023c01e50181011100c8008900660000) else (if page < 15 then (0x2e8037817c0bb04f8258038018e283841aa09f048eb0278130097044c780c205e01f00ec03e01d00b5d00480042e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a4045b20d505e02e01640a48003e81e40ae0370100064029ac43880fe07c03c00fbac40e77004001c40dc06c034013c09bfa0de06e036c1940bb04fde02e00f807602000f807402800efd07d03781b60cf066826a000e106a833c18a0a0027d8010006102e016009e0208f018409e03e010007c03400ebe02000fa074036013403b6004001840bc05c02800677c17409e04d822a000fa07a03c81d80d806801e00e2f008003e81e40d005701c5f010007d03a01c40d603c015f283241600a9048e5f0e282172f87141cbf40be05d82a813403acbe1c506ade010007d03c81a00b00388083e01ee0d605f82db8a0c0028803f2f87140cb1802c00e004001900a001f5881e40b405900cc600f205501b808003e019d6212e03d81dc0dc06401f00c005e00eb704001e40ca03c01b80c806002900a6b102f815009e01f8003e41e80e706382e3fc1fa0f9070836c13b97c18a04c0240116aa013c05e00f0027703981bc0d6068033c1940c802775638183981c8066032756381955038808003e81c40b802d014f5638185e01c807f03c81c40d406402c4001e40ec07403400f806e032013005b58955038817f03f818405a01f00ec001fc0e206702f00dc06002f015756381871028208003e819806002d8003e81d00c205e02d81400760208003c81d80e806801800a404c0248003c81d80dc068033816008c026f403e01d80c005a02a00f8074023b807c03b01800bc05a0240070032000fa07a03a01b007c03b015006b5887102fc08003f815003e01be204b0238030016808003a005e202000fe07103580bc05a024,0x1492142c13ef13b3134f132a130512e012bb127f125a123511ec1189113d112510c1106b0ffc0fa60f4f0ef80e940e3d0de60daa0d3a0ce30c7f0c430c1e0bf90bb00b8b0b340aea0aba0a950a3e09ff09a8092808ab086c082207d9079a075b06eb069f061f059f052204af043f03cc035c02ec027c020d019e012e00c800640000) else (0x174013c0900308086e80278130090010ea83141780a004e82335885f82f80f004001fc0fa06601f00eff41f40e506e0334179ac42c00f804001840bc05001000775883f41a80d006782800f205900cf101dc0b0057827c109920910450226bf00dc03201700500133c13e08f0426482a4114089cf048823c1095f8aaa012cf057823c1095e09104782122810c084d6217e04001fc0dc06402f015007c037cbe1c5002e5f06281c40a204f022ec02801320960446b10bf02000fe07d03701900bc05401f6b10bf035010007f03c81b80c805e02a00fbfc1f40f9077037817dfa0e104e82681337804001e40ca05802280e2e008003881b80d8050014c001e40ec07103601a00b004f0187b03b81ce0d9064831414d1e02f00f806e01f00e80680330006102f016c0a003b01000740297e04001fc0f406b02f013c07dc408f01840b601f00cde010007903a01840ae03700cdfa2e882b01500258003e81d00c205b01f00ec04001f00b756381847c0fa07903b01c4076038bf02000fe07a03c813c07c0378003881b80d004d01c00c00520260127e03c01c80dc06803341880ac0464001f40e807103580ec06002d0065f010007d03881940b803cbe82dc10007903a016007803701900800320148e01840b603b0100074019c404001e40d006101800a4048019008c001c40dc06802800e00600290130092000fd072837018a0bcfd07603541a00cd0648232000fe07a03c81d00bc05801f00df5885801f008003081780b405001071409a005d621c407f83f41c3c401f807f880bf057fb02f816e0a604b00db880fa05f02f011e08bcbe1c502aff03e41ea0c0008c600b005501c0080032016e202fc13fac41f006102d01640a9c407f82ff2f87141980c8eac7030be02000fa07a03a01c40cc03c,0x1471143213f313aa132a12e1126e11fb11b111821136110710d810a910841055102610040f840f5f0f130ed70e570dca0d810d450cee0c970c270bd10b6d0afd0a990a4f09eb09ac092f08bc085807db076b06fb06a4060c05b5053704ba0470041a03aa0337031402d502b2028f024601fc01d7019b0144012100d500b200800000))) else (if page < 18 then (if page < 17 then (0x3c01800ae05602a00639a09f04e8247b583f81f808003c81d80dc06802f00f8071a80cf05d82dc14009f0427e83841bc0d0064827c13355023c05e01d80dc04001f0070012000e407103701900a004d01f00dc05e02d0090038009ac4aa811e042015009e03e01b808003e004aa8110042014009e04501800b4040019008f5638184b80e206401d80dc06002f0076b10e285f00fe07d03881a80cc05601e7f83b81cc0db06b034019e0cd064013aaa01f40d806102800c005a02400e8046000f2076038819407803801800b4055f40f207603881b80d004f02680e25011801800a404c02000c80580235502c205e01f00ec03e01d008e802dc13a0990488238110084bf02000fe07d037019c076037bf02000fe07102d813c07c03bd621c40be05e00fa0790388192c007903881840b605802800822007103080c003a011006001eaa04b00d803b01800b4018006d625540e205fc0fe06100f80678817009a02d014808003a01aa003c018007c03a014008802efe08003c81d80e2030014809ba80c005a02a010007403400ce204d80f205701c009803f1c030815407802000e806a000ff07e83901a80cf05f5e010007f03c81600aa0378e01f40c202d00e80680232c03e813406002d0120047781760b7050027c11c084b801e40e206c03080a4023c407d02f015e09f045ed833414009d04c822fd81ce0cf06482bc153c407b02e015209f043e8706601f40ba05600ec700c205b01d80740338009e04c02400c2021e204b80e206701780b78807f03e81c405e02de203d815e0a904b7e833413a099048f101fa0db055027e000e106f03601a009db8834014009104701b00d003c01c00c005a029f407603701a00ce05e02e016c094046013006be81e80e806c01c00c806002d012008403bc0c2fc0e404001fc0fa066032017809e03e8f017806e02000f806801d0007903b01840bc050010006402ddac3880fe07e00838803f017dd0016809402400a0034e80d605b01f00f007602a00fde025008003c819c06e030014f102f011804001e40d00610100066e008003881b00d00610180047880fa05e02bc13a08b,0x184e180517d6174916f3169d162a157914ec145f13df135f12e2126211e511761105109f103c0fd80f740f0e0eaa0e460de00d7a0d180cb60c520bf00b990b420aeb0a940a3d09e60990093908ef08a6085d081307c7077d073406ea06a00663062705ea05a00508047203e9035c030502950256023301e70183011f00ae004a0000) else (0x3fc1de0e4067f7839019e0afea05f02dc1640b0054829812c088da06b0353a81cc0e4aa812c03600ec06002d0088017880710188047fc1f20f4074036016fc40b8058027408003881ac0c205b02800f8060020e203fc1d60bc057826b88033e2039019e0b005782475885800f207103081600a8050010007f8419a0bc05802a413a091e106682c015e099048e5f05802bc14009904881c40a204dfd07d03d01d80e105e6b10e202000fa07900f8074033c409d01fc0b602a00ec780c205701f00dc03e01d00d71010007f02d80a804001f8f016c09e03e01d808003e011e204e80ba05b01f00ab2f07102800c005400c0051740afc55408c027813009002c00dc015c409b01d80ce05702380f8071ac42f008003e81e40d005d02d00e2f008003c81d80b005501c6b108c01680920370100064023c401ef101fe0fa06f02c415e0ab04f826b5887101f207c0307101600af054e002f013c09d04d02601280900466b10e203f81f80f807870303e81ec0cc06401df1025c06e01800bc05a026ff07e83d01d80dc05e02eee8155038811802c00e005e02000c805801fac438812f03e81e40e2064ff06a033c16e0a004f8212e008003c81c40dc04f02480c2e007903881b809e04d01800b7fc1de0cf018eb10e204640fa0790388193c81c40c205b02c014007602000e8053ab1c0c2e00e404001c40dc04f02480c005b7401a80cf05f028010801e00e7b03a81c80be05b82a412c036cba1c5078014409e011bf02000fe07603881ac07c03bbc02000fe07902a80dc033ac42f00f804001d00e206a03200df5887102e207d03c81c40c997818009e04c02400430006102f01540a0038010006402d5fc1780a004e826811807c02600880310007f03d01c40dc06c02f014007c030b801e40e206e030812406197438a0e502add204e02601200150085c0100071032813c08a030ed610007703901bc0d405f01f80f1f20f607a03a01b00a9,0x161e15ef15c01550152e150c14a61476142d1388133e132812de125e120811bf114c1103109d10530fef0f980f340eea0e910e110dad0d3a0ce30c7d0c670bf60bb70b870b170acb0a7f0a2809d2094508ec0896083207ce079f074606ca063d05d70574052804c4046d03fa03a1035502e5026501e80191015f011300bc00490000)) else (if page < 19 then (0x35887102f00e003c81d80abc405782a41236004001840b8058028007e000fd07a03c01c80dc06602f015997438a0cc06401975881fc0be054027fe83e41c20de06802835885801f0080030817809a020008cb00de06b01e00c005a024e407083501a20cf06282135881840be05400fdd00e2038403c01cd6207903881a80d3ac4ba0555d621c40bc81c40c202f0168078021ac41c20d906481580a9d58e061c40bf01fc0e2064030807ee008003881a00ca06102680c31413a091046821a000e206e03601a0078030016809001974025c072037019009e03e01b80c005e02d0090013901a80d006783141600a004c8247b583f81f00b604001b80bc03e01c00dc064016cba1c50428196aa013c03e00f0027101fe0f607403901b60bc057829813a0970425d00e202400c2021d620fe03881bc0c91c030816c07602d00e8047880ff07e83e7880c004f8264123fa0f907083781b40cf066fc83841ac0d40678274123fe0fa07b03901a80cf05f7101c209f04ce002f816e0a004f8267fc1f20e4070835019e0bee203e41c20c0008f101c209d04cf7039017c0bb05802bc11c0848003e41c20cf0668282000ff07c835019e0bb057dd00e20078038010e406782f815e0aa0530213880fd07c8387841ba0d604ef083581760a004e82338809f04e8247880ff07c8387841bc0d6067832418a09d04c8117880e104f8277e41b40d904cc001f20e106e034019e0a0e2033415e0a004f8277fc1c20df06a7f83bc1c80afe406f034019e0ca06302bc109a80cf05f028013e09d04270837c1a809fe106f835019fd40e405b82a414fc407f837c1a80b8053026ffc1be0d4067ff837c1a809f,0x131a12c11291123a11c9118a114b1102108f10380fe20fa30f640f250f000e8d0e410dce0d6a0d2e0cb10c0a0b9a0b000ace0a8f09f709b80979092208f208b5085f080907b30783073a06e406a70677061405ca0573053404de04ae047f0436040603d603660336030702b002660237020801a5014f012000f100b5005e002f0000) else (0x7030be03f010007903601980c803c01df030be03f010007903901b00cc06401ddd00e2030012202200b8028009dac38813607f03e007c02600b57e01b807c02e00a0025d00e203840aa015d621c407c02040e37403880f605f029813c017d621c407802040fdc407f833c15e0a904f825ae008003881b00ce0610180046dc14009904a024410f3209104502272e87141980c8002ff83f01f40f007703801bc0c005f02dee007903881b80d80500184e0110078024010007802800c0048003e81d00d603b01800b40535501320910448018009c408e008003e01d00a00335885e010007903881a00c205a01b80a758974838817c08f047013c09c04802000fa06101f0080021d80c005a02a010007c03a005e2018404201fba01c404880700317403880e10480087b585e01fc0f804001d00b0037e106d0364193f80f0076833015974023c09e04c015c09e03e011008001ddac1f80f804081c7b59d58e821c404081875885c0100071032013c09a030016f2035019e0c5058028013a091ee07203841a80cf066823809d7e02200ac04e02400a00300100022f008003c81a00aa04501c7141aa085cba0cc06403140aa045cf06502ec15e09a046022e000fd07a03981b80c505e65e06002d80fe03f00ffe838417809d04d0244119c40bc03f41c80dc06682000f2071033fe83d01cc0cd06482ec15209db805b810007e03881b00d406803300c005dfe0fd07a039819a0bb04eff83f41ca0cd05d82765007903380dc0600290124b00d803b01800bc05a00cf207403881b80c204901c00c3ab1c0c2f00ff07b839016e08003c81c40cc038d621c407f81f00c1d58e0617003c81c40c806102480c005f7e04001fc0d605e02780f80777804001e40d006102a80e2e807101f20e10606362e8871016002e01465f07b03d01d00da05b81e00910007f03b01c40dc06c02f014007c030e205e025008003c81c40b00290127102f012804001e40ec071014809b5887100fa07903881b80ca030ba01c407f83e41ec0ee06a02c415e01e,0x173b16bb163b15d5156f152314e414a5144c140d13b61352130912da129b121e11c7115810f510a910520fd20f110eb00e800e410e020d9c0d6d0d310cb10c720c260bb30b500aed0a7a0a230a0009b4095e090708bb086507e7078406f906a3065a060305ac054a04b0047103f1038d033602f702ab024501c8015700e600800000)))) else (if page < 23 then (if page < 21 then (0x4001fe0e406f035016e0afd621c407c8180041ac423c06102a00f807602000f807402d2c06782f815e0a904701c40ca03c01800b67406b02d80f807803b016806a5807103580ec06002d0067f833c17c0af0550298109fa0d806a8334192094bf01fc0f4079038817807c037aa811e08e00f8076037010007c03a0110057101a00b0057828013e091aa80bb050027412208400c8054015fa0ec068033418809d048ed03501920b704c825011174038811e04f024407c02000c005801d74038811c04f02440b802000c0053880ff07703501a00cf0668244109c407703781a80d0067833411c084ba01c408f027812205e01f0080030016e106682ec13a094048c001c80e106a033c18a09d0488213841a00cf062827c122085cba1c507f01e40ee05a01be5d0e283f80be04f00ff1027412c03580f806002d012006b5885e02580f804001e40e206403081680a803b01c00dc06002de205c027408003881ac0d003e018006b5887102f012c08c038010007903880c005a02000ceb108e03800ac05401d80740337e8ba21c409704b01e00c906002440e206b01f00c005fac42f012c04001e40ec071032016007603801b80c005bc4070833c13e091bf02000fe079038816c07c03b01b80bef008003c81d80e2057024de01000790388154092038d6217809702dc10007903881840b405601f00ec07003701800bf841b40c905b82641233a035816c07c03c01d80bc0356004001c40c205802b813c03bd58e0617809703fc1d00e4067832416e08003c81c40cc06401f00ec070030017c600f206101b807c03a019cba1c50b804041c20d503881b809e030e406a033c18a0af0548280123dac1c20de06802800f8078eac7032aa04b80dc06401f00c005e02d00f801358974023c09e04c015009e03e01d808001dfe0fd07203841a80cf06282801220848f017809e03e017808003e01acba1c50b803e01aa08003881b809e0308003fc1f20e506282dffc1c20d50680314141c508003f41e80f007203541780acff07e838419e099048e802c015e0a004e8244111f00e106a033c1920bb05c02c81520a004e824410bc20c90548280132094f0068030015c0ac050024411c08cdc06282f014009d042e802a41400910470233880e106a028013e08ed506282a4140099048f101a80cf050027c1232c03d81ac0780300168093841ac0c505d8274122086,0x1b1f1ac81a891a09197e191a18c3186d182417c0173316dc1669161315bd153d14ca145913e81368131f12ae125811ff11b3114210740ff60f4f0ee90e350d810d440cc60c6f0c180b4a0b010a9d0a39093708e0086007fd07a4070a067d0600059c051c04d20489041803cf037902d5028c021c01d3018a014000f700ad00560000) else (if page < 22 then (0xaa8110030812406002d00f8046000e1068033c18a09d04c813e000f9070835019e0c504e82678817803f81e40c202000f80672f87142e008003e81c40c8030c6c5f907f03001740ae04f00fe000f207603881b80c20490184001c40dc04d016808002200ebe01f40f207103080f005a01deac7032aa07102f207101680a6e807102f20e104c80c005a011d621c403e81e40e206e02800c39c18c0c5054825812208e043fd03a01c40d006102680f006155022208501d80dc05a029008f141aa0bc056028013a0900424001c40d004d01e00b4052011d621c408f01840a801f00d005b8419a0bb05802bc13a091e406782f815e0a90488212000ff07703781a80bb05bc001c20d4067832414009de205f80fe07903881ac07dc40b082000f20550100066f008003e81e40de06701bf030e2047c0fe079038817bf41c20d7068033c1920a0bf01fc0f206e03080dc03fc403a01840aa02400f80665807102680b405201de506482dc1520a6048f6b0e2038419e07e03e72832416e0a905302225803b01680a402200be204001fe0fd06783378811e00f8074022007bc01fc0f206102a80df601520a004c82501232c03e81c405a02a014f141ec0bb05b82bc15355038802f01680a40232003000840380180084800c002100f0070021c20b7057827c133c407c83300c2051f9070830013e09dfd07c8384132091e283901bc0d4068033c17c0bb05b82bc13a08401d00db2e87140c8054026012004400a0030012c008003c81840aa04d01000465807d02680c005a02a008f101e80e505e02a4129c407a029013a099d6217809402dc10007903500dc060029aa811e02f00ec06e02000f8044009c00df06a833813dac42c00ff07002ec100071027811404001dd6265d0e285f81aa08003f81f40dc04f01f65d0e28214098048cba1c506a8130091dac3880e103c0082f812c08e02ec10007d03880f0076030016808003a019008eb10e205e01fe08003000f004001d00ceb12e91554130018,0x16c4165e15fa1596153214cc1466140313a0133c12d61270120a11a7114510df107b10180fb20f5c0f060eaf0e580e010daa0d530cfa0ca40c4d0bf60bac0b630b170ace0a840a3a09f009a6095d091308c9087d083307e907ad0770073406f8064605c60562050b04c1048404040391035502c8023b01fc01bd017e00bf003f0000) else (0x6b10b802000f2071028013c08a030016e5d0e285c01f00d504001c40c804f01875638185c0100071034014009e04501875638185e01fe0f807803b81c80e006f030017c0bb05b82000e807101c00df5887102fc11e04001fc0a802000feb10e205f82f00fe072038410007101f00e004155022005002781140600200088023341920a904e8217880ff07c03c01c80e006002f015e0a9050827eaa04b022007102680ec06002d0100047880ff07e839019a0c905782a413a099b802000f20710360124060011aa8110038818406002d010006402200eaa81100388184092030016808002200eeac7032aa04b025007103300f007603801800b4052024eac7030bc03fc1ee0e406782f01760b705902bc15209904001e40e203801bff83e01ec0f007703901c00de06002f81760b7e203fc1f20f0072038019e0c005e02bc152099e203e41c80cf06482bc1540a90457101c80e1067832415e0a604f813bf41d60be05d82c815409ae203fc1c80e1067832415e084e203fc1fa0e406002bc13e099e106a02ec16e09d04cc001fa0e106a034419e0c50500277fc19e0c505d828013e09dff07e838419e0c504f827409fc407f83ec1f20e406a02a413f74038809d00f0063880ff07e03c01c80e006a033c1800a9bf45d109602a414a07d03880ec05f0007e83d01b60bc04dc001fe0fd077039c1c20de06c832418a0c005e02b81580a904865d0e285f81f80f806a033019008003f81b809e03eba05540e20478238118088038413a03e01c00c0023d58d621c40bc03e00fa079038819007002f00f80678187102fc17809702000fe07903880f807002faa81c40bc04b023008003c818406002d00c8046580c905b82a414c08803881ac076030016f5638185c01c807d03c81c40d406602780c3ab1c0caa812c09401c40de03c01c00b40539742e00cc06402000f2071037019009e030e061780b801e40e206102480e006e030d6217e06a02000fe079032015009e03ee283e41c80cf05f02ec16e0af0530212aa071023c118088014006001f00c80472e87142e008504001e40e206e02780c2000ff07203841a80cf062828013a084eac7030b802000e2066032014005e02dd621c40bc02000f2068030815003a019d621c403f81e40e206102c014004001daa812c09401a007603001680a403a019ff072038419e0c9050027411c04ee106603241700b00500270132091d621c40bc02000fa0790100074033ac42c008003f81840a004d01000675885c40fe07903881b80c203e01bf5638185f00fa071033018407601dd6217004001e40e206e02800c005b0007903081540a003b010007c03be80dc03e01d80c005e02d013006b5885e01c20d904c82000fe06802a4001c40dc05002680f005a024008eb10b002000f2071030817809a020,0x1fcb1f4b1ecb1e4b1d561ce31c491bd61b9a1b021a821a0419a0192018a017ec16f7166015c8155714e61490142c13c8137f130e12b8125511f111b2113410c110770fab0f040e5d0db60d1c0c820bf70b6a0add0a5009d0095008d2085207d2075406d4065405d4055404e404740401038e031b02a8023501c5015600e300730000))) else (if page < 25 then (if page < 24 then (0x6872aa071019c0cc04001fc0e206101800b4040019008e872aa044019c0cc04001fc0e206101d80c005a02000c8046aa07100fe07102800c005e02d0100064023c404001fc0e206101780b403e011d621c40bf02000fe07102a013eaa07101fa0cd06002a013e09c04c81c40dc05001800bc05a011e203f41d609f04302138185c00fe07903901c40a0030016f101fc0f80720380180080018007aaa047c0e204d01d80c005a020008cb019e0cd06482f815e0a904e81c40ca03c01800b7880c004e8078030010aa804d016803400d74038817804e81fc0f20610100042aa071025805001800b4052026010007c023fa0ee075833c19a0bb057f5639687102fc0fd077033c19a0af04001fc0f20710377030e205e01fc0f804001fc0f20720388140060029d621c407f03c01c008003c81840b003001780b403c010d621c407f03e01e00e006002701000610180080039ac4ba21c409703c01920c004882000fe07901800bc05bac43880fe07c02000e206102800c005a020d621c407c02000fe07103080c005e02d00f0074021abcafc1c404001fc0f207102c00c005e02d010007403355038812c08e00c005a02000e803c00dc40bc81ec06002d01000740190007903881940a003c01800b4019ac4ba01c407f030013c08003c818405a02000ef5638185c010007d03881bc09e030014f101fe0f906782bc13e09ae203fc1f20e406702bc15209f04ef101fe0f9072033c15e0a904f026358858010007d038818409202000ff101fe0f9067830015e09f04e0243880fd07c82a413a085e203e41e80cf05782a413a099f9072835c1920b7e203f41e80f006a033c1700af04f82772f87101fe0f9067833419209dcbe17006402000fa07103080c005f7c04001f40e805b01e006f4485c019808003c81c40c804f0186890b0038019808003c81c404001ffd06a8334192099eac6b10e205e01fe0fd07c03c01dc0e4070037819a0c004001e40e206101c7101fe0fd072035019e09dcba1c50b803e01ca080038813c061fa0f907a03b01c209de204601f20f607282bc1520580100067880fa07b02f81700af04e8264109fe0e5067832417c0bb05b82bc153ca0d505e02e01640a404ef283701b00d505e02e016409de203fc19e0b00578213880ff07e839415e09d04ced03501920b704c8217880fe07c839418009d0428047880fd06a033c13e09d0427101fa0f9072835019a0be0548274120089e203f41f20e506a02bc15209ce203f41f20e506a0274133fa0f4076036c17609dd621c40bf03f81ca0e104001f00f407903880fb5881fc0f606002f81580a801e,0x1db71d031c421bb51b441ade1a1019c6195318e2186f17ca1780174116ce164115eb1537149013dc1335128111f4114d109910190fb50f450eab0e2b0dd40d630cf20c7f0c0e0bc40b600b240aa60a4009cd0976090308900854075f07080695064c05ce055d04ed0497043403ea0393034a02e6028f020401a00149010000660000) else (0x65e06002e8075720b701400628413c06000f0070031800ba05400e8051800ba05b00e806d800ba05700e805d900c005401200518009c04c00700318009e04e00780398009e04c0078031800a804f00a003d900c005d0120075900c005b012006d900c0057012005d800a804c00a00319c0c004c01380319c0c0057013805d9c0c806001380919c0cc0270133301800ba02600eb301800b602600db301800ae02600bb3018009e026007b301800a802600a3381800a802700a30013809000e00433818009002700430015c09001700430013c09000f00433018009002600432018009002400430013009000c0043301900c002601230015c0a801700a35883901a80c504001fc0f2058027811407c038010006400bd007c03c01d80e006402400f80740320160076b104001f40f206c03400f0076038019009003a019d621c4070827c12208003f81e40dc05501780a8033c4060024403c01c00c6af0e202000fa079030815404001f00ef1010007d03c818404001d00cdd00e2030003c01800847007602d010007c03a005e202000c205b02c00f805402000e80678813603c815c07c02600ceb10e205f823c11804001fc0f202000f8067ab1ac438817807202000fa07901800b4053ac438817809402000fa07901800b4053740aa81c40bf838413a03e01c00c0023ac438812c036019809a030016804758871025a0fe07c02000fe0790150080033ac42c00f804001840b404f010007c023ac4aa81c409604780c205a02a00c005a02000f80475887102f007d03c81d80c203e010007c01dac438817c08f02000fa06101f008003e0160075540e205f410007903080c005a019008f101fc0e40700300101c407f03f41c80e006002000c3c406002701200610108043f41dc0e4067833417c0bb05b82c015e09d01dd801000790308178092020008f101fc0e40700300100030fd06b035019e0cd05d827eaa833818004e,0x15f315c115921549150d14d114951459141d13e113a51369132d12f112b51279123d120111c51196115a111e10e210a6106a102e0ff20fb60f7a0f3e0f020ec60e8a0e4e0e120d510cbb0c140b6d0b230aa30a3f09f3099c091e08c7083a07ad072d06ad063a05ad052d048603f9035f02df0295023101da014300df008800320000)) else (if page < 26 then (0xeac70334487101f20cc04001f40e206101780b758997c38817007f839419a0c005481e405e02deac7032d407102e20e404801c40c804f01780b4025c403c81c40dc02f01680a75887101fe0fd07c03901bc0cf06683000c802f016eb132f87101fe0e406682000f207103780bc05bfe0cf05f02ec13e096045eb10e203fc100079038819409a02f016f101fa0f907283341600a90486890e205c01f20cc04001c40dc06101800b75887102e208003f81c40c802feac70303f81e40e204d01800b4054011e203f41c80dc06682000f207103380bc05b0007f03b01c40dc06b03400f8076030016eb10e205f81c80e104001fc0e206401c00bc041e20c0e2030015009103080a0043ca0e106a8334133ca0cd04c824410b74038811c06002440c205a02b00b404001f00e805c0155501980c806001b80bc04f01f00c005e02000f8064022004d621c407c02000fa06401800b4053ac438808003e81e40c803001680a758974038809e04e0260023bc0bb05b828013e091043f100fe076037016c09e03e0150077b81ce0de06b834019e0cc0275540e204b025002d01480440097e0aa81c409604a01580a80480044009c20de05d82dc13e0910427142000fd07203841bc0d0064830015e0ac04e8260120084ba01c508003901c20d404f02441080218003f41c20de068027412355025812801d80dc06002d0148044009ac0b604f01f00ec05a02000f803bf81800ba05b027807ffc0c005b027807e02fc680ae04f00fc06f97438a10007c835416e07eba01c508003e41c80e104f0240043c507203781a00c005b827412007f01f807c021c507203841a80d005d82dc15e09d04265e06002e816c03f00fe5f2aa05382200c504201b80bc04f02280c004001100700138a0fe06a830016c09e01feb108f015009e03b01b808003e011eac70304001f40f206401d80dc05a029008d550e2030003801800900432f07101800ac01580a0021c50378146aa8300120010e2030015c07801700432f071018009c00e5a706002b805d55418009c00e555060027803d55418009800c6603201800ba01d7141980c806002b805dc506763706065e31a83032e03038a04e,0x18c8182e179416ed169615ef155514ff147f141b138e132812a8121d119310f910e4108d105110150f610ea00e2d0dba0d610d0b0c9a0c370bd10b510afb0a3c09bc096508e50876082d07e407a5074c06d9064105c3057704b6045f03ec035f030602ad028a0258020e01cf019d016b0139010700cb0081006b0053002e00160000) else (0x2e905e41ba09e04e024010006102c01431b17443880ff077033c15209f0176b12e887102e00f8072030012006f01800b403ddaceac72d077033c19a0bb05781c40da02dd625d10e205c01fe0f8077033418009003280c005a01ed625d10e203e0180090037813406002d00f6b10e205e02580f803881bc0c806102480c005bac4ba21c40b803fc1f00ee060024009c04d01800b403dd58e0665f07f83b81c80cf05b82a40f207103481935887102e20ff07c030012006502680c005a01ed625d10e203f81f00c004801bc06002d00f6b12e8871018009001780b403df20f606a83241700a9,0x72606a606330599050c045803cb0331027d01d6013c00af00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1677 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9358 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000020000000000000005001000100000002010100000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9359 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9359 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9359 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9359 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9359 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9359 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9359 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9359 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9359 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9359 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9359 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9359 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9359 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9359 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9359 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9359 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9359 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9359 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9359 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9359 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9359 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9359 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9359 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9359 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9359 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9359 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 13, refAt (1664+i.val)<9359 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1677) : refAt i<9359 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9359, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1677) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9359, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1677
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9970244c184409130c9b0244c311c091307990244c0f24091301790244c229c0913068b0244c2aa40913091b0244c057c091309670244c3104091308870244c3134091309fd0244c22e40913006f0244c1ebc091301e90244c1714091306d70244c002409130b330244c039c091304b10244c0c0c091307330244c008c0b15014b80508052e19c2014b83398052e190e014b86818052e0b4e014b825d8052e0c52014b82298052e13e6014b81758052e0f22014b80078052e0872014b82338052e087a014b86428052e08a2014b82268052e0cca014b81718052e1a32014b822f8052e1a12014b86898154201430ce10050c19cc01430c870050c340c014305a70050c12ec014306290050c114c014309f30050c0bac014307910050c003c014304390050c119c0143043d0050c3214014304430050c183401430bad0050c183c014302e306854003e190e000f86708003e0ce6000f86818003e0b4e000f81758003e0896000f825d8003e0c52000f82298003e071a000f84f98003e089e000f82248003e017e000f80d48003e001e00a1810680286033600a180e480286161e00a1835480286113600a182c0802860b3a00a1852180286112e00a181d680286074a0b808007c12ec001f06290007c114c001f044b0007c1124001f01a90007c113c001f00bf0007c321c001f0ce10007c19cc001f0d030007c169c001f02eb0007c0e34001f09f30007c0c84001f043f0007c2c2c001f07910007c003c014304650050c1eec0143016d0050c33940143066f0050c0174014305eb0050c21240143070f0050c0214014300a100a5c06fc029705dd00a5c1aa40297058100a5c0f3402970a4300a5c23340297014b05c04003e0976000f83148003e0892000f80078122619c20489833981226190e04898681812260b4e048982298122613e604898175812260f2204898585812260656048982258122603520489822781226017e048983b2812261176048981c681226087204898233812260f2a0489821e81226190a048982218122611d6048984628122609960489822881226089a0489833281226087e0489821d812261582048985f78122608be048984d881226058a0489830781226114604898086812260c22048986238122615520489848d8122618820489844381226189a048985ef81226091206fb833781bee08b606fb82a881bee135206fb813181bee16ae06fb833a81bee041e06fb840f81bee062206fb81a381bee081e06fb82c081bee139206fb823981bee121606fb805481bee00f206fb830c81bee062e06fa85efc112c17bf01a905efc113c17bf00bf05efc0e3417bf089b05efc01bc17bf020105efc083c17bf0ccd05efc1ccc14850ac1822882b0607e20ac1822782b0608960ac1825d82b060c520ac1822482b06017e0ac1822682b0619c20ac1833982b06081a0ac1817082b060da20ac1830882b0611160ac1808b82b060c9e0ac1862382b0611be0ac1855482b06069a0ac1862082b0617060ac1810781792136308bf04d8c097c1363079104d8c113c1363044b04d8c02fc1363045104d8c11341363062904d8c117c136308fd04d8c344c13630bdf04d8c2f841363055104d8c08041363020704d8c116c1363016b04d8c29d4136306f704d8c01bc136301d704d8c18441363030504d8c0c44136305c704d8c2ccc1363032904d8c26c40fd1000f86708003e0ce6000f86438003e1a06000f82d38003e0976000f83148003e08a6000f84f98003e05d6000f83c88003e1616000f82258003e0352000f82278003e017e000f821c8003e08ce000f821e8003e190a000f82218003e08a2000f83068003e175a000f80bd8003e093e000f80888003e0226000f83078003e12ce000f83278003e188e000f844d8003e00de000f831a8003e0402000f82808003e001e0c4c83c8c05940f23017702a84169e064605a780488263205d703450175c338405d706730175c27cc05d704bb0175c18a405d704530175c321c05d704390175c340c05d704670175c10f405d70c850175c110c05d708c50175c113405d7044b0175c0c8405d706650175c10fc05d70d050175c0d3c05d70d0f0175c183405d702eb02d3c06640b4f019b02d3c07240b4f01f102d3c09240b4f049302d3c22540b4f060f02d3c111c0b4f099702d3c2b040b4f0d0d02d3c18440b4f027902d3c11940b4f07bb02d3c25bc152902798228809e617c20279855d809e608960279825d809e60c5202798229809e6071a02798670809e60ce6027984f9809e60f2a02798226809e60cca027985cd809e6174e0279847b809e605ee08308124c112c049304bb0124c18a4049304530124c0e3404930ce10124c19cc049309f30124c1e54049304390124c10f404930c850124c2314049304cb0124c11440493044f0124c1134049306650124c321c0493043f0124c0cec049303b50124c0f2c049301770124c1264049306bb0124c26640493031f0124c02a4049304650124c208c049305af0124c15fc049304470124c265c049307990124c0bbc049303f10124c1bac04930ba70124c1e44049302790124c18440493024902d3c168c0b4f0b6b02d340bae087202eb821e80bae190a02eb822180bae1a1e02eb830680bae1a0a02eb81a280bae19c202eb833980bae13e602eb825d80bae0c5202eb822980bae190e02eb868180bae08ce02eb83ca80bae08a202eb822680bae0cca02eb821f80bae1a2202eb824980bae0c1e02eb868a80bae1a3202eb823280bae19a602eb822380bae05de02eb81f880bae0fee02eb816580bae058202eb848180bae11f202eb8175814421a33044b068cc12ec1a330629068cc114c1a33038d068cc33841a330673068cc27cc1a330c87068cc10e41a330d03068cc119c1a330795068cc10f41a330c85068cc11441a33044d068cc10fc1a33043b068cc2e6c1a330611068cc345c1a330c47068cc2da41a330117068cc05e41a330447068cc265c1a3302ef068cc0fc41a3309a1068cc1fdc1a330b2b068cc04941a31) (ReplayFast.packedGroup 3 0xa1821e80286190a00a1822180286089600a1819080286087e00a18585802860f2200a180508052e029604898232812260f76048980b68122619a6048982a881226132e048980ba8122602160489808c812260cde0489830781226188e0489802e81226035a048982f58122605c60489816d81226046e048982ee81226064e04aa80a5c33840297067300a5c321c02970d0300a5c169c029704bb00a5c18a40297045300a5c27cc029702eb00a5c1e4402970b0b00a5c003c0297044b00a5c0e340297043900a5c119c0297043d00a5c32140297044300a5c113c0297044d00a5c1d8c0297043f00a5c10ec029708bf00a5c097c0297014b0244c183c0913010b0244c22b40913010d0244c193c0913))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f100a5c07240297019b00a5c06640297000f00a5c321c02970ce100a5c19cc02970d0300a5c169c0297043900a5c119c0297043d00a5c32140297044300a5c0cec02970d0700a5c244402970249030640286001e00a186438028619c200a18339802861a0600a182d38028605d600a184f980286097600a183148028608a600a1821c8028608ce) (ReplayFast.packedGroup 0 0xa5c02840297))))
def a0 : List (Nat × Nat) := [(7,0x6b12e887101fc0f8060024005a01e), (80,0x6b12e887102e00f8060024005a01e), (165,0x6b12e887101f00c0048019405a01e), (316,0x1ac438817807f83f41f00ee070033c19a0c906002bc152061), (373,0xd625d10e203e018009003780c005a01e), (723,0x18d8ba21c403880c405c02d), (968,0xb802000f2071037019406002d), (1240,0xeac70332f87102e00fd072033c19a0af05482000fe07903881b806002d), (1519,0xd621c404001fc0f207103701ac0c804f01800b403a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b848f804ae190e012b821c804ae08ce012b8670804ae0df6012b85a2804ae1782012b8637804ae08160bb88011c33840047000f0011c028400470c870011c19cc00470d030011c169c004704390011c119c0047043d0011c3214004704430011c113c0047044b0011c0c84004704bb0011c18a4004706650011c10fc004704490011c04ac004706470011c008c09b3020d026cc066409b3019b026cc068c09b301f1026cc19ec09b302eb026cc111c09b308c1026cc249c09b304e3026cc050409b30c0f026cc183c09b304d902d0c11940b4307bb02d0c17ac0b430697033741366080e04d9867081366014204d982268136607d604d9864381366087e04d9821d81366171204d9802081366170e04d985da813660c1a04d98553813660d9604d9841482c4205d7044f0175c112c05d700bf0175c216c0ff1002386708008e0ce60023825d8008e0c52002382248008e0cca002380958008e0c8e002380078008e0142002381a58008e190e002386818008e0b4e0023821c8008e087a002386428008e0886002382288008e089e002382268008e0896002381908008e087e0023801180bae08ca02eb83dd80bae029602eb822380bae118202eb849380bae080e02eb867680bae181e02eb814380bae0d2e02eb833780bae02c602eb833880bae0bd602eb82a780bae0cda02eb830880bae03fe02eb808c80bae0c1e02eb85db80bae0cf602eb862380bae09c60c028143c12ec050f06650143c191c050f044f0143c112c050f00bf0143c110c050f04510143c1134050f02010143c0214050f067b0143c17ac050f03370143c0504050f066f0143c183c050f01d70143c05d4050f067d0143c1aac050f054d0143c1544050f03110143c0d24050f01150143c0cfc050f098b0143c0bcc0eb5014b83398052e0976014b83328052e0c8e014b82278052e02f2014b810c8052e0aa2014b834b8052e02c6066e8011c3384004706730011c12ec004706290011c1124004706650011c04ac004706470011c003c004700a10011c321c00470d030011c169c004704390011c119c0047043d0011c3214004704430011c008c0297033900a5c33b402970c0f00a5c01040297076f00a5c203c02970c4700a5c0c5c02970915060540106117e0041812f801060da60041816f8010607be00418204801060f2a00418170801060a4e004181438010617160b888011c3384004706730011c12ec004706290011c1124004706650011c04ac004706470011c113c0047044b0011c02fc0047000f0011c028400470c870011c340c004705a70011c10e4004704670011c1e540047043d0011c3214004704430011c11340047064f0011c29f4004708c10011c24d4004703170011c05e400470c9b0011c311c004709390011c1534004705510011c246c00470c410011c039400470c4d0011c18440047014b0011c183c004702190011c008c0083066f0020c1bfc00830a750020c07b40083003d037b4008e0896002381c58008e089e002380e68008e017e002384758008e0362002381df8008e0d6e0023823f8008e008200238011821420433044f010cc07340433044b010cc02fc04330673010cc0804043301e9010cc126c0ff1014b845f8052e04be014b82288052e089a014b82d08052e046e014b816a8052e16b2014b841c8052e04320abe8095c12ec025706290095c112402570ce10095c003c025700a10095c0d2c02570c870095c19cc02570d030095c169c025704390095c119c025708eb0095c113c0257044d0095c112c0257033b0095c0dd4025701770095c3014025703390095c24d402570a870095c230402570c470095c0734025703cf0095c2aa40257091b0095c310402570c4d0095c0e2c102d00a1825d802860c5200a1826c802860ce600a1833280286138200a184f780286042608c08007c321c001f0ce10007c19cc001f0d030007c169c001f044f0007c1134001f044b0007c0c84001f04bb0007c18a4001f043f0007c114c001f09f30007c0284001f01990007c066c001f01c90007c003c025704650095c1eec02570697054a4003e0872000f821e8003e190a000f86708003e0ce6000f86438003e1a06000f82d38003e0976000f83148003e08a6000f84f98003e05d6000f80508003e0336000f80a58003e001e012b844a804ae132e012b8124804ae0c22012b8221804ae02560751830681d4608a20751822381d4607e2075183cc81d460392075180c981d460896075181c681d4608ce0751822781d46089a0751833281d46117e0751812f81d4607d20751836881d4608be0751848881d46174e0751813c81d460ea2080786238201e1922080785488201e166a080784828201e18da080784768201e0442080785998116a0ea306d103a8c22fc0ea3025f03a8c11440ea303f103a8c0bbc0ea3044f03a8c11340ea3083503a8c24040ea307e903a8c0b2c0ea30b3303a8c26a40cdd0249822580926071a024982278092613360249857980926070a024980d6809260d2e066e8095c1144025704bb0095c18a402570ce10095c19cc025700a10095c114c0257014b0095c2254025704470095c0fc40257000f0095c0bbc025709970095c0724025701a30095c066c025701990095c321c02570d030095c169c025702eb0095c112c0257038d0095c27cc025704390095c119c0257043d0095c3214025704430095c113c0257044d0095c19940257043f0095c0444025702490095c326c02570c470095c20d4025704890095c22fc0257025f0095c1bec0257060f0095c04ac0ea30a3b03a8c0f340ea3061103a8c225c0ea307e90599404ae19c2012b8339804ae0222012b8225804ae0976012b8314804ae08a6012b81c6804ae13e6012b8227804ae149a012b8342804ae02560751858081d460ea2080785f48302a0df70439037dc119c0df702e3068b412260896048981c681226118a0489822781226064204898232812260f760489840382d8a0493017b0124c23140493044b0124c2c0c04930c1d0124c0e1409ad) (ReplayFast.packedGroup 3 0x7d1025bc2d24096f0c47025bc3244096f0829025bc2d9c0d9503d3864380f4e0df603d3809580f4e00160c468137c0ed404df033b0137c113404df02e50137c321c04df04390137c119c04df08230137c22fc04df025f0137c12ec04df06290137c251404df04470137c247c04df064f0137c338404df00a10137c0fac04df07950137c10f404df0c850137c110c04df08c50137c114404df044f0137c19cc04df06650137c123c04df05e90137c1b8c04df0b0d0137c0d3404df06150137c278c04df012b0137c183c04df010b0137c166404df06490137c0cfc04df06110137c190404df06250137c168c04df09010137c23e404df05af0137c12dc04df0c6f0137c09bc07a703d304a6404ae128a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91f0137c193c04df00a10137c0fac04df05a70137c1e5404df043d0137c321404df04430137c231404df043f0137c10ec04df033b0137c0dd404df026f025bc077c096f01e9025bc1264096f0567025bc0c7c096f04b3025bc0c1c096f03d3025bc183c096f010b025bc1664096f0649025bc0cfc096f0611025bc1904096f0625025bc168c096f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x230137c0b9404df0c870137c10e404df0d030137c119c04df08230137c22fc04df025f0137c338404df06730137c12ec04df06290137c251404df04470137c05e404df) (ReplayFast.packedGroup 0 0x4df000f0137c113404df))))))
def a1 : List (Nat × Nat) := [(7,0x35897443880f8060024005a01e), (17,0x35897443880fe060024005a01e), (32,0xe203f41f20e506682bc152090), (80,0x6b10e203e41e0081), (149,0x17443880ff07c839019e0c005480b803c01c), (165,0x35887102e00f004001fc0fa06401800b4052024), (268,0x1ac438812d07802000fe07d), (292,0x358871025808003c81c40dc064030812406002d), (311,0x1ac4ba21c40b803b81800a9048019405a01e), (323,0xd6265f0e205c025a0fd07a033410007f03c01c40c806101800b4052024), (373,0x6b10e205f82f80f004001fc0fa06e), (489,0x5d10e203fc1f20e4067830015209001700b403c00d), (580,0x1d58e065fa2e8955038817809604a015008003c81c406002d), (893,0x31b17443880ff06782a413e02e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x665025bc12ec096f01b3025bc0954096f0835025bc09bc096f0c5d025bc1fa4096f0abf025bc2d4c096f0775025bc049c096f04d3025bc104c096f0999025bc0cdc0a21026f83c4809be089a026f8225809be05b6026f84f6809be04d6051080d9c1134036703e900d9c1144036702ef00d9c1e24036704cb00d9c112c03670ce100d9c148403670c5f00d9c3194036702db00d9c14440367026900d9c09ac03670cf300d9c1fa4036704f100d9c23ec036703dd00d9c2fcc036707eb02c8404ae02ca012b80bb8200a02370777008dc23cc02370773008dc231402370451008dc113c0237064f008dc265c023709cd008dc25a40237093b008dc1dd402370b13008dc06ec023701c1008dc07cc1509000f82258003e0976000f83148003e08a6000f81c68003e0ce6000f84f98003e0eee000f84798003e089e000f83328003e0892000f83b28003e017e000f80d48003e001e011b81068046e0336011b80e48046e15a6011b82ce8046e0cde011b844b8046e0c8e011b833d8046e1486011b824d8046e079a011b85878046e075a0b808007c12ec001f06290007c114c001f044b0007c1124001f01a90007c113c001f00bf0007c0e34001f09f30007c1ddc001f08f30007c1dcc001f08c50007c1d8c001f0bf10007c0464001f064f0007c2734001f09690007c24ec001f000b0007c1dd4001f03690007c003c02370791008dc037402370103008dc29d402370a43008dc19bc02370733008dc076402370033008dc126c023701fb02a04040e089e010382258040e0976010383148040e08920103805f8040e13e6010382298040e08a2010381008040e1836010380118040e01520b82806ec113c01bb044b006ec02fc01bb020f006ec2f340b01002382278008e08960023825d8008e0c52002382248008e017e002382298008e071a002384f98008e0402002380e082dd2001f044b0007c0e34001f08f30007c23ac001f08c50007c2524001f01870007c0dd4001f03cb0007c11bc0de9000384628000e08a2000382278000e089a000382258000e06420003825d8000e0c52000386708000e0ce6000386438000e087e0003821c8000e087a000386428000e0886000386818000e08ce000382d38000e001e000380508000e00460003848f8000e128a000381728000e0c9e000382238000e02f2000381378000e032a000380cc8000e0336000380d08000e03e20003837f8000e0bd2000383718000e0d820003830a8000e0c4e0003812f8000e0cde000380d98000e000600dd8095803760c1e00dd8085803760d0a00dd806e8040e0206011b808d812de08ca04b783dd817aa0237019b008dc113c02370c87008dc10fc0237043b008dc208c0237030d008dc172c0237011b025bc047c096f0611025bc1904096f0c41025bc2a04096f08f50318404ae190e012b821c804ae08ce012b8227804ae0896012b81e9804ae025604b78623812de192204b78635812de11ea0cbc8001c09bc0007019b0001c12ec000706290001c003c000700230001c2514000704470001c321c00070ce10001c19cc00070d030001c169c000700a10001c113c000701f10001c1bfc0007025f0001c19bc0007091f0001c193c000701790001c1b8c000708c50001c17a4000706150001c1144000706c10001c0664000701950001c10e4000704670001c10f400070c850001c110c0007044b0001c0c84000706650001c10fc000704930001c183c000703c10001c0f4c0007012b0001c195c00070c470001c324400070c6b0001c000c1991025f84628097e08a2025f82278097e0932025f80548123a0257044d0095c0b9402570c870095c10e4025704670095c208c025708bf0095c097c025706fb0095c311c0257083d0095c04ac096f0c6f025bc1024096f06d3025bc2ee40ef5026f8670809be0ce6026f825d809be0c52026f8007809be0046026f84a2809be088e026f80bc809be123e026f8327809be0142026f8643809be1a06026f82d3809be0872026f821e809be190a026f8221809be0cca026f821f809be04de04b78232812de096e04d9830781366021604d985e381f2a096f0c87025bc10fc096f0321025bc09bc096f07bb025bc1194096f0ce1025bc19cc096f04bb025bc18a4096f000f025bc008c096f0945025bc111c096f0179025bc247c096f064f025bc0284096f0d03025bc169c096f0439025bc119c096f043d025bc3214096f0443025bc1994096f03d3025bc311c096f0c91025bc200c096f0119025bc219c096f071d025bc05bc096f0c6f025bc04d4096f0611025bc2ecc0c1903d3822880f4e178a03d3812082ef204df0ce10137c19cc04df04bb0137c18a404df000f0137c008c04df09450137c111c04df01790137c247c04df064f0137c028404df0c870137c340c04df05a70137c10e404df043d0137c321404df04430137c09bc07a7054d01e9c042c07a7011901e9c183c07a706fb0623409be001e026f8226809be0046026f8172809be190e026f821c809be1a06026f8233809be1046026f8670809be0ce6026f825d809be0c52026f84a2809be088e026f80bc809be123e026f8327809be0142026f81f5809be0b4e026f83ca809be087a026f8642809be0886026f8462809be0996026f8228809be089e026f8332809be068a026f813780f4e092603d3830780f4e0df603d3862380f4e100603d384f580f4e067e03d3833780f4e117203d3803780f4e096e03d380f480f4e0ade03d3853a80f4e063203d381e981366001604d9820481366173604d986378136611e204d981f781366177204d985cc8136607f60506825bc321c096f06fb025bc12ec096f0629025bc2514096f0447025bc247c096f064f025bc3384096f00a1025bc1134096f03eb025bc10e4096f0467025bc1e54096f08c5025bc132c096f0451025bc113c096f0673025bc1994096f05e9025bc1b8c096f0781025bc2c34096f0615025bc0d1c096f012b025bc31bc096f08f1025bc2e6c096f03df025bc0fbc096f0bb9025bc1da40a0d) (ReplayFast.packedGroup 3 0x59185b281646118e059183bf8164600160591842982f3a0a0f0ce10283c000c0a0f000f0283c11440a0f02ef0283c19940a0f06730283c12ec0a0f07770283c18a40a0f04530283c27cc0a0f011b0283c04640a0f08f30283c2c2c0a0f012b0283c124c0a0f04a10283c0d140a0f044b0283c0e340a0f07730283c1e240a0f044d0283c0c840a0f01590283c07040a0f0b2b0283c12dc0a0f05250283c13640a0f0c3d0283c313c0a0f02db0283c08dc0a0f05110283c09a4085d04d980e081366010a04d9847981366089a04d9822581366106e04d980ba82a52096f0451025bc0fc4096f02ef025bc1ddc096f0ce1025bc19cc096f0119025bc252c096f044b025bc0e34096f0789025bc1134096f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b383bb806ce0c5201b38229806ce13e601b3808d806ce023201b38479806ce161601b38095806ce092601b38250806ce068a01b384a5806ce089601b381c6806ce0ee601b383c4806ce12ca01b38226806ce064201b3862f806ce03660591816d81646165605918092816460a22059180dd816460372059180db81646038e0591842a8164604d6) (ReplayFast.packedGroup 1 0x6ce0a0e01b38670806ce000601b38007806ce08a201b38177806ce0cca01b38339806ce0976))))
def a2 : List (Nat × Nat) := [(1,0x1ac4ba21c4060024005a01e), (7,0x6b12e807101fc0f8078024005a01e), (17,0x6b10e204b41fc0f807203840e2020), (110,0x7102f208003f81d80dc030016808003a00c), (129,0xd621c409683f81f00e103e01c4040019), (141,0x1ac4ba01c407f8240100079038818005a01e), (149,0x17004001e40e206503080c005a011), (217,0x1ac438817007e83e01800ae054824005a01e), (303,0x1c40be04b010007d038819406002d), (311,0xe203fc1f40ee06782bc15209f), (489,0xe203fc1f20cf06002bc13e090), (603,0x1ac4ba01c40bc05801fe0fd07703001580a904f8240100079030813809002e), (620,0x1ac438817009682000f207103080b4052011), (643,0xd621c40b804b41fa0f8060024005a01e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6650000c12ec0003007d0000c0214000301e90000c0004036705e900d9c1b8c03670b0d00d9c08f40367062700d9c1dc40367026d00d9c2d1c0367031b00d9c0e2c0367002500d9c047c03670b6700d9c2184036708b3061e4046e19c2011b83398046e0006011b83bb8046e11e6011b80078046e0142011b825d8046e0c52011b80308046e128a011b82238046e131e011b83278046e02f2011b84f58046e0456011b808c8046e0a9a011b81a28046e1006011b819f8046e089a011b81728046e1296011b83b98046e023601b3845f806ce07a601b384c0806ce0366023b8205808ee066208f08115c113c0457007f0115c0784045706ff0115c097c0cdd01b38226806ce05ca01b38411806ce047601b383ba806ce061a01b38225806ce173e01b382fc806ce17860770808dc1134023702e5008dc0fac02370773008dc20bc02370ce1008dc02840237098f008dc193c02370673008dc23cc023704bb008dc18a402370945008dc111c02370179008dc200c0237033f008dc04640237054d008dc27ac023708c5008dc113c0237044b008dc198402370001008dc046c0367066f00d9c1acc0367096f00d9c29d4036701e100d9c0e0c0367000700d9c002c0367080b00d9c1dc40367059505a34046e02f2011b82a68046e068a011b82268046e05ca011b84a28046e07d6011b83c48046e089e011b86708046e0676011b82458046e0c92011b86328046e0c4a011b85a48046e120209e28000c3384000306730000c05e4000308f30000c1dcc000309650000c2314000304510000c113c0003044b0000c1994000304bb0000c01fc0003007d0000c07a4000305e90000c1b8c00030b0d0000c197c000306270000c1dc4000303350000c04d400030b470000c0fbc000302410000c0e2c00030b670000c165c000304df0000c00940003011f0000c0c2c0003036b0000c0004023708b3008dc14e402370435008dc08ac18a900618001801860eee00618670801860ce60061800780186131e00618327801860232006184a580186014200618479801860ee6006184b28018608a2006182268018606420061825d801860c52006181ab801860cca00618643801860892006183b7801860f1a006186078018607fe0061820080186067600618246801860a9a006182a7801860686006180bd8018602ea0061819f801860cde006183388018602c6006180308046e0a4a011b83058046e18e6011b86288046e176e011b81408046e0a4e011b81f18046e07c2011b808d806ce08ce01b383f8806ce084e01b38601806ce059601b3815d814ea023708f3008dc1dcc02370bfb008dc1dd402370b4705fa4018608a2006181f8801861296006182268018607d6006183bb8018611e6006183b980186064200618670801861906006182208018607be0061854c801860a4e006181fc8018600c2011b80208046e1712011b85a38046e176a0bfe8030c0f7c00c3044d0030c0fac00c3044b0030c338400c305210030c129400c30cef0030c14a400c302690030c30fc00c3028f028a4003e19c2000f83398003e0006000f83bb8003e11e6000f84b28003e0976000f83148003e08a6000f84f98003e001e0061808d801860672006184a580186023200618030806ce032a01b380c9806ce032201b380cd806ce039201b38524806ce168e01b383b8806ce001601b38429806ce179e05468030c338400c306730030c000c00c304bb0030c18a400c304530030c27cc00c3000f0030c046c00c307770030c23cc00c309650030c113c00c307630030c04ac00c3006100d9c111c036703c900d9c05e4036709eb00d9c19bc036709fd00d9c1ebc03670c1100d9c002c03670b4703b8401860cca00618670801860ce60061825d801860006006183bb801860c52006182298018613e6006180078018602360061808c8018611e6006185858018602560061824980186068a006184a5801860ee6006184b28018608a200618227801860896006181908018605de00618283801860366006182928018600c2027383f8809ce046e02738307809ce189e02738221809ce02da027381b8809ce157a02738571809ce190a027383d3809ce0c9a0273821e809ce168e09b8811bc1e24046f0451011bc1134046f044b011bc0b6c046f02370139c144404e70269021740186036600618283801860cca0061825d801860006006183bb8018619c200618339801860c52006182298018613e6006180078018602360061808c8018611e600618585801860256006182508018612960061822580186071a006184b280186118a00618227801860642006186438018608ce0061861e8018602da006181b880186165e0061855e801860f4e00618030809ce0c9a027385a3826e20367050700d9c1144036703f100d9c33840367000300d9c003c036702ef00d9c19940367067300d9c12ec0367077700d9c18a40367045300d9c27cc0367011b00d9c0464036708f300d9c2c2c0367012b00d9c124c0367034500d9c252c0367033900d9c1dcc0367096500d9c23140367044f00d9c1134036701b30139c095404e708350139c09bc04e7060f0139c110c04e704b70139c06ec04e701b70139c071c04e70b6d0139c316c04e7027302c8c31740b2307e902c8c1b440b230b3302c8c117c0b230b6f02c8c2d4c0b23045b02c8c24540b23077502c8c23b40b230c9702c8c0c440b23000b02fb409ce117e027383c4809ce11e602738228809ce089e027385b2809ce180e02738183809ce066e027382d7809ce04e608c2825bc000c096f0773025bc3384096f000f025bc1ddc096f0673025bc12ec096f0629025bc114c096f09f3025bc046c096f0119025bc23cc096f0b0b025bc0d14096f0451025bc0bbc096f01b3025bc09bc096f03f1025bc20d4096f044d025bc0954096f0507025bc1994096f012b025bc124c096f04a1025bc252c096f0339025bc112c096f038d025bc0c84096f0b2b025bc12dc0b230c5d02c8c05440b2307e902c8c29240b230abf02c8c2d4c18c1) (ReplayFast.packedGroup 3 0x1df00d9c079c036701e900d9c332403670c4f00d9c124c0367063100d9c0dd403670b6700d9c1bd403670b4703b84047e0ee6011f84628047e08a2011f82278047e0896011f86708047e0ce6011f83328047e0976011f82f48047e0dc6011f85868047e0cbe011f83138047e0ee2011f819a8047e026a011f85a38047e07de011f81208047e023e01b3823c806ce0d5e0c508000c3384000306730000c23cc000308c50000c113c000306650000c12ec0003000100d9c06cc047704a1011dc19bc04770c3d011dc0dc412dd01b38245806ce02d20c3c8000c3384000306730000c23cc0003022b0000c05e4000307730000c1e24000309650000c2314000304cb0000c113c0003044d0000c112c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0000c263c0003064f0000c04640003094b0000c02840003044d0000c0fac000308f30000c1dcc000309650000c0c84000304bb0000c18a4000306650000c0184000309450000c0b94000304470000c05e4000309eb0000c200c0003054d0000c0d140003022b0000c046c000305250000c0004023f07f1008fc0f4c023f02ff008fc047c0367) (ReplayFast.packedGroup 0 0x300030000c1ddc00030ce10000c19cc0003))))
def a3 : List (Nat × Nat) := [(0,0x1ac4388170060024005a01e), (7,0x1ac43880f8060024005a01e), (277,0x6b10e2046410007d038819806002d), (283,0xe203fc1f40ee06782c015e09f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66f008dc0174023705eb008dc21240237070f008dc0194023703cd05bb400e60886003983b1800e60976003985f8800e6021a00398307800e6022600398306800e6022e00398308800e60cca00398323800e60896003981c6800e6089e00398368800e6136200398233800e6002200398671800e60406086c8001c3384000706730001c0004000700610001c01d4000704bb0001c1994000706470001c112c000706290001c114c000701a90001c27cc000704390001c10f400070c850001c1e5c0007044f0001c0c8400070c870001c10fc00070c9b0001c000c00730465001cc1eec00730aed001cc1a5c00730489001cc225c007301ff001cc0f340073066b02af4000e0ca60003821b8000e1936000386708000e0ce6000380008000e00c20003803a8000e0976000383328000e0c8e000383148000e08a6000383b18000e17e2000381958000e08a2000381f88000e0896000380d48000e071a000384f98000e0996000382278000e089a000386438000e087e0003821d8000e07d200038001800e6062e0039808d800e6192a0039801c804fe12ce013f8337804fe093e013f8622804fe058a013f809f80506041e01418521805061352014181988050607be014183688050609ee01418621805060212014182f2805061896014183668050609460908809fc1144027f03f1009fc112c027f01a9009fc0004027f0797009fc3384027f0673009fc1994027f04bb009fc157c027f0581009fc051c027f034d009fc312c027f07f704d8400e6062e00398329800e6097600398332800e60c8e00398225800e60352003981c6800e60f2e00398462800e6089e00398331800e615a600398037800e603ae003980ba800e614ea00398103800e6041e003982e3800e608fa00398182800e6101200398521800e601de00398188800e60072013f8399804fe111e06ce808dc12ec02370665008dc018402370647008dc27cc02370629008dc114c02370797008dc23ac0237044f008dc112c02370067008dc003c0237066f008dc1af40237004b038a401d6097600758332801d60c8e00758225801d60c5200758229801d60352007584f9801d60f2e00758100801d6038200758569801d60abe0075844b801d6079a066a8030c112c00c304bb0030c18a400c304530030c06a400c3038d0030c27cc00c308eb0030c231400c304510030c113c00c301650030c0dd400c303cb0030c05dc00c3059d0030c219400c3020f0030c174c00c304730030c02a400c306ed0030c1b9400c303ab03134000e0ca60003821b8000e08a2000381f88000e08960003825d8000e0c52000382298000e0352000386708000e0ce6000384f98000e0002000383cb8000e118a000382278000e089a000383328000e190e0003821f8000e0876000380018018600c20075864a801d604aa00758076801d60c8e0075808d801d612ce00758337801d6093e007582a8801d6188a00758162801d6027e00758366801d6126600758626801d60062007580a0801d6081a0075854c801d60fee00758185801d6069a0075824d801d608fa007580fd801d600ea054080a0c00040283045100a0c113c0283044d00a0c112c02830ce100a0c19cc0283066500a0c12ec028309a900a0c26c4028301bd00a0c083c028306c30625404fe0896013f8670804fe0ce6013f808f804fe1352013f82f2804fe0da20c42808fc06e4023f01bd008fc083c1849011b86708046e0ce6011b825d8046e0cca011b80008046e01da011b83238046e0006011b82268046e07d2011b82258046e0c52011b82298046e0352011b81c68046e13e6011b83cb8046e089e011b86438046e087e011b821d8046e15a6011b80378046e0d2e011b86728046e041e011b846b8046e0632011b819f8046e02d6011b85218046e0a56011b86218046e0e66011b811081b3201db044b0076c12ec01db06290076c114c01db01a90076c0e3401db09f30076c23ac01db08c50076c059401db03750076c0f2c01db01770076c167401db01bd0076c083c01db04730076c174c01db03ab05bb401861936006182288018607e20061822580186071a0061800080186089e00618670801860ce600618332801860976006180bf801860916006180078018612ce0061833780186093e00618413801860dfa00618622801860406006181a680186058a006183fb8338a001f017f0007c1e5c001f07010007c2b4c001f03730007c080c144d000382258000e0976000383148000e08a6000380d48000e071a000384f98000e0f2e000380418000e0402000380e08000e16ee000385698000e0b3a000381e68225a000308c50000c11440003044f0000c112c000304bb0000c18a400030ce10000c19cc000300030000c1ddc000309650000c23cc0003000f0000c263c000300a10000c193c0003094b0000c000400c301950030c064c00c3019b0030c07c400c300610076c251401db04470076c05e401db05e90076c1b8c01db06c10076c189c01db083d0076c1dc401db0b470076c137c01db05970076c191401db0383034c4018600060061800780186131e00618327801861296006184b28018619c200618339801860eee00618479801860002006180cd80186089e006180c88018616da006180cc80186041a006180ca801860142006183b980186118a006182288018608960061825d801860c52006181ab801860cca00618224801860ede0061860780186017e0061819d80186091a00618675801860cf60061827180186027e006180a08018600c200ed80768046e0cde011b824d8046e0152011b80558046e0bc6011b835c8046e1992011b83b88046e189e011b85c782e3201db019f0076c066c01db006f0076c075c01db01750076c175401db06f70076c29d401db03670076c141401db000b0076c03b40b55006184a5801860eee00618479801860ee60061822780186064200618641801860882006180308046e1712011b80208046e168e011b85dd8046e171a0bfc8030c338400c305210030c33bc18a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x653000dc311400370717000dc1b1408c5001980478169a00070ce10001c19cc000709f30001c12ec000706290001c114c000704390001c10f400070c850001c110c000700010001c1e5c000708c50001c11440007044f0001c112c000703210001c1d8c000706650001c321c0007043f0001c2fc4000700610001c191c000700750001c000c00330117000cc044c0033010d000cc18440033060d000cc183c003302c5000cc00e400330019000dc006c02370a75008dc19bc0237011b009fc1194027f07bb009fc1944027f00a902b54046e0da2011b84d88046e19ce0466801cc112c007301a9001cc10e40073044f001cc0c840073043f001cc00e402370465008dc1eec0237016d008dc1a5c0237) (ReplayFast.packedGroup 2 0x704bb0001c18a4000704490001c321c00070ce10001c19cc000700190001c00040007044b0001c10fc0007043b0001c198c0007076b0001c1d8c000706650001c114c000709f30001c22ec000707650001c018400070bf10001c000c00370647000dc193c00370c0f000dc14bc00370119000dc044400370ac9000dc326c0037))))
def a4 : List (Nat × Nat) := [(0,0xd621c4060024005a01e), (1,0x6b12e887102e00fe07c030012002d), (7,0xeac7032aa071010007f03c81c40d606401800bc05a01f), (12,0xc6c5d10e201c406202d), (48,0x6b10e203e00fe07103280c005a01f), (58,0x358871025a0f803f81c40c801f), (118,0x6b10e203e00fe07103280b404001f), (143,0x6b10e205e410007f03c808003e019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0900a0c31240283055100a0c209c0909013f819c804fe19c2013f8339804fe0cca013f825d804fe190e013f81a2804fe0942013f8249804fe08ce013f813c8312a023701c1008dc02e402370085008dc1e5c023708c5008dc113c0237044d008dc112c0237016d008dc2a54023709d7008dc01bc10110117825d8045e0c52011782298045e01c6011786708045e0006011781a78045e13de011786438045e0ce60117800c8045e0002011783cb8045e118a011782278045e0642011783b18045e087e0117821d8045e0c9e011784cb8045e0f32011780bc8045e19aa011782328045e01ca0117808b8046e1616011b82a88046e0656011b80af8046e12ce011b84fe8046e1172011b81a08046e00de011b853a8046e03da011b82e28046e0852011b81828046e0652011b80778046e0062011b86228046e0d9e011b81638046e0a32011b828d8046e080604ec808bc3384022f0673008bc265c022f0179008bc0f24022f064f008bc326c022f044b008bc0e34022f034f008bc27bc022f0c87008bc0064022f0439008bc0004022f0797008bc23ac022f08c5008bc113c022f044d008bc1994022f04bb008bc10fc022f043b008bc1284022f0493008bc119c022f0c4b008bc0954022f0117008dc057c023701ad008dc2b3c023703c1008dc1d34023701c5008dc07cc02370719008dc18ec023701d3008dc007c02370627008dc1b34023706dd008dc24cc0d9d011784cb8045e01ca011780bc8045e0c9e011783cc8045e0f0a011783cb8045e118a011782288045e089e011783b18045e0976011783378045e13fa0117845c8045e00de011784b78045e14ea011780f68045e0852011781b98045e060a011781888045e00620117801a8045e0d9e011781f78045e0be2011781ed8045e08b201178130829ca01cb01c10072c07a410ad00e3864d8038e089600e381c68038e19c200e380018038e069e00e384f78038e0f0a00e386438038e0ce600e3800c8038e087200e3821e8038e190a00e380008038e0f2e00e384628038e089e00e381908038e0cca00e3825d8038e087e00e3819d8038e076a00e381db8038e02ca00e381ba8038e079600e380bb8038e0f2200e382cc8038e082200e381a28038e189600e380668038e13a200e384ae8038e022a00e386228038e188600e3867a8038e08ce00e384d28038e030a00e3807180396093200e5818f8039601ca011782328045e0a4a011785978045e15da011784eb8045e096a011780328045e060e061e8072c05dc01cb08c50072c0dd401cb05670072c0c1401cb044f0072c126401cb006d0072c326c01cb07970072c23ac01cb044b0072c2fac01cb0a790072c313401cb03070072c08d401cb02330072c1f8c01cb04570072c0f7401cb00270072c121c01cb0c3906204038e079600e382258038e071a00e384758038e118a00e380e08038e0ba200e382378038e132200e3825c8038e06ba03988066c1e44019b03450066c0594019b01770066c1044019b03cb0066c0dd4019b03b70066c0ed4019b044b0066c0e34019b034f0066c23ac019b08c50066c113c019b06650066c12ec019b064f0066c265c019b02d30066c00e4019b048b0066c159c019b025f0066c2694019b01f30066c11c4019b05c30066c0614019b073d0066c0d6c019b04b90066c26dc019b00f30066c038c0731003981da800e6067600398225800e6071a003983c2800e6118a00398226800e60382003980f4800e6133200398247800e6069a05108001c321c00070ce10001c19cc000700190001c10e40007043d0001c3214000704430001c0004000704bb0001c18a4000703570001c19940007043f0001c112400070003001cc0284007300390066c1dbc019b09350066c193c019b0c0f0066c0464019b0bf90066c0cec019b048d0066c1534019b054f0066c119c019b0ced0066c05d4019b00410066c19bc019b01630232400e619c200398001800e601420039825d800e60c5200398224800e6190e00398339800e600320039821c800e6087a00398642800e6088600398000800e608a200398332800e6087e0039821d800e619360039800d800e60c8e0039801c80336088e00cd846080336124e00cd820380336181a00cd84af8033619da00cd8427803360e2e00cd8170803360d9a00cd836780336170a00cd854b8033607b200cd85c380336059e00cd848c80336080a053a801cc338400730673001cc12ec00730629001cc112400730665001cc000c0073001b001cc191c007300a1001cc321c00730019001cc0c840073043f001cc05e40073054d001cc1544007300390066c1194019b07bb00a5400e619c200398339800e601ca00398621800e6069600398412800e6193200398050800e6043200398227800e6039a0039825d800e60cca00398323800e60002003983cb800e611d600398225800e6063a00398320800e61882003981c5800e6003e0039801c80336036200cd81df811fa007300e5001cc113c007301cd001cc05e4007304bb001cc199400730647001cc1e5c007308c5001cc19bc00730587001cc01bc007306ff001cc29d400730173001cc1a94007301ed001cc1714007305b7001cc2024007306f7001cc0d9c007300ef02824006e1936001b86708006e0142001b81a58006e0976001b83148006e0892001b86438006e0ce6001b800c8006e0002001b83cb8006e118a001b82278006e0896001b83328006e087e001b819d8006e076a001b81ba8006e02ee001b86028006e0672001b84608006e104a001b80e68006e0432001b812f8006e0cd2001b81e78006e1932001b83798006e0cce001b80f38006e0df2001b818f8006e1896001b800d800e608ca003981c482d8a00370795000dc079400370ce1000dc19cc00370177000dc0dd40037033b000dc326c00370001000dc1e5c003708c5000dc11340037044b000dc095400370a79000dc24a400370307000dc08cc003704a9000dc2d6c00370027000dc310c0037055b000dc059c0037066b000dc03340b85) (ReplayFast.packedGroup 3 0x41080b1c1e1402c7045100b1c113402c70ce100b1c19cc02c7066500b1c12ec02c7016b00b1c342402c70b9b06214050619c201418339805060cca0141825d8050602220141808a80506188a01418621805060da20141838f8050605d20830809fc0004027f0117009fc2744027f0339009fc12ec027f0629009fc114c027f00e3009fc112c027f038d009fc3384027f0003009fc0d3c027f09ef009fc321c027f0673009fc0064027f0439009fc10f4027f0c85009fc110c027f044d009fc1994027f043f009fc0564027f008d009fc0704027f00e5009fc2eac027f0b2b009fc111c027f0c43009fc046c027f0465009fc1b44027f013f00a0c2c2c0283010b00a0c312c028308ff00a0c09e40283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1738208805ce02f601738622805ce17c20173847b805ce081a0173854c805ce1736017383fb805ce134201738185805ce18860173819a805ce189a01738595805ce037605b880b3c044402cf011500b3c311402cf0c4300b3c2f8402cf06d1047b405060cca01418670805060ce60141825d80506092601418625805060cde014180a08059e0786) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14181a2805060002014184e8805060896014181c680506069e014184f7805060f0a0141822880506089e014182268050605de014181f88050602820167819e8059e02ce) (ReplayFast.packedGroup 0 0x14183328050619c20141833980506097601418249805061896))))))
def a5 : List (Nat × Nat) := [(1,0x358974438817007f030012002d), (13,0xd625d10e203f81f20c0048019405a010), (28,0x3ab1c0c38812d07f83b81bc08003e81e40e2065), (102,0x35887102e00ff06782000f2071032818006002d), (113,0xd625d10e205c018009003c819405a010), (114,0x1ac438812d03e81e40e2064), (139,0xd625d10e205c01f00c0048018005a010), (141,0x1ac438812d04001e40e206101800b405201f), (159,0xd625d10e205c025a0f8060024005a010), (160,0x6b10e205c01fe0fd06002bc15209003c81bc0d006403080c005a010), (177,0xd6265f0e203fc1dc0cf06002bc15209003c81a40c8010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1418332805060a4201418624805060a520141867f8050617620141811080506176601418620805060d020c4c8098c247c0263064f0098c2744026304bb0098c18a4026309450098c111c0263044d0098c0b94026303eb0098c0d2c02630ce10098c0d3c026309ef0098c1e5c026303150098c19cc02630c870098c10fc0263043b0098c2d140263040b0098c340402630c430098c2ec402630bbf0098c3264026301530098c0554026301ef0098c2f0402630bb904ea404b61936012d8670804b60ce6012d825d804b60c52012d8001804b601c6012d84a2804b6088e012d80bc804b60002012d848f804b60c9e012d84e8804b6069e012d84f7804b6190e012d800c804b60f2e012d8227804b60896012d83b1804b60cca012d8330804b6087e012d819d804b6076a012d81db804b60cd2012d81e7804b60226012d82ff804b60282012d8232804b602d2012d838e804b60d4e012d84d2804b6025a01318098811da0283091f00a0c193c028309d100a0c112c0283079700a0c17fc028304bb00a0c18a40283094500a0c111c0283044d00a0c0b94028303eb00a0c0d2c02830ce100a0c0d3c028309ef00a0c113c0283067300a0c050402c70b4500b1c312c02c7041f00b1c108402c70c9900b1c0c34104501418670805060ce601418196805061a02014184b5805060c4e0141862180506022a07108089c020c022701e5012f40436089a010d817280436128a010d848f8043607d6010d8670804361762010d80c0804361a02010d85a28312a01c70ce10071c000c01c7034f0071c27bc01c70c870071c19cc01c700190071c10e401c7043d0071c321401c704430071c000401c707970071c231401c704510071c113c01c7044b0071c0c8401c704bb0071c18a401c707630071c199401c706610071c10fc01c704530071c038c021b010d0089c0464022709d10089c04ac02270b0b0089c0d14022704a10089c124c022704670089c183c0227011300a0c11940283052500a0c1eec0283016d00a0c334c0283083700a0c136402830adf00a0c2e540283069900a0c111c0283017500a0c1834028302ff00a0c19bc02830d1300a0c13440283099f00a0c117c02830be300a0c018c028301bf00a0c268402830c9300a0c251c13ad011382218044e0cca0113825d8044e02560113808c8044e1616011382498044e0c1e011382508044e08ce011381a28044e0896011381c68044e0f0a011382288044e089a011383148044e0226014184f58050602f6014180bc805060c1a01418223805061a26014181778050607e20141822f805061736014183fb805060c220141819a8050616560141809280506038e05728089c110c022706650089c12ec0227066f0089c04fc022703c30089c2da40c21010d822580436071a010d867080436069e010d84f7804360f0a010d8643804360ce6010d800c804360872010d821e80436190a010d822180436118a010d822880436089e010d8226804360642010d8332804360976010d821f804360c9e010d84cb804360f32010d81e48043602f2010d85b4804360c22010d808b804361946010d84588043601ca010d823280436021a011380af8044e035a0113826b8044e104e011383458044e0822011383a68044e03e6011382338044e0c1e011381958044e02260141805480506093a014185cd8050616aa01418306805060a020141819a8050605060141818281ec2021b00e50086c05e4021b0b690086c1844021b03c90086c1e14021b04430086c1144021b044f0086c1134021b06650086c12ec021b066f0086c29d4021b013f0086c2c2c021b05510086c04340283001700a0c183c028306bf00a0c119c028302e300a0c2e6c1a11013f83c2804fe08a2013f8226804fe0942013f8249804fe08ce013f8307804fe1736013f80b381c7a022f0997008bc1994022f04bb008bc0cec022f03b5008bc0edc022f00cd008bc2cc40c1d00e3825d8038e0c5200e382298038e19c200e380018038e069e00e384f78038e190e00e383398038e003200e3821c8038e087a00e386428038e088600e380008038e08a200e382278038e089600e381908038e0cca00e3821f8038e087600e3864d8038e01c60117808b804fe0672013f84e8804fe027e014180a08058e08ca016383dd8058e02da016386698058e15da016384eb8058e0d2e016382238058e09120163844b8058e0cde016380318058e02ae016381c38058e068e0163819e8058e17560163834e8058e134606ce80a0c04fc0283011700a0c12ec0283062900a0c114c028300e300a0c33840283000300a0c0d3c028309ef00a0c321c0283067300a0c00640283045100a0c19940283014100b1c2c2c02c7088b00b1c042c02c7011100b1c310c02c70c4b00b1c311402c7016300b9c259c02e7066f00b9c154402e7017900b9c111c02e706d100b9c117c02e708ff00b9c344c02e70c4900b9c339c02e70cf700b9c0b2c1205016380718058e19c2016380018058e069e016384f78058e190e016383398058e00320163821c8058e087a016386428058e089e016381a08058e02ea0163834b8058e0aa20163818c8058e067e016380b98058e05c6016280b9c113402e703e900b9c000c02e70c8700b9c338402e7067300b9c006402e7043900b9c10f402e70c8500b9c0c8402e70c4900b9c129402e70cfd0483405060002014184e88050601c60141822580506071a01418670805060006014181a78050613de014183c280506190e014183398050600320141821c80506087a01418642805060f2e0141818a80506118a0141822880506089e0141822680506097601418314805060cca0141821f805060876014181a2805060942014182498050608ce014186258050604aa014180b180506028201738223805ce0792017380bc805ce15ca01738208805ce188a0173808a805ce1886017385cd805ce02ce0173838f805ce11ee017380d6805ce159e01738131805ce0f6e017380dd805ce03e601738539805ce16e209d480b3c0ba41061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc4b0098c04c4026b0465009ac1c74026b0135009bc04dc02c70c4500b1c1b3c02c70bb300b1c310c02c7016f00b1c0454082101418085805060926054c8098c000c0263044d0098c038c026302e50098c321c02630ce10098c19cc026300190098c10e40263043d0098c3214026300010098c0c540263013100a0c1024028302df00a0c22040283014100b1c095402c7082300b1c1b4c02c703fb00b1c08fc0ef5014180008050608720141821e80506190a014186438050619c201418339805060032014180018050601c6014180988050607be0141816f8050619360141825d805060c52014184a280506088e0141848f805060c9e014182268050607d6014181a78050613de01418221805060642) (ReplayFast.packedGroup 2 0x25b0ce10096c19cc025b04bb0096c18a4025b00030096c038c025b09450096c111c025b01790096c247c025b064f0096c0d3c025b09ef0096c321c025b00190096c10e4025b043d0096c3214025b06650096c10fc025b043b0096c326c025b012d0098c05040263))))
def a6 : List (Nat × Nat) := [(113,0x358974438817007c030012002d), (134,0x65f0e205c01fe0f9072030015209004001f40e206f03080c005e010), (137,0xe2047c10007d038819406002d), (139,0x3589a2438817007f82000f2071032818006002d), (150,0x3589744388170060024005a010), (159,0x7563819a24c6c5f90e203fc1920a903881bc0cc064), (160,0xeac7030b802000e206c032018409e030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b84e68006e0036014581e48051609ae0145811580516002e0145842b80516112e0145845c8051603c6014580f28051603be01458037805160e160145859d81dc2002f0179000bc112c002f038d000bc23cc002f0797000bc2314002f044d000bc1994002f04bb000bc0594002f0375000bc044c002f059d000bc029c002f0669000bc260c002f009d000bc1044002f054b000bc0d14002f041b000bc005c028b033700a2c00e40acd01358001804d612ca013583bb804d600020135818a804d6099601358228804d6089a0135825d804d60c5201358670804d60ce601358332804d608920135809a80516131e014581f5805160142014583b7805160c9e014586078051607e2014583ff80516028a0163808c8058e06760163833d8058e0416016384278058e0e2e016382bb8058e0832016383ba8058e0ee2016381988058e066a016385cb82e1a026b04bb009ac18a4026b0449009ac1ddc026b08f3009ac0c54026b09f3009ac04d402c7064f00b1c1ffc02c7011905ea404d60eee01358479804d600c20135803a804d608960135825d804d60c5201358229804d6071a013584b2804d60f2e0135818a804d6089e013584e6804d6003601358071804d603f6013580fe804d6183e013583b8804d600620135835c804d615720654800dc2594003701bb000dc06e4003701bd000dc06dc00370aeb000dc2cec19a1000380008000e0f2e000384628000e08a2000382278000e08960003825d8000e0c52000386708000e0ce6000386438000e0032000380018006e032e001b80cd8006e03e2001b800d804d6069e013584f7804d6026a0163848f8058e128a016383278058e088e016384e88058e02f2016383718058e0d82016382f48058e0bfe0626809ac3384026b001b009ac0d3c026b09ef009ac000c026b01c9009ac068c026b019f009ac066c026b0199009ac0644026b0197009ac064c026b0c87009ac19cc026b0019009ac10e4026b043d009ac3214026b0443009ac0004026b0797009ac113c026b044d009ac112c026b0321009ac12ec026b0629009ac10fc026b0453009ac029c026b0895009ac111c026b0997009ac1e64026b09d1009ac2924026b013500b1c059c02c7060f00b1c04dc02c7046500b1c1eec02c70697054a404de19c201378339804de0232013784e8804de069e013784f7804de08860137825d804de0c5201378229804de0f32013785d5804de08a2013781f8804de05de013780b1804da02cf08d5060c4058e0fee016383688058e066a016383088058e024a097a809bc2744026f0ce1009bc0d3c026f09ef009bc110c026f04bb009bc18a4026f0453009bc19cc026f0799009bc2eac026f0abb009bc0464026f044b009bc0e34026f0451009bc1134026f0665009bc321c026f043f009bc10ec026f0131009bc23fc026f0a81009bc2e9c026f0aff009bc0cdc026f0903009bc0bdc026f0611009bc1fd4026f040f009bc1b7c026f09a70638404d619c201358339804d6097601358314804d608a601358001804d603360135800d804d6000201358643804d60032013581a7804d613de01358053804d6112a01358223804d60f32013580e4804d60326013584cb804d613a201358524804d608720135821e804d6190a01358221804d60346013585d5804d6033e013580cc804d6032a0135821f804d6087601358331804d60ed601358332804d60cc20135864d804d6091201358366804d6026a01378098804de18960137867d804de021601378249804de028601378233804de0fea01378124804de0d9e013785b58310a026b0451009ac0fc4026b02ef009ac113c026b040d009ac2684026b07f7009ac2a64026b0c4d009ac0cd4026b030b02dc404c6089a013181f4804c608a2013181f8804c60f3201318225804c6097601318314804c608a6013181c6804c619c2013181a7804c613de013183cb804c6099601318227804c60ce601318332804c608be0131847f804c61a12013185d3804c6132201318481804c6149a01318207804c6059601318251804c6006e0131833a804c60632013185278116a014f044b0053c0e34014f01f10053c0724014f019b0053c065c014f08c50053c1144014f044f0053c1134014f01650053c0dd4014f03cb0053c05dc014f04990053c097c014f059d0053c173c014f00a70098c265c0263009d0098c26dc15b9001b80018006e0392001b80cd8006e041a001b86438006e19c2001b83398006e0032001b80008006e0976001b83148006e0892001b80718006e0142001b80968006e0676001b800d804c6126a0c048096c0284025b01f10096c0834025b06730096c1994025b04bb0096c191c025b095f0096c0bac118100e383cb8038e089e00e382258038e097600e383148038e0cca00e382298038e13e600e380308038e071a00e380d48038e15a600e3833d8038e148600e3844b8038e074a066a8001c321c00070ce10001c19cc000700190001c00040007044f0001c1134000703210001c12ec000706290001c10fc000700030071c0d3c01c709ef0071c038c025b03eb0096c247c025b09450096c0b94025b064f0096c111c025b09d10096c05e4025b012d0098c0464026309eb0098c200c0263033f0098c04c4026b0465009ac1eec026b0169009ac19bc026b09dd009ac1a5c026b0347009ac0f44026b0159009ac1454026b096b009ac0cc40aed01318670804c60ce60131825d804c60c52013184a2804c6088e013180bc804c6069e013184f7804c6190e0131800c804c6123e01318327804c60232013182a6804c613d6013184e8804c608720131821e804c6190a01318221804c60cca01318098804d60cde0135809f804d60c22013585df804d602b2013580f781aca026301190098c27440263044d0098c0b94026309450098c247c026303eb0098c321c026300190098c10e40263043d0098c3214026304430098c1e5c02630ce10098c0cec026306690098c044c026306490098c184402630d010098c2d140263060f0098c004c0ea9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb83328002e19c2000b83398002e0976000b80008002e0006000b83bb8002e026a000b81a78002e13de000b83148002e08a6000b800d8002e028a000b82498002e0942000b81a28002e0232000b818a8002e0ffe000b84798002e12ca000b80408002e00fe000b80418002e00fa000b80ac8002e0382000b85928002e15fe000b83ba8002e02de000b80b98002e081a000b81ef8002e1532000b854b8002e0616000b83b88002e001609d880b9c0ce402e7044b00b9c12ec02e7062900b9c114c02e7038d00b9c338402e7034f00b9c27bc02e7067300b9c199402e70c8300b9c110402e7016900b9c317402e70c5f00b9c180402e70ba700b9c2dac02e7033700b9c1fd40ee1016f825d805be0c52016f8229805be12e2016f854e825aa02d3045100b4c0fc402d3033900b4c112c02d304bb00b4c18a402d3045300b4c0e3402d30ce100b4c0d3c02d309ef00b4c1e1402d3079700b4c0c5402d304cb00b4c113c02d3044d00b4c19cc02d3066500b4c058c02d30c8500b4c181402d3025500b4c2d8402d309f100b4c2d7c02d3061d00b4c0cdc0f390163819c8058e08960163825d8058e0c52016382298058e071a016386708058e069e016384f78058e0ce6016383328058e0886016383088058e1756016385d48058e12060ba680a2c23cc028b00a700954006e0896001b825d8006e0c52001b82298006e071a001b83bb8006e11e6001b84b28006e0f2e001b818a8006e089e001b83278006e132e) (ReplayFast.packedGroup 0 0xb82288002e07e2))))
def a7 : List (Nat × Nat) := [(1,0xd625d10e2030012002d), (5,0xd621c409683f41f00c005482400de02d), (11,0x6b10e205e01fe08003e81e40e2065016808003e011), (13,0x1ac4ba01c407f83e0120080038818005a01f), (83,0x1ac438817107f82000f207103280c005a01f), (113,0x1ac438817e0bc04b01f007f03880c005a01f), (150,0x35887102e20f907801fc0c801f), (152,0x358997c38817809d04b01fe0fd07c039019e0cd06002a413206403080c005a01f), (154,0xd621c407f030012002d), (155,0x6b132f87102f016009d04b02200ff07e83e019e0c005481900c2030016807c030011), (162,0x1ac43880ff04001e40e206503080b403e011), (177,0x6b132f87102f016007f83f41f00ee072033c180099030812004001f), (179,0x358858023c0f8040018409e03e01d808003e011), (180,0x6b12e807102f016008f03fc1fa0f8077039019e0c005482640c205002400b804001f), (183,0x6b10b003e0100061026808003e011), (185,0xd625d00e205e02c011e07f83f41f00ee0720300152099030814009c04c02400b804001f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f800d8027e0eee009f84798027e1656009f81908027e0016009f82928027e0cca009f80a28027e0232009f85858027e0926009f82508027e068a009f818a8027e0ffe009f819c8027e12ca009f84628027e089e009f82268027e013e00c980a880326029e00c980ab8032602b200c985248032616da00c98597803260eea00c9861e8032618a200c986278032618e600c985ca80326174e00c985d48032605b20b90804fc002c013f0665004fc3384013f0673004fc12ec013f0001004fc000c013f0777004fc04d4013f034f004fc27bc013f0629004fc114c013f001b004fc0514013f0119004fc23cc013f0b0b004fc124c013f0315004fc1ffc013f0965004fc113c013f0c83004fc1104013f016f004fc04dc013f0771004fc027c019300c900cac2e94032b0c4f00cac1804032b083700cac0b3c032b09a902424032608a200c981f880326097600c983148032608a600c980a280326023200c9822580326071a00c98479803260f2e00c9822780326065a00c9820780326059a00c980b480326149a00c9845a80326016a00c9847780326068600c984b38200a013f044b004fc3384013f0673004fc12ec013f0629004fc114c013f038d004fc0004013f0003004fc04d4013f034f004fc27bc013f001b004fc1ddc013f08f3004fc2cac013f000b004fc1994013f0145004fc0464013f0b0b004fc124c013f0345004fc0c54013f07ff004fc2594013f00c9004fc01fc013f0083004fc01f4013f04d9004fc2c94013f08d1004fc313c013f016306314002e08a2000b81f88002e0cca000b86708002e0ce6000b825d8002e0002000b80018002e0eee000b809a8002e069e000b84f78002e0c52000b82298002e0036000b80a28002e0232000b84798002e1616000b82498002e0942000b818a8002e0ffe000b84b28002e089e000b80058027e013e019580dc80656037a019580db80656038e0195857f8065616da0195859280656026e019583ba806560ee2019581ec8065602d2019580b980656081a0a9880b9c320c02e7044100b9c2e9402e70c5d00b9c317c02e70b6b0300405a608a2016981f8805a6089e01698225805a6065a01698207805a6059a016984b5805a6116a01698549805a6068608f4804fc12ec013f0629004fc114c013f0003004fc1ddc013f0ce1004fc19cc013f0001004fc04d4013f034f004fc27bc013f001b004fc0464013f08f3004fc2c2c013f000b004fc1144013f03f1004fc1994013f0145004fc124c013f04a1004fc0c54013f07ff004fc0ce4013f044b004fc0e34013f044f004fc320c013f0441004fc2cac013f009f00b4c103402d303df00b4c2a6402d3030b00b4c05cc02d3016f00b4c04dc02d3016900cac1dc4032b09a10300405ce11e6017384b2805ce0f2e01738462805ce089e01738225805ce02a6017380a8805ce02aa01738524805ce0eea0173854b805ce0ee201738425829b202d30ce100b4c19cc02d3011900b4c0d3c02d309ef00b4c1e1402d3045100b4c113c02d3044d00b4c05bc02d3013700b4c1dc402d309a100b4c315402d30b9b061f404de097601378314804de08a601378584804de12d607f4804fc112c013f0ce1004fc19cc013f04bb004fc18a4013f0453004fc0e34013f0001004fc000c013f0135004fc0d3c013f09ef004fc006c013f0777004fc23cc013f0b2b004fc0464013f0b0b004fc002c013f0665004fc0514013f0493004fc1284013f0345004fc0c54013f07ff004fc0ce4013f0965004fc113c013f0c83004fc1104013f0169004fc013c013f0155004fc2fb4013f0a49004fc1dd4013f009f009bc3174026f0c5f009bc1804026f0ba7009bc2dac026f0337009bc1fd40ee1009f80018027e19c2009f83398027e0976009f83148027e08a6009f83bb8027e0002009f809a8027e069e009f84f78027e0036009f808c8027e11e6009f85858027e0016009f819c8027e062a009f83ff8027e0896009f81c68027e1656009f80b48027e009e009f85248027e0eea009f80aa8027e016a009f804f804de009a01378228804de07e201378332804de028a01378250804de068a013783c2804de0f2e01378475804de099601378226804de026e01738642805ce0c0a0173812a805ce16c2017385af805ce13e20173819b805ce092a017383ce805ce11de066e80b4c002c02d3066500b4c338402d3067300b4c12ec02d3000100b4c000c02d3077700b4c04d402d3034f00b4c27bc02d3062900b4c114c02d3001b00b4c051402d3049300b4c128402d3034500b4c0c5402d307ff00b4c0ce402d3044b00b4c0e3402d308f300b4c259402d3079700b4c113c02d30c8300b4c110402d3016900b9c317402e70c5f00b9c05cc032b015100cac053c032b0a4900cac2db4032b077500cac1804032b0ba700cac2dac032b033700cac217c0ee101738670805ce0ce60173808c805ce067201738225805ce097601738314805ce08a6017381c6805ce069e017384f7805ce0cca01738641805ce0882017380b7805ce02e601958300806560eea019585d380656024e0195819b8104a02d3000b00b4c114402d303f100b4c04d402d302ef00b4c199402d304bb00b4c338402d3067300b4c000402d3000300b4c1ddc02d3034f00b4c27bc02d3062900b4c114c02d3001b00b4c051402d304a100b4c0d1402d3031500b4c1ffc02d3033900b4c112c02d3038d00b4c1e1402d308f300b4c259402d3079700b4c132c02d3044f00b4c113402d3016900cac0544032b014f00cac0574032b0a4900cac2db4032b077500cac065403630c8500d8c18140363025500d8c2d840363093d00d8c27c40363032d00d8c1874149901958670806560ce601958000806560006019583bb80656026a019581a78065613de0195825d806560c5201958229806560036019580a28065611e601958221806560262060c80b4c338402d3067300b4c046402d304bb00b4c18a402d3045300b4c0c5402d3016900cac3344032b077500cac2e94032b012700cac0cb411cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f84b28027e118a009f82278027e089a009f85958027e013e014f80648053e02a2014f80a78065602ae019580ac806561492019585b680656165e019583ba80656187a0195862880656189e0195863980656172a019583fb8065617520195816082e42019300030064c1ddc01930ce10064c19cc019300010064c04d40193034f0064c27bc0193001b0064c0464019303150064c1ffc019304bb0064c18a4019304530064c23cc019304510064c113c0193016f0064c04dc019307710064c268401930c550064c314401930b930064c05b4019303710064c1e9c0ee9009f82258027e19c2009f83398027e0976009f83148027e08a6009f81c68027e0002009f80018027e026a009f81a78027e13de) (ReplayFast.packedGroup 2 0x9f86708027e0642009f80058027e0a4a009f82288027e07e2009f809a8027e05de009f83328027e0ce6009f825d8027e0002009f80018027e0eee009f81a78027e13de009f83148027e08a6009f800d8027e028a009f808c8027e11e6009f85858027e0926009f82508027e062a009f83ff8027e0672009f82258027e071a))))
def a8 : List (Nat × Nat) := [(5,0x6b10e205c01fa0f806002a412002d), (79,0x6b10e205e02e00fd07c030012002d), (100,0x1ac438816007e83e01ca0c0054024005c02d), (155,0xd6216007c02000c205001d808003e01d), (180,0x1ac4aa81c409604781fe0fd06a82740c2030016808003e011), (185,0x1c407f83f41c80d406002a413a099027013009002e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb84f98002e089e000b83328002e02fe000b82458002e19c6000b81018002e17ae000b84138002e0c22000b82428002e02d605508001c10e40007044f0001c112c000700bf0001c12ec000706290001c1a0c000704530001c0e34000709f30001c11340007043f0001c0804000700850001c0234000701c10001c2b4c00070b370001c2a540007098d0001c119c00070265023240006118a00018227800060976000183148000619c2000183398000600020003818a8000e0006000b83bb8002e12ca000b84798002e026a000b81a78002e13de000b800580046131e001184a2800460c9e00118223800460ffe001180bc800460022001b80cb8006e0336001b80f88006e0dc6001b82f48305a00230ce10008c19cc002304bb0008c18a4002301350008c002c002309450008c111c002301790008c000c002307770008c263c0023064f0008c0464002300010008c0c54002307ff0008c1134002302e50008c0fac0023034f0008c27bc002306630008c1db4002304370008c23cc002309650008c1e5c002308c50008c113c0023044b0008c200c002309eb0008c0cfc0023022b0008c00440037033b000dc10240037066f000dc22e400370515000dc01bc00370331000dc1c2c00370771000dc006c029f069700a7c29d4029f031900a7c001c029f0a9704674006e02b2001b80f48006e0aee001b82f4825aa00230ce10008c19cc002300030008c1ddc002308f30008c04d40023034f0008c27bc002304bb0008c18a40023000b0008c2514002304470008c05e40023098f0008c193c002309eb0008c08ac002306650008c1c4c002308030008c0cfc002301190008c1534002300010008c0c54002307ff0008c198c0023076d0008c10dc002309650008c113c0023044d0008c006c0023001100a7c23d4029f00c900a7c1384029f014f00b4c050402d3066f00b4c1c7c02d3006f00b4c1acc02d30ab300b4c077c02d30c4f00b4c234402d30c3d00b4c2bfc02d3064303084004619c20011833980046131e001183278004602320011825d800460c52001184a280046088e001182268004605ca001181f580046069e001184f7800460f0a001184798004612ca001183cb80046118a0011822880046089e00118225800460cca001180418004600fa001180ac8004603d20011859280046013e00118371800460bd200118586800460eea0011830a800460c4e001186528004612d6001183b88004611f2001180148004615260011817a8004618260011817f80046127a00118008805a6173a0c5e800dc338400370135000dc0d3c003709ef000dc000c0037000b000dc263c0037064f000dc19cc00370777000dc23cc003704bb000dc18a400370945000dc111c00370179000dc200c0037033f000dc27ac00370119000dc153400370001000dc0c54003707ff000dc1134003703eb000dc198c0037076d000dc10dc00370965000dc113c00370665000dc006c02d308f500b4c138402d3014f00b4c19bc02d3071f00b4c1a5c02d306b300b4c095c02d3031900b4c077c02d3052b00b4c0c0c0d59014f84798053e0f2e014f82278053e0896014f81ba8053e0cd2014f80898053e0d32014f84fb8152a0193048b02504027e065a009f82058027e12d6009f828a8027e06620576800dc338400370673000dc000c00370777000dc23cc00370135000dc0d3c003709ef000dc12ec00370629000dc002c00370945000dc111c0037022b000dc05e40037098f000dc193c00370119000dc000400370315000dc1ffc00370965000dc231400370451000dc113c0037044b000dc199400370083000dc01f4003701e9000dc2bfc00370b25000dc17a400370b0d000dc1dd400370ca5000dc25ac00370771000dc2a4c003703ef000dc18f40037062b000dc317400370611000dc004400370b5d000dc32140c09000b86708002e026a000b81a78002e13de000b83398002e0006000b83bb8002e11e6000b84b28002e0002000b818a8002e08a2000b82278002e0976000b83148002e08a6000b800d8002e0ffe000b808c8002e028a000b80058027e0326009f80cb8027e0322009f80cd8027e0346009f844a8027e16da009f85928027e026e009f82238027e0eea009f83b88027e07e2009f81ec8027e013e00c9820680326134200c985c980326153200c9862a80326155e0c50804fc0004013f0003004fc1ddc013f0965004fc3384013f0673004fc23cc013f0135004fc0d3c013f09ef004fc006c013f0315004fc1ffc013f000b004fc065c013f019b004fc113c013f0119004fc068c013f0137004fc1dc4013f04bb004fc18a4013f0453004fc0514013f0895004fc111c013f0169004fc064c013f0191004fc2c94013f0775004fc1e5c013f0167004fc2db4013f0aff004fc0724013f019d004fc0664013f0321004fc1994013f0c83004fc1104013f0ba5004fc183c013f0601004fc110c013f02cf004fc3214013f09a9004fc10f4013f0485004fc19bc013f08f5004fc1384013f0cc7004fc1a8402e5000b86708002e0ce6000b80008002e0006000b83bb8002e026a000b81a78002e13de000b825d8002e0c52000b82298002e0036000b80a28002e0232000b818a8002e0ffe000b819c8002e0f0a000b84798002e12ca000b83cb8002e118a000b82278002e0896000b85858002e068a000b80058027e088e009f82998027e02f2009f80728027e13d6009f847a8027e13fe009f82708027e03ca009f80f98027e182a009f843a8027e0692009f819b813ca001706650005c3384001706730005c12ec001700010005c000c001707770005c04d40017034f0005c27bc001706290005c114c0017001b0005c0514001701190005c23cc00170b0b0005c124c001704a10005c0d14001703150005c1ffc001707850005c2594001704510005c113c0017044d0005c0c840017000b004fc1494013f009f0064c06dc019301c70064c070401930aed0064c2db4019301370064c0324029f0c3d00a7c3144029f0c4f00a7c30240ee1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb821c8002e087a000b86428002e0886000b83418002e1176000b84f98002e08a6000b821f8002e0876000b83318002e0ed6000b83328002e0cc2000b80058004608ce001184be8004608ca001180b6800460022001b86488006e0fca001b84908006e1482001b81168006e049a001b82318006e1802001b85048006e158a001b82cc8006e065a001b81618006e0c1a001b82428006e17ee001b8107826a2002304650008c113c0023044b0008c12ec002306290008c1124002300bf0008c0e34002306650008c2bb400230b750008c07fc0911000b86438002e19c2000b83398002e0002000b80018002e0872000b821e8002e190a000b82258002e0976000b83148002e0d06000b82298002e071a) (ReplayFast.packedGroup 2 0x230c870008c3384002306730008c000c002304390008c10f400230c850008c113c0023044b0008c02fc002304bb0008c18a4002306830008c114c0023043f0008c05ac002309670008c184400230ad30008c080c1489000b86438002e19c2000b83398002e0002000b825d8002e0c52000b82248002e0006))))
def a9 : List (Nat × Nat) := [(0,0x6b10e2030012002d), (1,0x6b131b174438812d04881fc0e2030), (5,0x358974438817007f03901c20c001800b404001e), (8,0x6b12e8871018009103f81a406002f), (79,0x35885801f20f60740354170080030814004001f), (100,0x3ab1c0c25807103780ec05e02d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5980ec801660e6605028001c113c0007044b0001c12ec000706290001c1124000700bf0001c0004000706830001c114c0007038d0001c3384000706730001c27cc0007044d0001c321c0007043f0001c10e400070003002cc083400b30199002cc067400b301c9002cc2b4c00b30b37002cc2a5400b30467002cc25f408c9000386438000e19c2000383398000e00020003825d8000e0c52000382248000e00060059821c8016608a200598341801661176005981f88016608a6005982258016603520059822780166017e00598005801660c9e005981c68016613e6005981848016611d600598462801660642005983b1801660cca0059821f8016617e20059802c806560c8e019580bf80656081a0195800d8065608ce019584be8065608ca019583dd8065602da0195834b806560aa2019583378065606860195802e8065611be0195842480656069a058080bfc338402ff067300bfc12ec02ff062900bfc112402ff066500bfc191c02ff043900bfc10f402ff0c8500bfc110c02ff0c8700bfc000402ff000300bfc1a0c02ff08bb00bfc27cc02ff045300bfc113c02ff044b00bfc0c8402ff043f00bfc05fc032b046700cac25f4032b046500cac1eec032b016d00cac1a5c032b049f00cac19bc032b060d00cac267c032b02c500cac06fc1351017f8670805fe0ce6017f825d805fe0c52017f8224805fe0cca017f8323805fe0872017f821e805fe190a017f8221805fe0002017f8341805fe08a6017f8225805fe0352017f8227805fe017e017f845d805fe13e6017f8008805fe19ca017f824f805fe0cde017f8306805fe058a0ce6802cc059400b30375002cc0f2c00b30177002cc126400b3059d002cc053c00b305d3002cc159c00b3006d002cc00fc00b3035d002cc03cc00b30aab002cc01640af1000b86708002e0ce6000b80008002e0d06000b84f98002e0976000b83148002e08a6000b8005805fe041a017f80cd805fe0392017f80f8805fe026a017f84cb805fe04be0894809ac193c026b044b009ac12ec026b0629009ac114c026b038d009ac19cc026b09f3009ac113c026b0763009ac1994026b0661009ac1124026b0765009ac02fc026b01a9009ac2b4c026b0b75009ac1674026b0897009ac2e0c026b067b009ac290c026b03cd009ac0764026b03ad009ac2fdc0c6d000b83278002e19c2000b83398002e0002000b83418002e13e6000b825d8002e0c52000b82298002e0612000b84628002e089e000b82258002e0016013584cb804d60792013580bc804d6023201358616804d61256013581b4804d61506013583b3804d60d46013580f9804d60dba0626808cc338402330673008cc265c02330179008cc000402330683008cc27cc023304bb008cc18a402330453008cc113c0233044d008cc0c8402330665008cc321c0233043f008cc10e40233043d008cc321402330443008cc045c023308b1008cc039402330cd5008cc11940233097d008cc0fa402330467008cc128402330b43008cc22dc02330551008cc0c6c0233033f02524002e0896000b825d8002e0c52000b80008002e0d06000b82298002e071a000b86708002e0ce6000b84f98002e0612000b84758002e118a000b82288002e089e000b83b18002e0cca000b83318002e1906000b82208002e088a000b82248002e1176000b83b28002e017e000b80d48002e17e2000b81f88002e0016011983b68046612ca011983b980466185a0119849580466086e01198520804660206011981b480466029e0119832380466023201358206804d6026a017f80b9805fe02d2017f8672805fe0aa2017f8337805fe0686017f846f805fe069a017f824d805fe03f6017f8102805fe0e06017f833c805fe13f6017f8258805fe00be09f880b9c25f402e7060500b9c317c02e70c8500b9c22ac02e7010900b9c184402e706d1062a404d6089e01358225804d6017e01358033804d617a201358399804d6147e013581038236a02330ce1008cc19cc023304bb008cc1994023308c5008cc23ac02330629008cc000402330683008cc114c023309f3008cc112c0233038d008cc06a402330369008cc053c02330647008cc093402330a41008cc1144023303f1008cc113c023300bf008cc320c02330441008cc111402330119009ac04d402e7097d00b9c08b402e70a0900b9c103c02e7045f00b9c05a402e70ce500b9c154402e7045b00b9c0d0c02e702f1046f405a619c201698339805a6097601698332805a6118a01698475805a60c5201698000805a60d0601698229805a613e601698225805a6071a016980d4805a606d2016980a7805a60c8e016984b3805a602da016985ef8313a029f037500a7c0f2c029f047302ce404d606d20135825d804d60c5201358000804d60d0601358229804d60896013580d4804d6071a01358670804d60ce6013584f9804d611d601358462804d608a201358332804d60c0a0135862f804d6190a013580be804d6115601358221804d60f2201358306804d608be013585ef804d6058a013584b3804d608b601358337804d61352013582a8804d60cea0135806e804d6068e0135803c811ca0233044b008cc0e340233044f008cc019c0233048b008cc338c02330bd1008cc081c023308db03994002e08a2000b86708002e0002000b83418002e1176000b81f88002e0976000b83148002e08a6000b82258002e0892000b80d48002e089e000b805f8002e0ce6000b84f98002e0642000b81ab8002e0cca000b86438002e087e000b821c8002e0006000b80058046606760119824680466081a0119800d8046608ce011984be8046608ca011983dd8046602da0119834b804660aa2011983378046606860119802e8046611be0119842480466069a0580800dc114400370ce1000dc000400370683000dc22ec003703f1000dc12ec00370629000dc114c0037044b000dc1124003701a9000dc113c003700bf000dc19cc003709f3000dc004400370ce5000dc15440037066f000dc0d0c003706fd000dc0d3411bd) (ReplayFast.packedGroup 3 0x45100d1c25f40347017300d1c181403470c5f00d1c117c03470c8500d1c22ac0347010900d1c2f7c0347044300d1c18440347060d00d1c116c034702c500d1c19d4034702f100d1c150c0347040f00d1c242c034708f900d1c0a440c7d0067825d8019e0c52006783418019e08a6006784f98019e0cca006784628019e11d6006782258019e071a006780d48019e06d2006780a78019e0c8e0067802c8019e089e0067805f8019e00ce01a3861a8068e032a01a383138068e0e6601a380128068e148601a3833f8068e041e01a38569819ba032b044f00cac112c032b00bf00cac28fc032b0207046d401660896005980d480166089e0059805f801660402005980e08016615a6005982c08016612ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b18229806c6089601b18332806c6068e01b18207806c60d2201b18504806c615da01b18116830f2034704bb00d1c18a40347000100d1c1a0c0347045300d1c1d8c03470ce100d1c19cc03470bf100d1c0cac0347006700d1c1994034708c500d1c23ac034709f300d1c112c0347038d00d1c06a40347036900d1c053c0347064700d1c29040347) (ReplayFast.packedGroup 0 0x6c619c201b18339806c6000201b18341806c613e601b1825d806c60c52))))
def a10 : List (Nat × Nat) := [(1,0x6b12e887101fc0c003000c005a01e), (5,0x358871018006001800b404001e), (13,0x6b12e887102e00fe07a038418006e03200c005e02d), (44,0x6b10e204b410007f03c81c40dc019), (51,0x35887101c209f04881fc0e203001780b403a019), (140,0x6b12e887102e00ff060018006002d), (154,0x6b10e205f82f012c07f03e01e006001800b404001e), (167,0x10007903b01c40ca03c01c00c805a014), (180,0x1ac43880ce06002a00fe06901800b403a019), (185,0x7102e00fd07283381800a904881e40e206e02880c005c02d), (191,0x1ac4ba21c40b803f81c80e1060019006002d), (202,0x1c404001fc0f207102d80bc05401d), (209,0xd621c40b803f41c20c0054828013e07f01800b403a019), (216,0xd625540e203f41ea0e106002a014009f03f81a005c02d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6830077c27cc01df04bb0077c18a401df04530077c113401df044b0077c2a5401df05e50077c314401df0c730077c299c01df028104d44037619c200dd833980376097600dd831480376089200dd833280376000200dd83418037600c200dd83238037613e600dd82298037612ce00dd824f8037600f200dd803a80376001600dd800d8037612ca00dd80bf80376001e00dd822880376117600dd81f880376089600dd80d4803760f2e00dd806e803be041e00ef8576803be0cf600ef82c0803be18a200ef861e803be028e00ef8335803be069a00ef8162803be11c600ef80d8803be065a00ef83fb803be047200ef847e826ea01bb0001006ec094c01bb0ce1006ec19cc01bb04bb006ec18a401bb0449006ec199401bb0683006ec018401bb0647006ec27cc01bb0453006ec259c01bb0551006ec0d0c01bb049f006ec19bc01bb0079006ec1d8c01bb0bf1006ec0cac01bb000b006ec01d401bb0451006ec22ec01bb03f1006ec112c01bb01a9006ec113401bb00e3006ec2a5401bb0897006ec140c01bb0209006ec314401bb0347006ec0cc401bb08d1006ec0b1401bb08df006ec186401bb0443006ec26a401bb02f3006ec337401bb0a37006ec242401bb0611006ec04240c1d005380308014e00ea0053825d8014e0c52005382298014e0896005380d48014e13e60053802980376023e00dd8071803760a0600dd80fe803760c2e0732803cc12ec00f30629003cc112400f30001003cc1a0c00f30453003cc1d8c00f30ce1003cc19cc00f30bf1003cc27cc00f30061003cc01d400f3000b003cc006c00f30965003cc05fc00f3000f003cc199400f30647003cc114400f308bb003cc0fc400f30797003cc231400f3044f003cc25f400f30079006ec2b4c01bb006f006ec075c01bb0175006ec29d401bb0207006ec171c01bb0429006ec03bc01bb0311006ec00c401bb0c55006ec16b40ee100798000801e612fa00798670801e60ce60079825d801e60c5200798341801e608a6007984f9801e6089200798030801e600ea00798005801e60036007984b2801e602fe00798007801e60cca00798323801e608a20079845d801e607e200798227801e612ce0079824f801e60aa20079862a801e6068600798162801e600f200dd83b880376045200dd82d68037604a200dd82618037604ee08de803cc338400f30001003cc1a0c00f308bb003cc25f400f30673003cc12ec00f30629003cc114c00f309f3003cc112400f30061003cc01d400f3000b003cc006c00f30965003cc05fc00f3000f003cc199400f30647003cc259c00f3049f003cc315400f302c5003cc154400f30343003cc19bc00f3033d003cc181400f30c85003cc113400f303e9003cc1d8c00f30bf1003cc0cac00f30451003cc0fc400f3044b003cc06a400f30797003cc0c8400f301a3003cc1dd400f30253003cc05cc00f3020f003cc071400f3067b003cc160400f30337003cc0d3400f30079006ec13dc01bb08df006ec1fdc01bb004b006ec0afc01bb03e5006ec13bc01bb09f9006ec0c6c094900798107801e6037a00798225801e60352007981c6801e611d600798462801e601ba007985bb801e600f201b384fa806ce079a047280b9c094c02e7097d00b9c127c02e70c5500b9c0b1402e7032b00b9c140c02e709a900b9c0cc402e7017300d9c337403670909030c4068e089601a380298068e023e01a382f28068e135201a3836881842001f06650007c12ec001f000f00d1c209c0cdd017f8030805fe00ea017f8101805fe038600e2800dc338400370673000dc12ec00370629000dc112400370665000dc191c00370001000dc1a0c003708bb000dc27cc00370c87000dc10fc00370439000dc019c0037097d000dc119c00370ceb000dc006c02ff040d00bf4019e089e006782258019e0642006782328019e0f76006782f58019e0d2e066e8005c0184001700750005c07fc001701bf00714000e0c9e000382258000e0976000383148000e0002000383418000e08a6000381c68000e19c2000383398000e13e6000381848000e11d6000384628000e08a2000382278000e089a000383b18000e0cca000383318000e0cc2000380058000e0006006784cb8019e0f32006780bc8019e005a0067808c8019e0ee6006786168019e1256006785208019e05ae006781b48019e198a0067817f8019e00ce01a380b48068e116201a3866a8068e034601b380d8806ce0d1601b38249806ce02be01b384b3806ce13fe01b3845c806ce00de01b3853a806ce03da01b380f9806ce0b8a01b3801e806ce0d2601b38073806ce085201b38313806ce0e6601b3804b8232203630c5f00d8c25f4189d01a384958068e089e01a382258068e101a01a382508068e133a01a384ab8068e10da01a3845b8068e001201a381b08277a02d3017900b4c059402d30375061b4019e0792006782258019e071a006784758019e118a006780728019e06ea046e8016c066c005b01f10016c097c1129000380058000e0c9e000382258000e0976000383148000e0002000383418000e08a6000381c68000e19c2000383398000e13e6000381848000e11d6000384628000e089e000383328000e08920003805f8000e035200038001800b612ca002d83b9800b6185a002d8495800b606d2002d80a7800b60c8e002d802c800b6005a006781068019e0392006782c08019e1486006780ec81cca005b0ce10016c19cc005b00010016c12ec005b06290016c1124005b00670016c1a0c005b04530016c27cc005b06650016c2314005b08eb0016c112c005b038d0016c06a4005b03690016c053c005b06470016c0164005b0a410016c1e24005b04510016c22ec005b03f10016c113c005b00bf0016c0c5c005b01a30016c05a4005b0ce50016c1544005b066f0016c0d0c005b033d0016c06c4005b08df0016c0d34005b02f10016c09d4005b049b0016c109c005b01ff0016c0814005b020f0016c2c64005b0a430016c30f4005b002d00d9c08b4036709f900d9c0c6c0965) (ReplayFast.packedGroup 3 0xe2803cc114400f303f1003cc1e5c00f308c5003cc113c00f30ad3003cc01bc00f301d7003cc29d400f30207003cc10a400f30305003cc0c4400f30031003cc26ac0ee10053803c8014e0976005383148014e0892005380008014e0d06005382298014e0ec6005386708014e0ce6005385f88014e0656005380308014e00ea005380058014e0036005384b28014e0cca005383238014e08a20053845d8014e07e2005382258014e0352005383cb8014e13e6005384b38014e0cde0053824f8014e0aa2005381a18014e01ba005383ba8014e00a600ef83b8803be04a200ef8164803be01de01738107805ce15da017382c0805ce18a2017381a6805ce0452017382618237a01df0ce10077c19cc01df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1650029c112c00a7038d0029c27cc00a703090029c231400a703210029c021400a700b90029c070400a701e90029c308400a707ad0029c327c00a708d304654006e0976001b83148006e0002001b83418006e08a6001b86708006e0ce6001b82248006e1176001b80308006e00ea001b80058006e00360053803c8014e00a600dd8106803760392) (ReplayFast.packedGroup 0 0x29c338400a706730029c12ec00a706290029c000400a706830029c114c00a7))))
def a11 : List (Nat × Nat) := [(1,0x1ac43880c003000c005a01e), (5,0x6b10e204a41f007f03880c005a01f), (7,0x6b12aa071025c08003f81e40e206401800bc05a01f), (13,0x35887101fc0e106000c005a01f), (22,0x6b10e205c410007d03c81c406002d), (41,0xd6265e0e204b418007d03280f806002d), (51,0x1ac4bf45d10e204b02500a8038819006002d), (180,0x6b104001f40f207103280f007603801900b403a019), (191,0x6b10e204bc1f007f03880c005a01f), (216,0x71019c0c0048813805c028)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4384758010e0c52004383418010e08a6004384f98010e0896004381c68010e132e004381848010e185a004384958010e02d2004380478010e0122004385208010e0362004382498010e114e004381b48010e049a004381e48010e0cc6004383b68010e086e0043803d8010e0646004381908010e112e0043842b8010e0d26004380378010e03a2004382388010e0b8a0043818c8010e01d2004380738010e0fda004383138010e0e66004381968010e0e7a004382c58010e14120043819f8010e0606004381168010e0036087e8016c12ec005b06290016c0004005b06830016c114c005b09970016c0f24005b0c870016c3384005b06730016c000c005b00190016c01ec005b064f0016c112c005b038d0016c27cc005b08eb0016c2314005b04510016c113c005b002d0021c0dd4008700530021c0704008701f30021c11cc008707ad0021c123c0087030b0021c0cd4008700a90021c15b4008703050021c010c019707710065c0fbc0197025102984014e06ea005386708014e0ce60053825d8014e0c52005380008014e0d06005382298014e02ca005381e48014e190e005380018014e00320053803d8014e0122005381918014e0c9e005382258014e071a005384f98014e118a005382268014e0642005386418014e08820053839e8014e0e96005381988014e00a600cb81898032e11ba00cb83ba8032e18fa00cb81298032e00f200cb843f8032e11c600cb84168032e162a00cb86288032e0f5a00cb86398032e019605c2803cc086c00f30ab5003cc1f5c00f303e3003cc099c09e1005386708014e0ce6005380008014e0d06005384f98014e0976005383148014e08a6005380b28014e0896005381c68014e0e7a005381ba8014e0f2e005381e48014e190e005380018014e0032005384b28014e00f6005380488014e0646005383278014e0612005384758014e118a005382288014e089e005381908014e0ee2005384e78014e04a2005383998014e09060053801b8014e03a6005382478014e0e0e005382388014e00da0053864f8014e14d2005383088014e044e005381588014e042e04f88016c1e5c005b04bb0016c18a4005b00010016c1a0c005b04530016c265c005b03c90016c1e14005b0c870016c3384005b06730016c000c005b00190016c01ec005b00910016c023c005b03230016c193c005b044b0016c0e34005b09f30016c23ac005b08c50016c132c005b044f0016c1134005b03210016c2254005b08a70016c00b400a709670029c19bc00a708970029c0cf400a701ad0029c071400a701f30029c1d3400a7049d0029c0d3400a701d30029c0cd400a70053003cc237400f30753003cc1b7400f30775003cc189c00f30615003cc094c00f30029003cc211400f308cd003cc125400f3031b003cc154c00f3032b003cc186c00f30331003cc0ae400f302bf003cc173400f30913003cc23e400f3072b003cc06c400f308a9003cc1c8400f30511003cc21a400f30293003cc0a5400f3026b003cc314400f309e7047d4014e0896005381c68014e118a005380d68014e0e9a005381a68014e0f2e005381918014e11d6005382288014e19c2005383b88014e139e005381f78014e04a20053800f8014e092a005382a98014e06560053830d8014e00a60079843f801e6142a00798400801e615b6007983f7801e618a200798087831ca00a702510029c114400a703ef0029c112c00a7038d0029c1a0c00a704cb0029c113400a7097d0029c0fa400a708e50029c181400a70c550029c321400a7010f0029c218c00a706110029c06c400a707470029c2c5c00a702b70029c284c0fcd002d83cb800b60976002d8314800b60002002d8341800b608a6002d81e4800b6190e002d8670800b60ce6002d8001800b60032002d803d800b60122002d8191800b60c9e002d8225800b6071a002d84f9800b611d6002d8462800b6089e002d8226800b60642002d8037800b603a2002d834a800b60e0e002d80f9800b60062002d801b800b60ee2002d84e7800b604a2002d800f800b60e66002d8241800b60d26002d839e800b60c4e002d819f800b613ea002d8238800b60b16002d818c800b60606002d800d800b610fe002d8639800b605620a14800dc0fa40a51000383278000e08960003825d8000e0c52000380008000e0d06000382298000e071a000386708000e0ce6000384f98000e08a2000382278000e0642000383328000e0cc6000380018006e0f2e001b800d800b6132e002d83cc800b60792002d80bc800b6005a0053808c8014e0eda0053821b8014e00a600798453801e601ca0079866a801e600f200dd81dc8037600de00dd80e8803760d2a00dd834b8037614ea00dd83838037603e600dd818c80376070600dd81b980376060a00dd818880376006200dd801a80376006e00dd83b880376139e00dd83f68037607de00dd812880376124600dd82d6803760be200dd825680376167200dd8399803760c2a00dd84e38037607ce00dd81ed80376066a00dd839e803760b1600dd82e080376067e00dd818180376097200dd8293803760e3e00dd806e803be15d200ef8195803be01e600ef827e803be0fc20c54806ec0b4401bb03f5006ec114401bb044d006ec338401bb0673006ec199401bb04bb006ec0d1401bb0493006ec2b5c01bb01b1006ec0b7419950079825d801e60c5200798341801e608a6007981e4801e60f2e00798225801e6071a007984f9801e611d600798462801e6089e007984b3801e60cde0079844b801e60aa2007980d6801e60782007980e2801e603e6007983a6801e60e320079831d801e6093a007980e9801e6003e00798313801e6027209ce8029c338400a706730029c12ec00a706290029c000400a706830029c114c00a709f30029c193c00a700030029c006c00a709970029c00b400a707970029c113c00a706650029c0cec00a703b50029c0edc00a700cd0029c045c00a70b310029c110c00a70053003cc097c00f3048b003cc079c00f301f3003cc30840361) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c50016c1144005b044f0016c1134005b06650016c265c005b07990016c0f24005b002d0021c1dcc00870c2d0021c24ac00870a410021c0b5c008701690021c0da4008701b10021c3314008708950021c124c008702ff0021c010c00a701c50029c07cc00a704730029c15fc00a709ff0029c1b7400a705930029c01dc00a700730029c029400a700ab0029c057c00a701ad0029c189c00a707330029c154c00a700250029c196400a708cd0029c173400a7005f0029c03ec00a700f50029c177c0961004386438010e19c2004383398010e00060043800c8010e005a004383b98010e0c9e004382288010e089a004380008010e05ae004386628010e05fe004383328010e0976004382278010e118a) (ReplayFast.packedGroup 2 0x43805f8010e00de004380eb8010e0dee004384048010e0622004383998010e095a004383cf8010e060a004381c2815b2005b0c870016c3384005b06730016c000c005b00190016c2594005b007b0016c0244005b008f0016c193c005b044b0016c12ec005b06290016c0004005b06830016c114c005b038d0016c27cc005b03090016c23ac005b))))
def a12 : List (Nat × Nat) := [(1,0xd621c4060018006002d), (13,0x1d00b705802a4148088), (22,0xd621c407f83000c002d), (33,0x1ac427412c06e02f014009d04001fc0f206c035817807803b01b80b403e019), (60,0xd805c02dc1600a90500264122037)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d30016c19bc005b006f0016c00f4005b00430016c00b413210043825d8010e0c52004382298010e024e004381c68010e149a004383138010e00fe004383de8010e070e06e0801ec1e5c007b08c5001ec113c007b07bf001ec02d41011002d8000800b60006002d8670800b60ce6002d825d800b60c52002d8341800b608a6002d84f9800b60672002d84e8800b60052002d8012800b602da002d8225800b6024e002d8269800b60cde002d80ba800b60f0a002d83cb800b611d6002d8462800b608a2002d8227800b6089a002d8332800b6065a002d81e6800b6158e002d84bf800b60db2002d81b6800b60f56002d81b9800b60692002d8043800b60326002d84ff800b6144e002d80a0800b613c2002d8177800b60362002d8088800b6127a002d8481800b61342002d8288800b605c60c548012c12ec004b06290012c1a0c004b04530012c3384004b06730012c05b4004b09f30012c112c004b01270012c134c004b066f0012c2744004b06650012c0d14004b04a10012c124c004b01890012c0f14004b01b10012c009411cd002980a8800a602b20a488012c1e14004b03390012c2314004b04510012c12ec004b06290012c0cb4004b097f0012c1ad4004b09030012c0d24004b04470012c0bbc0a21000382258000e0976000383148000e0002000383418000e08a6000381c68000e19c2000383398000e13e6000381848000e11d6000384628000e08a2000382278000e089a000383328000e190e000383278000e0006002580478009601220025803d800960032002584b280096005a0025822480096017e002580d4800960052002583b980096185a00258495800961482002581268009606d2002580d880096029e002580be80096004a003d8107800f60392003d8569800f60cf6003d85fb800f60f6a003d84b3800f60cde003d819b800f6079a003d8091800f60152003d8055800f60aa6003d8662800f6199e003d8239800f601f6003d807c800f601ea003d81ea800f600ee003d8386800f60bbe003d802f8115a004b0ce10012c19cc004b04bb0012c18a4004b00010012c1a0c004b04530012c27cc004b002d0012c1124004b03090012c321c004b00030012c0064004b00290012c30b4004b008f0012c0244004b064f0012c1dcc004b0a410012c06c4004b017d0012c0164004b08c50012c23ac004b044b0012c0e34004b01a90012c24ac004b03690012c053c004b024d0012c22ec004b007b0012c0c8c004b03210012c2264004b05e50012c2fdc004b01f90012c081c004b020d0012c0094007b0967001ec19bc007b0503001ec1d84007b0553001ec0cc4007b032b001ec1864007b0a6b001ec242c007b087f001ec3194007b0c55001ec0b0c007b074704d44009612ea002582258009603520025822780096017e002584628009600de002580eb800960dee00258666800960c4e0025839980096004a003d83cf800f60bf2003d81c2800f6007a056c8014c12ec005306290014c0004005306830014c114c0053044b0014c00b4005304490014c06a40053044f0014c02fc00530c870014c3384005306730014c000c005300190014c01ec0053008f0014c193c0053038d0014c27cc005303090014c23ac005308c50014c1144005306630014c1984005300430014c0594005303750014c0f2c0053059d0014c053c005305d30014c06f40053020f0014c0704005301c50014c27d40053035d0014c1bb40053066b0014c2fdc005307050014c189c00530a6f0014c00a4009708450025c02a40097055b0025c15b4009703630025c0d84092d0043825d8010e0c52004380008010e0d06004382298010e0896004380168010e0892004380d48010e089e0043805f8010e190e004386708010e0ce6004380018010e0032004384b28010e00f6004380488010e011e004381918010e0c9e004381c68010e13e6004384758010e118a004382288010e089a004381908010e0cca004383238010e0086004b80dd8012e0372004b81078012e0392004b85698012e0cf6004b83768012e0b02004b84b38012e0cde004b80a38012e0cd6004b80558012e0aa6004b80d88012e13ea004b81e68012e0656004b82398012e0632004b81b98012e00ee004b80528012e09b6004b82a08012e0eea004b863e8012e062e004b80258032e0e3200cb818d8032e00be00cb84ed8032e09fe00cb82788032e0462087e8052c112c014b04bb0052c18a4014b06830052c114c014b038d0052c1dc4014b09cf0052c0944014b001f0052c1ccc014b058b0052c0c0c014b04f90052c13fc014b022703f34010e19c2004383398010e0976004383148010e005a004382248010e0cca004383238010e0002004383418010e08a6004382258010e0352004382278010e017e004386438010e00060043800c8010e00f6004380488010e0646004383278010e13e6004382268010e06420043802180296006200a58029802960eea00a5863e8029604a600a580398029612ce00a5844b802960a0600a581e680296066200a583358029600f200a583548029610fe00a5830580296041a00a5847180296087a00a582a98029618a200a584708321200e7044f0039c112c00e700bf0039c2b4c00e70207037b4014e089e005380188014e08960053805f8014e09760053844c8014e0cd60053856681f1200870ce10021c19cc008704bb0021c18a40087002d0021c1124008700010021c1a0c008700750021c1994008706470021c1144008708bb0021c0fc4008704530021c112c008701a90021c113c008700bf0021c321c008700030021c00640087007b0021c0244008703230021c193c008709f30021c0c24008708c50021c0c84008707710021c273c008702510021c0b240087001f0021c2264008705e50021c19ac008706a90021c2b34008702070021c0834008700430029c259c00a705530029c140c00a7032b0029c1ccc00a700370029c076400a7047d0029c156c00a70c9f0029c0c1c00a706110029c13ec00a704ff0029c08940fdd) (ReplayFast.packedGroup 3 0xb330025c27fc009706d10483400960872002580018009613a2002583cb8009606720025822580096097600258314800960002002583418009608a6002581c68009619c2002583398009613e60025822780096089a0025819080096190e0025821f8009615f200258093800960052002582248009609a6002583378009600de0025801e800960086002581e680096158e002584bf8009613220025836c800960f760025804d80096004a004b80438012e12fa004b820b8119a005b00030016c2744005b044b0016c12ec005b06290016c0004005b06830016c114c005b038d0016c3384005b06730016c27cc005b03090016c113c005b09650016c1dc4005b09cf0016c2f94005b01270016c1124005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1581c68005613e60015846280056089e00158226800560cca0015821f80056067e001580b58005602be001584b38005602da001583088005608ca001584be80056043e0015809f8005608ce001580258005610da0015845b80056002a0059818d801660c1e00598561828c2009701750025c0d040097015b0025c0234009701eb0025c2eac0097) (ReplayFast.packedGroup 0 0x158221800560872001583cb8005608960015825d800560c52001583418005608a6))))
def a13 : List (Nat × Nat) := [(1,0x6b10e203000c002d), (10,0x358997cc6c5d10e205e01fe0e004881c40d206401800b404001f), (18,0xd625d10e205e018006401800b403e019), (20,0x35887102f016107002000f207101800b4040019), (22,0xd625d00e205e018006401800b403e01c), (30,0x7100d606102d80a803e019), (33,0x1ac42f00f804001c40c806102d015007603701800b4040019), (37,0x3819a2425e0e006482dc15208804001e40e206b033019007803b01800b404001f), (41,0xd621c40bc02000fe079038807c03a019), (57,0x7100fe07903881ac05a01a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb090027c0554009f015d0027c2364009f0a77031340036089e000d8012800360062000d80018003613a2000d83cb800360896000d825d800360c52000d8000800360d06000d822980036071a000d8670800360ce6000d84f9800360612000d84628003608a2000d8226800360cc6000d8027800361322000d84b58003600ee000d833780036112e000d80d68003609a6000d81c380036070a000d808e80036024a000d83c3800360f86000d834e80036025e000d8088800360216000d8028800360102000d8044800360eba000d83bc800360cee000d841380036004e000d804c8003613f6000d82c480036001a008b84e98022e01d6008b80708022e0ace008b80548022e0a3e008b828e8022e030e0818803bc112c00ef04bb003bc18a400ef0683003bc114c00ef038d003bc27cc00ef0991003bc25ac00ef002d003bc274400ef0797003bc0c5400ef08c5003bc113c00ef006f003bc016400ef0065003bc1e1c00ef0563003bc202400ef012f003bc0e1c00ef00b305304013e0976004f83148013e0002004f83418013e08a6004f80018013e004a004f80168013e089e004f80188013e13a2004f83cb8013e062a004f84628013e19c2004f83398013e12ce004f80378013e009e0077803b8022e0f0e008b84048022e025e008b80ed8022e0166008b85308022e0706067c803bc000400ef0003003bc274400ef04bb003bc18a400ef0683003bc114c00ef0025003bc00b400ef0ce1003bc19cc00ef0967003bc113c00ef006f003bc013c00ef096b003bc019400ef0031003bc1e5c00ef044b003bc0e3400ef09f3003bc231400ef0a43003bc105400ef0081003bc020c00ef00b9003bc211c00ef0779003bc236400ef0a77003bc002419b1006583cb80196062a0065825d801960c52006583418019608a60065846280196089e00658226801960896006580d780196013a006583138019614b60065805a82022009f044f0027c000c009f09d10027c0094009f04bb0027c18a4009f00010027c1a0c009f04530027c3384009f06730027c259c009f006f0027c274c009f01750027c05b4009f016b0027c0c54009f09f30027c2f24009f07850027c2594009f002d0027c00c4009f03130027c1e5c009f03390027c2314009f04510027c1134009f044b0027c0c84009f06650027c320c009f04410027c1114009f032d0027c0484009f097f0027c2c24009f08430027c04cc009f0c310027c0d24009f009d0027c0cac009f01110027c0624009f010b0027c0144009f00810027c0224009f01530027c15d4009f04470027c298c009f05010027c289c009f03370027c0bbc009f03070027c0c14009f01b10027c1444009f047b0027c24f4009f02e30027c148c009f0c650027c1b4418a9002d84e8800b60f2e002d8227800b60896002d800f800b6145e002d826e800b6009e0a7a8012c000c004b09d10012c112c004b04bb0012c18a4004b00010012c1a0c004b04530012c0e34004b0ce10012c19cc004b09f30012c0c24004b044f0012c321c004b00250016c023c005b00910016c01ec005b00190016c1dc4005b09cf0016c2f94005b01270016c1124005b04d30016c19bc005b006f0016c00f4005b002d0032c063c00cb09910032c140c00cb01af0313400b60896002d800f800b613a2002d8670800b60ce6002d8341800b613e6002d825d800b60c52002d8229800b6005a006584b5801960c4e006580d782042005b07850016c112c005b001f0016c2744005b03390016c12ec005b06290016c1a0c005b04530016c0e34005b0ce10016c19cc005b09f30016c2314005b04510016c25fc005b08910016c1974005b03490016c0cdc005b01430016c111c005b01b10016c0bbc005b08a90288400960006002584e880096067200258670800960ce600258000800960d06002584f980096005a0025821c80096087a0025864280096088600258012801961176006586068019617aa006582978019617b200658088801960d8a060c8012c00b4004b00250032c10e400cb043d0032c321400cb04430032c000c00cb09d10032c1e5c00cb03390032c112c00cb04bb0032c18a400cb00010032c1a0c00cb04530032c0e3400cb0ce10032c19cc00cb09f30032c114400cb044f0032c321c00cb043f0032c005400cb09910032c25ac00cb005f0032c19bc00cb08970032c0cf400cb01ad0032c134c00cb03850032c0d1c00cb03c90032c049400cb07870032c111c00cb06110032c00dc00cb00770032c0194011704670045c33e4011708270045c11940117008b004dc056c0137008d004dc02ec01370a21004dc2eac0137060f004dc1b44013709a3004dc04c418e10065819e8019608720065821e80196190a006582218019613a2006583cb8019608a2006582278019608960065864380196087e006584be8019608ca006582f58019600ba006583d9801960f4a006580328026e0bba009b83068026e0216009b830f8026e064e009b84d18026e0c1e009b81838026e18e2009b81718026e1752009b8481812aa00ef0001003bc0c2400ef0661003bc328400ef0439003bc10f400ef0c85003bc110c00ef0003003bc274400ef0339003bc112c00ef04bb003bc18a400ef0683003bc114c00ef038d003bc338400ef0673003bc27cc00ef08c5003bc114400ef0665003bc321c00ef043f003bc0d1400ef04a1003bc124c00ef0467003bc183c00ef097d003bc08c400ef02ad003bc119400ef011b003bc2cbc00ef0157003bc2eac00ef09a3003bc2f8400ef0c71003bc23dc00ef0ba9003bc336c00ef0903052e4017e0896005f825d8017e0c52005f82298017e071a005f84f98017e1322005f82218017e0872005f83cb8017e118a005f82278017e0cca005f821f8017e0772005f80378017e02ea005f802c8017e024a005f83c38017e0c22005f84048017e033e005f805b8017e0172005f82a88017e027e0066802cc01bc00b3038d002cc140c00b30565002cc06bc00b30385002cc189c00b30697002cc02e41011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f0027c01ec009f004f0028c264400a3096b0028c019400a3066f0028c225c00a301ad0028c134c00a303870028c0e1400a3011d0028c049400a307870028c1f0c00a3069d0028c04bc00a3032b0028c062c00a3010b0028c014400ef0081003bc1d7400ef0779003bc0c1c00ef0027003bc026400ef047b003bc16f400ef0305003bc147400ef056d003bc038400ef006d02c44019608960065825d801960c52006583418019608a6006581c6801961322006584b580196005a006584e8801960f2e0065846280196089e006580378019600ca00778281801de0ac6007783c3801de070e00778404801de0166069c8027c00c4009f04bb0027c18a4009f04530027c259c009f018f0027c04dc009f) (ReplayFast.packedGroup 2 0x15800c80056097600158314800560d06001582298005612ce0015800a8013e00e604488006c0094001b03130006c000c001b09d10006c1e5c001b03150006c0ce4001b044b0006c12ec001b06290006c0004001b06830006c114c001b038d0006c3384001b06730006c27cc001b03090006c2314001b044f0006c1134001b000d0027c0c8c009f))))
def a14 : List (Nat × Nat) := [(6,0x3589740388178060019005a01f), (10,0x1ac4cbe6362e887102f00e004881c40d2064016808003e01a), (18,0x35887102f00c003200b403e01c), (22,0x1ac4388079030807c03a019), (44,0x35885e010007903881ac0d005802a00f807803b01b80c005a01f), (47,0x358997cc6c5d10e205e01fe0f803881ac0d006403080c005a01f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6580378019602d60065822580196071a0065822680196073a006581e68019606de0065809980196147200658219801960112006580ad80196011a006582e4801960282006584f0801960e06006582ba80196097200658088801960b1a006580a480e5a00bf04bb002fc18a400bf0453002fc04840f0d004786708011e0ce60047825d8011e0c52004780008011e0d06004782298011e12ce0047819f8011e02d6004781848011e001a004780018011e002a004780128011e185a0047821c8011e087a004786428011e0c22004786438011e087e004780b68011e08ca004784be8011e043e004782338011e0cca004782508011e00a2004784f98011e17a6004782248011e101a004782218011e02be004782258011e071a004782278011e089a004780238017e149a005f83138017e02b2005f80468017e1466005f845b8017e0c1e005f818d8017e15860a308023c3384008f06730023c12ec008f06290023c0004008f06830023c114c008f09670023c0cfc008f016b0023c0c24008f000d0023c000c008f00150023c0094008f0c2d0023c10e4008f043d0023c3214008f06110023c321c008f043f0023c05b4008f04650023c25f4008f021f0023c119c008f06650023c1284008f00510023c2034008f04430023c05d4008f044f0023c01bc008f03410023c057c008f044b0023c0e34008f09f30023c2314008f044d0023c0cb4008f039d0023c0f34008f0a390023c10cc008f008d0023c07ac008f01410023c2784008f0b330023c27fc008f060f0023c0444008f09070023c2814008f06d1062940096089e0025825d800960c52002582298009612ce002580378009602d6002584f980096089a0025822580096024e0025802b80096004a004780218011e1852004784158011e012a00478023817e2004b03390012c015c004b00290012c0da4004b01270012c1134004b044b0012c0e74004b039f0012c0f34004b0ab70012c25fc004b01330012c1bbc004b009d0012c1d5c004b05750012c0444004b05f90012c1634004b00470012c01fc004b05bf0012c0524004b07030012c12e4072d001580068005600060015822580056097600158314800560002001583418005608a6001581c68005619c2001583398005613e60015861980056024e0015800a8009602ca002581e581592002b000d000ac0004002b0309000ac24ac002b0439000ac10f4002b0c85000ac110c002b0ce1000ac19cc002b0683000ac27cc002b044b000ac12ec002b0629000ac114c002b0003000ac30cc002b0127000ac134c002b0c87000ac0064002b038d000ac113c002b0665000ac19bc002b0175000ac0054004b05030012c1594004b01a90012c0e14004b04490012c1a5c004b007f0012c066c004b00850012c2014004b0b2b0012c1544004b09870012c337c004b013f03084005619c200158339800560002001583418005613e600158225800560976001583148005608a60015800180056001a0015861980056024e00158269800560cde001581848005612560015821c80056087a00158642800560886001586438005600320015819c80056071a0015822780056089a0015833280056087e0015819f8005602d6001580b6800560c22001582328005612fa0015810f8005608ce00158406800560942001585ed8005600a20015801280056073a001584bf80056002a005f851c8017e013a005f818b8017e010e078a8028c203400a3044d0028c0fa400a301750028c113c00a3006f0028c0c8400a30ce10028c076c00a3004f0028c0c6c00a304a50028c2ccc00a303190028c175c00a303b3033e4013e03b6004f80378013e082e004f85838013e076605d88012c2034004b06830012c27cc004b044b0012c12ec004b06290012c114c004b01270012c134c004b066f0012c05d4004b038d0012c113c004b044d0012c1994004b0a4d0012c189c004b019b0012c0234004b00a30012c309c004b01410012c0c6c004b060f0012c2b0c14610015833280056097600158670800560ce60015864380056001a00158000800560612001584958005608720015821f800560c52001583418005608a6001580b68005608ca001584be8005608ce0015825080056101a0015821e80056190a001580b5800560c220015810f8005613e6001582258005600060015861980056024e00158269800560cde001580ba80056089e0015803780056068200158221800560032001581c680056118a0015822680056065a001581ce80056073e001581e68005614720015821980056011a001580f58005602820015858f800561666001584ff800560c1e0015808880056120e00158502800560da20c528006c000c001b03390006c112c001b04bb0006c18a4001b00010006c1a0c001b04530006c0e34001b0ce10006c19cc001b09f30006c23ac001b08c50006c1144001b044f0006c1134001b06650006c321c001b07970006c2744001b000d000ac0cec002b03b5000ac0edc002b0165000ac0dd4002b03cb000ac05dc002b00ed000ac1674002b0c0f000ac2664002b0991000ac1bac002b0565000ac0274002b0785000ac25ac002b0127000ac1e1c002b061d000ac1ee4002b0083000ac0554002b0197000ac16ec002b046b000ac111c002b048b000ac2c04002b04b9000ac0d74002b02ef000ac0e64002b0185000ac1b54002b09a5000ac2a3c002b0323000ac0244002b0019000ac06c4002b08e9000ac1dd4002b093d000ac3194002b0ba9062a400360006000d84e8800360672000d8225800360976000d8314800360002000d83418003608a6000d81c68003619c2000d83398003613e6000d822780036190e000d821f80036004a000d801880036001a0015821c8005600320015821e80056190a0015800a8013e1322004f8027801460cde0051844b8014609a6005181c3801460f0e0051834e8014600c6005180408014601120051803380146104e005184be8119a009f00190027c12ec009f06290027c114c009f00730027c017c0891) (ReplayFast.packedGroup 3 0x74704cc4014600ae0051856881bba008f04bb0023c18a4008f00010023c1a0c008f04530023c3384008f06730023c05b4008f09670023c057c008f016b0023c0cfc008f00150023c0034008f00030023c112c008f038d0023c27cc008f03090023c113c008f044d0023c1994008f0c870023c10fc008f00250023c30b4008f04390023c1194008f043d0023c25f4008f0c850023c119c008f04430023c1844008f080d0023c2f4c008f04a10023c087c008f04490023c0144008f005f0023c011c00cb03170032c019400ef0a4d003bc189c00ef0159003bc023400ef0a33003bc22dc00ef060f003bc0c6c00ef0ac30518401960cca0065825d801960942006584068019612ce006580ba80196089e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc870023c05ac008f015f0023c05b4008f00470032c0c8c00cb008f0032c006400cb018f0032c1dcc00cb0c2d0032c1e2400cb01270032c015c00cb0c2f0032c0da400cb0b1b0032c111c00cb08a50032c112400cb02ef0032c014400cb06270032c196c00cb03370032c1a1400cb01b10032c22a400cb02370032c144400cb087f0032c319400cb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x44b0023c12ec008f06290023c0004008f06830023c114c008f038d0023c3384008f06730023c27cc008f03090023c1144008f044f0023c1134008f03210023c1994008f) (ReplayFast.packedGroup 0 0x23c0054008f000d0023c000c008f))))))
def a15 : List (Nat × Nat) := [(6,0xd621c40bc030005a01f), (10,0xd621c40bc030005a01c), (18,0x6b10e205e01f007103481900c2030016807803a019), (35,0x1ac438817806001a40c802d), (39,0xdc06c035816c07c03b01800bc05a026), (40,0xe202000f206102a814003a019), (47,0x6b107c01840b4059)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580dc80016037a0005800a800160012000580e080016037e000580e48001608960005825d800160c52000583418001608a6000581c68001619c2000583398001613e60005818480016118a00058227800160cca00058331800160cc20005864380016087e0005800f80016063a000581b88001615da000582b8800160ad2000580338001619420005802d80016000a003380bb800ce0932003382b3800ce00da003384ae800ce08ea0578800fc0004003f0003000fc0034003f01b9000fc06f4003f0015000fc10e4003f01c3000fc0704003f01c9000fc12ec003f0629000fc1a0c003f0453000fc113c003f0ce1000fc19cc003f0665000fc321c003f043f000fc1194003f097d000fc119c003f048b000fc2654003f0827000fc00cc0cdd0015825d800560c52001583418005608a60015818480056089e001582258005612ca001584e78005612560015800a8007e024e001f802a8007e003e003583cb800d60db2003582f3800d606d60035856e800d612d60035801a800fe0ab2003f81af812c20013000d0004c071c001301b90004c06ec001300030004c3384001306730004c0004001306830004c27cc001304bb0004c18a4001304530004c0c240013044f0004c112c00130c870004c00fc001300090031c006400c7018f0031c017400c70c2d0031c049c00c700570031c0da400c7082b0031c1bbc00c706e1031340176089e005d84e8804da0013003f0004c113c001304bb0004c18a4001300010004c1a0c001304530004c3384001306730004c259c0013006f0004c05b40013016b0004c0034001301c30004c0704001301bd0004c06e4001301bb0004c000c00130c870004c10fc001306970004c29d4001306d70004c0e0c00130009002ec011c00bb0439002ec119400bb043d002ec25f400bb0c85002ec119c00bb0611002ec20341489004782258011e0976004783148011e0d06004782298011e071a004781848011e0cc6004784fd8011e008a004786168011e024e0047802b81512008b044f0022c1e5c008b09d10022c12bc14f5003f825d800fe0c52003f8000800fe0d06003f8229800fe19c2003f8339800fe02da003f84b3800fe02d6003f8006800fe0386003f80e0800fe038e003f80dc800fe0006003f8184800fe0896003f8643800fe0066003f800c800fe031e003f84e7800fe1256003f8093800fe00aa003f836c8239a0067044f0019c338400670c870019c10fc006706970019c0e0c006700150019c10e4006704650019c10f40067097d0019c3214006704670019c18440067080d0522400560896001581c6800560612001584e7800561256001580938005600aa0015800f81512001b00030006c0ce4001b044b0006c12ec001b06290006c0004001b06830006c114c001b038d0006c3384001b06730006c27cc001b03090006c113c001b0c870006c0034002b00150019c01140067033b0019c059400670c0f0019c264400670b1d0019c30b4006704390019c10f400670c850019c110c00670033001fc119c007f0cf1001fc1a7c007f0cf50306400ce19c200338339800ce118a00338475800ce097600338314800ce000200338341800ce08a6003384f9800ce0896003381c6800ce00060033800a800ce008a003380b2800ce0796003382b2800ce190e00338184800ce001a003384c8800ce163a00338616800ce00320033801f800ce0dd60033821c800ce087a00338642800ce0c2200338221800ce0f0e00338097800ce089e003380198011e06620047819c8011e0676004786078011e0f0a004780bb8011e08a2004782268011e0cca0047821f8011e12fa004784888011e08ca004785bc8011e1846004783968011e0d76004784268011e088e004781858011e0332004783068011e14e2004782cc8011e1206060e801fc05dc007f03cb001fc0dd4007f0165001fc0534007f0bcb001fc1044007f003f023640116002a004580068011600060045822580116097600458314801160002004583418011608a6004581c68011619c2004583398011613e60045818480116118a00458227801160cca0045864380116087e004580238011613220045858e80116185a0045821c8011600320045821e80116190a004582218011600ca00458092801160f0e004583088011600660045802280176025e005d802e8018e0cde0063844b8018e070e0063829f8018e00c600778040801de011200778033801de104e007784be8119a00bb0019002ec10e400bb0629002ec1a0c00bb0453002ec231400bb044f002ec10fc00bb03b9002ec05d400bb01db002ec01cc00bb0449002ec017400ef097d003bc04fc00ef0467003bc154400ef080d003bc067c1469005d822780176089a005d8225801760642005d8232801760f76005d834b801760cfa005d804280176012e005d804982612008b044f0022c112c008b04bb0022c18a4008b06830022c114c008b038d0022c27cc008b09910022c0064008b00650022c1e1c008b00330022c10e4008b07630022c1994008b043f0022c0c5c008b0045002ec053400bb0077002ec19bc00bb0897002ec0e1c00bb0385002ec0f2400bb0447002ec01ec00bb0467002ec25f400bb005d0041c119401070bdd0224401ee0cca007b825d801ee0942007b8413801ee033a0b0a802ec112c00bb0629002ec1a0c00bb0453002ec0e3400bb08c5002ec25f400bb0465002ec17ac00bb005d003dc1e9400f70063003dc066400f70085003dc0d1400f70493003dc15f400f70411003dc2b1400f7060f003dc0c1400f70343003dc183400f702ad003dc08c400f707a1003dc297c00f70217027e401de00320077821c801de0d06007784f9801de118a00778227801de087e007780ba801de0822007780cc801de0336007780cf801de00ce0077853b801de12fa007784068119a00cb044b0032c0e3400cb044f0032c113400cb04d30032c140c00cb05650032c19bc00cb01af0032c025c00cb03850032c189c00cb06970032c00cc00cb019b0032c02e41495) (ReplayFast.packedGroup 4 0x26000a00098006800260382000980df80026000600098670800260ce600098000800260d06000984f9800260976000983148002608a6000981848002611d60009846280026089a0009822580026190e0009821f80026087600098331800260ed600098332800260cc20009800f800260872000980048009e12c6002782338009e12fa002782328009e00ce002785768009e0e5a002783f28009e1922002781b48009e128604608004c007c001304390004c10f400130c850004c110c001304bb0004c18a40013000d0004c07cc001300010004c1a0c001304530004c000c001308c50004c3384001306730004c001400130aef0004c111c001301c10004c071c001301bd0004c06e4001301bb0004c0ce4001309f30004c113c0013044d0004c112c001307970004c2744001304af0004c28bc001300310004c0174001300090013c2eac004f05ff0013c0454004f0c8f0013c189c004f06110013c0ccc004f069d0013c2ea4004f021d0013c0c2c14c9001f80028007e001a001f80e08007e037a001f80dc8007e0376001f80018007e0002001f81848007e089e001f84b28007e0012001f86168007e00ae001f81b48007e0cf2001f83818011a0013044f0004c112c001309d10004c12bc001300310004c01140013096b0004c204c0013002705e740016001a000580de8001603720005800180016000200058670800160ce60005864380016002a0005800c8001600020005800180016001a))
def a16 : List (Nat × Nat) := [(2,0x6b10e2030005a01c), (4,0x6b10e2030006002d), (6,0x6b10e205e018002d), (10,0x358974038811e08c02440c201c), (34,0x358871023c11c030807c03a016), (35,0x6b12e8071023c11c08c030012206100e8050014004), (46,0x6b10e205801f0080030814003e01d), (50,0x6b10e205e010007903881a00c805802a00c005a01d), (61,0x1ac438808003c81c40ce06402800c005e02d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34b002bc003400af0251002bc322400af02af002bc320400af0355002bc0d4c00af0c83002bc0cb400af078f002bc222400af00d7002bc034c00af00cf002bc321400af0955002bc253c00af0a8b002bc10f400af07e7002bc015c00b30009002cc181c00b3038f002cc217400b3022303054015e087a005781a98015e06aa0057806a8015e0746005781e68015e065a005781a58015e19120057825d8015e0c520057805e8015e071a005784e58015e112e005784db8015e142e005780b68015e088e005783058015e0d7e005785158181200070ce10001c19cc000704bb0001c18a4000700010001c0d2c0007000d0001c0e4c000702510001c3224000702af0001c259400070c810001c320c0007030f0001c0e440007002b0001c000c00af0009002bc006400af00c3002bc00ec00af0449002bc0b4c00af003f002bc015400af0447002bc0f2400af0179002bc1cf400af068b002bc1ccc00af01f1002bc074c0afd0055817c832fa007f0c89001fc0b4c007f0251001fc0d54007f02af001fc286c007f04bb001fc18a4007f034b001fc0034007f0393001fc3204007f0353001fc1994007f0165001fc057c007f0967001fc124c007f04c5001fc00fc00ab019b002ac07a400ab0b23002ac2e8c00ab0a2304ff400fe00de003f81c9800fe0992003f8640800fe0d2e003f853a800fe06f2003f8182800fe006a003f830a800fe03b6003f8073800fe0bb600ac801ac0944006b0c89001ac0abc006b0355001ac2494006b04f7001ac1424006b04e5001ac0a3c006b07e7027e400661902001983958006607220019825d800660c52001981a580066001a001981c98006604a20019864480066055e001981a980066003200358013800d60e660035801b800d60066003582cc800d6032e003582ad800d60336003583468253a006701290019c3224006704bb0019c18a40067017b0019c05e400670a890019c1fcc088d00318037800c602ea003180ed800c601ce003182ea81542004f04bb0013c18a4004f034b0013c0034004f03930013c0944004f0c810013c0d54004f03530013c1994004f07cd0013c140c004f05650013c1cf4004f04930013c0e14004f03470013c111c004f03f30013c0b24004f00270018c19bc006304c50018c007c0d2d0027819e8009e034a002784d78009e05f20448800cc32040033072b000cc0e440033030f000cc12ec00330629000cc0d2c0033000d000cc0e4c00330251000cc0d4c00330665000cc05940033015f000cc259c00330493000cc13140033006f000cc007c0033068d000cc0064004f094f0013c00140e65001f81a58007e1912001f86408007e06aa001f83148007e0402001f80cd8007e03d2001f84c98007e1646001f85be8007e1746001f84ff8007e14460448800cc259c0033006f000cc12ec00330665000cc0d4c0033015f000cc131400330c81000cc1cac00330629000cc0d2c0033000d000cc0e4c00330251000cc3224003302af000cc0d5400330697000cc29d40033068d000cc0e1400330305000cc253c00330585000cc001400330627000cc1854003301a7000cc249400330449000cc286c0033061b000cc1424003304e5000cc0a3c003307e7027e40026000200098644800261902000981aa8002606a6000981908002619c200098339800260cca0009825d80026190600098196800260f1e000984448002601ae0009806980026019e0009806a80026136e0009864280026129e000985458002609260009819f8002602be000980b680026087a00098303800260fce0009838f800260c16000985158002607d2000985058002604ae0009830280026060a000982528002601820009818c81c220007002b0001c0c54000709650001c02f40007000300044003604a2000d864480036055e000d86408003606aa000d81a8800361386000d83ac8003612120cbe8004c32040013072b0004c02f4001304cf0004c0e4400130c890004c0abc001303550004c0d4c001306650004c12ec001300090006c003400330733000cc00dc00330019000fc3274003f0101000fc2dec003f019702ad400660e66001981bb800660722001981a58006607260019825d800660c52001984a9800661436001983f980066088e001981e48006602f2001980e981202001b00bd0006c0e4c001b07cd0006c0164001b04d303374002619020009839580026017a000981bb80026099e000981c8800260696000981c9800261912000981578002606aa000981a980026097600098314800260cca000980b28002602be0009824980026098a000984a980026143600098004800360336000d80f4800361646000d85d180036144609fe8004c259c0013006f0004c12ec001306650004c057c001304c50004c1cac001300bd0004c0e4c0013068d0004c1a5c0013094f0004c0e14001300050004c1ccc001306270004c06bc0bf50005801b8001610120005805a8156a000703770001c0e4c000704c90001c3224000703550001c0d4c000704bb0001c18a4000706650001c0cb40007039f0001c2224000703cd0001c048c000700d30001c033c000700d50001c17ec00070a8b0001c294c000701ad0001c330400070a230001c19bc000704c50001c0d44000704470001c01bc000709ff0001c22e4000701ed0057400060976000183148000619c200018339800060cc2000186438000608960001822780006118a00018475800060002000381848000e0d06000382298000e071a0003800180016067200058006800160376000580dc80016000a00098004800660032001f800f8009e185a002780938009e00ae002781b48009e0cf2002783708009e0e6a002784058009e148e002781e6811ca003f0c87000fc3384003f0673000fc0024003f0019000fc0014003f000d000fc06f4003f01bb000fc000c003f0001000fc113c003f044b000fc198c003f0797000fc2744003f04af000fc30ac003f0031000fc0114003f096b000fc17fc003f0813000fc27ec003f0627000fc0d8c0f51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b81a98016e0976005b83148016e0cca005b80b28016e02be005b84b38016e098a005b80378016e00b6006380618018e0076006382248018e142e006382238018e13fe006381e48018e11720063826a8018e03da006381bc802b200b70967002dc01bc00b704bb002dc199400b70353002dc057c00b704c5002dc320400b70165002dc124c00b7016b002dc1cac00b70393002dc007c00b70a75002dc1a3400b7094f002dc0e6c00b704a7002dc2f9c00b700f3002dc03c400b7019f002dc068400b70105002dc202400b700df031340166055e0059850b801660c360059822380166066a005981e48016602f2005983458016603e2049c802bc338400af0673002bc12ec00af0629002bc000400af) (ReplayFast.packedGroup 2 0xb30001002cc320400b30c89002cc0abc00b30355002cc2bf400b30ce1002cc19cc00b304bb002cc18a400b3034b002cc003400b30393002cc132400b30251002cc016400c7052d0031c0fcc00c702c90031c186400c707cf0031c124400c703d703a74016e0726005b82648016e1912))))
def a17 : List (Nat × Nat) := [(0,0x358871018002d), (1,0xd625d00bc038418009d04881e4076030016808403e019), (2,0xd605e02d80f807803b015007c02c00e), (4,0x35895502f00d0060028012208003c815407603801b00c005a01f), (6,0x3b587141f00e104e8244102071), (12,0xd6265d2aa07142f00e104e82440f207102a00f8076030016807c032016), (15,0x381997438a12d070828012208003c81c40dc06c03581980c805e01f00f0076030), (19,0x6b132e87142f00e104e82440f207103401780b003e01d80e006002d), (24,0x10007103701ac0d005b02780ec06002d), (25,0x1ac4cba1c506802800f2071036816405a019), (26,0x38a0f807083781ac0d404e826012208c), (31,0x358997438a0ff070827413009103c81c40d205401d80c005a01a), (42,0x3fc1fa0e106f034013a091), (43,0xd625540bc038418009d04c82440f205501d80c005a01f), (44,0x6b1070836018009e04e826412207903400ec06002d), (45,0xd6265d2aa07142880e1050026412208003c81c40d205401d80c005a01f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3550004c320c0013032d0004c1e3c001308890004c0e8c001300d70004c034c00130c850004c1c7c0013094f0004c2a2c0013043d0004c1f9c0013060b0004c28ac00130a0b0004c1814001303050004c08a4001302250004c256c0013006b0004c26cc001304590004c0a3400130ae70004c1404001300e90004c0c340013007f0004c0234001305e10004c1e2c0013004902a44000e0ee2000383278000e04a2000380008000e1912000381578000e1902000381aa8000e06a60003825d8000e0c52000386708000e0ce6000383328000e1906000380048000e069600038001800de001a00378107800de0392003780e0800de1746003785bf800de110a003784df800de193a00378084800de0fb20037807e800de16fa00378545800de190a003783f3800de14ae0037821e800de004e003782cc800de0d1600378262800de088e0037817c800de089200378061800de034a055e8013c259c004f016d0013c29d4004f060b0013c0c1414150009800080026191200098640800260976000983148002619c20009833980026190600098229800260012002783958009e0032002782248009e02fa002780618009e00660027801d8009e006e002783ba8009e15460027831c8009e088e002781868009e086200278013800fe041a0598801dc0944007702af001dc0d4400770213001dc245c007702c90223400de19c200378339800de097600378314800de08a600378019800de00020037800c800de089200378061800de1902003780be800de190600378004800de0e560037801b800ee0b32003b8106800ee10b2003b82db800ee0aba003b830a800ee088e003b81a6800ee124a003b81f9800ee080e003b817e81432006f0ce1001bc19cc006f0001001bc3204006f0c89001bc320c006f04bb001bc18a4006f0009001bc1cac006f0453001bc0064006f0449001bc030c006f0033001bc007c006f017d001bc0d4c006f03bb001bc009c006f066f001bc00ac006f0021001bc0ef4006f0627001bc2624006f055f001bc00dc00770739001dc07f40aad003381a1800ce02f200338223800ce080e0ba08013c0004004f03530013c0eec004f04bb0013c18a4004f04530013c0064004f04490013c030c004f0c810013c3384004f06730013c05f4004f0c830013c0024004f072b0013c3224004f001f0013c19bc004f03bd0013c0584004f09890013c157c004f07390013c041c004f01fd0013c2a24004f055b0013c24fc004f0037030a4007e02fa001f80378007e1326001f80eb8007e0b8e001f807b8223200330251000cc3224003302af000cc0d5400330a1b000cc0b4c003302fb000cc24fc003302b3027a4002608a60009812880026191200098157800261902000981aa8002606a6000981968002611120009806980026075200098067800261212000985458002614520009852b8002602f20009837c8002605f604488001c0e4c000703150001c1dc4000709650001c193c000700010001c322400070c810001c0d4c000704bb0001c18a400070ce10001c19cc000706650001c320c0007034b0001c0034000700030004c00240033072b000cc0064003f0775000fc007c004f00590013c0cc4004f02b90013c2c14004f02b50013c140c004f04490013c180c004f0a170013c06ac004f03af0013c111c004f04c50013c1a2c004f01970013c066c004f069b0013c1a34129d001f81ec8007e0976001f83148007e0696001f80068007e0726001f82648007e1912001f81a98007e0cca001f80b28007e02be001f84b38007e098a001f80378007e003e002780618009e0076002782248009e142e002782238009e13fe002781e48009e11720027826a8009e03da002781bc802b2003f0967000fc01bc003f04bb000fc1994003f0353000fc057c003f04c5000fc3204003f0165000fc124c003f072b000fc18a4003f034b000fc0034003f0393000fc1324003f0251000fc007c004f068d0013c1a5c004f0a750013c253c004f037d0013c0de4004f03850013c0c14004f0cbb0013c189c004f06150013c166c004f09250013c1564004f05370013c02d4004f0311005840066097600198314800660696001980068006607260019864480066055e001984b2800661902001981c880066003200278013800ce018600338224800ce05a60033802a800ce088e003381e4800ce02f20033839e800ce0d1600338399800ce03e2003380e9815fa004f09650013c0064004f03910013c0c3c004f0c810013c1cac004f04bb0013c18a4004f034b0013c0034004f03930013c0c54004f02510013c3224004f02af0013c0d4c004f00270019c00cc007f0599001fc065c007f019b001fc2894007f068d04a740066061e0019825d800660c520019800c800fe0186003f801d800fe007e0448800cc12ec00330665000cc0d4c0033015f000cc131400330c81000cc059400330493000cc259c0033072b000cc18a40033034b000cc003400330393000cc094400330019002bc007c00af0021002bc1a3400af0627002bc253c197500098670800260ce60009825d800260c52000980008002606960009800680026072600098128800261912000981578002612ca000981aa8002606a6000983328002619060009819680026073e000984448002601a6000980678002601aa0009802b800261516000983ba8002614ae000981c880026136e000982fa800260012005b80af8016e14a6005b83988016e098a005b817c8016e03c209fe8001c3384000706730001c12ec000706290001c00040007064f0001c1dc40007034b0001c0034000703930001c0c54000702510001c0c24000709650001c322400070c810001c0d4c000706650001c320c00070003002dc1dd400b70aad002dc036c00b7013b002dc015c00b7005b0031c016400c703310031c0ae400c70b050031c0ad400c705030031c112400c706030031c285c00c703a10031c06ac00c704470031c131400c7068b0031c07c400c703c90031c127400c709ff0031c12f40af5) (ReplayFast.packedGroup 3 0x55001fc111c007f0395001fc0f24007f0251001fc0d54007f0a1b001fc3204007f0ce1001fc19cc007f016b001fc0594007f015f001fc259c007f016d001fc0e44007f0009001fc1cac007f030f001fc1994007f0353001fc1314007f0493001fc0d2c007f000d001fc1a34007f094f001fc00dc007f0197001fc07c4007f055b001fc1d24007f0baf001fc1404007f0615001fc0c140069003781a5800de191200378640800de06aa00378641800de174600378591800de15ee003783f3800de190a0037821e800de0c1600378515800de141600378302800de060a0037803581402001304bb0004c3384001306730004c1994001300010004c0d4c001304c50004c3204001304930004c32240013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8644800fe055e003f81aa800fe06a6003f8641800fe1436003f8169800fe00aa003f8223800fe0792003f81ca800fe007e004980cd80126011a004980f4801261746004985bf8012615ee004983a4801260e7200498642801260a920049821e801260c0a004985158182a007f04bb001fc18a4007f0001001fc3224007f02af001fc0b4c007f) (ReplayFast.packedGroup 1 0x3f8332800fe19c2003f8339800fe0976003f8000800fe1902003f80b2800fe0926003f80b6800fe12ce003f8314800fe0696003f8006800fe04a2))))
def a18 : List (Nat × Nat) := [(1,0xd625d006002440c003b01800b403e01c), (4,0xd62554068030014009d04881ac0cc06402a812007003001680a003e019), (12,0x38a0ff07c838413a091), (15,0x6782000fe07103601ac0bc04f01f00ec06002d), (19,0x6b12fc04b01a00a004882380f207103480ec06002d), (25,0x1dac1f20e104e81c40da02d), (27,0x7142e012c06a03401800a004882000fa07903881b80d806b03200c005a028), (29,0x76b07c838419e09d04882040fe071), (31,0x1ac4aa80ff070830013a09103c81a407c030016807c032016)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0d0036c1f9c00db03530036c199400db09090036c1fcc00db00590036c140c00db05650036c066c00db01a50036c0e0400db03850036c131400db09590036c15bc00db081b0036c1a3400db03050036c0d9400db0a0b0036c26ac00db04590036c090c18f1006381e48018e072a006380bc8018e098e006380fa8120200570c810015c12ec005706290015c11240057017d0015c0d4c005703910015c26dc0057072b0015c0d2c00570c890015c0d54005700630015c019c00570a1f0015c1b1c005702850015c0a24005701970015c0c44005709e50015c253c005705570015c00ac0ab5006781c88019e136e006783328019e0976006783f98019e0a06006783e68019e034a006785948019e098a006781068166200c70c810031c12ec00c706290031c112400c7017d0031c111c00c7087b0031c0e5400c7068b0031c1d2c00c700490031c069400c701f104354008604a2002181578008605a60021802a80086088e002181e480086072a002180bc800860d160021839e8008603e20021819880086093a0021819a8186a00130ce10004c19cc001304bb0004c18a4001300010004c0d2c0013000d0004c0944001309650004c322400130c810004c0d5400130c830004c05ac001301650004c05b4001300090010c1dd4004303d90010c00740043072b0010c008400c704490031c00fc00c703f30031c0b2400c708210031c124400c7095b0031c27a400c700630033c242400cf00570033c188400cf061104d64018e06aa006381a98018e140e00638142831ca00af0665002bc12ec00af0c81002bc124c00af0c89002bc242400af07d3002bc188400af020d059640086000200218670800860ce6002180b680086003a002180b58008604a20021864480086055e002181aa8008606a60021850d8008605a60021802b8008608ba0021830a800860c120021848e800860d920c68800ec0f64003b0251000ec0d54003b0353000ec320c003b078f000ec3214003b0c7f000ec10f4003b0a59000ec182c003b0a1104d94002619c2000983398002602da000984b38002602be000980b28002602d6000981288002600020009864480026055e000981aa8002606a60009825d800260c52000981c8800260012001d800e80086064a002180108018e0892006380638018e007e006381f98018e0592006385068018e00c6006781458019e050a006786398019e15b20c648031c000400c703550031c0c9400c700210031c00fc00c702c90031c094400c703f30031c283400c704bb0031c18a400c704490031c031c00c700c50031c320400c7072b0031c0e4400c706650031c338400c706730031c059400c704930031c259c00c7034b0031c003400c70c890031c0abc00c709090031c1fcc00c706190031c016400c7020d0031c066c00c7005b0031c105400c705830031c0e1400c7038105014016e19c2005b83398016e02da005b80b58016e0692005b80d38016e12c2005b86338016e18e6005b86348016e15620c64802cc031c00b300c5002cc0c9400b3034b002cc000400b30c89002cc320400b30355002cc0d4c00b30ce1002cc19cc00b30c83002cc2e8c00b30b7f002cc1f6400b30c85002cc31fc00b309ad002cc2a840c09003f825d800fe0c52003f8224800fe19c2003f8339800fe12ce003f80b2800fe02d6003f8000800fe0696003f8006800fe04a2003f8644800fe1902003f81aa800fe1906003f8223800fe0a5a003f81e4800fe072a003f83ac800fe15aa003f8378800fe1212003f822a800fe03e2003f829e82eb2004303910010c0c3c00430ce10010c19cc004304bb0010c18a4004300010010c0d2c0043000d0010c094400430c890010c0abc004303550010c286c004302d30010c0154004300570010c1174004304470010c1ccc004306150010c1824004303c90010c1614004309250010c00d4004303490010c186c004302270010c256c004305090010c1f9c0043028d0010c108c004308ff0010c24f4004303fd0153400760002001d8640800761912001d81578007604a2001d8670800760ce6001d80b58007602ca001d80af8007612ce001d80b6800760722001d8004800760e56001d825d800760cca001d81a980076098a001d8249800760c52001d81a580076001a001d81aa800760cc6001d864180076007e001d800e80086005600218010801660c4e005980738016600ae00598224801660092005980ea80166088e005983e080166111a00598106801660b8e00598083801661746005985be8016600e2005983f98016618760a9e802bc12ec00af0ce1002bc19cc00af0665002bc000400af0353002bc057c00af04c5002bc320400af0165002bc124c00af016d002bc259c00af0629002bc0d2c00af000d002bc094400af0c89002bc0abc00af0355002bc286c00af02d3002bc015400af0447002bc0f2400af0395002bc073c00af057f002bc07c400af01e9001b400fe0002003f8640800fe1912003f8157800fe04a2003f8670800fe0ce6003f80b5800fe02ca003f80af800fe12ce003f80b6800fe0722003f8004800fe0e56003f8332800fe0976003f8249800fe0c52003f81a5800fe001a003f81a9800fe1906003f801f8015e0892005780248015e088e0057802b801660f36005981b58016606b200598544801660fa6005983f98016603f2058a802bc12ec00af0629002bc338400af0673002bc000400af0c81002bc259c00af072b002bc012400af0447002bc199400af0165002bc124c00af034b002bc320c00af094f002bc015c00b30a1f002cc1b1c00b30197002cc0c440ab5005780008015e1902005784a78015e0976005783148015e19c2005783398015e12ce005783958015e0092005782238015e0cca005780b28015e0926005780b68015e0696005786448015e06aa005786418015e0fa6005780fe8015e0406005781068015e0ab6005785138015e1746005784df8015e06220057836d8015e18a20057851583152009303c90024c0e54009306b10024c08440de1) (ReplayFast.packedGroup 3 0x2b8128800ae1912002b8157800ae1902002b81aa800ae06a6002b8190800ae1906002b81c8800ae0042002b8224800ae02fa002b8015801b6064a006d8063801b600c6006d8223801b607e6006d8164801b6141a006d83f3801b600da0077839f801de194e00778207801de0d8e007783fd801de07ee00778145801de050a00778144801de18fe007784ad801de0c3200778645801de054a0077812d801de096600778131801de04e2007782758237a00db00010036c322400db03550036c12ec00db06290036c338400db06730036c0d2c00db000d0036c0e4400db0c810036c008400db04490036c05f400db0c830036c0abc00db02510036c00ac00db00630036c111c00db02c90036c0fcc00db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc81000ec0d4c003b034f000ec285c003b0021000ec111c003b037b000ec0df4003b037f000ec0e3c003b0179000ec1a2c003b001d0036c066c00db01f10036c159c00db056f0036c127400db057f0036c188c00db03c70036c0ec400db057b0036c07740a15002b8670800ae0ce6002b825d800ae0c52002b8000800ae0696002b8006800ae062a) (ReplayFast.packedGroup 1 0xec3384003b0673000ec12ec003b0629000ec0004003b064f000ec0d2c003b000d000ec3224003b))))
def a19 : List (Nat × Nat) := [(4,0x6b12e805e01c20c004e82440f206901d00c005a01f), (14,0xd6217807f830013a09904881e40d006001d00c005a01c), (16,0x1dac2f00ff070833c13a09104001e40e206802780e006002d), (21,0xd625540bc038418009d04881e40d003a01800b403e019), (31,0x1ac41fc0fc070830013a09103c81a406002d), (36,0x10007f03e81e40e206b02f013c07c02d), (43,0xd6265d0e283841b80d4066028013208003f81e40e206402f015007c030), (44,0x35885c01bc0d4068030013a08404001fc0f203f01d00c005a01f), (45,0x6b10e283841b20c003f81e40ee06902a00e806c02e), (49,0xbc02000fe07d03c81c40dc06801f80e006002d), (51,0xd6217807e83501a00cf05002000fe07903881a009e04501f00c005a019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f80be801fe0a06007f8107801fe0392007f82af801fe01fa0b7e8037c05f400df05990037c1f2400df00590037c083400df01a50037c069c00df08590037c19bc00df00d50313401ae0002006b8640801ae19c2006b8339801ae0976006b8314801ae0892006b80be801ae1912006b8641801ae088e006b8296801ae0d16006b856a801ae041a0b3c801fc0004007f0c89001fc0944007f0355001fc0abc007f0a55001fc1df4007f090d001fc3384007f0673001fc12ec007f0629001fc2a94007f000d001fc114c007f022f001fc3204007f0321001fc2d2c007f027f001fc111c007f0a0f001fc0e54007f0179001fc1a2c007f0305001fc066c007f01c9001fc159c007f037d0010400260002000986448002604a2000981aa80026055e0009852a800260efa0009848680026064a00098670800260ce60009825d800260c520009855280026001a0009822980026045e000986408002606a600098332800261906000980b28002602be000984b38002602da0009824980026098a00098004800fe0892003f801f801ae00b2006b8035801be1652006f8100801be041a006f85d1801be16fe006f84de801be0fb2006f86428007200d70c890035c0abc00d702d50035c094400d706190035c32fc00d702c90035c0d5400d70a550035c1df400d7090d0035c2a9400d7087d0035c320400d703530035c199400d704bb0035c320c00d7078f0035c222400d700d30035c26cc00d70c7f0035c1c7c00d70c510035c2b2c00d709c90035c280400d7027b0035c096400d7073b0035c1d7c00d702a303e340166003e005980378016603ae005982cf8016601fe05d48004c199400130ce10004c19cc001304bb0004c000400130c810004c18a400130aa50004c114c001301650004c124c001309670004c3224001302510004c0d54001302af0004c29540013077d0004c2434001303250004c00340013022f0004c21f4001303530004c0c84001307630004c198400130b4b0004c2d34001308af0004c09fc001304470004c283c001303c90004c0c14001307af0004c31fc00130c590004c31dc00130c750004c1f6c001307d90004c1c8c10e5000383b88000e0c9e000380008000e1912000386408000e06aa000381a98000e0976000383148000e19c2000383398000e19060003818a8000e0006000980048016608a60059800c801660066005982248016602fa0059801d8016600ee0059822380166072a0059802c801ae0b32006b8106801ae03e2006b803f801ae064a006b8063801ae00d6008181fa80206136a0081839f80206194e0081814580206050a008181448020618fe008186458020614020081812d82c9a00d704bb0035c18a400d70c890035c01dc00d704470035c338400d706730035c006400d704490035c00ec00d702510035c0abc00d709090035c24fc00d705b50035c0cd400d702c70035c144c00d7006b0040c072c0c29007f825d801fe0c52007f8644801fe00ee007f8223801fe0032007f8224801fe04a2007f8157801fe1902007f81a9801fe0c66007f8546801fe1212007f849f801fe0b6a007f830a801fe066a007f81d48127200ef0251003bc0abc00ef02c9003bc0bf4122d0059800080166190600598640801660976005983148016608a60059800c8016614a2005982248016619c2005983398016600660059818a801661912005981aa8016606a6005981ca8016600b200778192801de018e0077803b801fe07ea007f84da801fe0e7e007f8653801fe0516007f8142801fe0512007f863f801fe1916007f8500801fe04b60b26803bc12ec00ef0629003bc000400ef0453003bc006400ef0449003bc320c00ef0ce1003bc19cc00ef0033003bc320400ef0a51003bc0e5400ef0059003bc031400ef0353003bc0eec00ef0c89003bc00ec00ef017d003bc094400ef02af003bc242400ef093f003bc16d400ef032f003bc0cd400ef02c7003bc01ac00ef0615003bc072c00ef0513003bc084400ef01f1003bc07a400ef0583003bc26fc00ef068f003bc1a3400ef03bd003bc16a400ef01b501cd401ae018e006b81aa801ae06a6006b8641801ae0f1e006b8444801ae01a6006b8067801ae18fe006b84d6801ae18aa006b8545832b200b304bb002cc18a400b30c89002cc006400b30449002cc00ec00b30c81002cc05f400b30251002cc0d5400b300590035c2a3400d707590035c08341459005981a98016607760059825d801660c520059800c80166089200598128801661912005981578016612120059849f801660b6a0059819a801660056005983ea801660c2a0059810880166039605128015c0d4c005703bb0015c3204005708890015c0ea40057049d0015c08440057055f0015c0ef4102900098001800260ee2000983278002604a20009800080026191200098157800261902000981aa8002606a60009825d800260c5200098670800260ce600098332800261906000981a580026001a00098004800ae041e002b80e4800ae0382002b85d1800ae16fe002b8442800ae16fa002b84de800ae193a002b83ec800ae01fa002b8484800ae1646002b8642800ae0fce002b852b800ae003a002b82cc800ae0d16002b8262800ae088e002b817c800ae0892002b802c800ae034a055e800ec10f4003b0967000ec05b4003b018d000ec182c003b0a0b000ec0994003b0305000ec1814003b006b02804002619c2000983398002609760009831480026000200098327800260ee2000981a580026001a0009800180026062a00098128800261912000981578002612ca000986408002606aa000981a980026190600098004800760056001d83ba8007607b2001d857e80076003a00778224801de14a200778296801de02fa007781f9801de059200778410801de0922007784ad801de13d200778036801de160a0077830c801de12120077850f801de0e7e00778142801de041a00778642801de12ee00778303801de194e07dc8036c0d5400db03530036c0e8c00db00d30036c20fc18ad) (ReplayFast.packedGroup 3 0x6783038019e195a0604801fc0d54007f02c9001fc0fcc007f0a0d001fc3224007f02f9001fc1e8c1641000981e480026072a0009824e800260e92000982bf800260d1a000981d38002607620009854d8002607360009809e815ea000707710001c25940007064f0001c000400070c890001c3204000703550001c0d4c000704bb0001c18a400070ce10001c19cc000706650001c320c000702af0001c0944000700030004c1dcc0013087d0004c2a94001302d50004c1df400130a550004c114c0013000d0004c2434001303250004c0024007f003f0033c112400cf006b0033c186400cf03310033c01fc00cf01a50033c131400cf05990033c072400cf00670040c1dd4010308770040c26cc1609))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6780ce8019e041a006786448019e06aa006786418019e111a0067802c8019e1652006783548019e1312006783978019e0f1e006784448019e190a0067863f8019e12da) (ReplayFast.packedGroup 0 0x6783328019e19c2006783398019e0976006780008019e1902006782498019e1616))))
def a20 : List (Nat × Nat) := [(1,0x358974018009103000c005a01c), (4,0xbe04b010007d03c81c40d806b032018009004501800b4038011), (14,0xd6263409603401620a004882380f2071034814406002d), (21,0xe0665d0e282000fe07d03701b00d205e02e015407c03c), (31,0x7141fe0fd070835014009d), (44,0x6782000fe07103701b00d604f01f00ec06002d), (51,0xd620e106a030013a08404001fc0f206c03581900bc05001f00c005a00e), (54,0x1c50bc03301800b604001fc0f2055), (55,0x358833c18a08003f81e40e206c034016009e04501f00ec06002d), (59,0x1fa0f9070833c13a091), (63,0xd620cf04001fc0f207603881a00b004f02280f806002d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4490034c322400d309090034c1ddc00d30c810034c0d4c00d303150034c004c00d3002f0034c0f6400d307cf0034c1a1c00d306890034c0f5c00d303050034c0a6c00d304250034c1f7c00d305610034c140400d304f70034c0c0400d303590034c0cc400d304b10034c01c40e35002f83bb800be0eea002f83fe821ba000f034b0003c0024000f0c830003c0004000f0c810003c3384000f00030003c1ddc000f089d0003c1dc4000f09650003c193c000f0c890003c0d4c000f04bb0003c18a4000f06730003c270c000f04470003c2dfc000f03c90003c0e54000f01790003c066c000f01c90003c07c4000f049d0003c1a34000f057f0003c0cd4000f03a70003c0ec4000f06270003c232c000f06150003c0df4000f03910003c20ec000f05670003c280c000f07750003c15ec000f00070017c093c005f013d0017c0774005f002f0034c112400d3052d0034c2c140bd9002f8127800be1912002f81a9800be069e002f8169800be0a16002f8310800be005e0069845c801a60736006980d5828f2005f03550017c0d4c005f09510017c0344005f09770017c1164005f0a890017c20cc11f100098001800260eee000983b88002612ca0009832780026000200098644800261902000981aa8002606a600098190800260976000983148002619c200098339800260cca000986438002619060009819f80026077600098249800260012002f8229800be154a002f83b9800be00b6002f802c800be005e00698026801a603ee00698035801a6062e00698127801a6048e006983ba801a600d2007d81f9801f6080e007d83d1801f61742007d8286801f6135e007d850c801f612f2007d814e801f6052e007d814c801f6069a007d8484801f60bde007d84a0801f60be6007d8393801f61682007d8198801f60892007d8528801f6117a007d8215801f60616007d828b801f60e52007d8374801f60692007d8173801f6121e007d82c7801f6196e06128034c000400d309650034c016400d3004d0034c01ac00d3024f0034c0c5c00d3007d0034c00bc00d307770034c016c00d30aa50034c1dcc00d30ce10034c19cc00d304bb0034c18a400d300330034c322400d30c810034c0d5400d303530034c0c8400d30c830034c1dbc00d304470034c0d3c00d303950034c1a3400d300690041c0cb4010709b50041c1cfc01070cb30041c12fc0107028b0041c139c01070c850041c181c0107029f0041c0a84010703ed0041c21c4010705250041c0c9401070cab0041c24c4196900698000801a606a600698670801a60ce60069825d801a60c5200698019801a6088e006981ca801a60d1a00698644801a60ede00698169801a60eea0069802d801a6190200698552801a60ee600698009801a612ca00698331801a601060069840e801a606620069815e801a60b6600698033801a6096200698212801a6000e0069849b801a60a0200698192801a600d2008584e28020201070c890041c0aac010702a90033402061912008181aa8020606a6008186418020606620081815980206057a0081830180206111200818067802060bfa0081849b8020618ca0081813e8319a00d707770035c016c00d70aa50035c322400d70c810035c0d5400d7092f0035c1d6400d709090035c2bec00d70ad50035c1ff400d700670035c1dbc00d70b4f04b94019e0f06006786428019e00b6006783b98019e1912006781aa8019e00ce006b8192801ae126e006b850e801ae1956006b8303801ae125a0cb48033c1dcc00cf0c810033c320c00cf03550033c0d4c00cf09b30033c1cac00cf09e50033c1dd400cf00130033c259400cf0c890033c335c00cf0a250033c322c00cf092d0646401660eee0059802d801661906005986408016619c20059844e8016606a60059802c8019e062e006781278019e16e6006783168019e0c8a0774802dc0bf400b702fb03b740166154a0059864180166190200598670801660eee0059844e801661912005981aa8016606a600598497801660eb20059856a8016615f6005983c1801661126005983ba8016616e60059831681912001306650004c3384001306730004c12ec001300010004c3204001303530004c0eec001304930004c320c001300030004c1ddc0013089d0004c1dc4001309650004c193c001306290004c05ac001301710004c057c001309670004c2c2c001304c50004c06440013019b0004c07c400130009002cc111c00b30059002dc0c5c00b7024f002dc2dcc00b7062d002dc19140ee9005983b8801660592005981f9801660cca00598670801660ce60059825d801660002005986408016606a6005981dd80166092600598641801660eee0059844e8016602e20059858580166033a005981068016602be005982628016612ce005984b2801661912005981aa8016606420059831480166141a0059857080166007e005982248016600b6005983b9801661142005981928016600b2006785948019e0f1e0067806b8019e190a0067863f8019e0c62006783178019e0c6a0604802dc12ec00b70629002dc112400b70ce1002dc19cc00b70665002dc000400b70353002dc057c00b704c5002dc259c00b70171002dc05ac00b70c81002dc0eec00b70493002dc320c00b7089d002dc322400b70315002dc004c00b70a51002dc019c00b700c3002dc031400b7005b0035c0aac00d702a90035c1e0c00d70c8d0035c319c00d70c3f0035c2d4400d7089305784016e1906005b80008016e1902005b86708016e113a005b81a98016e0776005b83398016e02e2005b84b38016e0976005b83328016e02be005b82628016e0026005b80338016e018e005b80628016e0186005b86448016e1212005b82498016e1616005b80cd8016e041a005b80b58016e06aa005b827b8016e00d6005b802d802060b06008180ea80206078e0081830a8020619d200818280802060e4a008181828020612460c7e8035c031c00d700c30035c320c00d7078f0035c222400d70c850035c31fc00d709ad0035c32b40c09) (ReplayFast.packedGroup 3 0x7d81a68143a00e30c890038c242400e303550038c0d4c00e3033b0038c035400e3096d0038c13dc00e303310038c2c1400e307cd0038c0e440ee900698641801a6000200698640801a619c2006983bb801a6113a006983b1801a60ce60069825d801a60c52006983b8801a60642006981f9801a606aa00698164801a6141a00698570801a6007e00698224801a617e2006980e4801a60336006980c8801a6041a0069810a801a612ca00698644801a606a600698332801a600d2007183b9801c6114200718192801c61652007183c7801c607460071841f801c6190a00718037801c60c0e0071843c831fa00d306290034c0c8400d303f30034c0d5400d302c90034c283400d30ae10034c00fc00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6981aa801a606a600698190801a6097600698314801a60ce6006983b1801a60cca00698506801a615c200698484801a6007e00698224801a602fa0069810a801a617e200698106801a6039200698038801a600d2007d81a1801f6098a007d80d2801f60a06007d8198801f60746007d830c801f612ea007d8155801f60552007d82c1801f60982) (ReplayFast.packedGroup 1 0x6983b8801a60592006981f9801a6190600698000801a6190200698670801a60eee0069844e801a61912))))
def a21 : List (Nat × Nat) := [(3,0x6b12e803f018007903000c005a01c), (4,0x358974018006903000c005a01c), (23,0x2e8155022009e04c0240108050027811406002d), (44,0x1740aa81c508803e41c20c004e824006002d), (45,0x10107c8384180011), (51,0x6b12e8071423c0ff07c83841a80cc064030013c09803700c0040011), (52,0x35897401fa0e1060028012007903400c005a01c), (53,0x358974038a11e07c83841800a004e82400dc030), (64,0xd621c508c03fc1f20e106c8350180056017008003e019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x83801881822002700090009c093c0027024b0009c0944002703170009c0004002704390009c10f400270c850009c1d0c00270c890009c1d14002703550009c1cfc0027096d0009c2424002706650009c3384002706730009c12ec00270c810009c1cdc002704930009c0d4c002707d90009c1f6c0027078f0009c0c84002706290009c321c0027043f0009c05ac002701710009c057c0027016d0009c1844002707250009c2dfc0027071f0009c11940027020d0009c0644002701a10009c020c002704490009c25d4002707d30009c021400270af10009c192c00270013064840216087a00858642802160e860085864380216188e0085806280216195e04688041c0fcc010707430041c3224010707450041c0d540107073f0041c25b4010709090041c0be4010708ff0041c207401070cc3059f401a6062e006981a5801a60fb20069825d801a60c52006984e1801a6088e006985bf801a60792006981ca801a602f2006980c8801a60336006980d0801a60392006980f8801a60afe0069824e801a607620069802c801a61196006981c8801a60d9a0069863d801a6150200698318801a60e560ca8802cc05e400b30395002cc0f2400b3016b002cc259c00b30725002cc1d2400b3062302804002600020009821c80026087a00098642800260e8600098644800260e8a000981aa800260e7e000984b6800261212000983328002619c20009833980026097600098640800260e6e000982498002606a6000983ec800260f1e00098190800260c52000983b180026190e0009821f800260012005980268016605920059801f801660c320059829a801660892005981988016606a2005985f88016612ea00598106801660332005980e4801660fa60059838d80166064a005981dc801660682005980ba801660e3e0059802c801a60f92006981a4801a6034e006980d4801a60c0600698234801a607f60069844f801a60f2600698232801a60f760069818d801a6071e0570802cc322400b30439002cc10f400b30c85002cc1d1400b3073f002cc0c9400b3090d002cc242400b30743002cc0d5400b3096d002cc186400b3003f002cc0b2400b303f3002cc338400b30c87002cc10fc00b3016b002cc05b400b30611002cc119400b3041d002cc0a3c00b309c9002cc1a2400b304eb002cc0f8c00b303e7002cc2e1400b305b1065c401360696004d8000801360872004d821e80136190a004d83a1801361912004d83a28013606aa004d839f8013612da004d8484801361902004d81a98013619c2004d8339801360fb2004d83c7801360e6e004d825d801360c52004d833280136190e004d821f801361386004d82238013616fe004d81e480136072a004d80bc801360336004d80e48013603e2004d82bf80136093a004d819a801360762004d8216801360c36004d8313801360662004d83738013608d2004d8003801360f92004d839e801360356004d81be801361406066e8004c0d2c001300010004c10e40013043d0004c3214001307430004c3224001307450004c0d540013073f0004c25b4001309090004c199400130ce10004c19cc001304bb0004c3204001307370004c124c001303530004c1f640013078f0004c0c84001306290004c321c001309bd0004c1f9c0013000d0004c2dfc0013020d0004c066c001301c90004c0024009b003f0026c1864009b04490026c0cc4009b09750026c1f4c009b071b0026c0c94009b03b90026c0d04009b01750026c2434009b071f0026c013400b307c9002cc0d2400b301a7002cc06a400b30603002cc11a400b303fb002cc227c00b30793002cc09740a45004d81a080136064a004d821c80136087a004d8642801360642004d864380136087e004d80b58013602da004d83088013608ca004d84e4801361416004d813280136060a004d81128013615ea004d82d28013614ea004d81228013605e607408004c000400130c810004c0d4c001303550004c3384001306730004c10e40013043d0004c3214001307d90004c12ec001306290004c0d2c0013000d0004c2dfc001301f10004c07240013019b0004c3224001307450004c1d0c0013073f0004c295c0013096d0004c1e3c001307370004c199400130c870004c10fc001304470004c14b4001303c90004c0e54001301790004c15fc0013049d0004c0cd4001303b10004c186c001306270004c0cc4001306e70004c11a4001300070004c0084001307c90004c0df4001301ab0004c280c0cdd0007847f8001e02da00078684811920007064f0001c000400070c890001c3204000703550001c0d4c000704bb0001c18a400070ce10001c19cc000706650001c320c000709650001c1dc4000700030003c1ddc000f089d0003c0024000f00070026c114c009b0aa50026c00cc009b005b0026c0164009b07730026c013400d301910034c2dec00d305550034c0d1400d301830034c124c00d301810034c112400d3033b0034c12f400d307370034c254400d300d50034c034400d300d90034c0b4c00d30cb10034c321400d30a890034c220c00d306050034c0c9400d30a7f0034c21c40c0d000780048001e1906000780008001e1902000786708001e0006000783bb8001e113a000783b88001e12ca000783278001e06a60007825d8001e0c52000783398001e0ec600078003801a607e600698164801a600d20083818b8020e0496008381278020e0ee6008383ba8020e00e2008380268020e0322008382668020e0106008585f881122010700010041c3224010703550041c3384010706730041c1994010704bb0041c0b4c010702f90041c1e8c0107007d0041c2784010703430041c05dc010704e90041c117c010702ed022d401f61912007d8640801f606aa007d81a9801f619c2007d8339801f60cca007d825d801f61906007d8249801f60302007d825e801f60e6e007d84a8801f601aa007d8068801f601b2007d8642801f61512007d8302801f61082007d853f801f6064a007d84388181a00e30b730038c18b40c89
def a22 : List (Nat × Nat) := [(1,0x1ac4ba00c003000c005a01c), (3,0x756381997cbf45d107f839019e0b703c81c40d2064), (4,0x6b12e883841800a004e81e406002d), (9,0xd625d107e838418009d03c81a406002d), (38,0x6b12e883f01c20c005001e406002d), (44,0x6b132f85f02580c504001f40f2071034811406002d), (52,0x6b132f97481f80c5050827813009004201e40e206e030015009e04501800b4038004), (56,0xaa8110028013c08a0300168080032011), (62,0x6b12aa071423c10007f83f41c80de06001bc04001f), (65,0x1b6c1b408003881b80d606802780ec06002d), (66,0x17e438a0de068030013c09d04801fc07e010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1677 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1677 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1677 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1677 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1677 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1677 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1677 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1677 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1677 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1677 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1677 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1677 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1677 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1677 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1677 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1677 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1677 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1677 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1677 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1677 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1677 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1677 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1677 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1677 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1677 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1677 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1677 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1677 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1677 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1677 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1677 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1677 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1677 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1677 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1677 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1677 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1677 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1677 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1677 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1677 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1677 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1677 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1677 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1677 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1677 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1677 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1677 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1677 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1677 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1677 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1677 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1677 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1677 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1677 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1677 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1677 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1677 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1677 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1677 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1677 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1677 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1677 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1677 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1677 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1677 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1677 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1677 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1677 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1677 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1677 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1677 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1677 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1677 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1677 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1677 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1677 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1677 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1677 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1677 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1677 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1677 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1677 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1677 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1677 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1677 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1677 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1677 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1677 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1677 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1677 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1677 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1677 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1677 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1677 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1677 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1677 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1677 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1677 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1677 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1677 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1677 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1677 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1677 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1677 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1677 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1677 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1677 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1677 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1677 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1677 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1677 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1677 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1677 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1677 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1677 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1677 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1677 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1677 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1677 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1677 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1677 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1677 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1677 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1677 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1677 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1677 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1677 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1677 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1677 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1677 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1677 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1677 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1677 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1677 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1677 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1677 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1677 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1677 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1677 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1677 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1677 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1677 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1677 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1677 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1677 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 47, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1677 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9327) : outRef i%2≠0 → outRef i/2<1677 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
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
        · by_cases he27_31 : i<1984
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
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
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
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
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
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
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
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
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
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
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_68 : i<4352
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
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_109 : i<6976
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
        · by_cases he82_86 : i<5504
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
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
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
      · by_cases he91_100 : i<6400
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
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
    · by_cases he109_127 : i<8128
      · by_cases he109_118 : i<7552
        · by_cases he109_113 : i<7232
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
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_122 : i<7808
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
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
      · by_cases he127_136 : i<8704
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
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9327 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9327 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9327 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9327 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9327 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9327 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9327 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9327 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9327 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9327 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9327 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9327 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9327 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9327 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9327 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9327 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9327 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9327 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9327 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9327 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9327 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9327 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9327 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9327 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9327 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9327 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 13, newAt (1664+i.val)<9327 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1677) : newAt i<9327 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
