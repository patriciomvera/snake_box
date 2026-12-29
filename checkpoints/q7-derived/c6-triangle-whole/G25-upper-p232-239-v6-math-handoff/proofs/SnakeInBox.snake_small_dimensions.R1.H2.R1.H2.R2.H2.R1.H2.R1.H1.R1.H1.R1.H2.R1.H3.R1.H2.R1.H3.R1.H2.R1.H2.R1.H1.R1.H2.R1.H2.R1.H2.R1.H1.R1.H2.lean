import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x64b19212d6992b648191a64419003108289647d919643d8ff2d78b5805f4b55643050c15447b5137c4ef14b191864398fe64358fd21dc87b09ec87a09e487863f06d71b8417205c416f1b5422008543ef057025909603eb0fa015b09542f40bc42f003c0228088821f08780ee055414e else (if page < 2 then 0x40503f43f0cf760fd4ffa3ddcfc10c002ff3d6c2fe3d642fd3d60f570a482913f082903f00fbf644c22d08b0f553d44188061cf780614f753dd0120047cf610478f5c3d6811d3d58f543d4ca2534d4a2234e8a243894d3264f993764b886b2200c4921f993d1ad06e52d846e32d80bf2 else 0x352902640810223334ff033450fe3360fee305cc263ee8c1f30790fd3088c21444993964c19266471914641cab3412d04c2900a3d4038a3e4040a4928fd0114035094403c97125e097e25f484420d483d20fc623184c6123ebc615185c6163fec6113eb8fad1850fe13f803e50fdc3f6)) else (if page < 4 then 0x5a7966052c956e51f95db526154c584d4a255855cd58495ac4da54b0514144f51352f743610da43851506591963658595a654194a651593c64d192a647991742999626581959653d94464a4ee83bd4ef7425995f4228e4d397907d4459958650993a64c59276454d4b35210213525023 else (if page < 5 then 0x61658584dd185761593294ca186b4c9d86a61a4f6a3da4f723dc4f683dc0f6f596965c5de9657597977c596165f5df56595f5965b5de5812597577b60a179b58b574d587d7ac588d7425f8d6295d1979a5678efa3bece605df94d25b894c35c854c85b0d74153316d15c6d7405145452 else 0x613584a6139850612d84f61458525ff97bc5edd7bb5d618a65d5d8a7626587f58d18a257f589756614df537989e5371878537588f513103040bd03d40b103740d902d40e903940b903c40ed03540e140e503585f503185e617540b617185b4f253c862153c762118834ddd3766169375))) else (if page < 9 then (if page < 7 then 0x1168456115044b11204471118444110843810d843410cc42f10b4424107c41c10604171058415104c40910143fb6150f50469919f46511824601168459115544b5126447d11744110e842a509d4234fbc3d3cdbd3540cde313cc282da0acc293498122208481bb46270fe41236121849 else (if page < 8 then 0x23f48fb23e88f323c48f023bc8eb239c8e423488d0233c8ce23148c222f48b422ac89a225088c1e0c7801dfc7771dd476d1dac7531d4474e1d347471cf87351cc87301cb87231c8871c1c687191c547131c0c6fa193064318ec4a41278495120847f11f847c11d047111ac466118c461 else 0x968257091817505cc15d054411704180f103bd99b666199444e10b63fd4d1d346cd163444d0e3428d0433f4cf831f8c7c31e0c75317cc5d315cbb42e90b8c2e28b872dccae82b78add27ac9e9279c9e627689d7274c9d226cc9b126c09ad26b09a626909a3268899e266c98b2614901)) else (if page < 10 then 0x60fcfac62c98f65a15868619d86663798df543186561918634a5581357c97275f7d7d755f56e75e5d67e4ed52be4ab52a04a751624560fc64444b2f3d9cf662214fc41bb069d3d88f603d7c0eb25b49683040e2120a0c090004b301a60b2e3734dcc2ca41162ca0ae02b701051a54639 else (if page < 11 then 0x3f7514e44891213ea517c45d117e5f78ec05e54e1f4675192665d992662d98a662598766199856611983660998165f918d007554004357c25f1043936d189a62006a72820d2c61dd4f8269cd2934ac0ed1dd89d927709dd27802af3424bb02eb4bb23434d0f45a4a7a26287112630d7c else 0x33212962ff986122887092e38feb43bd98f542d29a281890b1e4078843111714d9969152ec03400604c3249968c3898e2b5d8d1aa29f917032c58291b7c49f3600f0d38f90f0406d3da446198d4070ff92918d4e35746a959b16df18d0e193488c8c2f08ebd435d0593fd890a1e3d110)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x7d8f3b0d5c3ae4114d9a36703c7064d76a0a7c1d4073d4130adc19d4ae52b74a854464b1d3f805017c95fd47005829518594c1d7636145b5f458d6609d811420565250a17144d118474fd97c04b301ed545904e120c071404c8f622e8e366654e593940e6132cc488600178a541cefc else (if page < 14 then 0x2cf87c242a81df325482c3bc81032d4455f2a6ca333cb17654d0d8604b50dcf56718374ab0ae239f554e4ad134e577d7ef4c657ee5f9d42d50f93371bbd8434d0522262b851d1ff49673b386743614e7b044cd8c566c15e5be58934d7141d509020b04b4f430ac43b62a8caa12bf02d6 else 0xa9d3fe03fc2650590b40196d15d058d9961330f325efd2c85c7d0e9415505f0bf100a0e5500655a819c4210842081d4681f652d1441cc8d2f0ce1a348cebe3ea8ff73f78c8e4358d241c2cb7d2df81e7078c4c841514713414d3621b03c639a18905cfc2942bb92cd4c512ae2c31515)) else (if page < 16 then 0x2fb909e09cc28345290ee361c3c108499902bd865c2a70ee94438e2f05104b51c49057318820543542be083d00959b86065aa905e023c09a43dc54538b820e271d7443e5cf98406865a55bd2b607d050518ad3e83c9d99314296d934f805f01c82ac43b4661023001a130101f414031a else (if page < 17 then 0x5ad94b541e98a3543972453140d941896ec450c43b11404221ca07291df48a43480d022f054db56295f85a2583d2be0ef92c3c1c81ac43de0a1c2092130e2c31189133cad6db0aa058d3b641e20db88560cf0a8c13186830d6d64b2c70e5c4f7d00c046d01732d9028140d0075384857 else 0x2dfd2a22974d282a1880240210292cd41193cd54734b050f6511d01940944fa535850f5e2d6a949bd6ca0798d9e420038a0b684f23bc0be70870d7113d451c15981120aa4534166c590177818b0fa4acf28c84f44bc4f282a4491e05dc5542d48ff43c5425e36644ce5b908552921624))) else (if page < 21 then (if page < 19 then 0x39c86223638c4b62d90f1400116e61c04201b3c50d33b906d13c41ae4415002188432a638cd7d04997c34b418e262d57e64b3ca8b39d973e59e16775d9966b5988ffe41ac9204a5110605a884303e420335106930f2910204a18b428f14b61fad6ab3d480775ad541e2978d6a35b0a89 else (if page < 20 then 0x338c38b4074a992ab17c15ec1459539d14006687ea1c1c90626a04b61bcc9f42790bb5228c7911d510531e2d0c927e090c0dd0ad92b6898358b934d538d61a5f685b944011ff591d15f0cb53fd5db0fe20760ab2293951941c5034145932e1ff0a9828ed4d70de553f5d8832925ccf01 else 0x4b852aa4c54cd214c0e3838d0c1359c56f750dd3cf39a9070555c2ce51681910b645974afc4cb295d84c1991802529514c0484ba3610164943a96876118507488d2c2409ca37462583c246966734a93f4591575353b4c7f019035c63841ca509d06c3e140de0398d46110d8713b34d47)) else (if page < 22 then 0x48e921a47112192e3cc8a2af870f229472a1db89cf1cf0d173180d12320102b34214674d791f95ea17a760592d947dc63847ed1ab049cf5d55cd5135a3cfff01e182d3c88fbb35b848439a4d7a5ae0ed5361169221606823ca83bf4a6162162bd6fc44287e52cecb3253190ad56814b1 else (if page < 23 then 0x1ee54a44ef14414c2826042f11fa45ed8454d5513a27c161b27a88fe26650bd0338a8800a0a7d01a0f293b40cb50f153915af16b40b184f628493304cecbf54fd460950a931c553d3e6463933551ed13046d183634dce333b514e052b926d593d76e5db51c062cd1b244dc8a64f386dd else 0x144c20428741b406dc3112f3cecf38c120f368146b15781592f3882007bd55d0b741b807e013c0b2c1e40718c912cf48500b14854464d01835bca2d2494a0c5c8981c487527821a4bec34d090f39c4a18582121227948f934f0ede178c6ac094d32a102c8415bf584440155cb53656d7))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x45246a34eb95f5601180153f9069607c5612e4113c45c84010ec97802a08d6761550042a68dbb20e8e66409110b66390b33f40cf60609108016490e0fe8d2d0d90cb80e8d29703303d5300c4ff028c68c1630a7619d8e64389ca612aa8f0a1a207e729589591f48e6e54d48220b3c3d3 else (if page < 26 then 0x666548559d512b21013f26074d0b30754b32bc8af345e467027e85ba15dcdd43c7d0c61094b825b58b8322b550f0e483590d1127a17c4bff35c00e432c05f336f97ea36c51c146b0cac22741c259b543206f10033fc96c05b0542e18806e741bd26b4f042863add2c34fe8ed33b6882d else 0x49898f863d57be2db525a4f6527759298914e8d761577923b60698184efd1ee49cd5f63875258561173c593527b5d258f45d4126c58514426368451532d4923db401000517834a4143053c128c492524e62816c75b1981544cd5ad629115762858a55d5563362b58db2ac41040400dd3)) else (if page < 28 then 0x36c139536937c1b98acd56897820db430360c17284acd2d751394722c44076496525b0260cb751e9646504978e5060ef801d06c344043d4433086f58bc6aa5e0583504388ed5490dbf62497ed3d1407512cc691217d8415eb437254bc72b43e10f9157183b5324ab9497121e318d279 else (if page < 29 then 0x3ff101204954d860bd103402d4644e90a4449f8db345050ba4d654a34b486a228118624b258325da57674f60f442c812154b71220473d25747154d457095c051fd24b4cd92995fa089816d1853446597c4d144275b2d0cf60f8b9165ecb893464c612cac72605990dd234cc20573d839 else 0x3a71620227888e568ced150d0b2a453518a4610ebb41d04bd3154e5f0c58ea93ad011c1878de20014de53818b7a1ae4d4f5d9040639bce782224a3a0e19670084418a4918591568537a03dc5b13d2c1f14a0d5cc3ac0b9239442dc1c4040a2bd04b41fa17d3462c8672d650ca4c995f1))) else (if page < 33 then (if page < 31 then 0x4aa12484858a5208188a73a7421850992065178b1b399d5c3477d68a61c919a3d34618458cc1a4b393d53d912c6304532f4d29187322c199211501e0f902191fe0dfe600d346499d5f0378106e3d9575145784bc3568b0e2c8d1d94e1c72535d106742c50c841a9534432d4d131e50c7 else (if page < 32 then 0x45a96483a7d5d42fe141759317354425145450863d45115da5e8974e0fccb690c8d83a0cdc08e491039d532807901c01833d8d2650d44789240d8e0562cc8449a15b655a5153522d0ff3034caf298d2fe3e113af52597e44ac4ca34a2518810115851e349080bd525f241d1f845b52b8 else 0x42c95c955ad2bd4808e2251e121835acd60524d42240554d0186d26158752da3848b815ccd1e206c8ac85ffd4fa02cd5112b28d5f07b93785254dc8042135a1e514c13aa88ea27594815b414771dd01240fc12c5366c07322a474143084d0084d7540780c0c1cb02313598a842838c12)) else (if page < 34 then 0x5e58a831fd54a05911016529cf2d2144d90485d7b12968f8b5f80be24f448054b297123e092841d9c8042f8ca3820cc0e5350c8520e1468658ac3f209595310dc43ce29283c9290823009c54bc00e80b900e43c83534de743455495521453272548c35f9221518006b4abd28a3b4956c else (if page < 35 then 0x491d1f4032c8ec4d900e95240a092804394484c0e0035ce322a3cfdb2a380c72ba49b4247011439580df351403c08d80b42914a024570c991efcc9a416086825d401c4ee54804aa40d30e4559f300528537f4a410e6541f32a94c22a554ac3624d7f5298bed4ae83a20264d913649819 else 0x24c494056251970f5923c515d5c149d4382476878e187454d5c6854e0e1c936158061f55c05fb39e80c1585cbfd14e89f7560ccae55e43b45ead81e451cec8153d5664614f7f10842e804a42950950c2d3974d551af11983ff43a734191750ee46da2018d073c852820e30a0f49d80e8)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x31528048acf80214c80749c922c2a78bf6481d7eb56fcb0224ec937365461c1ebcd93136813f3a803830e10a4f0e70f2f491432e151c5480fb096c5b3c07e490c5443e312883e54f8d18652633e50d253b24e1e12fc4925ea46283e58f9306e997d65fd1485b7561013789fe4ad491d else (if page < 38 then 0x54b96bd57e95f960e16e905847bc39254fb52214aa207549d52094a9534c40760c556358618d951015d261090e25c790de5a0443a521d350533d49b5b2548652696355b21567659567d1e797b251d94ce14695861af4596494cecc24352c437745733af0122493070647c00133db91eb else 0x4f0163144c987907495c85c9968e28bd79e40052b055956901398a2e14d52bb5dbd7af2d2937f5b716bb5b347cf4935357499123d5d3c9585cf561c505962535310d0585449328e531b525061a60d12c060cd41950ac72742e558209a97e94d2c45b5b5549c2dbcadf03f462537b94a8)) else (if page < 40 then 0x4bf49f5605c5e407e8d7b15596ea46b4e3153b920b17616b70f0878c5f9492955c95682c256305b3161938a1587557d4c45d48d795e9941136e121c523d1ae17592101b39445227d5d14980d21564d0a84e492145ba1554476d82e21a944457615f44a9843c5b8d46f4b2c5c81f884d2 else (if page < 41 then 0x1740d9d0f4886e00b0317296452e4a3cbd120a4d3313505f55af95f71618eb138410325448f6b55c411a156d79c02250311f68da24cc46d11b48f6c51a89f637995bc2854e133148f4728a148348e04e9554d1de5529588138189f27e54d54a1979d4c014a15da12a32fa87e3478d4ad else 0x363c7b02aad24f200c0b146e502a150116f03f8e2349f43cd1aac13d1394a173c947c613a830f0a056164b8cf2650bd28128412e22544beb00ac03350555560f4518649c122d2fed1b04a4918337851910ce513f06d95ee57b4239483127f2951269487c1c149d02c124b51cd138c91b))) else (if page < 45 then (if page < 43 then 0x167d03317c95e80dad7ae57cc09016892ec5d212550d1d5ea290cdde4a3928d5544d56027503e4824342377cd823cc40cf2fdc5fe0144ecb0c90bf129fc0e30734a96039cd8b3cb86dc2c90d692524d882a047f929ac3a907b11d038b561e2f843bd3548be03c9126e5b943be2898c96 else (if page < 44 then 0x58ed63a5228a0b14e0f3c3ce44ec15082bf1540cdb161c512142c4f842bd088301ca552990948244052604e82c90ba506114f09120b2812c0b347c704d82d2155c3dd5630d945d304fb5564e9e32948262814d8d362839857bce143594731181ceca32c85063fccf9d2c048f8242431e else 0x13f054c13882cc13540be149410f025008a43994210f3cc0f25f03e649004b758355805d7c3f841346265d816281c3960e58d963858f16395b5163710096435d6d60f554964058fd5e95d6974b57ad62c574175c1908a27590589d3fe163e55916275c7157e5b496d358f575d5d79642)) else (if page < 47 then (if page < 46 then 0x158c4f91f2c7a620349152444849217081128ac6b3163c0921ac884a512894d06f47b6029012a159c5240c9946934fd1ea17987b102d44d936f028555892a749a8ac75cacac94690038523497435a123e2b2cd5724a90851fcc8662878982176880f2ab4b0332f0c9e5c4023814ec1be else 0x277c93c12c471b102078118904d144558f91cf49021e104771374485135c4d6138442311b4411103440f433447b22c075010ac5db148c52215f0562147859217441c0160852126b89af222843f025c47d11746f716d445f306cc58317046a2ad582c24655be5d646a84550541606cbd8) else (if page < 48 then 0x7747cd56f47f11f3041923d47a410a48a8248c92110f4922217441a35455e33f70bbe581d55c581843122586fe22348bb41044cd23d070a14815ce1bc84a539cc43254c117d46549e3113c46912ad19c58c813b1e5cc873f250c027c49a15cc119611307241d0871d2ee07211cb4720 else 0x199c11490ce2931609161477e1de84eb57fc7dc16104f356ec8af160d75622f0a1f))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x39492884a2928944683a44a2d71f548cbfd55f55780f5c3da4d08786131c68a0d3cdff027433724ac0e056083602100c3b0fe0c07526c34e2b8c92c2108273103087e027d49a0f40c39104cb3b12203b4051022608943b00eb440b0890af152d83e40fe442c0f2d6c5000167638597aa else (if page < 2 then 0x3c803b939c8e1c0ee8ead3874e6c4b202bf3a502be3a242bd39ace69097425c39b825b39a8e68521020007fce5c386c16e05b4e1f05ace1a38641120440eda0438e963a3010d397ce57394d4804c7547351d148a47d111754c133d550154556795ec58b568f5a6167b5c7458c3a2c2c0 else 0x3090fac3e30f9d5aa570f5b392cf5a0170e4a3d49d4f914465a3971453056c85b3d3525c5932d56c95b352892fb4fcd738252c9473bc89483c315ae2524f1d3bc57403c2d73b56955fc523971759d442b1bed631121d73f524943a163858d3ab858b3954e544b2d3d73a283a90ef43bc)) else (if page < 4 then 0x52e1660516934b574d5d14c4d3c057354ba57394b9573d6285c5532b5ce52c7381568b039ced73b616b547cd1f247c510f5b653825a456df5af96b25a896db31952cd4b312ce5a0d6ac5b443ce56b52ca4d393515acd353469567e4b4159a5665345566d5e956e8c253088f8d308cf9e else (if page < 5 then 0x4f6952852215794fd12ba54c553246d11bd2f90c4e4a88fe719908a2228065619d12465a852455a9d6783b6c107288d1a6449d1493dd96dd5c8114b3dd5734469167a451967952fd4bd5a9567c5a3565e52f14be03980f9182d73a5cf962552ed4b7539513803916b45a912445a8d5d0 else 0x41bd53e1e3c9881e413b413b04ba5b5513344c810431c561c446d71b4b096410fd514149d54955039622470493d26b893e0400c8b1cfd6c1527969c12555aa41cc8bc36755575b0936e1794c053010c005a31708476491449cd29a523ca9b2a786ce23acbe123c08ee23c4aa02f992a9))) else (if page < 9 then (if page < 7 then 0x11f16f25a6571344996c65b5111433fcd0033e895b3b311e40d2d4f14e2d33553b06dd3fb0f414e10ff128cc0281c54f6d2dd55bb26245fc2e34d322dcd3c240892ff550912e30a152757e12573db89513a955264c914a1560133f4c0d3154d3144a59a56633ecc78b0bf08353711719 else (if page < 8 then 0x3ae41a74c612e434fc25f451d14837ed53946452ee1f9081c58615a3304043656615c851507a0453948d47011284e30f1f2818334442d4a550ecf7f5b70b9053a40c856c51db0eb8912454537d4ab1366441032e29b4ae91a8ce97594111029f93812ec47d019b50c2431d40f06a9071 else 0x19d41f0129c4a429184d731211872d10e3d521551649944ca02511303db161728d10cc08c00f336ec51c09dc14a0b6c47b052451209c855f0224e0b126055a3b3914201c0f7154e0bf849ed57b0d9c09c37e09a30068d9f09301820d653e03b3cecb12e42bc4b955af27a09855add32f)) else (if page < 10 then 0x518d46a4d3ccf21d244ad24a10d24fe53d33da8a2b31b4c58300959554a94a65428c45125d52c40f1091422913c43d95a217e0fab3ebc4f045b84a2569d0e651d44813cacb9706652be26bc570319cdf7264429d4d0cd05067067219647d31a201d0305d3ce38fc08c340c5822368df6 else (if page < 11 then 0xba8c0331d01c75a110b3303039712c14cc16656e43b8c1195c915bc565d31f51491fc535c83f2f243e1530933012509233074946536152948f0ecd3b4410957792f0042c966259cfb04a6d53a38f95154248a7026a499619ad2bd44712c3497151b545cc2c374506643a50ed127c075 else 0x1d855c44dc0e9a52414b30ba42ed4e411ab41dd3594f193634c153b34d589451d8947c4d5d4a052c549f4534f7e3de85984438c4f54d53253acceb10a449645c8d50b5b8c8340e3c9a53ad8ee13df411745316e21238fed261d083064c1db58f969e599962118e436d15e42cf1cc0af2)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x30840d640a96bc1750d123b98ee21460e2b49c570659a109b55514e756c07d4492d4d12afcd3b2e641ac4d751d20d30ad925707183f050055a1447a1918d9c53752d70c712b356b1348531c399374c4b326acabc50e073e26d07693de162c4ea527a4c594705704d082550ee70cf4c0d else (if page < 14 then 0x44d0e644449412556957e5c143c65c0d6b8488155956dd5cc5a6d66a53bc1185b5c0764d010954fa560054650f2313010f2c2172244256190378fae44e536426a8c0159511cd553d44940950b444ed0384c81323553924c581d72b4f354a352b0bbe352883b3b289ac5b84a913dbcc20 else 0x40b0c4d3678b923434c465260f314f0d49c4a995c720cd499498d272572cda824e0eb7210c324297850f1d28eb225e8c63257969037d0dfa41c90d44c115334490d42179911131903cf45780c634d4df20e0d3893e0948149591924ba04cc1e44cfe25bd4f44cb10f152904c31c7d497)) else (if page < 16 then 0x5224fa6547459753b8a731f64a8059857cd32515f236190e55944eb54dd0b8c0e587a218994e1421d4b5435891d469d20e46b52f844a93db1581329248946f2af4fad304500f26511b800b087107481ae369cd0653c10e742584992d151b240290f343711994a7838b525951c5a55354 else (if page < 17 then 0x1cb01a044f40dc01c456c05a053915b905b56d4edf575127759dd34d597132845e8cbb5180c9248f55205250e7a3ae0f802f44cc33ec8c3a241012748ad26f3cbcf840f9854f29d07783b94c6e548569a40e47cb59ad0244c890f459c89ad3698f9f036c3060d553854c092aa59292ae else 0x40411544814392538c961e586120cb4092185c33203b467301d062218601c91934a6a25108493b40e081e8d34955051d654d059a348d0093ef8f374c5d0454a5511d453d1544bb12e14bbd1445051098272ca1f2d0cb983abcad714d0f1e0d1d355140499b2e24ec931a0aea311c251))) else (if page < 21 then (if page < 19 then 0x425c5130f346891a10a0850b95b95b4d64258cd433590c9084d416c73d1d1433de40723228eb4440062c4b255f047216f05b795d5562d72543110d1435541335fd0bf495504747e51f724591a345f55d64c7112d5bb43ca370d0f74b0111343e10fd470944356d945b43bcf7b31d8815 else (if page < 20 then 0x1a152a34af1057437d34445015a643e5308438cf3643646834c0548250050e4423154d58d8cb942c0feb56a12db3dc14d05b9d159579903d502ce1148856ba57154a830781e601cd2f74bf12914f1d0564c791b3423513e4ef93c8434c7ba25683bb414d39a52456c0503560143856ca else 0x44c513a296960a4fd917b53a8ce83ef56f30ea81ed2e2d7210b5c08b07a02b5310498e35acd6c515d252515945805a4b392cd922c362907e471cd314a593df5a813ae1e08e2a3b90eea05fd6553f842e33baca1238349683c9093351143c82dad20f4c451224d295b420b108441452a7)) else (if page < 22 then 0x2e2074018dc36132d8cd357ccd7844312c1360d4151f547cd24152b050f108e32e87cc50b10031ef8fff32d03b8470d07032d512b384c07701bc2e424801dd3cb4f7743691ac07b0cdb3fb8f464019004400100d3d0d40c3b8171250d514a0430da0405110634f8add0bdcbf72d90958 else (if page < 23 then 0x4c3d30e0718c3c1d3894d257c94220e8a7217d8093037434a31dce063828c7831e50024ef13bd44d546e0e493e1323cfc3416908f43a909042510fe426530b42c543640990a613510c150a446d28780052b980c90c08ed94810ae21654edd2bf058f4b9c5915a18edc40a10bd0c45088 else 0xe3436641e947e18e803318ec47e4b992dd3184ad04e909a64a491d74b4513f4cd937154bd2f54bf92f45931137309d3e34f2cf813cb8d793fa4c5f3efd294432166752b55f7523162f4c2446833d838c03ec99c1d2c74d02b078d42049c71ce11454a7d387466103100e40ae4a393ca))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x43fd08b339c94a57b41140ed45924f4124e47d4c4b246cf21267cf223098f480edcc1c3d2543e455d15f4ced4b231988690e08ad855bd31032f0c502de15e83824e9f368cc6b38c40b41b00fc231d470351d820300e06e91118e28237094335b91054c6d0db1df478c46b806c1914331 else (if page < 26 then 0x43e89184ec89a8217d52e3fc93e751e10ee51ed4792b3810a314401c037cdef3668df337d40b0307c94c2540d2834243434cf12fd4c9d32150010524a4d2ab4f5506c43a133e448c57631bd54356a53dc4fe10fb521cc2b03880e118945942050750365c84d50bd40a42d50012bc10c0 else 0x59c4ec357ed3ef40494110db037d03643812b680d8246810513b547d55dd3e84f980af269c0d1243c3574c313dd40453de4f6483c2440348190c4d02628b8a262ce253a15493137c4e1138089300ec8630140be04e2035d278c0c10e74d4902eccd24a7116054ac2090314c692e6834d)) else (if page < 28 then 0x51654024f155a151fd43f02fcce535b4cf3317068d31f894f14807510d1083d31fcd8b42f106851dd0fc167151e148cb8f1640e3b1c08d8032cc865433506451a1635255858331b076632c50ec4409453088c37a0d5123643c153f56acacf2ba15964784eb02f7c596231c8464b556e0 else (if page < 29 then 0x4bcc19e13589170d704fc11bc66a004c12901f056d42f811141211081e38bfc0234d99366cd9834091d40cac3070d142ef591142d433d60232c93d138c8e3338e4e3a1114e3c38989fa0d7c51742904a5120d07f1b845930b7916957fc8601bc90c5441d46257e5347569083233a4d6f else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f88b950ec49b031cc90c136512f13690a343750b643790c651c947a))) else (if page < 33 then (if page < 31 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else (if page < 32 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2)) else (if page < 34 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else (if page < 35 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else (if page < 38 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2)) else (if page < 40 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else (if page < 41 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2))) else (if page < 45 then (if page < 43 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else (if page < 44 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2)) else (if page < 47 then (if page < 46 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2) else (if page < 48 then 0x5f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2 else 0x17e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e2))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x9784a65e11fc405e02b013cb42532d08fcb423b2d08ccb4223ac07602d015f602d015802e5211f94847652119948447380dc05e027ce037014809f7014809c00fb80bc05202790845f08084032011c202100e80470808403a0198403a019008c201f00c8046100f80740231f08ec7c2331f088c742331d088c201f00e806ed80ec03e01bec03e01b005db01d8074037d807403600bec03e01d00dc642236404201900bd701b807c02f5c03e017003ee01f00b801f700c805c00fb807c032017a20210088026200f0068026780bc03e00f9e02f007801e780bc01e00b9e01f007802e780bc02200f9e01f008803fe011007801e7804401e00b9a02d00880366807402200db403a011006da0110068016480a403200992029008802648064022009a4032011004d20110048016480a4012007c8044012007,0x9b809a2098c095f09490933091d090708f108c308960880086a0854083e081007e207b5078807720744071606e806bb068e0661064b0635061f060905f305c60598056b053d051004e304cd049f04710443041603e903bc038e03620334030602d802aa027c024e022201f401c60198016b013e011000e200b40087005a002c0000) else (if page < 2 then (0x33c0de05f027e7813c09600fcf037813c0979e04f025811f3c0a204f007e7817c0a204fcf028813c08f9e051027812f6813408a00dba04d02280376817409a045a204d0228036e814409a0459a04b022803768134096045ba04d02581175813c09600bb604f025802f5816c09e04b9e04d025802f5813c09a04bb604f026812e92119d20490228026c812408a009d205902481174812408e045ce04f023801eb813c08e007ce057027811e7812408e007ce04f024811eb813c092047c5032811400b8a0550228017140ca055022e2813408a005c5032813408b8a055026811714092045002e28194092045c502a812408b8a04d0248117f80fc05e01ffe03f01b80bff01b80bc03ffc07e03b017fe03b017807ff80fc076037fc076037017cec25f3b096cec2533a05d01e807c03c01d80c80357607b01d806eec0f603b015dd80ec05601b9b84be6c0b601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e03f01b809f880c405e029,0xb8a0b5b0b2c0afd0ace0a9f0a700a410a1209e409b60988095a092c08fe08d008a208740846081807ea07bc078e0778074a071c06ee06c0069206640636060805da05ac057d054e051f04f004c1049204630434040503d603a8037a034d031f02f202c402970281026b025501f101c201930164014e00ea00bb008c005d002e0000) else (0xe206f02780bff81c40de04fe206f033813f881bc0d604fe206d02680b7e81c40da04de206d03280b7e81c40da065e206d03580b7881b40d604de206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065f206903380a7881a40ce029f2071034819ec212db084a6c211fb08476c2119b08447081640a2021c205d02c81470817c0b2051fe05f027807ef815c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02b813ff81840be05bc205f02d813f0817409a01dc205d02a8077e81740b601dc205d02d8077c81840b2019c20590248067081640aa019f205902b8067881840a2011e2051024804708144092011e206102881278814409a011e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781369c06e02f014009e04a023003b3c0de04f007e7817c09e00f,0xb280afa0acc0a9e0a700a420a1409e609b8098a095c092e090008d208a408760848081a07ec07be07a80792077c07660750073a070c06de06b006820654062605f805ca059c056e0540051204e404b60488045a042c03fe03d003a203740346031802ea02bc028e02600232020401d601a8017a014c011e00f000c2005e002f0000))) else (if page < 4 then (0x1ce0b7057829e020e10608287841820a1048f08304142099c10508264123c20c105082770414209d048e0828413a099e1060828413f820a104f82470414209f04ce0828413e09dc105f828413fb60bb04f826e6412e095044e082c4142091cf057827c11f9e0af048823f3c13e091047d482641120878103c81c40c30207f0388186040fe079030c081fc0f2071bf85f6fe179bf85c6fe14fbf84eefe137bf84befe12dbf84a6fe11fbf8476fe119fe07b037817efa179be85c6fa14fbe84eefa12fbe847ff81ec0b603bfe07b03580eff81f40f603bfe07d03d816ef2171f20750348167c81dc0ae037fe07903b80dff81e40ee057fe07903b819ee214fb884bee212db884a6e211fb88467f81bc09e02fde06702780bff81bc0ce04fde06b02780bff81bc0d604f,0x941091208e208b308840855082607f707c80799076a073b070c06dd06ae067f0650062105f205c3059405650536050704d804c204ac04960480046a0454043e0428041203fc03e603d003a2038c03760360034a0334031e02f002c2029402660250022201f401c60198016a0154013e0128011200fc00e600b8008a005c002e0000) else (if page < 5 then (0x3a41a20c9062ec83441920c5c90638314113d20c90638317641920c7062f3833c18e087d7067831c10fce0d7067831f3c1920c7043f3833c1920c7d7067832418fca0c504281175418a085022f2835418a045d5066831408b920c50428117541920c5022e6832418a0458083041620a18083041720a18083041720b1c105c82c41430106082f41430106082f4163820bd0588286020c105f8286020c105f82c70417e0b1050c041820bf05ce082fc1720a1c105f82e41630106082fc17b820bf05e82870417e0bd058c041fe0c105fff82fc1760b7ff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82dfe817c0bc05d82c815409afb05d826c077f60bb05580efdc16e09701bc041e20c1058f88304162091f106082c4153820b10548247c41820b1056e082c415a091c105882b4153e20c105882bf041620af048e082c415e0a9c105882bc15b820bf05882bec415e0a7047d882bc15608f,0xbf20bc30b940b650b360b070ad80aa90a7a0a4b0a1c09ed09be098f09600931090208d308a408740844081407e507b507850756072606f606c7069706680639060905da05ab057b054c051d04ee04bf049004610432040303d403a50376032002f102c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060ff83f41f60bbff07b839c16ff20f706b82dfe41ee0e705bff83bc19e0afff07783ac19fe20ef06782bffc1e20ef067fe83b41ca0cdf90748394193fe0df067827ffc1c20df067fe837419a09dfd070837419bf20d906b8267c41a20cf048f0834419e091f1070834419fa20cf0648247841a20cf064e8833c19a091e1068833c19bdc0de068033c1940c604777833c11e04fdf067823c09fde0df067813f3c18e08f027f7833c18e04fdf067831c09f9e0cb047813fbc19e0cb027ef833c19604fd1067823c09fde0d1067813f7c1a20cf027e8833c18e04fd1067832c09fda0cd06282377419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062e6832c18a08ded066832c18bba0cd0658317ac19e0cb045ed833c19608beb06d833c1979e0cd065822fac19e0cd065ed833c19a0cbe90648314113b20c90628227a41b20c9062e8832418a089,0xbef0bbf0b8f0b5f0b2f0aff0acf0a9f0a6f0a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f206c306940665060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1580a804800b0050010c80480120046010ac04800b0046010f804f02400f001e00870027812006000f00433013c09002600780219009e048012003c010ae04f024005c01e00856027812002c00f0043f813809003f0070021f009c04801e0038010f004e02400e001c00870027012006000e00432013809002400700215c09c04800b80380109e04e024003c01c0087f026012007e00c00426012007300c00438013009003000600219c0980480138030010cc04c024009801800864026012004800c0042b813009001700600213c09804800780300109c04c0240038018008560240058013008714189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7b40dbd606be9034f3819f940cbc2061df02fee8177640b392049bf01fd880c6bc05f5a02dab015d480a69c04f420219f00fce80766c037320199700bc880463c01f0a0058083c41c20c18083e41c20c1,0xa8d0a440a0809cc0983093a08f108a8085f081607cd0784073b06f206a90660061705ce05920549050004b7046e042503dc039303570341032b0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c01470132011d010800f300de00c900b4009f008a0075006000300000) else (if page < 8 then (0x7f03c013807e0380073e01e009c03c01c0039e009c03981c0039fc0e004e01f80c001cf807002700f006000e7002700e606000e7803801380700300073c019c09c0380138039c00cc04e018009801cf006402700e004800e7f02b813807e0170073e015c09c03c00b8039e00ae04e01c005c01ce005702700c002e00e7c02b013807801600738015809c03000b00395c0ac04e00b805801cc8054027009002800e57027005c02300e7c027813807800f00733013c09c02600780395809e04e00b003c01cfe07802600fc07000c7c03c01300780380063c01300730380063c01c00980380180031e00ce04c01c009c018fe06402600fc04800c7803201300700240063f815c09803f00b8031f00ae04c01e005c018f005702600e002e00c7002b81300600170063e015809803c00b00315c0ac04c00b8058018c8054026009002800c5702a013002e0140062b015009801600a003158098016008c031fc09e04c01f803c018fc04f02600f801e00c78027813007000f00638013c09803000780319809e04c013003c018ae04f026005c01e00c54027813002800f0063e013809803c00700315c09c04c00b8038018ac05400b0050013ae04f00b803c013ac04c00b0030013fe07002400fc0600087803381200700270043c01900900380120021fc0ae04801f805c010ae04801cc05c010f005702400e002e0087002b81200600170043e015809003c00b0021c00ac0480180058010ae056024005c02c0087c02a012007801400438015009003000a0021900a80480120050010,0x11cb1182113910fd10b4106b102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c870c3e0bf50bac0b630b1a0ade0a950a4c0a0309ba0971092808df0896084d080407bb0772072906ed06a4065b061205c90580053704ee04a5045c042003e403a8035f031602cd0284024801ff01b6016d012400db009200490000) else (0x12c01e00bd803c017e00d005c700b801e700b801e3803c00f7004801e2809400b1402a0058a00d002c50048017b51d5fa01cb78b1c0ff81f00f003f01e00e1f00f007001e00e0060f807803380f00700277f03e015c07e03c00bbf815c07e03980bbf81e00ae03f01c005dfc0e005701f80c002ef807002b80f006001778038015c07003000bbc019c0ae038013805dc00cc057018009802ee006402b80c00480177f038015807e03000b3e01c00ac03c0180059e00ce05601c009c02ce006602b00c004c0167f02b815807e01700b3e015c0ac03c00b8059980ae056013005c02cfe07002a00fc06001470032015006002400a3f815c0a803f00b8051f00ae05401e005c028e005702a00c002e0146602b015004c01600a3f815c07e017008ff815007e014008eb015002c014008fe013c078039807bf81e009e03f01c003df00f004f01e00e001ef004f01cc0e001ef007002780e006000f78033813c070027007be019809e03c013003de00cc04f01c009801efe05702780fc02e00f7c02b813c078017007bc015c09e03800b803dc00ae04f018005c01ecc057027809802e00f7f02b013c07e016007be015809e03c00b003d5809e03980b003de00ac04f01c005801ec8056027809002c00f5702b013c02e016007ab015009e01600a003d5c09e017008c03dfc0f804e01f80f001c,0xf850f640f450f270f060ee60ec50ea60e850e640e430e220e0a0df20dda0d910d480cff0cb60c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6068a064e061205d6058d0544050804bf0476042d03e4039b0352030902c00277022e01e501a90160011700ce008500490000))) else (if page < 10 then (0x7083781b80d806803078a04d024fe83d41abfa0f907af2831414bea0e5062f6839418bd20e5062f683a41cbd60e5d50628257d41aa0c5dd06a8317641aa0c5e406a03301900c50427e830417b820bd04ee082f415b820bd05dfc8304173820b904ce082e4153820b905bd682a414b5609b045e2829410b8a095042e2823410b8a089042fd03c81d7b81cf681ac097bc0d2067ca045012ed03281174819408b7c0b601bba05b025f702b805ea811402bd40aa045ba055022d902a81168806402a01300900450027d01e8077d01d8077c80e4053e4072037e406e019e406e029ea015ea0259402be80979019f6037019e5014809690128016d0148096b011ce023e805400bd00c8056a013,0x84f080607e307c1079f077d075b0739071706f506e006be069c067a0658060f05ed05cb05a9058705650543052104ff04dd04bb0499047704550433041203fe03dd03bc039b037a03590338031702f602d502b402930272021b01fa01da01b901980178015801440130011d010a00f700d700b60096007600630050003100120000) else (if page < 11 then (0x1ac0d0e0cc0267563a083c00e1d58e5a0ea03574038b83a80d5a20cba0c802476907f03e00fc078ed20fc07c01f00f1dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f39f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c004dc06082741340998e011407802000e806800b0007c83941b00c505c4001f20f60728314171c5066032013809000e00430417c0bc05c0204063c507283378a0e5064c7809e03e010007c034016b002000c205c027813404001fb802000e206c030813c06002fe28334193e80c105d82dc148094e282b013c085016007ae008003881a009e04901800bee008003881a00c204f01800bf0402200f0048016020c104c01e00e006000c40418209e03c01c00c001e80830413c07e03c018003d0107f830413c078030007a020c104f01f80f806000f5e01f00ec04001f00e805802800c80830415c078038018005d0106082a00f807803000a2020c105401e00e00600144041820a803f01f00c002880830415c07c03c018005d0106082b80fc07c03000ba020f106081f80f80788003f81e80ec06102f01600a003e0106082c413c07001600a003d820b104f026005802800f00630416209e03800b805001eb802000e206e036013c09a030,0xf410f0f0edd0eab0e790e470e080dc90da40d8e0d780d620d4c0d270d020cea0cd20cba0ca20c8a0c720c5a0c420c2a0c120bfa0be20bca0b8b0b4c0b100ab90a6f0a2509ce09850962093f08e80884082007fd07b4076a070606a20666060f05b80561050a04b3044403ed0396033f02e80291023a01f00173011d00ba00640000) else (0x1d58e06071036819808a02dfd07a83301900c504275638185c0100071032013c09a030014c001c20de06a834018bc5066032013c09c00f00738a0cc064027013001c00c7141980c805702a005c028e2819409bd00dda06a0330193811ac7901980c80628257c41c80d4068833c18a084b002000c2058027812404001fb4c09c00e5a604c00638a0f8066032013007800c7141f80e006603200f8060e283f01f00cc06401f00f1c80d40660314152091044f703a01ce0d706782dc14d9e0be05b82bc1540a9048f202d015006e02200c805c014004aa800a00300123006102480e0032014008c700c205501d807c03b9e0be05802bc1540a6fe07d03c813c09a03b01bff03e81e80f204f02680f8078037f107603a01c20d006082c3201820b904482181096004001840bc05c0248114041dac2020c103e01e2e008003881b809e04d01800b7880c105ff203501980c805a02a00dc04401f00bf002400d406603201800217004001c40dc06802680c2f808003e81d00d805c01e5f810007f03d01c40ce03e01bf5638181a80cc064eac70303881bc0c804fc104e826813208ceac70307201e40e206a034eec357f5638183900fe06f032013e4c0f341a00cf02f014009fbb0d8605f027807fa01c5c0de04f017c001f40f407403881b80d806801e00c2000fe07a03b017807c02000f806802dce0c705c02c01520a4f1076039c1a00cf05802a64207202d01580a8012c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063961c5c1cc066,0x12b9126012171197114d10f6109f104810250fe60fce0f920f3c0ed80eb30e8e0e370de00d890d330cdd0c870c180be60b8f0b450afc0aa70a3809e20999093508f60892086f07f3079d074606ef068b064c060005c4056b055304fa04a10462042303a6032902e0028a0240020e01dc01aa01780146011400c80096006400320000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x25006801c00c00520240045f810007f03b01b80bc03e8f017807c01f00d005801d2e03700f805e02a013003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20030010004401c00c0044001fa0f1077033c19a0b088014006002000880380191802c00e004001900a002230038010006402c0140046783241600a004c824411d1c02e00f004001d00a003220050018008002200c0046e031417809d04d0217141780a004e826810ba00c5050024411c085ee06082ec15e0ad0476282f01600ad0550217c419a0c105682a81191602b00780300170034001f20f607a03241710007e83d01d80dc05de0828413e06000e0063f817e0ba05b02b813dec0de06c035c18c0968003841bc0dc068028230058010006402c0088083f81f80f80780383c01620ae05602a01210007c83d81e80d805c4001fe0fa07b03b81bd0007f83e81ec0ee05f4001fa0fa07a03b01797804001e40ec06802c4001c20de06c0340141bc0be050027c12c08ef007683a81c80cc0566c030413a0990447e83e81f20dc060f6030415a0a90464001f20e806a8314171c506482163007502c0080032008e283fc1ce0be05c02dc164096e283c01c00d504801478a0d5057024005c010aa801f008803c009ac41aa06102f813f8a0e006a82700c001ce2835415009c0140072fc08003f81e80c205701f00dfa01c0ef008003c81d00e206701bde0100079038819c0b0037e282dc06f7003881ac0d005002780c005b6c09001b0042000fd07d03d019a0c505e710167c507d02f81760aa04af1417603b,0x1282122b11d4117d112610cf107810210fca0f730f1c0ec50e6e0e170dc10d6a0d130cca0c810c380bef0ba60b5d0b130ac90a7f0a3609ed09a4095a091008c6087d083307e9079f0755070b06c10678062f05f305b7057b0531050e04c40460041603cc038d034e030402ba0256023e01e70190016d010900da0083006d00230000) else (if page < 14 then (0x97013c07c03001780a804df40f2061024811403a019f807001e00d406603201823005801b808003e0190045c0100071027813405e02dbc01fc0f207102480dc0337c04001f40e807103580ee5803c01800b4054011002dfc0ec06e034019c08c026b001fc0fa06102780740236003f81c40c20580278082fc07f03e81c409e03b00fdf80fe076038818409e03e8003c41ca0cf06282c3601820a004c8258111fe0f1070835419e0c5c806282a01200890435f010007d03d0170067aa0c505e028013a09afd07c83a01c20c9060f8838418a0c104882165806c01e00c005a023bc02000f207303400e3601920c10548274133b00c505c0280132085e705c02c01520a40447603341820ad0548276000fd07d03e419a0bbb705802a4148099043c001fe0fd07a0334177fe0fd07703781820bbde06082dc13e0990476082dc15e0aa054823b0413e09904b0250111820a10300078038018fd07c83a01b00c1c104e826412c088d404e026012a084fc07c03d41c80d48f01fc09e03e010007c034011b002000c205e02781240400199d02e80fe05b01f00ec06401dbf01fc0ec06e02d813c07c03b8c01a409204501c0080032014b8033c100071036017c09e030bc02000f207603881940711c03e818408a02000e8016e008003881b00d004f01866832c18a0bc05002741351801b8080032014008801ffc1d80eb06783281760aa8003f41e20ee074033c19bf20e706c034019e0c90446803241820a9050024411dfe0cf05f027c1340960475200d0058028012408800887013805c01e007802800d7e04001fc0f407603700fa3805c01e00740340140064b80dc03e01800bc04c00eb002000c205e02c01400416004001840b805802800825006801c00c00520260124b007803001680a804800c,0x146c141513c0136a131312bc1265120e11b71160110910b2105b10040fba0f710f280edf0e950e4c0e030dba0d700d260cdd0c940c4b0c020bb80b6f0b250adc0a930a4a0a0109b8097c0940090408c808640800079c073806d40670061905c2056b051504be0468041103bb0365030f02b80261020a01b3015c010500ae00570000) else (0xb004f01800a404001900a0044019e20eb06e033c19a08c88013c08a030016808002200588014009e030016808002200b88013c092030010004400f2e02780f807603001780b404dc08d5e013e046af039c400a004f01800a4040011003f6a381c780bc04f01f008003e016008df810007f039813c07df20f6074035418a0b8ec06282f015a0aa042f883a019e0cd05782b7b51abc0e406a03301935881680ac054d6207f030817c0a97c04001f40e804d02280f001bc08d5e07f02f815009f1e02d813c07c03b010007c01dc08d5e06102f815009fc20de06e033c1920a004cc4009e0300100044018008e046af03c81840b4059e046af03c81680b20199401c40ca03801800a4011c20cf05f027c12c091e204780fe05b010007c033ab838a085d5c1c5032dd305600b2e982a00517ec16c036bf60ae01763705d00eb2f8320091a2419c04ed120cc0265f805600b36d83800c18d015c02eafe09c04c00700317441580a801600a2fd02b015002c01470235784600c205a01b8080032008e204a023005801800a40400190044600b002900f806402c011e046af02d01580a9b00c90608274132091d600ce057013805d7e04001fc0ec05e02780dc05fc509d01e807c03c01d80dc0352e03f81ac07c03001780a801d7804001e40ec05502280e2000fd07083781b00cf066c001e20ec068033c1600afafc0d806282e014009904a002f8a0f00380130090023e2833410bdc0de068033c194097043e282e014009904b02165007103380dc0600290127141820b705902bc14c096,0x11d41165111c10b810540ffd0f990f740f4f0eeb0ed30e6f0e250ddc0d930d4a0cfe0ccc0c8d0c290bdd0b790b2d0ad70a800a3409e80991094808f108cc08a70882085d0838081307ee07c907a4077f075a0735071006d10692065305e0056f051804d90490045103ed0389032502ce0277022001ba0170014d00f700ae00570000))) else (if page < 16 then (0x740376871010007f03881900bc02d014f5638187102fc08003f81c40c805e8e00ec05a02000e80640172c01d80c005a02400e802f5883c00e1ac40d40660325c0100071034019c0c204f0184b80e206e01f00dc05e0290075540148064014009eae6b1d62023d62013b002000e206102e016c09e020eac7030be02000fa0710330170077d58e0607d03881b40cd7e03f81e80dc05702780f806f55023803b01680ac04001d00d001abf0240021c00c105402840c002800f00636d1abc1c20d904c81580a98d01820b101700b2000fe07a038819c07c03701800a4011ac41c0060e2046406002d012008003a0190065540148044014009d5e0e003f817c0a804fcd05e02c015a0aa0525c010007f03881b009e030008c001f20f407803901b00c805c02a3811abc0fe06102f8152aa0538220084037017809e04d02280c00400110027203201680ac054026012008a01200275638181fc0e206f032554088013c0920300100074023ac42fc08003f81f40f406e02a013c07c037aa80190088028013c507802780e004c024007be41ce0cf06482dc15fac0cba1c50260123570714098048ed46af03881bc0c804faa8013f906482c01520a404cfa03141780b8059026410b2801c00c0052023004554088013c09a0300100064023c80c005f02d01580a804e00f004bb01c20cf066832813a08cbf02000fe07d037016c09e03ee7c6ed8c01540920380100064023f20f1070833c15e0a9bf02000fe07d037017807602feac7032aa04b80dc06401f00c005e0290070012aa013c02200f002554088014009e045018008002200ced46af03501980c90006102f01600a0038010006402c014aa8110027813408a0300148080022004aa8110027813408a030010004400c0048c01600920380100064028011e806ed03f81bc0c804fd5e0e003001680ac05488013c092030010006402200e,0x157b14fb1488143113da13b51383131f12bb127c1264124c123411d0115d111110ad103a10150fb20f590f1a0e9d0e780e070dc80d7c0d330ccf0c5e0c120b6b0aef0aa30a3d09b00971091a08d108920860081407fc07b3075d071306ad063e05e80584056c051504cc046803ce038f031c02dd026001e0016000fc00b000640000) else (if page < 17 then (0x67830416e0af05502a7a01920c105482901237803f81e40d006102bff83c41d80e8070833f2418a0c104e826412dfe0eb06783341760adfd066830415a0aa048c840c802c01400940090f03e01e00ea06402a7e839419a0c9054f3f07f03c00fc070ba409c048007002174813c09000f0042e9026012001800855504f026003c018ba409e04c00780315541c00980300062e9027813801e00e55507f02b80fc02eaaa0cc057013005d5541fc0a803f00a3880ff07e8304123c407e8384182099e204001c20c104ef4030415a0a90537f83f41ca0cd060f03011c001820bb04880ee5e08003881b809204501c00c0052024aa8110042014009e0450180080022008ec06801f00dc06403001480980480168003f81c40ce05e02800f806002f0074e825807a01f00ec06002d012002ef012804001e40ec06801800a4011c40b8050026812805a02000e806bf81f40f407902e013c07c03c01bc001fc0e206b02f014007c030015ff03e813c07602f016808003e01dbf02000fe07d035817809e03ee283fc1d00e705f02dc1600a9e204901c00a40480200088032c008003f81840b004900f8046fc08003f81d80dc06b01f00ee9206802c00c005202000c80223c05702780f804001f00c803a000fe07a02b80dc04001f00d44009e04901800a404001100758010007f030816009e0490104001840b004d01e00740280118e01840b603b01000740291e02f00ec04001f00b003a000e106f036019a0c50504b00e206b01d80c005a024bc02000fe07903a01a006fb80c104e8264119bb00fe05f02a013e5806c02280f006002d002f4007001c40de064030013ee008003e81c40d004f01800b7ab1c5c1d40e603881bc09f10027812406002f0100064023ac40c205f02a013f880f9048eb10e204a410007f02a008003e01a,0x14bb1472142913df1396134d130412bb1271122711eb11ac116d112e10ef10b0107110320ff30fb40f750f360ef90ebc0e7f0e430e070def0db20d340cb40c380bbb0b4a0ad90a6a09fb098b091c08b8085407f2078e072a06c6066205ff059b053704d4047d042603cf0378032102e502a6024f01f60192013900d5009600730000) else (0xbf45d1076030415402c0146803141600910470216fe08003881b80c205e0248114060020d5e17007f02000e206c028011406002fb002000c20550280114041c08d5e16004001f40c20500278080033bb00c205f02a013f9f1c540fe06f027ca00ca04501c00c0052026940114070030014809800bd00d5e17e04001fc0fa06e03201780a803edb066830413a099048e282e016c0b005702a410bda8d5e07f03881bc0c9dc0eb06082f815e0ad0476af07f01c40de064027f1507f03f00f8071037813f8813407802d01480800320118003841bc0d80648304123b809e03e01b80bc05a02900c8046000fe07c83941c20c505c02da000f907a03c01b00c806282e01510007c83c01c80cc06403141700a804268833418a0c105682a6f011805b82000f205801b8080032008eac7030b803900fa07903881b80a0030eac7030bc03900fe07903881a80c80588003f81f40ec04f01d808003e01d0074001c40dc06c02800f006002d0120032d80ec05e02780f806e02900f8064023d58e0617c03f81f40e807103300eeaa02000e206502800f007002d014d54028013c07603000e8064022009ed46af0b802000fa0710278124061780b004f02480f806e01f00c8047f81f40e204f01d808003e01a008c4009e04901800a404001f008f1025811c01800b404001d002f102480dc05a0290100044019fc0fa07102780ec03e01d008d54088013c092030016808002355022005002780b4052020008cb80dc04f01f00dc05e029008d5408c016006e02000c802801155022004f02280c0040011007fc03c01d40d40660320150045fc0fa07403881b009e03b00fc4009e049018007c032011cf06482dc15e096044021efc07f03e81c40b604f01f5800fe07d030813c09a020e204780fe057010007c03b2801b80c005202400c801e5806c01800b404801d008dc40ec071033813c092026f006701c00d4066032013af807f03e81d00e206b01e47007602000e805002200bb801f40e206e03401400611e030813c07c01f00b0047d81dc0e7067832416e0a98f01fc09e02f010007c035abc1c007f02f815003ff20d7067832416e09f,0x1870181717ce175016d0167915f915ba157b152414cd144013f713a1135512ff12b3125a11f811a1113210ce105d0fdf0f960f180e980e180d9b0d1e0ca10c2e0bbb0b480ad50a6609f70993092f08cd086b0805079f073b06d5066f060d05ab055404fe04a7045003f903a2034b02f4029e024701f00199014200ec009500490000)))) else (if page < 21 then (if page < 19 then (0x5e010007d03c81a00ae038d5c1c5028813c023ab838a17004001c40dc06c02780c2f808003e81d00e206b01e00af5707141abcf80d40660326ae0e281840a204fed60ec06e03040f8078d6065d0e28330191c5066032013009000c00431a02d815c0a804001fc0f205e027805ae9027813802100c80471a030417e0360176ae0e2815757071422004f01780a403e019008c4009e04d01800b402200e0046b032e87140cbac0cba1c5038814409fac0cba1c5028813c023ac0cba1c50b80440100071037014005e02000e804401dab838a0e5eac7030b8039010007903881b809e04d0186b032e871400bf20f6072838418a0b8cbe1c5042e5f0e283972f87141abfe0fd07a03701820bbd6065d0e28217588580100079030815009e0490105e010007d03c81a00b0038f107603a01a00cf05802bf4419a0c505e02c015a0a4cd06583141780b00568293c41dc0e50680314161a20c906282e01600a90526483141700b00548298149ac0cba1c5030814409fac0cba1c502ac001820bc05c02c004201f00ec001fa0ec07203301900c505e02132f87140cb1802c00e004001900a001f5881e40b405900cf803801800b405402000c8058022005ce058028013c09203001780a4011ac40de069032013c05f6e08003c819407803701900c0052014e206502780f807602f016803b58071410a065d5c1c5002eb032e87141abac40be054027807fe41920c10548290123a00b0050024811806002901000678a10007c83c01aa0b805465f0628130090045aa804f017803c009d80c105682a8153b20c906282c01400910475fc10007103701840bc04d02280c00417004001c40ca05002280c2e008003881b80ca04501858010006102f015408a020,0x13cf1378133912c61262123d120b11cc1180114110ea106a101e0fdf0fba0f470ee30eb10e650e190d650d400cb30c810c380c130bee0bc90b800b4e0adb0a840a2e09d80982093908e3088d0841080f07ab073a071506be067f06040595054904cc046a0438041303e103a2035902ea02930254021501d90183010500ae00570000) else (if page < 20 then (0x19781820bf05b80e806c02ed6211e02b015009e03e010007c03a00eeac6af07801fc0de064027eb032e87142c008003081780b004f01065d0e285801c008002f01540410007c83941ae0c505c7f83e41e80d806082df8a0d506082b014009d0486c030416e09f04c825358840418207e0384400e2061018007402200c0045d004801b80a004f01f00dc05e0290100066e8037018208c00e0062aa83f813807e00e555056027805801eba00900085d2060828403c01c00c55507f02780fc01eaaa0e004f018003d5541c00a803000a2aa827813801e00e5d004c0062aa82b813002e00c76a2d381680ac054aaa0fe04c01f80315541fc0e003f0182e8027803d74013801cba011e04f015c09e03e011008003200eba05a70115d22d4808ae9169c13c02200f70835418209ff807803901900b805802a4148088d8060828013209604a7883841820bb054827e000fe07e83d01be0dc06082eae80270130021008f141f80cc06401f00cbb00c806082a014009904a0240109fe0e106f03541820a0d6207388013c09a030010007402200efd076036c1a00cf0668233fc1fa0f1074034019e0b0b802000e206e03601a009e04d8c01e40c202000c80580110006082f017003f010d80258080030817809a04501e00c005a0290107c83d81bc0d7067832412dbb038a05a02b4001c20d5067831414004fb001840b80570278064023a00c10488238118088b002000c205c0278124040019b002000c205c02c013c041c08d5e05f02a013c03ffe0f1076033c1820918f018409e03e010007c03400ecd062830413a09a04cff83c41d80d00678304161f409e04d01800b404001d008803af808003e81d00d804d00edf010007d032817008a03c,0x13b1135812d8127f11ff1199114f110610af106610270fc30f360eea0eab0e6c0e470dfb0dbc0d7d0d3e0cff0cda0c9b0c5c0c1d0bde0bb90b940b140aef0aca0a8b0a5c09ec09a3095a08f608b7086d07fd07b4079c073806e2068c062805d1058704ef04990467041003b90370030c02b50269022001bc0173011d00ae00570000) else (0xff06b030417e0970436283041740ae056824410b920c5060827c13a099043f6a35781c80e206d03300b7811abcaa811e08e018407c03b00f80740237e03f81e80f206102f00f806f7e04001fc0f407902780f806fac40e206a0348114053d80c105802b41540a4e506282f01600ad0557703041600af055027c11d820ad055029012208cbc02000f2076032811407197c38a05a02b7e836c1820bb04e82663806102d80ec04001d0067101820ae05602a0140090d003801800a404802000880380180088003881b00d005001e00c005a0240066b032e955038a11002780c0052020008e282e01600a90530216d80ec05e02780f806e026010007c02c011fa079030817809e04d0168083f41f20f607403067812407c037010007c03401900a4001fa0e506e031417900070836019e09f048f0307801c38a04d002d550e282a00980480147101fa0f90728354183c40788304141c0c0e406a03301932418a0b805802b41520a6fd07d03c41d80dc060eae2aa071422004f0180080032011e406a031418209d04d026412c084c105b02c015c0a9042f56381871415c08503881bc09fc401f807f9f84041c20c103f01f3f41f20eb06e03341831c02a811407602000f8077a01820b705782a41497004001e40e204f02480c005fe20cd06082b415208cff07083601a00cf0608283e41e20ee07603a01820aff706b830414009904a7002fc1620ac03000b3ab1c0caa812e037019007c03701800bc01c004d5e11e07003500a804f01f008003e0160076b032e87141cbac0cba5540e2844009e0300100044011c406f027c13409604765f0e281578a0f007281c0098048eac7032aa04b80c804f01f00bc05a02900276a357955025c072032013c07c03b01800bc009da8d5e06f032013c05fc405702780f002e00f00432f87141980c8ba009e04e02400c205c02c013c07c03beac703037819009e02f,0x15a8155f150914b3145a13cd1369130512b91270122711d11188113110ff10b6105f10080f8c0f0f0e8f0e460dbc0d5a0d1e0caf0c650c1b0bf60bd30b870b3d0b0d0ace0a780a2f09bc094c0903089d087a082e07e5078e074506e10698064205ec05a3055a04c00433040103810337031202c8023b01a1015500fe00cc004c0000))) else (if page < 22 then (0x1bc0cf05f02ec14009f04c82133c19a0b00568280122084d006782c014009104602133c1920b00568280122084aaa0ae05400b80515541fc0ac03f00b2e80270130061010dd00608284038018ba00c105080780397401820a100f0062aa832013004800c555064027809001eaaa0a804c00a00318d8aaa0f005701c005d55415c0ac01700b2aa838015c06001755507002b00c002ccf064831c1760ad04e821009f5c09e03f81840be0540176a033c1820be04f82581238a0a904882281139e09f0478212000ff07e83d419e0be05bc001fe0e406a033c17c0b7ff07c83b81c80de06a030417d9a0ad046821b3c12208f04257e2aa804b3c15e08f04245021810997c38a005cbe0c5038814409e045cbe1c507c82dc1600ad0548267d81bc0d70678324132096e283d817c0b805b82c814d97c38a061028813f58974013c084027803c009fa0f9068832418a0c1d6217e072035010007f03c81900a804f01f76b07e83d81820710348127ab1c0c2e008003e81c40c804f02480c2aa82b812002e0085e0100079032816008a038b802000e206b02781340610007e03c41dc0e706883141600ac054e3408003fc1dc0de05b0278138098048013c07c03b8003c81d80e206c034016009e030f6077039c1b20c9062829ae80fe07d038813c07602d00f806a000c205e02d814007602000e8052fc08003f81e80d605e02780fa5c06702780f806002f014803be41e20e906a033018a084ee070834019e0ca06302bc13fb0838a0d4fa07703b01d60cf06682ab2f87140d4066e204780c205b00f8066e208003c81d80d0030014809afd17441580a8012ff833c17c0b005782a8123abc1c006a03301900c1c507d02f81780bb055026b641ac0d40640304142091,0x13f1138e133812e2128c124d120e11cf11901151111210d31094105510090fca0f8b0f4c0ee90e930e3d0e010dd20d7b0d240cc10c920c630c3e0c0f0bed0bc80b7c0b160ac00a690a2a09d1098808fb08a2082207e3078c073506b7061005a0054a04da046a040603a2034c02e902c4026e023c01f2018e014f00f900ad00560000) else (if page < 23 then (0x4600c20490148074033f20e1066830413e091cd05d82c015a0a4045f7030416e0af054823b3c1920af054825810f1c01d8074032011005f4107803800e0060c105682a411e084e7e0fe07c01f80f1fa0f90758370183d00c105682a4111cfc1f00f003c01c3a083e013c07800f7101fa0db055027eaa83c013c07000f55507802700e001caaa0a804f00a003dabc1c007303075638195502fc11e072021010007f032015c09e03e010007c009c08d5e65d0b0035019008003e81840bc05002280825c072032013c07c03701800bc0540120070028009c08d5e16006a02000fa06102f0140092045010756381955025c07103200f80760300178038009c0c2fc0e404001fc0fa066032017809e03eeac7030bf02000fe07d032017809e03e01deae0e285c010007903881b80a004f01800b65c07f02780f806002f015003b0417609d04c8230117d80ea06082e815c0ad054e682f01600ad05502a6000c205e02e014004001d00d0033c817809e04901f00dc03e019008cb80dc04f01f00bc05402600ff8833c15e09104602230416e09f04c82501117809402000f206701b80c0053fa0cd06082b415208cb802000e206c0340184060011e1067830417c09f04b023ba01b00d00678324132087e1064830415209d04cea83141780a004e8233b583e41820be05802800f9a00c5058028013e0910446b032e871419e0b0050026412397438a0fe0660320108071037f203301900c505c02801320880427f83e41d00d70648306fc08003f81e40bc04f01b80befc07f03c81c40bc04f01f00df2f87142fc08003f813c07c03bcbe1c5068833c12397c38a0cf05802b4140091ee06782f81600af05302132f87141fa0f1070833c14197c38a10007c83c419e0b0cbe1c507e83c41c20cf05874031416e0b00548244114084ed45550e283573c19a0a00488230110084d621c403e01e00e17402000c105f02e016001e00e68033c18a0b005002441197401820a104f00dc038017,0x16931649160015b7156e152514db149c1460142113e513a9136a132b12ee12af1270123111ff1131108a0fe50f4b0eb10e240d970d0a0ca60c5d0c070bbe0b4e0adf0a7b0a3209e90985093c08d80882082c07e3079a074106eb0685061f05af05660502049e043803f903a0034a02f10298023f01dc01aa0154011500af00590000) else (0x4001840bc04f02480c005e019008f6a35784a00e206a01c00bc0520088003f81d80e204f02680bc05a01fa004f01b80c003e01900a0044011d80e005a01f00e806402c0110046802800c0052024010006402200efe06802780ec06e02f01680a6fc08003f81c40b604f01f00eefc08003f81c40ae04f01f00df3c19a0cb062828013209104265f0e285c00fe07d0388140061c506e83341600a8050026012355023a06c030813406001d008c400e2061018007402200c003ee026811407603701780b4053f40f206102f013c09a02d00ccf01d80dc05e02d014807c011fc0f9070833c18a0c104f0267f81ac09e04d01d80b404800cc204f01f00c003e0160088023f819c09e04901b80a4048008aa811c01d8074034019008801a000c205b02800f003e01d00671023a06801800a40400190047102780f805e02a01000440119e07f03e81c409e03b01780b6fe08003c81d80e2030014809bf813c06002f015008003e01a8f80c005a02a010007403400c8003f81d809e02f010007c035c0c1820ad05002040fe07de283f81e00e0037818009f7004001c40ce04f02480c23e06702c015c09e03700ff1427406b01d80dc03e01de2047410007f02d808003fc507f83ac17c0bb05902b6000ff07e83901a80cf05f7f83901820af0548244109e20cf06082f815e0aa0424e80fe06b01e00ec05e01ab801f40f207102780b4053c509d01f40d603b01b80bee8035418a0c105d827c0397803e81e40e206702b80e25c07102780dc05e02900fc001fc0e106a831414009ecf066830415209d0488213c013c07003501980c801ef004e01c00d40660320072fc07f03e818409e03b017df010007f03e819408a03b9701fc09e03701780a40231e03f818407601f00e805b8811e010007c03200e005e783341400910458223841820a100f0060021abc1c007902d0164033fe0fd075833c19a0aaff07e83d01d80db060eaf07f01840be054027ea83141760a004f8277c41c20dc06c0304123ec0e7067832415e0a9,0x17031693162015b0154114d314641402139e133a12d71271120d11a7114310e1107f101d0fba0f580ef60e940e2e0dcb0d670d050ca20c3e0bdc0b780b150abc0a650a0e09b70960090908b2085b080507af0758070106aa065105fa05a3054c04f604a0044a03f3039c034502ee0297024e020501b90170012700db009200490000)))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then (0x76a35783c00e10006102f01540a0038010006402dc507d02f81760af04d022ff41f40f1066830413b0007e83e81ca0c505e4001fa0fa06a8314179ca0c505e02e0164094cba1c507281575707142000ff07e833c17d740aa80c105081b00c205c02680ec06001e008e36078830416202e0146b10e201f80f8070ed61c407881f00f174813809804800540216c07603700f807003701900c005e0260077141ce0c705f02e016e0b2d5e16007f02000c2058028013c08a020b802000e206502781140610007c83d01ce0e0067832018e0c5fe07801c00c205f02a013ec00cf04001bc0c205802780838a0cd04f824406397438a0d606a01840b204c00cf6b07f03f010007903b01b80d005e01f00e39f83f81e006f035813f9f07140d4066ed4741357e5d0e283800d406603065d0e283e00e206a0348198099c505702140980480174b80dc04f01f00c005e029003e5d0e283c00e006a03355408f0178076037010007c01c004ba010006082bc15209f00e5a82aa8240024010eac703358197438a17004001e40e206e02800c005fc08d8611e06d03580bc04f01f007c03a0190077563819ac0cba1c50b802000e206e02780c005bc08d5e11104001b80c2054027813408a0200077e83e41e20ee07403501a00cf0640314109ac4aa811e042015009e03e01b808003e004c680b605602a009204501f00ec06002f0077563819ac0cba1c50b802000e204f01800a6aa0440108050027811406002d010006402355029c06e02b814009e04900f806c02e004fa07903881b009e03c01900c005202400a4001fc0dc06102c815c09e03e00f8047e81e80f206102f014009a04501e0082f011804001e40e80490228080032014cbe1c50b881fc0fa0790388124078038d6065d0e281fc0fa079037013c076037d6207903881900c20540278124060020e0465d0e2858010007d03081780a0020d621c50be01fc0fa07103501980ac03cb082000fa074030813408a02000e8052f011805b82000f205801b8094040019d620d403e81e40c2054027813405a020f207103081780b004f01780a403b0007f03c813c06e02f010007c033f40f207603881b80d004f02680e3e01c20de06d834019a0c80608263e81d00e206102f017009e02d00cc001840aa05002280f004001d00679033813c09203e01b80c005e00e,0x1a8f1a5d19ed1996194d190318b91870183e17e5174b16ff16c01681163515ab155414d4147d140c13b61352131512af122211d611a4117f113310cd1083101f0fd30f600f070ec80e210d870ced0c530bc90b3c0aaf0a2209950908087f08020786070806880608058805080488040a038c030c029d022d01be014e00df006f0000) else (if page < 26 then (0x1da0e7fc20cf05802b4132091fd07303901760b00568293581a1c1820ad05482740fa071036f6a2d381840b405900cf603041600ad0520232000ff07d03b81a80cf05f555070030416207003000bba003800f206a0348180053c40608284123c407f830415e023e203fc1fa0c1011f6b0e203040fc0788003f81840ae05001b8080032014e202000fe05b015008003f2e038813c07c02f01180463c05b02780f807602000f80472f17e418a0af055829c08a03a01b71007bac43880f903e0182e9030414209000f00700217e8ba20c105880b0051c406082bc1537e01820b101600a3801820b104e018005802800e6c030413a09904b6b108f015009e03b01b808003e00e8f00f807602000f807402c00e88013c09a030016808002200ee406783041760af05682125c06e02780dc06002f01500475785c01f008003881b809e04d01800a6e008003c81c40dc04f02480c358955025c06e032013c07c03701800bc0097003c81c40dc04f02680c005b2e037013c07c03001780a8023fe0ef06780c7fc1fa0f407603041778d8ba20ae05401c4063bc0cf05f02dc13e09a04502134019e0b0050027412208604275638185c01c808003881b809e04901800b6e8035019e0be050021003c01c88014006002d0100074022008f707382e01600a90527f83501820a004f826811d8409e03e01b80c003e01900880238a0f00700330120051027f8038019c0cc048014409dc507282f01700b005682a72418e0c505c02c015a0a9e106082dc13e09904765d0e283c00a204f008dd004f026006e017e0465d0e281680adc80cc06403141780b80590290109d60cd05e02c015a0a9045c780b604f01b808003e00bfa06082ec1640af05500ebc418a0c105b02b8152085e506282f01600ad0465f810007f03e81d809e03e01ddf810007f03b01c40d603e01dde010007f03c815406e019,0x15691551150814b2143f13f313aa135312fa12a11271123411f711b8114810f1109a10360fc30fad0f6e0f150ec90e990e5a0df70dbb0d480ce40c800c2a0bc60b460ae20a5509f1098d095e091508c9086608030776071006ac0663060d059e054704f1049a044403fb03af0370033102c1026b021401be0168011f00bb00570000) else (0x39019e0bb05802bc13e084e203fc1fa0f9e203fc1fa0f18003f41f20df06a02f01718d8ba20e406782f811c08401700b0051a80cf05f02ec14009f04270835818209d04a0232000f1072035019e0c506082a41090007e83841a80cf0648314141fa0f907083781b40cf066fc83901bc0d006783341600ad0548238117f20f107703901a00cd06082c39819a0c105682a413ba80cf05f028013e0990427f83e81ec0e406a033c17dfe0f907203841a80cf05f72033c1600af0568298117dc0e406082f815e0a904702139019e0c105f02bc1520848003841bc0d806b030413bfe0f907203781a80c105b80db5019e0be05b828013e0848003841a80cf0648304133c5067833417c0b705802be000f9070833c19a0a0e4067830417c0af0568212000ff07c835019e0bb057f101fa0f9078ff83e41c80de06a030415fc80cf05f02bc1540a604272033c17c0af055029813f0007f83901bc0c105782a411dc407e83e41c374038809d00f0042000f9078833c15a091e2027c13a091e106f035819e0c90628274132045f003901c00b405602a00480140060026af03901a80cc064011002800c004ba05b02ce000f1074035019e0c505802135019e0be050027c13408ee406b03501900c505e028013e09d04a7203781a00cf065031815e084d406782f814009f04e82135019e0c105f027c13a084e106f835019fe20e406783341760ad054f3039019a0c105d82b4153fe0f9072035019e0c105f74108083040fc0720387101fe0df06a02e014c09bf1077839019fd5c0e5fe0df06a033ffc1de0e4067f7839019e0afdf06a033c13fb40d606a7503981c9dac3880fd07d83e41b00c101055409601b0076030016804400b2801b80c0052026008801788033,0x13ee13981368133812e11261120b11c2115110ed1097100d0faa0f610f0b0eb50e5f0e090da60d500cf90c960c400be90b920b480af20a9b0a6b0a1509bf0969090508d50896084c081c07ac072f06bc069a063605e00563050004aa0454042503cf0379032302d7028002510239020a01db01ac017d015b013900d3006d00160000))) else (if page < 28 then (0x2aa05e40dc06801f00c005e0290130012aa0710220071030808003a011007001b880f10608247601820a004c825011a08aba00d8060828013c09401b805f041760b705800878a0fe07e03681820bb05b826bf01f00e406a03301900c505e02e01650007f03c81d00ae04f01f008003e0190076102480e006001900a004401df20f1073835418a0c1fd07a03c41b80c1056eb83141700a004c82171413a091046821b3c18a0b0050024411fb40c90608274132091d6065d0e284bc10007103701a007003001480938013c06002780bc01e004d4067830416e0a004f82135019e0c105d828013e084ba012e03901b80c804f01f00dc06002f0168048009ac02e00cc06402000f2071037013c06002de406a034019e0c50580280132091ff07083701a80d00608283901a80d006282c0140099048823bf81f20f407403981c20c105b7203501a00c5058028013a09104776b07203841bc0c105f02bc0fa07b01dda8048013c05e0120078013f81e80dc05802b813c08c03e01b805b2e871410a065ed463509702e80dc03e01b80c005e00ecba1c506a830413e060ed61c507f03f01f008003700ec06e01ae106f830413fabc23c0e006a015009e03e017807c034016f407203501980c806282f01700b2fd07d03d01e20e606283078a0cc0640270038005e2833019009c02a8073fc1f20e106c033c14009e04beb109b02d80b405902280f80700370197e83e41e20e406d833c19bfa0f9078839019e0cd05deb10e201f00e003faa804f00f803c009ac4ba455504800423a07301e00e0048014e284e807c03c01d80c805401afd07d03e41c20d6060c001fe0e406a033c1820b7dd85540e284780bc03e010007c03200ee204001c00c104f02701317401bc0d806082f816e01e00c5f907f02b80e206f0326b107f01c40de0648e01840b603b0168074023c407f83f419e0cd060f101820ad048dd204f0270120061010f703501a00cf05f028013e084e406f035019e0ca064031818a0af04882139019e0be05802bc10803a01b00b39019e0be05802bc15a084,0x1792171216921662160c15a6156a1506148913ff139d1354130b12c21286123d11f4115a110410ae10580fb10f240eb40e5e0dee0d8b0d1b0c9b0c420bc60b940b140ac80a480a19098c091c08c6087c083207cf074f06f906a30664062505e6059c053804ef0498041803c1035b030f02d00279022f01ff01b3015000c600560000) else (if page < 29 then (0x780330190061028813f8a0d504f01840be04fd601c5066032000bc507f83841aa0c1048ff83841aa0d0067831418397438a0cc06401975881fc0be054027ee030415a09d04a0247b81d60de06b034019e0c8047022f811b0c1c005f027807ffc1c80cf06082bc15a084c105f0280102031e283f81e00cc06401f80e1c507803801980c803801839418a0b805802a4111a80d0067830415209f048e783141820b004e82441100868c015408a038010006402dc08d5e16004001840b8050022808003f0007883b81ca0d0062e282f01740b005702b410b0007c83941ae0c5060c001fa0f1072033c19a0b08003fc1e20ec0680314161b60c1050027412808ccba1c50bf03941c008003f81e40dc03e9601bc0d603c01800b4049a80cf06082dc13e0910427283141780b0056824410dc80d4068833c18a0910427a03b81c80c506082f81780b805802bc12808e0427703781820b0057828013e084ff07203301820b0057827011c08d0427883841980c80628304123fa0f107283801a80cc06283041390007e83941c00d4066031417809ce806082a4148099048ea033c1820af04f8274109a00c506082c013e0910447203841a80d10678314109c507f83f41bc0c105df101820a00380078039c406082800e0060010004788179060eb103c81c40d4069d625d02aaee836818209d04c8223880c104e024005c02800e0043880fd06082b4153ac438810107803040c1c407f83f41b80cf060e362e8871018202e01476a3579740aab7443880c103800b80517ec3880c103800bb1b17441820b101700b31b17441820b105400b804b7401820b704a022003c0189401a006e030014804400fabcba05550e20304102071030da82aa82b813802e00e6af07c01c40d406903300a7880c1057827c13bfa0f907603a01920c1,0x14af1466141c13dd1393133d12fe12bf1276120611ba1164112810d1107a10310fdb0f780f210ea10e570e010db70d600d090cc00c400be90b930b3d0ae70a4309e00963090d089d082c07e3078d073706e10697064d05f605d30594056f052604c20485043903ef03a30371032502e6029a024101e80191012b00df008600490000) else (0x1820bb05902b413e08604200ebc41c80e1067830415e09fba00d4067830417c08400f00732e033c18a0c101d00b803c01ce283e81820bb05b826afc08003f81ac0bc04f01f00eee807141a80c105d827c13a08ebf00e8060824411002d012f6a39f83c00e1cfc2020f106081f80f9dac38a0ee06a03041780bb04e81f80f9dc0c506082ec15e0ad01d76a32e87140fe07b03301900ad4009e03701800a403e01900a00471b17441dc0c506082ec07402e01676b064830417007f03e01dc06fac0cba1c5088013c060029010006402200efd07c83141820bc05d82dc15a09901d7e836c1820bc05d82dc13a03acba1c50bf03f810006e02f00f806e005cba1c5070014409e011cb80f60608258074036a804c024011405801c009003401400600265c06f83501820bc04e80e806d8d8bf20c105d829812c036bf00c10530220058028cb813606082e81700b6057029811003e01c00b002dac438a0f9037819005fc406082c2e9030414209000e00600217804001e40d006102a80e2f008003c81cc0b0038ba457f060828404401e00e6af07f017c0a804f00feaf08f03800a804f01f00ec04001f00e803bf41cc0c105802b41540a4aa804500b8028013740aaa007d406782f814009f04d021357155038a11002780b4052020008f141f40be05e02ec16409acc06282b012008d04544008a030010004401c005b002000c205e02c013c040011c105e02e012208101fe3405b02b813c09c04c017809e03801000239019e0c105b82c015e084d6065d0e2833c17c0a004f8277e81820bc05d82dc13403ac681c406080b8051dac2f010106081e40d005801bf100fe07903581840bc0300168090019c08aaa0c1050808803c018ba40c1050824003c018008554011f6a2aa8240021c40bc046010007903080940400198003e41ec0e807282e3b5840418207e03e71027407f03580b4035c0c38817804001e40e407103500a404fd041fc0e003f01838a0f607382f81700b7059021e000fd07d035417809d,0x16e51682162c15c61560151614b2144c13f313c1137512f5129f123911ca115710f110640fe70f840f040eb80e6c0de30d7d0d240cd80c310be50bc20b690b120ac80a6f0a2309960940090108dc0886081307bc0773071c06b8066f05e2058c052604d00491042b03ad035402fb02e302b1024001f601b7016d00ed00ae004a0000)))) else (if page < 33 then (if page < 31 then (0x19e0c50580280122085d4067831c13e09d04d8213781a80c105b827c122084d6217e0b805801fc0f007002000a004501f00c005202094019408a03801800a401174038a0de06082f017601e00e6082ec16e0ad04f821810803aba00c1047014401a009de060827c13409604772832018a0c105802a41300900427141e00e006a8344121ac438a12c03301340760300168092f008003c81a00aa04501c7141fe0fd07283801a80c104e7f835018209f04e8238109ca0c505c02c01520a6d5c1c50660322aa87141fc0cc06401fb0415e08501fff033019007e028813c023dac1f40f1073031418207903ade00f207603881840b0029e2835410bf80e006a03301820bc050027412808ccba0cc06403140aa045c506082bc15a0aa042f141f00cc0640260072029c1057827c12208c0446082dc15e0a90520223b587141dc0d406082f817607e03e63406082ec15e0a404600b2e8027013004f01c00c00400160088030011dac1ce0c103e01840b2019d6207f037819009f4e03701780b204f025012408a00ea701b80bc04f025012408a00e004de023008003c81d80920450100067901a80cf066832c17c0b704200da000fd07a03981b80c505e7e837418209d04c8223f41c80e106a033c18a0c10500213f41c20d4068030417809dcb80fa07b030410803a01b6b032e87140e406a03301680adac40fa06102e815808bfe0f907203841a80c1057f5635781cf8802d0098046000f207603a01c40dc06802800e00612803c819c06e03001480923205d02a80f0070024de06a030417c09f04c8238109c507502dc15e0a70455d006a033c1820be0420078031d58e06170076037018208003881b80a00490187141c00cc06401800abc507003301900650307141fc0e006603200fc060d601c50728156000f907283801a80c80628304131fe0f1060827c122060f1077039419e0c50580246aa833815804e0166b10e203fc0f8060,0x160915c0156a15141460140913a3134012f412ab123b11f1117e112710c3106d10240ff20fa60f770f210ebb0e640e410dc40d780d2f0cd80c8f0c460bd30b7a0aed0a940a5509e4097309020892083b07f20782072c06d3066d062105cb05a6057604f904a2045803f503ab034502ab0261021701c0018e011d00d4007e003f0000) else (if page < 32 then (0x73f08083f818207e03e01e3880fd0708304141f20f707203781b60cf05f02ec16e09f04200ebe41e20e1067827c13bac4cba0f8078033019008003e81b80b004f02280e0060029ff07203781b20d4068033c1980c5050027012208e8003fc1c20d806803141410007e83e81e80e6056e5d0e2833019006a0335550e283c01aa070aaa1c507f03c01c807e0385e02c00f807002000f806402755438a0f004281c35707142000e106f034014009de284001fa0f9073835c1760b78003c41d80d0062830415fc507c02400f004f017803f1a07141ae0be05c02c815c0a8013d54088014009e045018009c04001d008803bf41f20f10760324183a009e04901c00c0052024010004401d55022004f02680c005a0200088012000f907a03c41d00e40660314132084ba011e04f02600ae04f01f008804000e8003f41e20cf06282b41238d8aa80ae04f013c01e004c6855409702b81580a803f813c07c00e0024b80fe04f01f00c005e029003fe03301900c503e015408b0007883901a00c1057827c109600ae04f01f00e004001f00c805001d748afe0f804c01e0031748aaa0f804e01e0039da8d605550e28396000f9072838418a099e283c01aa0ac03800b2000f907203841a80cf0628280109ba0d6062826e000e106a033c1920a004cf6b07e03e01020718003f41c20de0678264123c50780330190070032de010007f03c819406e029d6217004001c40c804f02680c005b74022009e04e024009e04d01800833c1920b7053026411c087e283c01aa07002601238a0fa07582f81780bb04d022f901a80cf06282c014009d048c001fe0e406a033c1820bbe1062830416c09e04c8217b51abc2e008003881b80a004902280c005bc507f83f41e00e4067830415e084ed60f406e030417607e03e5d206e030412008c00e0060021fa0e106a033c19a0c104cf6a3579748aaa09800c6b12e9155413801cba00c104d026405a011006f2033c1820af054827c1097401bc0d406082f813e08e04200730413a0990478213b5837c1a80c105c01f00f18a0c10500274134085,0x17b7175e1721168a1641158014dc1485143b13ef13b0135712f512b6125011ec1195113e10cb103e0ff50f790f060e880e080db10d580ccb0c670c110bad0b310ae50a990a5a0a1009c60955092608cf0890083907ef0798072506b2065c061205ae054b04f4049e041103a0034702e1028b023f020001a7015100de00a200490000) else (0x1c507803800e006a0330183fc19e0c505e02ec14009f04ec001c20de0678334140099dc06282f014009d042f142000fd07a03c41aa0a004e82501200848003f81f40f205802780f8076037d506282a4140099048f883901a80cf06282a41400910426af0b803c01c008003701a80cc06002280c32e04b81740b605702b015004f01f00c3c419e0a905002741239e0c505c028013e09a04c825811dc5078033019007f038017c09fe20ec074033c15e091d600cc064014409e011ee072030415e0ad04f82138a0e406082ec15e0ad04ff0835818a0bb04e824410dec0c105d82dc14c036bf40f106082c4058028e203fc1fa0e1056ef03501820bb050027c11c084dc06801f00c005e0290130038011c505682440430007e83e41b80d70648314179e80c105902b4152094d5e6342aa03c01c00cc064030417e0a804001fc0c806002a013c03e01d00d00135418a0b8050026412d74013c09c04c00872e87141fc0fc07803800c004f01f00c31a02d815c0a8037013c07c038018009003e008e2833c19a0a004c824411808acf06282c015a0a004e8246740ba03681ac07c03c01d80ca3004501b808003e019002f383601a00cf06482a411155038a11e08c02d80a804f01c00a404001f00e806c033820b705782a4123820bc05d82c815e0aa04d00eaaa833013804c00e555066027809801ee506282c0152099048f2831416e0b005782a73c15e0a9050026412355419809802600632e87141980c8002f141980c8048013c03e00fe806282e01600a9042dc00f207103701b00a0030ba40c1050813c05e022009003c009c406081c00c202100e6360e2030407e02c00c74107c03800f0060d6065d2aa071422004f0180080036017008d54037017808a03e01800bc04001f0070034013c4078830415fc409481540700240100064011ac42f008003c81c40d006102d00dc0537403880c100f0062e8155023009c04c00e0040016008802b5785c01fc0f004001f80d80500278114061abc2c00fe04001840b80500278114041c4030808403fac438817e0bc01fc0f2070030817807c029,0x17ed1796173316dc169316081598154f14df145213d21389131912b5126c122011ca1173111d10d41088104b0fe80f790f490ee50e9c0d9a0d510d120c920bf80b940b3e0ada0a830a2d0979093d08da089b085c081307ca07810742070306ac0663060c0599054f050304c40437039d036d03090289024a01ca013d00bd008d0000))) else (if page < 34 then (0x1c506f835017c0bc05d82e016fac42c008003081600a004f02280832e87141f00d504001c40c204f0180080033dc0d4068033c18a0be050027c1230007f03841aa0c506082836183f81e00e004f01c00be04fe406a033c18a0b0054828012397438a17e07f03f01e00e404001c00dc04f01f4780bc04f01f00bc04001f00d65d0e285c01f00d504001c40dc04f0187f83501820bb04f82441090007f83e41ca0c505beaf2e804781c00d404f02600a804f01f00dc05e020aaa1c504281300910007f83901a80cf05f02efab1c0c2e00e404001c40c805002780c005a029d6065d0e2833c1980b0054824411997438a16007803801000700278080033c507e03e01780b805902178a10007e83d01e00e406a82f0159c507802140e004c0247f839019e0b705802bc109c504c021409804800c65d0e285801e0080038018409e02000cf5638185c01c808003881b80a003001680a75783800be054027807f811abc0c205a02c8114033d00dda55409701b80c804f01f00ec06002f0027141e00e0037818009e02f8f018409e03e017808003e01ad6211e08e018408a03e01d808003e01d0074700da061026811407802000e8052000ff072035019e0bb04fe5d2e807141c006002780bc01f1c01e008003a019007802f8a0e505e02e016409c04c65d2e8071423c09c02f00f804001f00c803b1b17e425c0d406082f817606e01f00d806002f00765d0e283c01c007002f807f2e955038a12e07001b80c806001f00c005e02d00765d0e283800be04f00feaf2aa071423c118070021409e03e01c008003e019007002bb01800b404802000e80640178a0bb05b82b4152091cba5540e2847811404f01f008003e01d00500132e955038a11e042813c07c02000f8074009abcaa811e08c03f809e04501d80e004001f00c8028009974aa81c509701b807c03701800bc05a00ecba1c507801bc09e02fcb80cf06282c015e0ad01d00db2e87141e20d1067818358197438a0e106782dc15e0a004e826758197438a0f905b82a414009d04cec032018a0b705402801320940487141aa09e026012003dfe0fd070833c132091d6217004001e40e206e0278134061e20e4067833415e0ad050027813a0940424001f20c90628280132094048f5638197e8aa812e05602a00c804f01f00c005e00e0025c02d814009e04c8217901bc0dd067833418c0c5057821358197438a17e04001fc0fa07903701a809e03e01deb032e87142000e106f033c140099,0x1c2d1bc91b561ac91a591a02199c1939189f183b17bb1765171b1674163515de154414d1145113fa1389133f12e9129f121f1192114610ed10530ffc0f980f0b0e9a0e430ddd0d860d2f0ca20bfb0ba20afb0aaf09ee098d094408aa081d076906dc0690062a05de055e04eb047b043103e8037502eb028701d3018a011a00730000) else (if page < 35 then (0x1c506f033c1760b7056827c134084ee07203041760b00578238109ac4cba554066032010808003c81840bc05402780f806e02000f80135783f81c009c02f815009e01cff07203501a00cf064831416c09e04c024411c089eac7032fd155025c0ac054019009e03e01800bc0099e0c505802b413e09d048eb132e85801980c804001e40c205e02a013c04001fed46af32e974038a0f80700278130080028013c07c02000feb135785f02f011e070035010007d03c815009e03e01e00e004001f0074001c80e106a033c18a09d0488213a01c5caa812e02780f805e02d0148013b51abccba6362e8071423c0fe057027813005402780f8040004d5e17e07002000fe07903201800bc04f01f00df579974ba05550e285801c009e04001e409e04c0106b032e871419e0b0056824411004cd6065d0e28580100079030817809e04c0106342aa04d825c12808f033c16c0ae054013c08a03e01c00c004001f0024b809e03e01800bc047abc38a0fe04f01bc09e02f00f65d2aa071423c08502780f804001f00ee5d0e284b02500e403c80f007003001680a403a005cba1c507f01e40ee05a01bd5409701b809e03e01780b4052004d5e0fe037819009e02faa811e02f013c07c037010007c014004cba57e0e2816806e01f00b802aaa071417c0bb05b82b410801f00e806c00997438a0fe02f813c03f974ba01c508f027010a04f01f008003f740aaa073d6217809603e010007903881900c205a02a00ec07003701800b75884701c005602a00ec03a019d6217809602000f207603881900b003b01c00dc06002ddb46af07f83e81c80d406782f816e05602a4e80d605b01f00f007602f00d58010007103081600ae04f00ee362aa04b815c09e037013c07c03b01800bc00c004e283e81c00de06d835019e0cc05f02ec16409c045f2831415e0a904c82470416c0ae054824410bd58e0655409701b80c803e01800bc05201f00270232e955038a16107003500dc054028013c07c02f010007c01dc505f02f01760b7055026b2e87142e00e004001c40c004f01800a7fc1c80cf05d82c015e084ff07203501a00cf06683181760b7047021006db0c1fc0e002f813c03fc508f03801aa0b804c822009e03e010007c01dba0cd06282c01400910476af0b803f81980c804001f80e204f02280c005bca0c505b82bc152091cba5d00e285801f00e004f0260100061028013c041c80d4067831415e0ad0500247ab1c0ccba170066032010007d038819009e030b802000fa071037013c09a030e406a033c18a0af0548280123dac2e00fc07c01c409e02d014e282f01740a004f027410bac4ba011e04f02600a804f01f00ec04000ee806ed31a04b815c06e032013c07c03b0180048009ac0cba1c50b803f01f008003881b809e030ed66b032e87142e00fc07c02000e206e02780c3fc1fa0e4070835019e0be,0x207d200c1fa91ece1e681dc41d1d1cc71c201b5f1a771a06198618b8181e177717041677158f154514df145f13b8135f12ec12a0122011ba112d10e11061103c0f6e0f080e540dc70d630cff0c580bb30b6a0b210a8709b9096208e2088c07f507a9071106bb062105d8053104ce043403d0036d030702b10224017d00f000560000) else (0x358197438a17e0b0038010007f03c813c07c03b010007758197438a16004001e40e206102f013c04001dd6065d0e283c41c20de0608267b583e41e20e406a030413e07ee7c1c5097013c07c03b01800bc01dbc0d406082bc13e0990427141aa0b80540280132090e284001fa0e507002f01390007883501a00cf06282bc152084ed665d0e283f80fa04f01f00f0076037010007c03a00ee106082f813e0990470213589748aaa09800c7141e00e0028813c023ac4cba1c50b003f01c0080027808003a011d6065d0e2833c17c0b005782b7811ac0cba1c50b0038010004f0100074023c08d5e11e02a013c07c03b010007c03a00ed6216007e0380100050027811404001dd5e5d02aa85801fc0fc070013c03a011ba05550e283c00a204f008e7831416e0af05682a4133ac425c066032013c07c03b01800bc023dac2f00f1077033c19a0ad05482000fa05801c55409d03c41c80cf06682e815a0a904200f807803b01b80740099e0c505b82c015e0a904feaf0b803e0100078038819009e04d01800a6aa04400a004f02280c005202000e8047b51abcba455504f007bf41c20d40678324182099ed46af32e87142e008003881b80a004c01800b6000ff07c833c18a0be05b82665c07102780f806002f013003b8a10007f83f41dc0de05f02df58197438a10007f83f419e0beed455507801c357997438a17e072038010007f03c81900c005402780f8077c08d6065d0e2858010006102f014004001d008fe83841a00c104f8267b583c41c80d4060827c0fc07ce283801aa0600260122aa82601200180084b00e206b01d80c005a00cba0555002dd02aa802e3e04f02680a803a01a007002f5817442580cc05602a007803001576b0bc03f81f008003a01a006f8d8ba212e05702b015004f01f00ec06e030cb80ba05b02b81580a802780f807003000b65d0e284001f20f406a82dc0fd9741980c8030814409fa00ce04f01f00e006002f014809001d980c805701840a204f01765d0e283c41aa0b805481f80f1974aa81c509701b809e03e01800bc05a02900776a3579974aa81c50a703800c804f017807c036017e046ed32e87142c00e0040013c040019d5e0fe07002b80be05402780bb5785f81c80e004001fc0fa064030015009e03ef107683501900c50568213589974aa81c508f03501980c802f00f804001f00e803bb51abccba1c5097013c07c03001780b405202200fc001e20d4068033c18a0b005482135897e825c0ac05402780c804f01f00c005e004,0x1c8e1bda1b401ada1a741a0119ab195418fd188c17d81782174316f9166c1606157914ec146c13ec1393133d12bd1223115510ff10720ff20fa60f500eb60e520dee0d8a0d240cf20c310b970b4e0ae80a9e0a5f0a0809e309be095a08e7088107f40767070106b5063905e3057d04e3043c03bc035602bc026601b2010b009a0000))))) else (if page < 42 then (if page < 39 then (if page < 37 then (0x554097047819e05102780f806002f010007c00900078835019e0c506082b4109a80cf05f027c13a0990427141ca0e0030013009197438a11e070013c07c02f010007c035c08cba1c50b0038010004f0100067c41d80e406a033c1920c505682a4109fa0d4067832413e09d04c8213811ac0cba1c50b002000f206102780835885e02500b704001e40d403701800a7c41ca0c806283041520980480212000ff07e839418a0bbe284001fa0e507002ec13997438a12c09403800de06001e00e006002d01480935885801fe0e005d82000e204f022808003bac42c010107f8380100050027811404001ded465d0e285c01f80f8078020009e030cba1c506a814409e011d6065d0e285f02f011c08c02000fa07901e008003a019cba1c50b803fc1aa0bb04001c409e030aa8110028013c08a0300100074032011aa8110028013c08a0300100074022006fd07c839019e0bb05b82bc10803ae046b032e87141fc0e0040013c07c037010007c03a00eed46b032e87141fc0e0040013c07c037010007c03a00ed6065d0e285e00fa079030817809e02d01480831b17e425c0d406082ec0dc03e01800bc05201f0076b132e87142fc0d504001fc0fa06e02780fa000fd07c83c41d00e40678314132084cba554088033019004f018008003a0110076b132e974038a0e504001840bc04f018008003a011cba5540e2844010a04f018008003a011ba00e106a0304176084027804401fac42f80fc07c02000f405602280f003b9e0c505f02dc1600af054d5408f01fc09e03e01b808003e01d0088013c41c80d406783141760ad0548264109ac4ba011e08802780c204f02280f806002000e80472e871410a04c02478839019e0c105d82bc109ac038a0d5026012358071410a04c0246b00e282140a204f008f703841820b0057827c10997438a0d502601232e955038a12e072813c07c03b01800bfa01c08d5e17e04001fc0dc06402a013c07c03bff07c83841820b701b4001e40e206e02781240700300100064028011e2835412004c02400438a0ff07e83b81c20de05f02dfe41e20e106782bc15a011aaa1c5072813009155438a0d5026012381197438a11c08c01e407803b01c008003a01900880239f15579f169fa09abc1e00708003e41e20cf06282c0153ac0cba1c507883b819e0be050027f811abc38816008e046010006102d008003a019008eb132e955038a0e406a821010007f02f015009e03e01b808003fc507c03801700a004c8217811ac0cba1c50b003f81c0080027808003e01d,0x1ccb1c311bcd1b771b2d1aad1a3a19bd195a18da185a17ea17a0174916a216151588150814bc14081388130812881218116410b010160f6f0ee20e640dd70d300cb00c3d0bbd0b670ada0a5d09b60977092108e208a30857080107c2074206a8065f05c8057e051a04c4048504460392037a0362033002d9026601bf00f1009a0000) else (if page < 38 then (0xe2038014209e04e02633c1820bb05782b4153c407e83e41ee0c104ef101fa0f9074030413bfa0f907783901920c1f9078835418a0c1054f1023c01f00e804400f1c030813405a01d00cde00fe079030815406fe80c105902b41520948003041780b004c8246000c105e02a41400919401c409202d01480670417c0b80578274123820be05d82a4132091c105f02ec1520a0048c001820be05e02e012320030008403c0180087e83e41aa0c5060e082dc15e09f04ce082dc15e0a904ff101fe0fd07283870416e0af054823b880ff060827c13bfa0f90738360183ac438808103c8187880fd06082bc15bdac3880810388187141820b10578296aa827012001c0084001820ad04c82470415a0a90530223fc1c20c10578246000c105482741230006082f815a0a9c105f02b4132091c105f02a413a09180030415a0a905070830417c0ad054f1018209f04cf16358197438b8a0ac0540296e809e03b01b807c03a0198003fc1f40ee06a033c16f00078830413e099048c001c20c105f02bc1231c030813403a01a008c001c20cf0668304133d58e066af072038016c08003f81900ae04f01f00e006e03200b65d2aa071422008502780c0052020008f141c80de06a034019e0bb05b82bc13a084ed46af0bf02000fe06402a013c07c03bc680e106a033c16e0af04f82740398a0b705802bc152085e283901bc0d4068033c17c0bb05b82bc13a08401d00db2e95f838a11e030813c07c03b01b808003e011cbc63507703141820af05680eb8a0e003001680ac005ff06a030415e09f04e8212e8030411e08400e0063c41c80c105f02bc15a08e04265d0e281900a804c024008801400600278833c18a0bb05782a413e045ee074039c1bc0d006783241780b005682a411c084,0x142c13e21399134f130512bc1273122911df1195114c110210b8106e10250fdc0f930f490eff0ec30e870e4b0e0e0dd20d950d590d1a0cdd0c9e0c620c230be60baa0b6e0b310af40ab80a7c0a3f0a0309d309a10972091c08c5087b083107e7079d06cf064f05c4054404d1048803d6033c02d6028c023601ea0187010700a40000) else (0x39c1c80cf05782b415208bff07e83b81c80e1060827f76840418207c03c01c80e10007f83f41f20e1067832630037010007c0320140047101fa0c1056828013e09de203f41f20f706082f015bc506b82f81700b7059029afc07f03d01e40c203700fff83ac1c80d706782ec16fc50780380120070028813f141700b60500278132085fe07e83e41920c104f82678a0f907382f816e0b20534700b804d01d8074032011bf01fc0f206e03080dc03f1e03f813c07601f00e8047141780ba050027813a085cbe1c508003f41e20cf0587f83e41c80de06a030416f3605b01fc0f203b01b809b341820ba04e826412208a8003e41ec0c906282c0153d00e606082d815c0ad054fc839418a0b605802b8153c403f816c05402000f8067841820af04f8274109e20c105b82bc152088e106082ec15e09f04270830415e09f04c8213fc1e20e5062830415f2c038813405a02900ee783241820b705802bfc419e0b705782b413fa00c1056826412208eff07e83c419e0b704ff141fc0f0037813c05f55438a0e006603200c1fe0cf05782a814c09fe1068833c0980480086af070017c0a804f00fe7832416e0af04c821fc419e0a90500274123e00cc064014409e011fd07c83941c20c5060f583141820ad0548217f41f20ea06c0314183920c1056827412208ec105b828013e0990475d006082dc11c01e00c7141a20cf04881c00c1f20e507083141820999600ec05a029008802ff41f20f10708304177ce0c105782a4148088bf41c406080b0050010d5c0cf06082f815e0a9d0064830415a09d048e360e2030405c02c0144a00f207101800a40471c01d807c03a011002f003381980710288047c016c090028813c06d9e0cd05802a4140091,0x13be1368131212b91262120b11b4115d110610af105910020fac0f560eff0ea80e510dfa0da40d4b0cf50c9e0c480bf10b9b0b450aee0aa50a5c0a1309ca0981093708ee08a5085c081307c9077d073406eb069f0656060d05c4057b053204e904a00457040b03c10378032e02e5029c0250020401bb016f012500db009200490000))) else (if page < 40 then (0x1ce0c606282a412c091047021ee803fc1a80cf060827410801e8003fc1c80de06a033c18e0be9701b80ce04f01f00bc052011fa071027812405e0290130022e007903881b80d804f02680c3400e005a02a014809803a011ff07e83e41dc0de06b8314153b40d4067827c13a0990430213f81f40f407902c013c07c0378003e41e80c90628280132094e283541780ac05002741200848003881a009a03c01680a4023de0e406082d815c0ad05582a7f81e40e203e01b80bc05200eba00fd060827411808800c7f83c41c80de06a030417760040018409e04d00f80778a0fd06782bc15a0a904ceb032e84001c20cf04f82665007903880dc05e0290127f83e41dc0e4070830413fca0c505c02d81600ae054eb032e83c41820af054827efc07f03c81840b603b01bff83841a80d00668304133a80cf05d82bc14009f04cc001fa0f10678314152091ff07e83901c20d406082bee007903881ac09e04d0187142000ff07703781760b7f106782b4140099048823bfc19e0af050027c108031e406782f815e0a904882135418a0c105d027813a091fd067827c13a09904302125007102480e005a029008e803341820af04c82441097f03f819c0b0057027805bb01820bb05802bc15a08eba01c506082ec11c01e00e7141bc0c105e02ec13e09dee072030415e0a904f82131a03b01820bb056829005d0007e83841bc0cf06682678a0fe070033019009e02ffe83c419e0cd04e82301179e0c105782a013e0910427c83c41a80cf0628304153c506a03041760b704e8267fc1a80c104f826411c084fd07c83bc1c80cd0628306740ba03f81ac07602f00d7203041760b005782b411d00070835019e0c90500277c41c20de06a032418209dc505802b814009e0488216e907101820af04f80700210007f03e41aa0c505b02a75418a0bc05c0274132091e283f01f00bc05c02c810b2c038813407802d0120046c007d030813c09201f00cc7007802d00e8068032011,0x166d160a15a4154014dc147a141613b4135112ee128c122811c4116110fe109c10430fed0f960f3f0ee60e8f0e390de30d8a0d330cdd0c870c300bda0b830b2c0ad60a800a2a09d4097e092708d1087a082407cb0774071e06c5066e061705c1056b051504be0468041203bb0365030e02b80262020901b2015c010500ae00570000) else (if page < 41 then (0x4001c40d804f01f00c005e026008f5638185c00fe07903881b00a0030e281f40dc06b01d80dc06002f00771410007f03e81b80bc03b01b806aaa05200d0058027812402200a0026802c0140060029010006402200efa071030817809e04d01800bc0417809e04d01f00ec06001f00e8047c41d80e8072035019e0c5058021358197438a06e01d80dc05e02d014eae0e281fc0fa07902780ec06e019e282000f2074038819c076037017cf024811405a02901000740320118003e81c409e03e01d80bc05a011f1072033c18a0bb05782b4153ac0cba1c507883841bc0c104ed540880184092030016807c023fe0fd07003501820bb04e00eb8a0ff06a03041760b704f80da000f9070833c18a09f04c813f2418a0b805802a414c09904b4001f20e50700314182098022eb032e83c419e0af05682a413397438a12803500e0060029002dd02aa87102580300168074023fe0e7072035019e0c705d82deaa071023c07f030807c0220048003841a00cf062827413204fe205e00fe079030808003e019cbe1c50b802000fa07103200c358197438a0cf0580244118088cba5d00e2807c03a01b00c805f2e974038a09c00f806c032017e1067832418a0b704e826408ba00c506082b415009d04c0246e807141bc0c105e02ec13a01ecbc5f906082f815e09f01d00db8a0ff07e83801820bb04f0272000fe07602780c005e02600fe362fc835c1820be05d829806dac0cbc5d1060823807402e0167141980c805d02d813c07f01ff1427407f02d80f007603700fe783301900c506082a4132091e406f835018a0c104e8264109c404001fc0c205700e8064023c506603201820bb05b8274133fe0d406082f813e09d04702138a0d406082ec16e0a004e826758197438a100070833c182099e204a006002d0148074032011ff07e83e41dc0eb06b835019f7401fe0fd07703901a80c100f7e83c41dc0e40648314182091e4067832c1820be05802bc109fe0e7072036c1a80cf05d82df041740b705802bc15808e043ee83641a80cf05f028013e091e284001fa0f106a033c1920b0e282f01700a004e8264122085fa079038816009e03801680a78808003f81840ae05000f8067b81c80c105782a413e08e04272035019e0c505802b4140091,0x19bf194f18dc186b17fa1787171816a9163a15ca155714e4147314041394133112cb12651202119e113a10d71073100d0fa70f410ede0e780e140db00d4a0ce40c7e0c180bb50b520aec0a860a2209bf095908f3088f082b07c807650701069d063a05d60570050c04a9044303e0037d031a02b7025401f0018c012a00c600630000) else (0xcba1c50b8021410007903881b809e030e046af0b002000c2050027808003a019b003f41f20c506082000c205e0280082000ff07203841a80cf062828013a084e0465d0e28580100061028013c040019aa811e042018409e03e01d807c032004e406a033c1980c5050024411808a0424001c80e106a033c18a09d04c821009f7402c2050027811406002d0100074023dacd6065d0e284001f20ef06081f00f174038809e04c00b4052022010004400bc0c2fc08003f81b80c805e01f00ec06f0007883901c20d4062830415e0ad0425b01e40dc06701f00dc064030017803ad809e03b01c00dc04c02000f807402d55023805b02280f004001d00c804400d55010006102a814007803700e8064023ac425c06e032013c07c02f01680a403fac42fc0d404001fc0fa06402a013c07dac0cba1c503e81e40c205e0280074033c40bc04f01f00dc05202000f8064023c40d005002780dc05201f00c804401db809e03e01d80c005e02d0100074017e20d406783241780b005682a413fc506b82f816e0b205702a0132086d6217e04001fc0fa06402a013c07dc507f834019e0cd05d82dc13208efd07883b81c80d4062830415a084cba1c509b016807c03801b808c03fac0cba1c5070833c19009d04c821a000e206e027813406002d01200775885c0100071037014008a02d014d5409400dc0600290120044014004cba5d00e2816803e01900b80280099e0cc06283041700a904c824411dac0cba1c5070833c1980b704e82675884b81e006401d80dc06002f00776b0e283fc1a80c105d82dc0fc07ce4067832c1740b005782b0152084d6065d0e2838419e09f04e82641097809402000f204902280f4060029e4066032018a0c104c824410e084e283e81ec0e706082f01760b704276b0e283501820be05d82700fc07ce283041760b7057827c10a03a01b76b07f83b81c80de06a030417c07cd805002680f005a029010004401dc506782f81600af05302100fc070c205002680f006001d00a0044011fe0fd07083501980c506082f013bfa0e106f03501980c506082f013b55038812808c00c005202000c802b5018a0c105e02b413a0990488212000ff078835019e0c505802b4109ac40fa079030815009e0490148083e41e20e407083781a80c50500212000f107703b01a80c50580244109a00a003801680a404001d0088023c41c80e106a03141820af0548212000f2061028013407801d00c8033f81f40c205002780ec05e02000ef883901a80c5060827412208e04271030813407603001480740320118003c81840aa05001d808003e01d,0x1d801d001c801c021b841b041a841a0719891909188918091789170b168e16111591151114911411139113151299121d11ad113c10c910580fe80f750f020e920e1f0dac0d390cc90c560be30b700b000a8d0a1c09ac093b08c8085707e4077507040695062505b5054204d2046103ee037e030d029e022e01be014f00df00700000)))) else (if page < 45 then (if page < 43 then (0x1c08d6065d2e8155038a09e04c01b809e03e01800bc040011ff07e838419e0c504f827409f2e038813c06e03001780a8023c407e833415a09dd6211e02a013c07c03b010007c03200e8003fc1dc0e406f03501820b7fd07883901c20d4062830413bda8d5e5d008f027813005402780f804001100276a32e98d8ba01c507f02b813c09802780f8060020008f5639684001fe0fd07c83c41c80e006b835019e0c806282b810d0007f83901a80cf05d82be000ff07e83e41e20e406a031413a084d6065d2e807142200e006f035015209f04e823810804f01800b40400110074001fc0fd06a831417409de041c5070017c09e01ffd07883901a80cf06282ec16e09f04200e806df20f107703841a80cf06282c0109fa0f107203841a80cf06282c0109ac0cba1c5070833c16e0af04e82671a15f826c12e09402d815c0a804201b809e04501f00e0061d58e0655403701900bc03e01800bc05201f00d0058009ac4cbc5d106082fc15007f03e81c40dc06402f01500a1fa0e406f03501a00cf06482bc1580a004e8264120084eac7032aa04b822006e032011407c02f016808002200efd07703901bc0d4068033c1760b704f8210074036eac7030b803301900ac04001f40e206e028013c06197438a17e07e03e01a80cc06402000fe06e02780fb5784b80e406e032013c07c02f01680a404401f00263409b04b82500b605702a00dc04501f00e0060029e060e404001fc0e407103201780a004f01f00bc023c08d5e55408f015009e03e010007c03200e0027403811abc2fc0f004001fc0c805402780f807774013004f01f80dc06002d014808003a01100755409b04b82500b6037011407c03701800bc053abc2c00fe07c03c0100070030814009a04501055409701c80dc06402780f806e03001780b400955010007d03c81c40dc04f02681140520110046b10e285801fa0f906082000c20500278083ab1c0caa812e032013c07c03b01800bc009d58e0617007201f40f2071035019809e030cba1c50bf033019008003f81f40dc04f01f70232e955038a14e037014009e01f00d805f1b174416c0ae05402000fe07903a01c40499742e00cc06402000f2071037013c08a030d621c40bc03c01c008003f81e40a002000ee5d0b8033019008003c81c40dc06402780c32f858018a07f03e81840a8050027811404197c2c00c504001fc0c20500278114040019cbe1c504001e40e806803081780920380106ae0e282d80dc04c01f00c005e029012003b811abc38807f03c81840b00560100064011a80cf06382d814009f04e826011c084d6217e07202000fe06402a013c07c0378003fc1c80d406782e816c0b0057827ef812c04001f40f204d02280c005a029d621c509703e40c803e01780b405200ee061780b801e40e206102480e006e030be04b010007d03a013408a03001680a75885f81a808003f81e40c805402780fb8a0f9072033c17c0bb05b82bc14c084d6065d08003f41f20e106f033c16e0a9d625540e284b80dc03e01780b405200ed6217e06a02000fe079032015005e01fd6065d0e285c0100079038813c05e02d,0x23552294223121cd2190211020ac20491faf1efb1e2d1dd61d581c631c0c1bc01b291ab91a4919d61915186117ad16fc164815a414fd145613af1308126111c7112d10930ff90f5f0ec50e2b0d9e0d110c840bf70b6a0add0a5009c3093608a9081c078f0702067505f8057804fa047c03fc037c02fe027e02000180010000800000) else (if page < 44 then (0x10006082f01700b00506082f81780b80580282000fd070834019e099048f0235787102fc11e04001fc0a802000feb12aa07102520f803e01c006002d014808003a011bf021010007f03e81e40dc05e01f65d0e285f81f808404001fc0f206e032017807d5500c204901b80c005a02000f806402355038817f038818406002d01000740230006102a814007802000e8064019ac4ba05540e2027013008003f81840a002000e8047b51abc2000fd06682ec13a07203881b405b55038817e09604780fe07903080c005a01f008d540e205fc2f008003c818406002d00c804758858010007f0308134040019008f0235787102f008003f81e40c20290130080032011d5e1c40bf05e01c80e004001fc0f207103201835787102fc17807002000fe07903881900c0059e061c40bc03f81f008003f81e40e407102800c0053ac43880fe07c02000e206102800c005a020d621c407f03e010007103401840a805001800835887101e00e004001fc0f2061028008003bc08d5e5d02aa07102380e004001e40d006101f00c005a029010007c03babcba01c404001fc0f207103080c005a02000f807402355038812c08e00c005a02000e803c00dc08d5e1c40bc0470100079030808003e01d0064001e40e206502800f006002d00670235787102fc08003f81b80c2054d5e1c40bc02000fe07903881840600290100074023ac4388178094038010007f03c81c0060029010007c03bac438817807c038010007f010007c03a00caa811802c00dc040019006802800dac438817807c02000fe06603080c005a02000e80335887102f00e003f81e40ac01d00cd5400e804401a006e201fc0f206102d808003a00cba01c408f80c005a0290130074023d00dda17e04001fc0e206402f014007c030017803bf41aa0cd06482672e87142e00f807282000e204f0184001fe0fa06a033c17c0af94046016e07701b80c005202000c8046000fd07c83681ae0c104e82678a0ff06a030417c0bb05b82bc13a08401d6b10b802000f2071028013c08a030016f033581abccba1c50bc05c01c008003c81c40a004f01c00c0033c08d5e16004001f40f2061028011404001fd6065d0e285c010007903881ac09e030cba1c50b803e01aa080038819009e030e0465d2aa07142fe06e02f014009e03e010007c01dfa0e106f035019e0c506082f013bae0cf06382f81700b7059029c06dd58e0617004001c40d005002781140617e038a0fd06782bc05802800c5c01fa0f907a03901c20bb04001fc0e204f01800479f9abc2fc0fe07802000e006402a013c07c03bed465d0e285c0100071032014009e030016f023581974aa81c504001840a004f0180080032011d6055507003380c004ed105a707003200c0048eac7032aa04b025007103300f007603801800b4052024ba455507002700c001ced45d22aa8270039ac0cba5540e2844009e030010006402200e,0x20ed20a3205a20031f831edc1e6b1dd11d511cd11c611bba1b2d1a931a06199318ec185217b81711168415ea155d147513c1134112a7123711c4111d10690fdc0f690ec20e4f0e100dac0d390c920c560be30b8c0b0e0aaa0a1f099f08d1084407c40744069d062d05bd053d04d704320398030b0264021801cc011800cc008d0000) else (0xd621c409402000fe07903801900c20300148080032011d6216007c02000c205c027808003a011e201d005a02900e8064023c4094817006002d012008003a00cd625540e203e00f807001680a404001d00c8046aa071025812803400e006002d014809003a004aa81c408f81d8070030016808003e01d008f5638187102000fd07883900fe02d012008003e01d002d540e204b025002d01480440095500a004f01d80dc06002d0148080022004ed60fe07c02040c3dc0d7068033c1940b8050026412808ecbe1c505b01f40f203e01d80dc06002f0075e010007f03c81d00ce038014eb132f87142f80f804001fc0fa05600eeb10be05e029c0d404001fc0fa07903701780ae054028013c09200ee284001c80e106f03501400990427141fe0e106a8280021820bc05b82c014009ffd070830417c099fd078830417c0b80587140a200fe281bc0a3da8dda10106082f016e0b003f01e00e0011ff07c830417c0bc0587e83841820be05c027ebf95543881000708260038018f106082ec1700a004fc001e20c105e02a41410007883041700ad0507e83841820b80580282000c105e02e015e0a080030417c0bc05782a70417c0b805782b41417481820b8058028413e0150087e83841820be05c0282000ff06082f016e0b0ff07e83041700a004fc001820b004e8267fc1fa0c105b8282000ff06082f016e0a08003841820be05c0277fc1e20c105e02dc161f20f106082f81780aff9070830417c0bb04efc83841820be05e027f0417c0b8058027c13bfe0fd06082dc161620a904f00b803c013e006682f817009c03000bc03fe20c105f02f01700a0e2833b8a04e80030417c0bc05b8282000c105d827c13300070830417c0bc05c027f841820be05c02bc15b00070830417c0bb04cf083041760af054c001820bb05782a6000c105f02c0141c20c105f02f01700b080030417c0bc05c02c2000c105f02f01700a0,0x15e0152c14ac145513e4134a12b01223116f1109107c103d0fc00f330ecf0e4f0d740d030cb90c700c340beb0bc80ba50b180acf0a860a2009d7098d094308fa08b00866081d07b7076e072406db069e0662061805ce0585053c04f304aa0461042503dc03790330031a030402ba027d022601dd01930157011a00dd0094004a0000))) else (if page < 47 then (if page < 46 then (0xba05540e202600fe06101800b405202000f8046e8155038809c01800b405202000c8046aa071025205e02780a404001f00cf02357955038806101800b405202000e80678812904001e40d00580100067c818409e04d01d80b404001f00ef4037687100f206102680c005a029010007c03babc1c00b703c81c409a03e01b80c005a029010007c03a01ae065540e204a010007903901c407c03001680a4035c409682000f207101480900420198003f81e40e806e034013c07c03700ff100f206701f00c005202400b5540e201b00a004f01800b4052020008d540e205c406002d0148044009c403c81a00ce03e01800a4048016e206102680b405202000e806b8810007f839015e08eed60fe07e03e00f204f01e00ec06e032012008403b5502500b7034014009a03701800a4040019008802388184092030014809803a019d5e55407003501920a004c82100c005401b807c02e004aa81c402800c005202000e806402200a004001aaa071023c05e028013c060029010007c023abcaa81c4070014009e030014808003e01d008d540880140060029010007402200ee283841a80cf064827c138098048e5f0e285f810007f01d80bfe41dc0e406f033c19a0c505e02c015a0a904702135882dc10007f03881b80c805002480ec06e0300148047588710100079038818409e02000e80672e955038a13607f02d80f203e01d80dc03a01b002756381955010007f03c81c80e204d01d80c004001d00c80472f87141c80e104f82440633a05d01e807c03b0178074017c20c905b02c015c0ad054827c133c20cf062827c122085e283fc1f20e40708350140084ba41c508003e41c80e106a0278132090010c001fa0f4070833415b74838a0ad04f0270130021d621c40780206aa04a00d004501800bc05201700500138a10007f83841b0099048df010007d03a01c409a01dd6265f0b8031410007903881b809e04501870835019e0be04f82641097402000f907083781a009e04e0086000f207103701b00d005502280e0061ac438816007c02000c205000f80775883e00c205a02ceb10e205e02c20e004001e40e20300168080033c403f81e40e206b016806b5887102520f803f81c406002d00feb10e205f82f012c07f03e01e006001800b404001ed621c40b804b4100079038818405a029008eb10e204b41fc0f807081f00e202000ceb10e204b41fc0f807203840e2020d6265f0e205c025a0fd07a033410007f03c01c40c806101800b4052024d121c40b803e419808003881b80c2030016c001fc0ec07103701ac0d003e01d80c005b0007e83c01c80e106a83301780acaa81c408880c005202000c802aaa04400c204f01800a404001d008f1023008003c81840600290100064022008,0x1f341e9a1e1a1da71d1a1cb61c471bad1aec1a4519d4195718f31873180d179c173a16f0164915a21540148c13f2136512cb125811e7118e10ea10360fb60f0f0e4e0df50d910d210cd80c740be70b9d0b440b120a920a3b09e409570901088e0811079e075f06c5066e05fb055404c7044703d402ec025f01d5016400fe008b0000) else (0x6b10e203c00f006000f6b10b002000fe061028012404001daaa1c403f01e00215543880e003000780317e838802800f0060021c407803840f007000c6b034387101fe061028804788078030008403a018008f102000fa05682000f2071033f101f97e816209803800b8058018aaa0f804e01e00395541e00980380062fc0710058010e046af2aa071010007f030814004001d00c80471a02c405c010e041c403c81c40c202e016808003a019008f100f207101680a404001d00c80478806c01680a403a019008f101f007803080b804001d00c80431b071005c02c0087101f009803c00b8030010e2026012002e01400600216209801700b0030010d621c4078027c0c1e00e005881c00c002e00871014009f04880b805001ce202601220780170063880af04f80b0038010aa81c409604a01c80cf05782a805a029008dd00e204a405a029010007c03a011aa81c403580b405202000f8074023740aa81c407081c004001f008d540e204b40d0029012008003e011bf01c4078038013c079038018005c02d0148080038011bf05540e2027813005001680a40400118003881b00c204901c00c005a029008dd00e200b4052026010007c03a01100476a35797e0aa81c4054028413c09003c818405a02900f8047811abcaa81c403080b4054024010007c03a011e203e013c07803800b803d6209e04881c005c01ee2027813802e01400780396209e01700a003c010bf05540e2047c1580a800880139f87101f007803800b8021c403800b8050010b104e026005c02800e0063880f007080b8050021008e360e200b8050010e046af0e201e40e206102d00a7801620ac038018005c02cd5e5550e202b00e002e01676a35795543880280085d20e202781200700308087035784781c005402780ec05e02000f80778810007e83e41d60e004f82738810007f83901bc0af8003081780b005001f008003e01a00b76b07f03e0102071ba01c408e81c409a030016808003a0118003fc1f20e406a033c17dd58e065540b881c407803b01b80c005a029,0x176b171f16ac166d162115d5158b153214db14771461140813c9138a135812be128c11ff118e113710c6108710300fd90f900f510efb0ea40e5a0e100d830d100c9d0c370bc40b100a900a13099308d2083807e10798074106f80692063905fc05a6054f051004aa045403fb03af0356034e02ce026a022001a3016400e4008d0000)) else (if page < 48 then (0x38806802c00a404802000f806401197c3880fe07003200e2068030816005202000f8067880f90780278139c403c81c40c2029010006757955038812d07003500f204f014808003e019e202740c001800871013809103000735887101c2079038807c03a019e202a013802800e00438809c04881e40e2061014807c039ac43880f803c81c40c202900f80778807903881ac0c205e014807c03bc408083e00f207103080a403e01d0086af0e203f81f007f03c81c40c202900f807757955038810107001e40e206001f00b405201ae202b40c001800871005fc407c82a413bac0b4e1c408003fc15c0a904e8132aa83e01500780147101f20eb04ef1013a099e2038413b74838809c0380180038010aaa1c404e018003c01ce203c013807003000700315541580a104e00b003c01caaa0a804e00a0039c40b004001fe07903881840b0050e04687067033010007903080f804001f00b0046aa871013807e0300072aa827013001c00c7102020700300070023c408083e015209f04edd20e2027003c01c00c55507002400c0010bc02000f20710328160071c404e02400fc06000e00438810007c838015209c04c73f08083f40fc078ed61c407803801b80ac04e026813007eaaa1c407081f80c001eaaa09e04800780215541500900140042aa83c012007000876b0e203840fdc407f833413f7403881190168074032012008801b5887100f2071032018405a01e00e8066aa83e01580780167102000ff056827c13004e02655507c03800f0060ba45550e203840f001ee046ed0e202b00c002c00f7102000ff077833c15bdac3880ff07702b413e07ee203840f001e0085550e203f80fc01e00c7101fc0ac03f0180058018e203c01c207000f0062aa83c01500700145d22bf87101f007800f0063589748b4e5550e20078031c407081e003c018,0x1502149113ea13ad135612bc127f124211dc1192112110ae103d0fbf0f320e980e5b0e450e150da20d630d330d100ced0c940c480bf10b980b590ae80a4e0a0209c30979092f08e308a4084d07f6079f076006e006940655061605d705a5057505020482044303df03a0035402fb02b10258021b01cf0178012e00ef0096003d0000) else (0x9481d406e02900f8064023c404e01c40c001f0085550e203c015c0ac0540182aa07100e201fe203e41e00a904f5540e202b815809c04c00b003e011e202b813a06000c7101f00ae03c018003155038806802c00a404001f00c8047880ff0678277880a803c81c40c002c014007c033c08aa81c404c018005801f008f1034013c06e02900f8064023c407f83c019e0af04f0273880a804e00b005001cd121c407c01c40c202900f80478810007f83c01d40cf057d540e204041f00a804e01c40c002900e75635887100fc079038819405a01f,0x690063905ef05960564052704b40477042d03ba038a031902b3025101fa01b0014a00f300730000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3091 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6556 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000200000000000000080020082020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6557 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6557 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6557 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6557 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6557 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6557 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6557 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6557 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6557 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6557 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6557 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6557 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6557 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6557 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6557 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6557 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6557 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6557 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6557 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6557 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6557 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6557 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6557 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6557 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6557 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6557 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6557 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6557 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6557 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6557 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6557 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6557 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6557 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<6557 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<6557 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<6557 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<6557 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<6557 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<6557 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<6557 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val)<6557 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val)<6557 ∧ rawSeed (2624+i.val)=rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val)<6557 ∧ rawSeed (2688+i.val)=rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val)<6557 ∧ rawSeed (2752+i.val)=rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val)<6557 ∧ rawSeed (2816+i.val)=rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val)<6557 ∧ rawSeed (2880+i.val)=rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val)<6557 ∧ rawSeed (2944+i.val)=rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 64, refAt (3008+i.val)<6557 ∧ rawSeed (3008+i.val)=rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg48 : ∀ i : Fin 19, refAt (3072+i.val)<6557 ∧ rawSeed (3072+i.val)=rootMask (refAt (3072+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<3091) : refAt i<6557 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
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
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := seedPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := seedPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := seedPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6557, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3091) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6557, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3091
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f03b9c56cc0ee715c703b9c5c6c0ee7020303b9c159c0ed9071b819c81c6e0626071b8bfd81c6e00a2071b811181c6e300e071b82ad81c6e0aae071b82a981c6e0a9e071b8c0f81c6e2fd60f8c8362c5c440d8b00510362c075c0d8b176d0362c12040d8b12cb0362c0ce40d8b03130362c5fec0d8b02230362c601c0d8b055b0362c155c0d8b05530362c400c0d8b181f0362c28c40d8b17df0362c0d0c0d8b0ec70362c0c840d8b0e290362c15b40d8b07d70362c16440d8b05550362c27240d8b0e250362c15640d8b055d0362c385c0d8b15c70362c2bd40d8b0e8b0362c602c0d8b04fb0362c3c0c0d8b057f0362c04ec28e104818b8881206067204818189812062ff60481802881206044604818c03812060ab6048182ab8120606120481818c81206200604818c0f812062fbe04818bb68120606860481876381206064204818714812061a020481866d812060ade048182b5812060ad204818396812060c82048182c9812060aaa048182a6812060ab2048184e4812061c4a048188a1812060aba0481870b812061c12048182b8812062b8e0481842d812061d16048186748120605de048184e2812062ede048182a58120615920481824081b160ee606c5849081b16147e06c58bf481b16065606c5809d81b160d8606c58bc981c6a044717110111c0ce4044703130111c5fec044700510111c400c0447181f0111c5f7c04470ec70111c15b4044717610111c1554044705590111c1574044702230362c082c0d8b12c50362c3a440d8b00390362c15c40d8b17e70362c5fac0d8b055f0362c156c0d8b05570362c5d5c0d8b16e10362c15fc0d8b04fb0362c5f940acd04fb8bb6813ee0ade04fb8362813ee09f602028111c5c4404470ec70111c5f7c044717610111c1554044705590111c1574044703390111c0c4c044717fb0111c607c04470aad0111c088c109b05710426c1db4109b0e170426c17b4109b054d0426c157c109b05930426c156c0aad02238b888088e0ade022382b68088e10920223819c8088e062602238bfd8088e00a202238bf385fb200a317110028c607c00a317df0028c5db400a3056b0028c134c00a30ec70028c088c00a317d30028c5f5400a30ae10028c217c00a30cd30028c4b2c00a3020b0028c276400a30adf0028c5ee400a300070028c122c00a300510426c2134139b179904e6c0be4139b04f904e6c4be4139b12fb04e6c0ccc139b063f04e6c0c9c2ffd084d8b8882136303e084d8111821362fa6084d8763821362fbe084d8570821360416084d8bdc8213619a6084d84ec821362faa084d842f821360fa6084d82b48213602d2084d8c1282136301a084d84e6821363026158a8111c5c440447181f0111c0c4c044703390111c5f7c0447176d0111c5fec044718230111c609c04470cd30111c088c109b17d90426c2764109b17c90426c214c109b0ae70426c6044109b17f10426c60a4109b055f0426c3864109b055b02ab4088e304e02238c118088e0672022381898088e2ff602238c0f8088e0ada022382b48088e093a02238111821360056084d8003821360c0a084d85fb821362f86084d8c1285da20c0b17110302c5db40c0b12cb0302c0ce40c0b03130302c5fec0c0b181f0302c15a40c0b179d0302c05a40c0b18250302c60340c0b0af50302c602c1e0502238b888088e0ad20223824e8088e2eda02238c138088e259602238c118088e0672022381898088e2ff602238c0f8088e1462022387638088e0642022387148088e0ada022382b58088e3056022387908088e1592022382a58088e2c9602238bcc8088e0fa60223842f8088e02d2022382af8088e0ab6022382ab8088e0aa6022382a78088e2b0a0223801c8088e009e022380088088e305a022384598088e138a02238ac48088e0a9a022382a88088e0aaa022382ac8088e0aba022382d48088e16ba02238b788088e0b16022382bf8088e0eda02238ad98088e0406022384e68088e2e0e022380cd8088e2d32022387d58088e0c6e022387438088e179615dc8101c5c440407176d0101c15bc040704db0101c15ac040704d30101c3b1c040705bd0101c1814040702f10101c0bbc0407084d0101c5b7c0407170b0101c0804040702030111c34640445164b8b888592e303e164b8c118592e2eda164b8c138592e2596164b8c158592e1e42164b85648592e0672164b81898592e2ff6164b84298592e2c96169782b885a5e1f82169783b685a5e0a9e169782f685a5e0aa6169782af85a5e0ab605568b25c5c442c97056d0b25c607c2c9718230b25c5db42c9718270b25c4b2c2c97182b0b25c3c842c970ac90b25c0bf42c9708530b25c592c2d2f00390b4bc160c2d2f05690b4bc12742d2f03390b4bc0c4c2d2f17fb0b4bc0d0c2d2f0ec70b4bc0c842d2f0e290b4bc15ac2d2f01690b4bc60b42d2f09c30b4bc153c2d2f05530b4bc155c2d2f055b0b4bc157c2d2f16af0b4bc3c042d2f09cf0b4bc5a642d2f16970936460b6090e182d824484fca305717110c15c5f7c3057176d0c15c3b1c30570adf0c15c1d04305708530c15c2754305711e90c15c38443057055f0c15c156c0aad18278b888609e3046182781848609e0672182781898609e2ff618278c0f8609e2fbe18278bb68609e1d8e1827839d8609e15c2182782a78609e10a6182784e98609e304e182b818e860ae0c82182b818c860ae3052182b870c860ae0aae182b82ad860ae0abe182b82f6860ae1f1a182b83b6860ae2fe205708c14c5c4430530ec70c14c0c8430530cdb0c14c15b4305309c90c14c513c305300390c14c01d4270118278b888609e2fbe182783968609e0aaa182782ac8609e0aba18278c0f8609e2eda182784298609e13a6182787638609e15c6182781078609e20ae1827857b8609e10b618278c128609e0ae2182783b68609e1c2e182782f68609e1c22182782af8609e0ab605568c12c5c44304b00070c12c3b1c304b03210c12c38a4304b05690c12c05a4304b019b0c12c0744304b08150c12c60941079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x585880181616303e05858763816160642058587148161603ae058580b4816161d8605858362816161e4205858564816160e36058583b9816161392058582c2821362b06084d82a6821361386084d82a8821361096084d8675821362612084d82aa821360ace084d803582136037e084d82ac821362bf2055c83b9c5c440ee7181f03b9c3c840ee70ac903b9c152c0ee7005103b9c075c0ee70cdb03b9c05a40ee713e703b9c156c0ee7055703b9c154c0ee7054f03b9c04840ee7056903b9c12740ee7100303b9c5db40ee70ec703b9c0c840ee70e2903b9c00440ee7182d03b9c22cc0ee70bd303b9c270c0ee709c503b9c160c0ee7054d03b9c15440ee7055503b9c15640ee7057703b9c15740ee7) (ReplayFast.packedGroup 2 0xd8b17110362c5db40d8b02f10362c33ac0d8b04fb0362c27140d8b057f0362c15340d8b05590362c15540aa105858b888161609020585819c81616062605858bfd8161600a20585811181616300e058582ad816160aae058582a9816160a9e058582b481616093a))))
def a0 : List (Nat × Nat) := [(40,0xe201c40c001f), (257,0x1c407f835019a0af), (273,0x38809c03880a403e010), (576,0x3880ae04e01c405201f), (637,0x1c408003fc19a0af), (706,0x71013807903880a403e018), (770,0x1c405782700e202c014807c032011), (866,0xd605a70e203fc15e04c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42f0218c4b2c086302230218c0244086310030218c607c0863056b0218c134c0863179d0218c0be4086304f90218c35f4086312fb0218c2bd40863063f0218c07540863013d0218c0c9c086307210218c05440d0d03b38b8880ece00a203b381be80ece024203b38bb680ece085e03b3896580ece0ad203b3824e80ece044603b3804880ece2faa03b3880180ece303e03b381a180ece1d8e03b3819080ece0ad603b3826980ece13aa03b382a680ece0aa203b382aa80ece0ab203b382ae80ece073603b3879080ece091603b3856480ece0b0603b381d9810c60abe043182ad810c60aae043182a9810c60a9e043187c7810c61f82043184e1810c62592043182e0810c619ce0431827c810c625f20431897d810c6090e0431809e810c606660431831f810c60d0604318193810c602ae068681d9c5c440767181f01d9c0244076717d501d9c5db40767042f01d9c4b2c0767039b01d9c0df40767056901d9c12740767022301d9c01440767033901d9c0d0c0767056b01d9c134c076705ed01d9c5abc076711e901d9c1db40767054f01d9c15c4076705c101d9c339c0767055301d9c13e4076712fb01d9c155c0767063f01d9c19440767073701d9c0c9c076713b701d9c055c1059039b83a080e6e0766039b81cd810c61386043182c182b2206fb171101bec3b1c06fb042f01bec082c06fb056901bec127406fb031901bec088c06fb009101bec5f5406fb005101bec400c06fb032d01bec607c06fb0a3101bec5f7c06fb176d01bec0d0c06fb056b01bec134c06fb177b01bec3a4406fb11af01bec278406fb034501bec04f406fb057101bec170406fb04f901bec4be406fb12fb01bec0ccc06fb063f01bec194406fb032701bec3fa406fb17fd01bec30ec06fb055701bec154c06fb0e0f01bec153c06fb17ff01bec270c06fb000d01be410be2e22042f8111810be0122042f8bea810be00a2042f8801810be303e042f8bef810be2eda042f81a1810be0ad6042f8269810be0ad2042f84e9810be0056042f8216810be2592042f82b8810be0b82042f8673810be1006042f827c810be25f6042f809e810be155a042f831f810be0242042f8003810be064e042f8322810be02a206868216c1cb4085b05550216c1564085b055d0216c1db4085b0e170216c17b4085b054d0216c157c085b05930216c156c0aad02238b888088e012202238bea8088e00a2022388018088e303e022385188088e2fbe02238bb68088e1d8e022381908088e1c52022382b68088e0ad2022382508088e03ae02238111810b61d3a042d82aa810b60ab2042d8216810be19a6042f8965810be0416042f8bd4810be15ce042f81cf810be0242042f8015810be288e042f8094810be10ae042f8bdb810be1d82042f8307810be05e2042f8c09810be1a2a042f827d810be2f8e042f8be2810be02a2042f80ac810be0b62042f87478205a085b17110216c088c085b00510216c075c085b00910216c5f54085b10030216c0cb4085b181f0216c5f7c085b176d0216c3b1c085b03210216c38a4085b0cdb0216c274c085b0af70216c511c085b01290216c0854085b0e1f0216c216c085b0aad0216c2b8c085b02f10216c0484085b0f210216c5f1c085b0ac90216c0544085b01590216c5a6c085b054b0216c3a3c085b13850bed4088e2e22022380288088e03ae022382b48088e09420223819f8088e012202238bea8088e200602238c0f8088e2fbe022387638088e0642022387148088e19b602238bfc8088e02d2022384e98088e13aa022382f18088e0da6022381058088e0a9a022388d78088e0aa2022380908088e300e022382aa8088e0ab6022382ac8088e0aae022382ae8088e0aa6022387088088e0a9e022387908088e27ce022388f48088e1592022383628088e0b06022384e78088e138602238aed8088e09120223867185c6a012300510048c400c0123181f0048c0c4c012303390048c15b4012305690048c5fec0123042d0048c1274012302230048c1204012300910217c00ac085f17f90217c001c085f06050217c2fdc2ed1042d8b88810b60672042d8189810b62ff6042d8c0f810b62fbe042d874e810b60aaa042d82ac810b60aba042d8216810be0ae2042f83b6810be1c2e042f82f6810be1c32042f82af810be0ab605568216c5c44085b17df0216c3a74085b05550216c1564085b055d0216c0144085b10030216c607c085b176d0216c3b1c085b03210216c075c085b04310216c334c085b12cb0216c082c085b17c90216c5ea4085b073f0216c0e7c085b0f210216c1614085b0ac90216c157c085b054b0216c156c085b05570216c3864085b09c50216c5744085b0ceb021740e7e085a039f81cf81c6e0e52071b856481c6e138a054a8218c5c44086300510218c075c086317df0218c3a74086305550218c15640863055d0218c400c0863181f0218c5db408630ec70218c0c840863073b0218c2bdc0863054f0218c085408630e1f0218c2ab408630ae30218c3c8408630ac90218c152c086305850218c157c0863055b0218c155c08630e190218c2724086309c50218c574408630ce90218416162e2205858028816160242058580eb816160ad20585825081616067205858189816162ff60585880181616065a05858c0f816161d8e05858190816161c520585866d816160ada058583f6816161f1a05858b4f816162a4e05858c0081616002205858a408161602b2058585e984502012317110048c0ce4012303130048c5fec012300510048c400c0123181f0048c484401230cff0048c5db401230ec70048c0c8401230cdb0048c15bc0123056d0048c15a4012302230048c0484012318070048c156c012305570048c154c0123054f0048c1204012312cb0048c16140123179d0048c3efc012305710048c3c84012300390048c0044012316e10048c1db401230ac90048c17b40123054b0048c1b14012305750048c07540123013d0048c2f4c01230b430048c04bc012309d10048c2264012308250048c0244178d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d30020c0df4008303b30020c001c008304310020c122c0083004100d4c0be4035304f900d4c4be4035312fb00d4c0ccc0353063f00d4c0c9c2ffd00418b8880106303e004181be80106086200418790801061592004182a5801060766004180288010620060041866d8010611ba004182b48010600560041809080106085e0041824e801060446004189088010619fe00418518801061d8e00418190801060ada004182b5801060ae2004183b6801060bda00418362801060aea004180ea80106027a00418a028010618fa004184e880106008201a98546806a60352048180258120600d604818ad681672086317110218c15a4086303b30218c00ac086300510218c0df4086301210218c5db40863) (ReplayFast.packedGroup 2 0x3b38bef80ece15ee03b3821680ece303a057081bec5c4406fb17df01bec274c06fb0cd30573406a62e2201a98bef806a61d3a01a982aa806a60ab201a982ae806a62e2a01a982b8806a6100601a98bee85ea2008317110020c0244008300510020c400c0083176d0020c15ac0083))))
def a1 : List (Nat × Nat) := [(32,0xe201c405201f), (72,0xe202700e201f), (212,0xaaa1c404e81e0050010), (273,0xe201e40e201f), (446,0x5550e20260050018), (461,0x5550560260058018), (463,0x55505602a0058028), (473,0x15543880f005702780f0028), (534,0x3b5155415c02e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176d00a6c0d0c029b0ec700a6c3844029b178b00a6c155c029b0f0100a6c157c0ab500298b88800a60b52002980b4800a6067e002982b4800a6093a00298bb6800a61d8e00298190800a60ade0029826d800a60ad600298269800a61c52002982de800a6062a00298b00800a62c7200298b18800a6068e002985ae800a60b1600298309800a60eda00298742800a623460029874d800a61f5600298aed800a6093200298aee800a60052014d80df819fa008317110020c009c0083100b0020c1534008303390020c5f7c0083176d0020c164c008305570020c156c0083055f0020c5d3c008307d30020c214c074d00358b88800d62eda00358714800d61d8e003582b5800d60ad2003580a6800d6008200358105800d6006a01558bfc8055602520155818a8055600aa015587aa805562c62015580cd80db2006b1711001ac3b1c006b0041001ac082c006b176d001ac4b2c006b014d001ac5f7c006b1761001ac1554006b0559001ac1574006b0169001ac009c006b0321001ac15ac006b04d3001ac38a4006b05bd001ac15b4006b0569001ac0554006b048b001ac080c006b009f001ac0744006b019b001ac3eac006b0637001ac00d40447022301a7c5934069f036701a7c5774069f10ab01a7c06e4069f01bf0a4c4088e2e22022380a68088e1d8e022380208088e0416022380138088e2eda022389658088e02aa022382b48088e0ada022380b48088e04060223804f8088e03a2022387148088e1f56022380cd8088e0c6e0223801a8088e068a022382458088e067e0223824e8088e0672022381908088e10ce022381b08088e0a9e022388558088e0aa6022383f78088e0aae0223833f8088e0ab6022380df8088e00f202238b4a8157a006b1711001ac122c006b0169001ac5db4006b0ec7001ac0c84006b056b001ac134c006b05bd001ac15b4006b0315001ac5bb4006b00350111c58e4044708170111c5b8c0b7102038b888080e0916020382b48080e093a020387638080e0642020382b68080e2f6a020382418080e04060223818a8088e2156022383f78088e17a20223833f8088e00ce0223803c8088e0cce0223845a8088e005a05d28101c5c440407176d0101c15ac040704d30101c16f4040716390101c58c4073101558b88805562eda015582b78055609b6015582b58055609a6015582de805560712015581b78055605fa16108020c5c440083014d0020c5f7c0083176d0020c38a40083056b0020c15a40083004100aac5fe402ab012900aac0c5402ab005500aac3d5402ab163100aac066c07d500418b8880106004e00418bef801062eda004182b58010609a6004182de801060082015581b8805562c9a038c8020c5c440083014d0020c3b1c008317df0020c5d84008305550020c15640083055d0020c05a4008303190020c0ce40083176d0020c15ac008304d30020c38a4008305bd0020c15bc0083056d0020c15a4008302110020c0784008308550020c2124008317f30020c010402ab163900aac115c02ab034700aac5d9402ab009f00aac066c02ab17e300aac18dc02ab003d05c6405362e22014d80b4805360ad2014d824e805360632014d8013805361d8e014d8190805361c52014d82b6805360ad6014d80288053603ae014d836980536029a015581058055602aa020380d48080e0a9e020382a98080e0aae020382ad8080e0abe020382f68080e201a020383b68080e0122020381018088e069e022381a88088e007a02238b708088e06ae02238bd18088e0ace0223804f8088e279e022380df85bba040717110101c15ac040700270101c053404070ec70101c082c040701a90101c153c040705530101c155c0407055b0101c157c040705ed0101c38a4040705690101c1274040703210101c0c64040700510101c336c0407056d0101c0554040701690101c075c040706d30101c3454040717010101c543c040707370101c02440407076d0101c40340407176d0101c4b64040703610101c00f4040716e10101c0dd4040715b30101c080c044705670111c027c044713cf0111c06fc2ddd01a98b88806a610ca01a9896c8219a02ab171100aac3b1c02ab020b00aac5db402ab12cb00aac5f7c02ab056b00aac5d4402ab12d901b7405362e22014d8714805360ad2014d824e8053602d2014d818c8053600a2014d80eb805360da6014d8013805362016014d82a6805360672014d8bef805362eda014d8763805360642014d82b6805360e76014d82c9805360a9e014d82ab805362f76014d82ad805360abe014d82f680536201a014d83b680536007a014d80a680556063a015583208055610aa015582b380556013e015589e780556037e16ee80a6c5c44029b17df00a6c1cec029b100b00a6c3b1c029b175100a6c1644029b12b100a6c362c06e100918b88802460eda00918714802460ad20091824e8024602d2009180eb802460da60091819f802462eda009181a1802461d8e00918190802460ade0091826d802460ad600918269802460b7a0091818a802462c0200918b18802461d160091874d80246029a15da8028c5c4400a300270028c024400a3100b0028c153400a303390028c3b1c00a317e10028c014402ab020b0020402462e2200918bb680246171e0ffc8028c5c4400a303770028c4ac406b500418b88801062fbe00418763801060ade004182b6801060c82004182c9801061092004182ab801061c3a004182af8156a004f17110013c0ce4004f176d0013c3b1c004f03210013c15ac004f04d30013c336c004f056f0013c15b4004f05690013c0c4c004f0a310013c607c004f00510013c400c004f00910013c5f54004f02230013c0104004f01a90013c0484004f037d0013c127c004f002b0013c0ecc004f0cd30013c4b2c004f17d90013c0e7c004f02f90013c13e4004f0d7d0013c4bec004f08570013c18fc004f01d50013c04f4004f03270013c1a1c004f078d0013c5c24004f01510013c0554004f01590013c125c004f008f0013c1be4004f081b0013c009c0d01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1778bb6805de008201778965805de004e01778805805de067201778bef805de1d8e017783a0805de1c22017782ab805de0ab6017782af805de2e9e017783e9805de10a6086080a6c5c44029b176d00a6c0104029b12cb00a6c009c029b100b00a6c1534029b055100a6c1554029b055900a6c1574029b05a900a6c15bc029b04db00a6c15ac029b04d300a6c16f4029b014d00bbc055402ef056700bbc1db402ef058b00bbc0bf402ef085300bbc5844076101558b8880556067201558bb6805560686015587638055606420155866d8055605e2015587808055609f6015582bf805560232015580bb80556294601558b7380556060e015582c3805562dbe0155827686012029b171100a6c5f7c029b) (ReplayFast.packedGroup 2 0x101c5c44040701770101c009c0407176d0101c3b1c040703210101c15bc040704db0101c15ac040704d30101c16f4040702fd0101c214c04070ffd0101c5844040706bb0101c2184040703a90101c153c040702d50101c154c0407064f0101c155c040703370101c0b7c0407055b0101c22540407168f02af405de2e22))))
def a2 : List (Nat × Nat) := [(19,0x7100e201f), (20,0x35787100f207103000a4042011), (26,0x155038809c03c81c4052010), (32,0x1c405701c40c0018), (40,0x3880a80388180030010), (72,0x1c0c3880790388184052021), (166,0x5540e201f80e20600148080030011), (170,0x1a1caa81c407f82bc0e206001680a4040011), (187,0x1c40388180058018), (212,0x174816e0af0480078030010), (257,0xe203f81f00f407081c40c004c0120080030011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8033800b600f2002d8333800b6116a002d80168174a006b00350091c048c0257012b00a6c01642ff1012b8b88804ae1c52012b82b4804ae093a012b80b4804ae0246012b80eb804ae0da6012b801a804ae0242012b8761804ae067e012b818c804ae004e012b8bef804ae1d8e012b8190804ae19b6012b82b6804ae2016012b82a6804ae0aa2012b82aa804ae0ab2012b82ae804ae029a012b8095805b60026016d8aeb805b60abe016d82ad805b60aae016d82a9805b61c1e016d8708805b60a9e016d8bdd805b62b8e016d8a46805b60022016d82b3805b60f9e016d852d805b614f2016d898b805b600f207028009c5c440027176d0009c4b2c002700270009c402c002701d70009c05a400270cdb0009c15ac002702f10009c58c4002704fb0009c004c02db09df00b6c153c02db074100b6c154c02db13e700b6c155c02db073302ad4004e2e22001382a68004e0aa2001382aa8004e0ab2001380908004e03ae001380b48004e0ad20013824e8004e2fbe001387638004e06420013866d8004e0ada00138009805b60ab6016d82ab805b61c22016d89f3805b6291a016d82bf805b6000a016d83e7805b62dca016d8b4984c5a002717110009c075c002701690009c3b1c002703210009c38a40027056d0009c15ac002705690009c157c002707330009c40340027001300b6c298402db006900b6c2f9c02db016d0936404ae2e22012b801a804ae0246012b80a6804ae004e012b8805804ae0a9a012b8090804ae02d2012b8714804ae03ae012b82b4804ae093a012b8761804ae0612012b819f804ae0632012b819c804ae2fbe012b8763804ae0642012b839d804ae0c82012b82c9804ae0a9e012b82ab804ae2f76012b82ad804ae0abe012b8806804ae2bae012b80958080e040602d5839a8088e2e22022382b78088e2eda022381778088e05e2022382de8088e0ad602238bc98088e15a60223831d8088e05da0ff08101c5a0c0407014f0b3e40536004e014d802b805360122014d8bdd805360bda014d82a7805360abe014d82a9805360ab605568091c5c44024700350091c05a4024717df0091c5db402470ec70091c0c8402470e290091c15a40247014d0091c001c024702030091c4b2c024702230091c0d5c024703610091c07440247019b0091c3eac024706370091c20f4024701bf0091c048c05ab15dd016ac157405ab0559016ac155405ab0551016ac1f5c05ab054d0b7e4048e2e220123801a8048e029a012382b48048e0446012387148048e2eda012381018048e2596012381ab8048e06c2012380e88048e02d20123840a8048e0936012387638048e0642012380038048e03360123841e8048e00ce0123834e8048e00f20123819d8048e004e012382b78048e09b6012382b58048e09a6012382de8048e19b6012382b68048e05fa01238b088048e024602d5846e80b562eba02d5898b80b5607ae02d582e980b5605aa0367868280d9e066e064e8091c5c44024700270091c272c0247054d0091c1544024705550091c15640247055d0091c16a4024700350091c0534024705690091c088c02470e290091c5db4024702030091c4b2c024703570091c0d84024701d10091c05a4024708150091c126c02470ec70091c0c84024700070091c066c0247083d0091c019c0247069d0091c06fc024706370091c048c06cf049d01b3c1b4c06cf0d1501b3c3eac06cf0c8101b3c2f4406cf033f01b3c1eb406cf056d01b3c5e5406cf03d501b3c576c06cf07fd01b3c2f5406cf011701b3c12dc0f4503618b8880d862eda036182b580d8609a6036182de80d8606c203678b2680d9e07f203678bae8112a06c3056701b0c1db406c305ed01b0c157c06c3055b01b0c155c06c3055301b0c153c06c3002701b0c217406c3175d020840d5e2e22035780b480d5e006a035780a680d5e1d8e0357819080d5e000e0357811180d5e17a203578bb680d5e04060357896580d5e06720357866d80d5e05e20357827d80d5e069e0357808c80d5e11ba03578bae80fba02331711008cc001c02330ec7008cc0c840233056d008cc0f8402330445008cc120c0233088d008cc046406af001301abc5a140cc1034f8b8880d3e2eda034f817880d3e09f6034f896580d3e0ade034f826d80d3e25aa034f8b4384f1a044717110111c00d40447014d0111c0cfc044703190111c15bc044704db0111c15ac044704d30111c16f4044703150111c014c044718030b004080e2e220203801a8080e029a020380038080e0612020380b48080e0632020380138080e067202038bef8080e2eda020387638080e0642020382b78080e09b6020382b58080e09a6020387148080e0b7a020382b48080e0e5a020383208080e0aaa020382ac8080e0aba020380148080e17a2020381018088e068a022380e88088e0336022387d58088e102a0223831b8088e107a0223819d8088e037e022380c78088e2bba0223817e8088e2c2202238b598088e1396022382098088e0a9a022386c9816da040717110101c009c040717df0101c5db4040703430101c15bc040704db0101c15ac040704d30101c16f40407050d0101c080c044704570111c5844083502038b888080e2fbe02038bb68080e0686020382868080e0e5a020382aa8080e0ab2020382ae8080e0b520203819c8080e06120203818c8080e1d8e020383208080e000e020380138080e0642020382b68080e20ae020382c58080e082a020381f28080e0eda02038bc88080e2f46020382418080e111a02038bc98080e089e02038b428080e260a0203800981982029b171100a6c05a4029b033f00a6c15a4029b049d00a6c009c029b0ec700a6c0c84029b0e2900a6c336c029b056d00a6c402c029b054d00a6c1544029b055500a6c1564029b055d00a6c16a4029b002900a6c0534040703450101c07440407019b0101c3eac040708150101c1b4c040706370101c12640407033b0101c3454040701770101c4f9c040702030111c162c044715dd0111c06fc044701c10111c2ce42b0d) (ReplayFast.packedGroup 3 0x17110028c0ce400a300270028c00d400a3177f0028c157c00a3055b0028c155c00a305530028c153c00a303190028c5f7c00a3176d0028c0d0c00a30ec70028c0c8400a3056f0028c136c00a305bd0028c15b400a3056b0028c15a400a317610028c5e3c00a300510091c5d5c024705550091c0c340247048b0091c15640247055d0091c16a40247058b0091c184c0247076d0091c405c024705c10091c200c024716150091c21a402470c650091c0c54024710ab0091c1fbc0247002d0091c0ccc024701630091c0574024706b90091c2a14024703270091c205c024700730454400b62e22002d82b6800b61d8e002d8190800b60916002d8855800b60fde002d82b4800b6093a002d85e8800b60cfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12380bb8048e2f76012382a68048e2ee2012380088048e0aa2012384598048e0aaa012382bb8048e0ab2012382ae8048e0b52012382c58048e0c26012383b68048e202e012382e08048e09f201238bfd8048e0ca201238b868048e05d2012381758048e043a012386848048e1486012386bc8048e1a16012385b28048e03ca012381008284a00a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12382af8048e0ab6012382ab8048e0aa6012382a78048e2eda012381a18048e0ade0123826d8048e0ad6012382698048e1d8e012382b48048e201601238bc08048e0082) (ReplayFast.packedGroup 0 0x1238b888048e0672012380138048e2efe))))))
def a3 : List (Nat × Nat) := [(9,0x15503880ff05781e40e20610148080030011), (22,0x5540e201a005a0290100074032014), (26,0xaa81c404e01e40e2029), (40,0x155038809c0388180052010), (140,0xaa81c408e03801980ac04e01c40c002c0148080032011), (145,0xe202700f007103000a4030011), (273,0xe203fc19e0ad), (423,0x1c407f83c01c20af)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8380dc8020e0106016387bc81a42025717110095c200c0257176d0095c0be40257056f0095c136c0257056b0095c134c02570ec70095c15a4025713730095c0ba4025702eb0095c0874025706410095c342402570a430095c35e402570d0b0095c2d94025701e50095c080414250123808d8048e16fe012380a885df202331711008cc017c023317df008cc3b1c02331759008cc0dac0233020b01f44017e2e22005f8bef8017e2eda005f82b78017e09b6005f82b58017e09a6005f87638017e0b7a005f818a8017e00aa005f8b008017e05f2005f81b58017e041603e88001c5c44000700510001c0cb4000700350001c009c000703390001c5f7c0007176d0001c3b1c000703210001c15bc000704db0001c16f400070cdb0001c15b40007056b0001c15a4000701190001c0be4000708030001c13e400070d7d0001c5fec0007170d0001c5854000707dd0001c4ac400070e950001c1cac000717510001c0d740007035f0001c153c0007048b0001c3454000701d50001c154c000705570001c156c0007055f0001c17b4000717010001c000c00bf0163002fc057400bf0d91002fc1fd400bf168b002fc5a34102d00038b888000e004e000384018000e0ade0003826d8000e0ad6000382de8000e2eda0003817c8000e2c2a0003874a8000e0a9e000382a98000e0aae000382ad8000e0abe000382f68000e0eda000382b48000e0ada000386be8000e2562000381af8000e013e000387638000e2fbe00038ba88000e09160003818a8000e0686000381908000e09a6000386808000e0246000380958000e00d20003803c8000e0ff20003845a8000e0ba60003802f8000e08e600038001805ae1086016b877080d52025717110095c009c025708030095c15bc025704db0095c15ac025705bd0095c5db4025702f90095c585402570e950095c153c025705530095c155c0257055b0095c157c025705ed0095c119402570d7d0095c0d7c025701d50095c15a40257056d0095c027c0257035d0095c345402570ec70095c5f7c025717510095c122c025703530095c1274025703210095c336c025707030095c1a0c025715870095c021c025701c10095c320c025706e70095c15ec025707f50095c0d64025705810095c2304025707b50095c046c06a901238b888048e004e012384018048e0ade0123826d8048e0ad6012382de8048e2eda0123817c8048e2c2a0123874a8048e0a9e012382a98048e0aae012382ad8048e0abe012382f68048e0eda012382328048e1afa012389588048e06be012380ea8048e0ad2012382b68048e013e012381ae8048e1a2a012387638048e2fbe01238ba88048e0916012381a98048e062a0123824e8048e06420123833f8048e00f2012380ab8048e102e012389a08048e0af6012383998048e0d92012381a08048e043e012386838048e0faa012381938048e0fea012382c08048e0dd6012381978048e03fe012386a180d6202331711008cc5f7c02330ec7008cc5d54023312b1008cc281c0233020b01bc401462e220051801a801460ad20051824e8014606320051801380146067200518bef801462eda00518763801460642005182b58014609a6005182de8014619b6005182b7801460ada00518bbf801460abe005182ad801460aae005182a9801460a9e00518028804660246011980038046602560119808c805ae1392016b842e805ae0a9a016b8707805ae1c22016b8b26805ae0aa2016b846e805ae07ea016b81fb805ae0aaa016b81f7805ae1a2a016b817c805ae0ab2016b8364805ae0aba016b82d4805ae0b16016b83b6805ae1a0e016b8193805ae029a016b8381805ae0e46016b80398561a029b000700a6c15b4029b056900a6c019c029b007900a6c4c5c115101198b8880466006a011980288046602460119809580466000e01198749804660ad20119824e804662eda011981a1804661d8e011981908046609060119808c805360916014d8bad805362cf6014d8a0d80536005a014d80b78053602e6014d88078053602ba08a4808cc5c4402330035008cc014402330123008cc04ac0233016d008cc5db40233014d008cc4b2c02330483008cc001c02330339008cc009c0233177f008cc157c0233055b008cc155c02330553008cc15a40233049d008cc5f7c0233056b008cc134c02330ec7008cc16f4023307d7008cc164402330555008cc272c0233164d008cc11240233170d008cc05dc02330333008cc05ac023306b9008cc294402330577008cc0c9c023302e9008cc380402330669008cc342402330047008cc0b7c023101778b88805de2eda017782de805de0ad601778269805de004e0177801a805de00a201778091805de0256017780a6805de25960177819c805de2efe017782af805de0ab6017782ab805de0aa6017782c8805de139601778b26805de2fbe01778763805de0fae017782aa805de0ab2017782ae805de0b52017782c5805de0eda01778224805de02da01778241805de000e017782b4805de093a01778190805de0ade017782b6805de17a20177808c805de111a01778364805de1a0e01778193805de0cd201778033805de1c160177833f805de091a05d280b6c5c4402db176d00b6c053402db12cb00b6c120c02db02fd00b6c0be402db044900b6c5d6c02db002d00b6c05bc02db017300b6c05740df5014d8b88805360906014d8003805360612014d819c80536004e014d8bbf805360abe014d82ad805360aae014d82b480536093a014d818c805362fbe014d8bb6805360686014d8763805360642014d82b78053609b6014d82b58053609a6014d82de805360ada014d8320805360b26014d8287805360a9a014d84e5805362c9a014d822a8053609f2014d89b98053614a2014d831f805360ca2014d819980536064e014d82268053617a2014d833480536023e014d84468053600ce014d870585b52025717110095c5db40257056f0095c136c0257056b0095c134c025705bd0095c0c54025700530095c5804025716390095c0be407ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x100b004bc1534012f0551004bc1554012f0559004bc1574012f05a9004bc1e74012f0121004bc15a4012f049d004bc0c64012f17df004bc5db4012f0343004bc3b1c012f0321004bc336c012f0347004bc1704012f17b1004bc11a4012f076d004bc3c8c012f05ed004bc157c012f055b004bc155c012f0553004bc383c012f0e11004bc153c012f08c1004bc5eec012f08e5004bc57bc012f0011004bc5724012f08c7004bc04bc012f0a79004bc59e40e0500838b888020e2eda008382b78020e09b6008382b58020e09a6008382de8020e062a0083802b8020e2c020083817c8020e07460083895880f62000717110001c01440007032d0001c00d4000703190001c0ce4000717df0001c5db400070ec70001c0c840007056b0001c134c0007056d0001c15a4000700030041c017c010701190041c0be4010708030041c13e401070d7d0041c5fec0107170d0041c04ac01070a510041c18fc010706510041c0ccc010703270041c020c012f0365004bc0d8c012f036d004bc5d1c012f011b004bc0034012f12e7004bc027c012f01d5004bc122c012f0067004bc063c012f0079004bc025c02c7015700b1c22a402c7067500b1c1a1c02c701b7041f4020e2e22008381968020e067200838bef8020e1d8e008381908020e0ad6008382b48020e0906008380168020e2eae008382ab8020e0ab60083839b8020e0abe0083808d8020e16fe00838b6c8020e001a00838b578020e01a6008380a88020e0316) (ReplayFast.packedGroup 0 0x12f1711004bc009c012f0035004bc0144012f0003004bc020c012f))))
def a4 : List (Nat × Nat) := [(1,0xaa81c404e01c4052010), (40,0xaa81c404e01c40c0029), (47,0x7101380780308084032010), (65,0xe202700f00610108078030011), (75,0x155038810104e01c4052018), (140,0x7101f009c03c0184032010), (145,0xd6208003f81c40c2049014808003a019), (149,0x7101f20f707803a815009f), (166,0x5540e204a40b002d0148080032011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b0041c3eac010713cf0041c1efc010701bf0041c5a2424d900518b88801460eda00518bb6801460686005182b78014609b6005182b58014609a6005182de80146062a00518048801460b821600801ac5c44006b17df001ac3b1c006b056b001ac154c006b0593001ac153c006b020b00d44000e2e22000382b48000e093a0003818c8000e067200038bef8000e2eda000387638000e0642000382b58000e09a6000380288000e065a00038001800d6010600358186800d6000e0035802c800d6025e003586cb800d602d6003584e4800d602da0035827c800d62e1a00358095800d614a20035831f800d6066600358193800d6006a017782ab805de1c2201778707805de029a067e801ac5c44006b016d001ac5db4006b04f9001ac04bc006b056b001ac134c006b0339001ac0c64006b0051001ac0cb4006b0083001ac0c34006b0d97001ac5c34006b012b001ac1944006b0003001ac0484006b003500bbc3b1c02ef032100bbc15b402ef056900bbc156c02ef073700bbc157c02ef05ed00bbc1fb402ef16af00bbc1db402ef0ce700bbc05dc036f048f00dbc1efc2d8d01778b88805de025e017782b5805de09a601778bb6805de02da0177827c805de06720177818c805de00a201778196805de010601778186805de1b2e01778b86805de02560177831f805de064e01778001805de00b201778763805de064201778090805de14a201778199805de28ea01778489805de08ea01778003805de0ad20177824e805de0cfe01778417805de00ce0177823d8570202db171100b6c05ac02db05e500b6c000c02db008300b6c014402db005900b6c026402db055500b6c156402db055d00b6c16a402db079d00b6c001c02db012100b6c00d402db056900b6c127402db17df00b6c5db402db0cdb00b6c15c402db03e900b6c1db402db0c4b00b6c4b2c02db05ed00b6c0f8c02db048b00b6c237402db06c500b6c2dbc02db01d500b6c230402db07ff00b6c04d402db07c500b6c1c9402db0cf700b6c3c6c02db01510342405ae2e22016b8028805ae065a016b8041805ae061a016b8097805ae1b2e016b8001805ae00b2016b804c805ae0aaa016b82ac805ae000e016b8090805ae006a016b82b4805ae093a016b818c805ae0672016b8bb6805ae1d8e016b8190805ae0ad6016b8269805ae0ada016b8a41805ae0906016b80b1805ae09f2016b8b86805ae0256016b8528805ae0c7e016b8199805ae064e016b85e8805ae0cd2016b85ba805ae00ce016b870585b5202c7055d00b1c16a402c7079d00b1c016402c7012100b1c15c402c7076d00b1c17b402c7057f00b1c5e8c02c70b6f00b1c07542ec5012f8b88804be0006012f8041804be00a2012f802c804be0132012f82aa804be0ab2012f82ae804be0b52012f8003804be0242012f801a804be0ad2012f824e804be0632012f8bef804be2eda012f81a1804be1d8e012f866d804be068e012f8178804be05f2012f82e0804be0eda012f82f6804be0abe012f82ad804be0aae012f8625804be012e012f84e4804be0bca012f8200804be1c1e012f8708804be1182012f83ff804be026a012f83e2804be0e4a012f867b804be1e36012f80a881a1201331711004cc5f7c01330ec7004cc0c8401330551004cc1f5c0133054d0b7e4025e2e2200978bb68025e0686009782e08025e0eda009781a38025e00b2009782d48025e2ec600978bd881e72010717110041c0144010700030041c04840107032d0041c00d4010705690041c1274010703190041c009c010703390041c5f7c0107176d0041c3b1c010703210041c15bc010704db0041c15ac010704d30041c16f401070cdb0041c15b4010700970041c585401070083004cc277c0133054f004cc154c0133073b004cc155c013312cb004cc156c01330741004cc157c013305ed004cc1fb4013316af004cc1db401331701004cc230401330571004cc339c013307bf004cc5fec0133170d004cc5b1c013310cf004cc04ac01330737004cc0b741d1900838b888020e012e008380138020e006a008380288020e000600838041802662016009982a6802660aa2009982aa80266024200998196802660ad20099824e8026606320099819c802662fbe00998bb6802661d8e00998190802660ad6009982698026619b60099804c804be09f2012f86be804be2ff6012f8b86804be2562012f8095804be14a2012f8328804be0666012f80978058e0aae016387088058e002201638a468058e1166016380028058e0aee016381e48058e2dca016382af8058e03aa0163833a8058e11820d908097c5c44025f00510097c000c025f01210097c00d4025f03390097c3b1c025f03210097c15a4025f055b0097c1cdc025f055f0097c002c025f05ed0097c5abc025f076d0097c339c025f177d0097c053c025f01570097c27ac025f0e0b0add402662e220099804b80266004e0099801a8026600a20099800180266010600998805802660a9a009982a8802660aaa009982ac802660aba009982d4802660f3a009980908026606320099819c802662fbe00998763802660642009982b6802660ae200998234802660eda00998791802660bda009982af802660ab6009982ab802661c1e00998708802660b260099800880266025e009980ae802661c0a0099853c80266066a0099840b802662dce00998038802660132016382c38058e13d601638b678058e300a016383e78058e08fa0163874482dba025f17110097c009c025f100b0097c1534025f17df0097c00d4025f05710097c1db4025f05ed0097c157c025f055b0097c155c025f05930097c3b1c025f0e110097c0c64025f0e0f0097c1544025f05550097c1564025f055d0097c11a4025f0f230097c025c025f00510097c000c025f00830097c16a4025f079d0097c0484025f05690097c1274025f03210097c15b4025f148d0097c0014025f07cf0097c5b94025f13170097c00ec025f00790097c5b84025f07030097c15fc025f0a790097c13ec025f0b350097c075416dd) (ReplayFast.packedGroup 3 0x12fb00b5c07a402d7033300b5c194402d70a0700b5c0dcc02d712cb00b5c046c02d7036f00b5c230402d7170100b5c1efc0ce9012f8b88804be1a7a012f82a6804be2fbe012f8763804be0aa6012f82c9804be0a9e012f8105804be1c0608668048c5c44012300270048c34f40123054d0048c5f54012317df0048c3b1c012317f50048c5d44012300350048c155c0123055b0048c157c012305ed0048c1db4012300910097c159c025f00830097c5d24025f03530097c380c06a100918b88802462faa00918bb68024610aa0091896880d42010717110041c38a4010705690041c05a4010703390041c5abc0107100d0041c1fb4010705ed0041c3b1c010703210041c15b40107056b0041c027c0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3390048c5f7c0123176d0048c0d0c01230ec70048c0c840123056f0048c136c0123056b0048c134c012305bd0048c336c0123056d0048c024402d7012f00b5c155c02d7055b00b5c157c02d705ed00b5c1fb402d716af00b5c1f4c02d7076d00b5c014402d717f900b5c170402d7057100b5c339c02d7161500b5c4b7c02d704f900b5c4be402d7) (ReplayFast.packedGroup 0 0x12317110048c000c012317d30048c15a40123049d0048c009c0123))))
def a5 : List (Nat × Nat) := [(1,0x5540e202700e2029), (26,0xc6c5f90e20078030010), (40,0xe061c40388184052021), (65,0x35887100fe079038818405a029), (72,0x5540e201c4052010), (75,0xd5e5540e204040f00610280074032011), (76,0x31a155038809c0148080032011), (151,0x6360e2027403c010), (177,0x34395503880f804f81e00e20610260074032011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5009ac048c026b0da3009ac1cdc026b054f009ac155c0aa5012583a08049606f6012581a68049613860c3a8048c5c44012300270048c000c012300290048c004c0123176d0048c38a40123056b0048c15a4012317f90048c04a4012303150048c015401230f550048c58c40123019b04f2400d6004e00358001800d6005200358009800d6067200358bef800d613ae00358bfd800d600aa00358bfc85d62005317110014c5f7c00530ec70014c402c0053054d0014c00d4005305570014c156c0053055f0014c1fa400530ac90014c152c005317830014c153c0053073b0014c082c005311af0014c4ac42f5500138b888004e00060013818c8004e004e0013819c8004e2fbe00138bb68004e0ade0013826d8004e0ad6001382698004e1d8e001382de8004e0026002982af800a60ab6002982ab800a62eae0029818e800a6304200298105800a62f7200298bd5800a605fa16108009c5c44002700270009c0ce40027056f0009c136c0027056b0009c134c002705bd0009c38740027174f0009c4b7c2f5500038b888000e0ad20003824e8000e2eda000387638000e0642000382b58000e09a6000380018004e012200138009800a6000e002980148049600b201258092804d605f20135827c804d625f20135897d804d606660135831f804d6064e0135809a805ae0916016b80a6819fa026b1711009ac0244026b0013009ac001c026b0003009ac5db4026b0125009ac4be4026b0333009ac00a4026b0059009ac3b1c026b0321009ac0be4026b056b009ac134c026b04f9009ac4bec026b063f009ac0c9c026b0829009ac1944026b0d7d009ac05ac026b12cb009ac0484026b0339009ac0c64026b0309009ac0554026b0569009ac1274026b0027009ac1044026b0409009ac0754026b0691009ac04d402db074b00b6c063c120901358b88804d6004e0135819c804d6063201358001804d6012201358184804d602aa013584e5804d62fbe01358763804d61c22013582ab804d60ab6013582af804d60bda01358bb6804d602d601358965804d6081a0135868a804d6005201358092804d61afa01358208804d603aa0135827c804d605f2013582b5804d609a60135897d804d60ca201358204804d6024201358190804d60ada013582b4804d60f7e16c68092c5c44024b176d0092c05ac024b12cb0092c00a4024b00130092c0244024b00590092c5fe4024b01210092c0ce4024b03190092c000c024b03090092c0554024b00270092c0144024b05550092c1564024b055d0092c16a4024b079d0092c001c024b05690092c1274024b0ec70092c0c84024b0cdb0092c15bc024b0b670092c15c4024b042b0092c103c024b06130092c2374024b041f0092c0494026b15e9009ac13ec026b0b6f009ac0754026b08c1009ac1ffc026b08e5009ac04d402db067300b6c062c0e4901258b88804960052012580098049601220125802c804962ff2012580138049606720125818c804960006012581848049602aa01258bb68049602d60125896580496081e012582458049616ce0125830980496024201258028804960aaa012582ac804960aba012582d4804960f3a01258003804960ad20125824e8049619b6012581a3804962f6201258460804960ffe0125809a804960f8a0125839280496024a016d878d805b602a2068480b5c5c4402d7002900b5c004c02d7009100b5c016402d717f900b5c048402d7002700b5c0ce402d7031900b5c000c02d7030900b5c055402d709cb00b5c153402d7000700b5c5f7c02d7176d00b5c3b1c02d7032100b5c15ac02d7056900b5c190402d7059300b5c106402d7157900b5c155c02d70d7d00b5c4be402d7041300b5c156c02d7041b00b5c0ccc02d716db00b5c157c02d701d500b5c055c2bc500298b88800a6004e0029819c800a6063200298001800a6012200298184800a602aa002984e5800a600a2002982aa800a60ab2002982ae800a60b5200298009800a6000e00298be9800a60ad20029824e800a62fbe00298bb6800a6068600298763800a60642002982b7800a609b6002982b5800a609a6002982de800a60fa6002982af800a60ab6002982ab800a60b16002983b6800a60052016b8708805ae1c1e016b82e0805ae0ae2016b8b0a805ae09f2016b897c805ae25f6016b818a805ae0666016b831f805ae0cfe016b81938053202ab171100aac5db402ab0ec700aac07a402ab137500aac380c0c8100298b88800a6004e00298001800a600a2002982aa800a60ab2002982ae800a60122002980148055602d20155819f805562fa6015582d4805560b16015583b6805560c26015583e9805560abe015582ad805560aae0155800980556000e015582b480556093a0155818c805562fbe01558763805560642015587148055613960155820a805561c22015587078055602aa016b833f805ae2e0e016b8742805ae037e016b8b7b805ae1f5615dc8028c5c4400a317df0028c154400a3072d0028c153400a30e0304e54004e2e22001380488004e000600138bea8004e0622001382b48004e093a001380138004e067200138bef8004e2eda001381a18004e1d8e001381908004e0ade0013826d8004e0b7a0013866d8004e0ada001382b58004e02d6001380908004e02da001382ab8004e0ab6001382af8004e0bda001383b68004e0026005183f6801462d5e005182e0801460ae200518673801462c2a0051897c8014603d2005184ef801460666005181d3801462596005183a0801462e0200518460801460f7e06748009c5c44002700270009c000c0027016b0009c05b4002705570009c156c0027055f0009c17b4002700510009c0244002701210009c5f54002705690009c1274002717df0009c3b1c002703210009c38a40027033f0009c05a4002701d70009c3b0c002715d70009c4b440027001301d3405b62e22016d8805805b60a9a016d8bea805b62fbe016d82a9805b60b26016d82a7805b61c06086080b5c5c4402d717d500b5c5f4c02d7181900b5c380c0755) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x358714800d60ad2003580b4800d62eba003580e8800d60336003587d5800d6102a003584f1800d6107a0035819d800d6040e00358b59800d6031e003586c9800d60b6e08588014c5c440053176d0014c15bc005304db0014c15ac005304d30014c16f4005317790014c0bf4005308530014c584410c500138b888004e00060013818c8004e004e0013819c8004e2fbe00138bb68004e0ad6001382698004e1d8e00138bb08004e0aaa00138009800a6065a00298014800d6006a005f80488017e0232005f802f804d62ef60135817c804d610060135827c804d62e1a01358556804d6258a01358095804d6259601358328804d6024a0135809a805ae0abe016b82bb805ae16fe016b803384b9a026b) (ReplayFast.packedGroup 2 0x6b0027001ac000c006b0029001ac0ce4006b09db001ac5eb4006b0035002fc5dfc00bf1797002fc157c00bf054f002fc156c00bf055702a9400d62e22003581a2800d6004e003584e5800d60a9a00358bb6800d605fa00358029800d6000e00358001800d62fbe00358763800d60642))))
def a6 : List (Nat × Nat) := [(1,0x2aa07100e2029), (9,0x1c404e01c4052010), (20,0x5550e2018003c018), (26,0x71013c07103000a403a011), (40,0x31a071013a01e), (146,0x5550560240058010), (170,0x3880f0054027c13a090)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0041c001c010700590041c5fe4010700830048c3c84012308dd0048c2b240123102f0048c152c012302d70048c024402af055f00abc156c02af055700abc154c02af054f00abc472402af09c100abc25c402af07a700abc0cdc02af0079036a402462e22009180138024600060091800980246006a009180148024600be0091802c802462ff20091819c8024606120091818c802461d8e009181888024601060091818e802460c820091866d8024611ba00918817802460122015780ea8055e068a01578bb68055e05ae015780908055e0ad20157824e8055e0686015781908055e0ad6015782698055e0bda01578aec8055e0eda0157817c8055e09f20157897d8055e12e2015783288055e066e01578b9b82ba2012312110048c5db4012317b10048c13ec13b900838b888020e2fbe00838bb68020e0686008382b78020e09b6008387638020e0b7a008382b58020e13c6008380488020e040e008382e08020e0e76008382018020e073a00838b0a8020e0a9e0083875f82b2200bf1711002fc009c00bf0003002fc004c00bf0035002fc5f7c00bf176d002fc3b1c00bf012f002fc5eac00bf0557002fc084400bf020b002fc215400bf055b002fc278c00bf0a07002fc216c00bf008302af400d62e2200358be9800d62fbe00358570800d61c0609da8014c5c44005317d50014c5f7c005309d30014c380c10c500138b888004e0006001382b48004e093a0013818c8004e067200138bb68004e1d8e001381908004e0ad6001382698004e19b6001382b78004e0ada00138009800a6005200358196800d602420035801a8017e000e005f802c8017e2ff2005f802f8055e02d6015782458055e11ba015780b68055e2ed2015788188055e05f20157827c8055e1afa01578b868055e0d92015784f28055e0256015781108055e03aa015785288055e0c7e015781998055e064e015785fa8055e0cfe015781838055e00ce015780ab805ce0c8a01738343805ce0616017381958284a02db171100b6c001c02db0ec700b6c0c8402db141b00b6c01941951016b8b88805ae00be016b8014805ae006a016b8009805ae00b2016b8bfc805ae000e016b8090805ae065a016b8001805ae0ad2016b824e805ae0632016b8013805ae0672016b8bef805ae2eda016b81a1805ae1d8e016b8190805ae0ade016b826d805ae0ad6016b8269805ae0b7a016b82b6805ae0fae016b82aa805ae0ab2016b82ae805ae0122016b8964805ae0b82016b82b8805ae19ce016b8b0a805ae09f2016b8b86805ae026a016b804f805ae0256016b8528805ae0c7e016b8199805ae064e016b8a3a805ae02d6016d82af805b60ab6016d82bb805b60aae016d8489805b61c22016d823a805b615de016d88a1805b62352016d88d5805b616fe016d8b6c805b600ce016d80dc805b6090e016d8030805b6010e016d83a5805b619060d3280b5c5c4402d7033900b5c0c6402d7002900b5c0cb402d7005f00b5c00d402d7001300b5c016402d717f900b5c000c02d7009100b5c15c402d7013500b5c15bc02d704db00b5c15ac02d705bd00b5c5db402d7034300b5c170402d7161500b5c339c02d712c900b5c009c02d717df00b5c3b1c02d707e900b5c1fac02d70e2500b5c2b2402d70e1100b5c155c02d7073700b5c048c02d717cb00b5c3afc02d7020700b5c1cec0a9d00918b88802462fbe00918763802460fae009182aa802460ab2009182ae802460eda0091870b802460bda00918708802460abe009182ad8155a00bf1711002fc00a400bf0035002fc004c00bf0059002fc5fe400bf0007002fc048400bf0003002fc009c00bf0339002fc5f7c00bf176d002fc3b1c00bf0321002fc275c00bf17fb002fc106400bf12cb002fc278c00bf141b002fc0194195100358b88800d6002600358014800d6024200358196800d600060035818c800d6004e0035819c800d62fbe00358bb6800d61d8e00358190800d60ad20035801a8017e2562005f8be08017e13a6005f802b8017e2596005f81cd8017e1e42005f80088017e1592005f84598017e15d6005f802f802460122016b81a2805ae03aa016b809a805ae2f0a016b8aec805ae0a9e016b82af805ae0aa6016b82ad8155a026b1711009ac5db4026b056b009ac134c026b02f9009ac13e4026b170d009ac04ac0ca100918b88802462eda009182b5802462f1a009186738024619d200918b18802460eda0e96802fc5c4400bf0003002fc00d400bf12b1002fc5db400bf17df002fc274c00bf12cb002fc0e6c00bf0013002fc00a400bf17c1002fc015c00bf0027002fc402c00bf054d002fc154400bf0555002fc156400bf055d002fc3b1c00bf0321002fc38a400bf0cdb002fc05a400bf01d7002fc571c00bf13e7002fc5e3400bf17a30813400d6002600358001800d6004e0035819c800d62ff60035801a8017e1e42005f85648017e00be00918bc28024616ce009182a7802460c26009182a9802460bda009182ab802460abe055a802fc5c4400bf0339002fc004c00bf0309002fc0c6400bf0ec7002fc009c00bf0003002fc00d400bf031d002fc190400bf0029002fc275c00bf0057002fc402c00bf054d002fc154400bf0555002fc156400bf055d002fc5db400bf0321002fc38a400bf0cdb002fc05a400bf01d7002fc571c00bf178d002fc0bc400bf13e7002fc13ec205d00358b88800d6201600358bef800d61d8e00358708800d613c6003582ab800d6040e003582ad800d60e76003581ce800d60abe003582a7800d6159200358bc18152a005317110014c004c005300030014c15a40053049d0014c009c005317df0014c5db4005303430014c3b1c005303210014c15ac005304d30014c16f40053056d0014c5f3c00530029001ac001c006b0053001ac120c006b0035002fc593400bf0ae1002fc4b2c00bf0adf002fc122c00bf141b002fc004400bf175b002fc59ec00bf175d002fc42ac00bf0067002fc019400bf100f002fc19bc00bf0751002fc05cc00bf086f002fc1a740d1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d30009c3c04002717a50009c5c7c0027019b0009c1a9400270013001ac5a44006b113d001ac5a54006b0929001ac06ec006b003d09c0400a62e2200298013800a6139600298001800a62fbe00298bb6800a61d8e0029866a800a60e7600298669800a6259604048009c5c440027176d0009c000c002717df0009c009c002709cb0009c3864002705570009c156c0027055f0009c1f4c002708530009c3b1c002703a50009c082400810003819c8000e0632000380098000e00060029869c80552000717110001c009c000700030014c004c005300350014c00a400bf0051002fc155400bf0559002fc157400bf0311002fc15a400bf049d002fc5db400bf0343002fc3b1c00bf0321002fc336c00bf) (ReplayFast.packedGroup 2 0x2717110009c00a4002705690009c009c002700030009c5f7c002709cb0009c3864002705570009c156c0027055f0009c17b4002706130009c2d9c002704a10009c1db4002703390009c5abc00270ec70009c5ca40027176d0009c0d0c002703210009c38a400270cdb0009c15b40027))))
def a7 : List (Nat × Nat) := [(1,0x7100e2029), (9,0x3880f804f01c40c001d), (20,0xe202780e202c), (154,0xe203e41e00e006482a013e09c), (182,0xe2014005a0290100074032011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f866d8017e0ada005f82b48017e2e3a005f82ab8017e0ab6005f82af8017e0bda005f8b578017e0eda005f802f8020e093e008380418046e0126011b82418046e0122011b808c8046e0b82011b86738046e1006011b827c8046e2e1a011b8bd98046e0256011b809a8046e0c7e011b81c08046e064e011b808d8047e2efa011f86728047e02a6011f80a88047e0ff6011f889f8047e1256011f8ae0857b2012717110049c5f7c01270ec70049c5fbc012702150710402462e22009182b480246093e0091819c802462d5e00918013802461c5200918094802462f6e179e8041c5c44010717df0041c0c54010700550041c5d2c1c41005f8b888017e0006005f80138017e2fbe005f87638017e2eee005f8ba98017e0416073a8020c5c44008300010020c004c008312b10020c000c008303390020c5f7c0083176d0020c336c0083130b0020c155c0083055b0020c157c008305ed0020c5abc0083076d0020c00f4008301210020c010400bf0059002fc017c01070cd30041c4b2c010718090041c1ca4010704830041c57ac01070ce70041c159c010701290041c5e8c0107081f02194017e2e22005f80018017e007a005f80008017e0026005f89588017e0082005f802c8017e0242005f8bef8017e2616005f82ab8017e0ab6005f82af8017e0bda005f83b68017e0672005f8b578017e2eda005f81a18017e1d8e005f866d8017e0e76005f866a8017e1392005f8af58017e0906005f86738017e0ace005f87458017e0252005f8b628017e2f46005f840f8017e2f36043e8020c5c44008300030020c009c008317df0020c5db400830ec70020c402c00830cd50020c1cec00830cd30020c4b2c0769003d8b88800f62fbe003d8bb6800f61d8e003d8988800f60e76003d8669800f62596003d810580dfa000317110000c5db4000305bd0000c15ac000304d30000c004c0003164d0000c4ac4000317df0000c000c00030e9d0000c1554000305590000c1574000305a90000c009c000303390000c0d0c00030ec70000c0c84000305690000c1f4c0003058b0000c157c000306130000c1db40003055b0000c155c0003171d0000c38640003130b0000c402c000309b50000c27240003049f0000c120c00030001001ec405c007b05c1001ec13e4007b170d001ec5ecc007b012b001ec04d4007b063f001ec10ec007b0327001ec047c007b0009001ec1e1c007b00370654400062e22000180098000600be000182b480006004e00018001800062fbe00018bb6800060b7a000182b58000609a600018b26800060fa6000182af800060ab6000182ab800061c320001880580006093e000184e4800062e3a0001895880006136a00018985800061d3a000182aa800060ab2000182ae800060b52000182c5800060eda000183d6800061d8e00018190800061c52000182b680006067e000180208000619a60001821e800062e0e000180cd800060d4a0001801e800060002008383dc8020e2f42008385ba8020e2156008380dd8020e2bba0c10801ec5c44007b17df001ec000c007b0e9d001ec1554007b0559001ec1574007b0b5d001ec3454007b05a9001ec162c007b0569001ec009c007b07d3001ec157c007b055b001ec155c007b0e19001ec402c007b049f001ec38a4007b019b001ec1a94007b07bf001ec4c2c007b171d001ec336c007b056b001ec00f4010713810041c011c010701bb0041c5774119d003d8b88800f60ad2003d80cd800f60ada003d804f800f61c52003d82b7800f60ad6003d8049800f6007a008383468020e171a008380dc8233a00bf1711002fc000c00bf17df002fc5db400bf05bd002fc15ac00bf04d3002fc593400bf07d3002fc157c00bf055b002fc155c00bf130b002fc0c7400bf0e19002fc272400bf171d002fc4ac400bf09b5002fc009c00bf100b002fc3a7400bf0555002fc156400bf055d002fc16a400bf058b002fc1db400bf0339002fc3b1c00bf0321002fc336c00bf056d002fc0d1400bf17a3002fc15fc00bf1705002fc4e0400bf1363002fc0c3c00bf03290bd7401062e220041819f801060ad20041801380106000600418bef801062eda004182de801060ad60041826980106002600418b26801060fa6004182af801060ab6004182ab801061c320041880580106093e004184e4801062e3a0041895880106136a00418985801061d3a004182aa801060ab2004182ae801060b52004182c5801060eda004185ae801061a2a00418749801061d8e00418190801061c520041866d801060ada0041821a801060082005f822b8017e2e0e005f80cd8017e0dea005f86408017e2d82005f83528017e0aee005f82278017e10da005f8aef8017e0376005f80dc8017e0382005f89c08017e16ea005f88048017e116a005f801e81752008317110020c000c008317df0020c5db4008305bd0020c15ac008304d30020c5934008307d30020c157c0083055b0020c155c0083130b0020c0c7400830e190020c27240083171d0020c4ac4008309b50020c009c0083100b0020c3a74008305550020c15640083055d0020c16a40083058b0020c1db4008303390020c3b1c008303210020c336c0083056d0020c0d14008317a30020c113c008317050020c4e04008313630020c0c3c008303290bd74004e2e22001380018004e004e0013819c8004e2fbe00138bb68004e1d8e001381908004e0ada001384e58004e2e5200138bfd8004e2e560013870c8004e0aae001382ad8004e0abe001382f68004e2d5e001383098004e16ce001380148004e0022001380098010602420041802b801062bb20041801a801061952004185f2801060cd600418292801060ba6004183c98010600760041823f801060e6a004186c6801061c360041819480106107600418c058104a006b1711001ac5db4006b0343001ac17b4006b076d001ac0ce4006b0121001ac0cb4006b16af001ac015c006b15d5001ac3a2c006b0ec7001ac0c84006b15d9001ac15b4006b0045001ac053c006b0d8f001ac5a742f8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35801a8020e0ae2008382e08020e19ce00838bd98020e026a008381dc8020e2efa008380a98020e029e008380ac8020e17ca00838ae7837f2006b1711001ac0ce4006b0003001ac5f7c006b0027001ac402c006b0e19001ac155c006b055b001ac157c006b16af001ac017c006b0041001ac3b1c006b0013001ac4ac4006b1721001ac0044006b0001001ac015c006b0121001ac0c84006b056d001ac0cfc006b00350041c576401070ca90041c2f9401070dfd0041c5e8c010705250041c1ccc010705d30041c04c40107003b0041c11fc1075005f8b888017e0082005f80008017e2eda005f82de8017e0ad6005f82698017e0026005f8b268017e2562005f80018017e0672005f8bef8017e0686) (ReplayFast.packedGroup 2 0x358b88800d600020035802f800d6024200358020800d62eda003582de800d60ad600358269800d6002600358b26800d6256200358001800d6004e0035819c800d62fbe003581a1800d61d8e00358190800d6201600358b90800d61c320035802b800d60022003582ab800d60ab6003582af800d60bda00358b57800d60eda))))
def a8 : List (Nat × Nat) := [(0,0x5540e202700e2060), (9,0x5540e20278138071), (26,0x5540e202700e2018), (30,0xe200b0050010), (32,0x5540e202700e202c), (47,0x5540e202700e2010), (72,0x35887100f207103080b403a019), (73,0x1c404e00a0038010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182c98010610aa00418518801060072004182a68010608b200418b35801061f560041801e801060bde004180af801061e3a004180348574a007b056d001ec15a4007b0e89001ec069c007b01c709b7400d62e2200358bef800d6000200358709800d60a9e00358763800d6200600358b9685c4a005317110014c0cb4005317df0014c000400530e130014c153c0053176d0014c0d0c00530ec70014c0c8400530e290014c15b4005305690014c1fdc00530c690014c2c1c005312cd0014c37ec005312ef0014c219c005308690014c3624005300390014c20042b8900098b88800262fbe00098000800261c26000982a7800262eda00098763800260012002982af800a60ab6002982ab800a6004e00298676800a613c200298432800a60a9a00298429800a60b260029810685d32004f17110013c0004004f17df0013c5db4004f056b0013c134c004f0ec70013c16f4004f0a410013c58e42e9900098b88800262fbe00098000800261c26000982a7800262eda000983fb800260fa6000986fd8002610a608648001c5c44000700010001c5f7c00070ec70001c5d5c000705570001c156c0007055f0001c1fdc00070dfb0001c40440007021301c3400062e2200018bef800061d8e00018190800060ada00018001800061d3a000182aa800060ab2000182ae800060012000180008009e004e00298958800a606fa00298014800d6006a003d802c800f6007a00418790801061592004182a5801060082005f82af8017e0ab6005f82ab8017e1c32005f84e48017e289e005f87048017e138a005f803a8017e00e6005f80ac8017e1096005f86c78481a008317110020c00f4008300090020c0004008300030020c009c008312b10020c0df4008300290020c00d4008300590020c0484008305690020c127c0083176d0020c16f40083056b0020c134c0083164d0020c0ce4008317df0020c0d0c00830ec70020c0c84008305ed0020c3894008300970020c1db400830e190020c15c4008305c10020c155c008317b30020c04d4008317c90020c047c0e6d003d8b88800f60012003d8000800f60006003d8bef800f62eda003d8763800f62616003d82ab800f60ab6003d82af800f61c4a003d866a800f60e76003d8669800f625960728801ac5c44006b176d001ac16f4006b056b001ac134c006b0027001ac5934006b0009001ac0004006b0003001ac5f7c006b0ec7001ac2764006b02090570400a62e2200298004800a6000200298001800a6004e00298958800a606fa00298bb6800a60b7a002982b5800a609a600298b26800a62fbe0029874e800a60aaa002982ac800a60aba0029819c800a6068600298b8e800a62e2a0029801e800a60126002982ab800a60ab6002982af800a62e9e00298048800a60232002982e0800a6100600298bd985ea2004f17110013c0024004f00010013c000c004f00270014c5f7c00530ec70014c2d7c005302090014c587c0053073b0014c100c00530ac90014c153c005309c102a5400262e220009800180026004e0009819c800262fbe00098bb6800260686000982b78002609b6000982b58002609a600098763800262fa60009800980026139600098b948002600520009870c80026063a000982ab800260ab6000982af800260bda000983e9800260c26000983b68002602420009801a8002600b20009804b8002616ce000982e08002619ce0009827c8002625f20009897d800262fae00098199800260ca20009839b800260012004181a0801060d920041831c8010609de0630801ac5c44006b0013001ac5f54006b0003001ac009c006b17df001ac3b1c006b03a5001ac0824074d00138b888004e2eda001382b78004e09b6001382b58004e09a6001382de8004e03d20013869c8004e26ea001387018004e2c020013852f8004e05f217bc8000c5c44000300030000c0ce4000317df0000c5db4000303430000c15bc000304db0000c15ac000304d30000c16f4000300130000c4ac40003164d0000c0004006b0041001ac0c74006b005f001ac0484006b00350041c0164010700830044c272401130e190044c155c0113055b0044c157c011305ed0044c1db4011300970044c15c4011305c10044c339c011304f90044c5c34011317b30044c04d40113012b0044c0f7401130a510044c2ac4011300090044c0d04011306c90044c18e4011304ef0318400262e220009800480226024e008982b4802260ada0089804f80226067200898b57802260fda008982f680226024200898763802260642008980448034e01a6011b80c58046e0372011b83488046e166a011b82d9817fa011300090044c049c011305690044c15b40113009f0044c01640113049f0044c15ac0113079b0044c19140113075d0044c02240a1100978b888025e067200978b578025e2eda009787638025e0642009787148025e067e009780948025e2d3600978aec8025e05e217c68041c5c440107005f0041c0004010700350041c0164010705690041c127c010701210041c0104010700130041c5f7c010700030041c3a74010705550041c15640107055d0041c0ce401070ec70041c0c8401070083004bc025c0237011b00a7c157c029f055b00a7c155c029f0e1900a7c047c029f057700a7c04d4029f016300a7c5c1425e101358b88804d62eda013582de804d60ad601358269804d62c9a01358958804d62f660134808fc120c023f0059008fc0024023f05d1008fc00dc1951011b8b888046e0906011b802c8046e19b6011b82b68046e0ad2011b82f68046e2d5e011b83b68046e29be011b86738046e284a011b83ae8046e153a075e8041c5c44010700110041c0164010705690041c127c010701210041c5f7c010700030041c3a74010705550041c156401070ec70041c0c8401070e290041c336c0107056d0041c075c0107175f0041c04a4010700910041c572c010714890041c1db401070ec10041c183c0107057f0041c3454010705b10041c5e8c0107016f0041c46b4010705670041c064428f9) (ReplayFast.packedGroup 3 0x120d0020c3bbc00830a490020c00d40083055f0020c156c008305570020c000c0083048b0020c15a40083049d0020c384c0083054f0020c0c8400830e290020c15b400830041002cc082c00b307dd002cc219c00b3054b002cc00e400b316f3002cc1b1400b3086b002cc59ac00b312ef002cc00f400b30fab002cc17bc00b3015f002cc3c7400b31665002cc21ec00b30069002cc126c00b3081d038f401062e2200418000801062fbe00418763801062ec2004182aa801060ab2004182ae801060b52004183ce801062e4a00418906801061dde0041852480106006a004181968010600060041824580106063a0041818c801062eda00418190801061c52004182b6801060ad20041832080106082e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17110014c5f7c005300290020c157c0083055b0020c155c00830041002cc37ec00b31011002cc278400b3059302a6401062e220041801480106000200418bef801061d8e00418bfd801060082005981b480166041603e68020c5c44008300010020c5f7c00830ec70020c5d84008305550020c15640083055d0020c16a40083079d0020c5c940083) (ReplayFast.packedGroup 0 0x53))))
def a9 : List (Nat × Nat) := [(0,0x388071), (1,0x710058010), (4,0xe20180030010), (9,0x71013e09d), (19,0xe202800c0010), (20,0x155038809e04e0184052010), (26,0xe202780c2021), (30,0xe201fc0f206b03080b403e01a), (143,0x6102801240700300168074032011), (154,0x7102000f9078032413e09c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1150020c04ec008316830020c01242da500198b8880066002200198245800660ad20019824e800661d8e00198190800660ada00198b9e80066262e001983e7800660cfe0019852e8006600d20019800c8573a00731711001cc009c00730035001cc0cb400730001001cc5f7c0073176d001cc3b1c00730321001cc38a40073056d001cc15a400730041001cc404400730213001cc352400730d7b001cc0f7c00730441001cc110c00730407001cc1cc4007312ef001cc074c00730039002cc164c00b30557002cc156c00b3055f002cc20042b8900418b88801062fbe00418763801060fae004182aa801060ab2004182ae801060b52004183ce80106004e0041801a80106001200418000801061c52004182b6801060ad200418524801060fee00418bfd8010618fe004189068010616d2004182af801060ab6004182ab801061c220041880c801062016004184e48010600be004180208016610d600598b358016626de005989b0801661f560059802c801ae034e006b825f817ba008317110020c5f7c00830ec70020c0004008307f70020c157c0083055b0020c155c00830e110020c2724008307d70020c1554008305590020c1574008300270020c00d40083032d0020c00240083176d0020c0c84008317730020c010400d716d10035c4b2c00d7180b02234017e0376005f80de829da00b31711002cc15a400b30e29002cc4bbc00b3056d002cc21ec00b30815002cc1c7c00b3049b002cc2ee4103900418b888010606120041818c801061d8e00418320801060002004183fb801060aba00418196801062fbe00418190801062ee600418111801062da204508013c5c44004f00090013c15a4004f049d0013c5f7c004f00010013c384c004f054f0013c5db4004f03430013c3b1c004f03210013c336c004f056d0013c009c0083030d0020c25a400830e2b0020c4bfc00830d3f0020c010400b3048b002cc5bf400b3054d002cc016400bf1011002fc164c00bf0557002fc156c00bf055f002fc17b400bf09ad002fc369c00bf0c69002fc2c1c00bf1677002fc217400bf002b002fc5ba400bf005f0035c059400d70a3f0035c01bc00d7134d0035c249c00d709290035c1c8400d7014d0035c01cc2cdd005f8b888017e0002005f8bb68017e0686005f85838017e18d2005f80038017e0ad2005f824e8017e1d8e005f81908017e302a005f833f8017e1252005f803581d1a00b31711002cc002400b30027002cc0c3400b30041002cc122c00b317df002cc000400b30e13002cc153c00b30969002cc026400b30555002cc156400b3055d002cc16a400b3079d002cc5db400b30e2b002cc4bfc00b30d3f002cc15a400b3049d002cc3b1c00b30321002cc336c00b3056d002cc292400b30c7f002cc2da400b317a5002cc027c00b30059002fc217400bf002b002fc5ba400bf005f0041c059401070b9d0041c01bc0107134d0041c249c0107074d0041c1c840107014d0041c01cc2cdd005f8b888017e000e005f82b48017e093a005f87638017e0642005f8c0a8017e0cfe005f83a68017e00d60746802cc5c4400b3048b002cc001c00b30ec7002cc0c8400b30483002cc004400b3167b002cc00b400b307d1002cc067c0c4900418b88801062fbe004187638010600820059880880166042600598c0d8101a008317110020c0004008317df0020c5db400830a490020c603c008304170020c4b2c081500278b888009e0012002782b48009e093a002780008009e2fbe00278bb68009e1d8e002781908009e004e004182af801060ab6004182ab801060082005982458016600b2005f85208017e2022005f810d8017e1a92005f86bd8017e062a005f83968017e0b26005f8c0b8017e0aaa005f82a68017e0ab2005f88058017e1392005f8ba18017e0aba005f8ba08017e2e7e005f878e8017e0b52005f85ae8017e08ae005f85428017e0b16005f868a8017e065e005f80b28017e2ce2005f8b9e859d200b31711002cc010400b3048b002cc002400b30569002cc127400b30001002cc3b1c00b30321002cc15b400b317fb002cc5f3400b30011002cc016400bf005f0041c2dcc010704230041c1184010717410041c33bc0107173d0041c4c5c010707cf0041c29740107067f0041c0064010700690ae74017e2e22005f80088017e0612005f818c8017e063a005f87638017e0c82005f82458017e0ad2005f824e8017e0002005f8bb68017e0642005f866d8017e0ada005f84298017e2eea005f8bc48017e069e005f81e78017e13aa005f801c8017e2e82005f81e98017e1a2a005f82a68017e0336005f82be8017e0aa2005f8b398017e0aaa005f89798017e26be005f82ac8017e0796005f82ae8017e0b52005f802f8020e0bde008381978020e02ca00838b9e8020e0d020083818d8020e0fbe0083803485d1200bf1711002fc122c00bf0569002fc127400bf0ec7002fc0c8400bf056d002fc018400bf015f002fc3c7400bf13f3002fc01a40fbd00598b8880166000200598bb6801660ad600598269801660b7a0059818a80166009e00598b1c8108a008317110020c5f7c008300010020c384c0083176d0020c3b1c0083176b0020c214c005317110014c5c64005302070014c084c08a500278b888009e0012002782b48009e093a002780008009e2fbe00278bb68009e0686002787638009e0642002782f68009e0fda002783fb8009e18d2002785838009e0fa60027866c8009e1482002788088009e04260027810d8009e10a60027818a8009e0776002781d08009e074e00278afb8009e091600278ba08009e1e3a002783fa8009e065e002780b28009e2ce200278b9e859d2001317110004c5f7c001300010004c384c0013054f0004c3b1c001303210004c15b4001305690004c000c0013048b0004c00a4001317d10004c009c001300090020c120c008303150020c33b4008310ab0020c219c008307ef0020c28c40083002b0020c4ddc008300470020c012c008300670020c01cc00830cc90020c225c2b9d) (ReplayFast.packedGroup 3 0x59802c801ae08be006b82b8801ae3016006b863f801ae08c6006b82ae801ae0ab2006b82aa801ae0aa2006b82a6801ae2e86006b80358020e010a008380438020e2ce60b948035c5c4400d70ec70035c0c8400d705690035c56dc00d70d030a25401662e220059800480166004e0059801a8016600820059800c801662e82005980088016606120059818c80166063a00598763801660c8200598245801660ad20059824e801661d2600598000801660642005987148016619b6005982b68016602ca005980af8016612ea00598448801663016005984358016625de005980cd801662b7200598b3980166172a00598a25801660b760059898380166090a0da08020c5c4400830ec70020c0c840083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcdb002cc15b400b30569002cc10a400b30e8b002cc602c00b304fb002cc5dcc00b30421002cc107400b3166d002cc5a0c00b30131002cc121400b300450331401062e22004180048010606120041818c80106063a00418763801060c8200418bfd80106004e0041801a801060ad20041824e80106000200418190801060ada004182b5801060082) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x559002cc157400b30c7f002cc002400b30011002cc0c2400b30319002cc0c7400b30ec7002cc190400b307f7002cc009c00b30035002cc5db400b30343002cc0c8400b3) (ReplayFast.packedGroup 0 0x2cc5c4400b30001002cc010400b309cb002cc153400b30551002cc155400b3))))))
def a10 : List (Nat × Nat) := [(4,0xaa81c404f0270052010), (12,0x5540e201a005a029010007c03a011), (19,0xaa81c404f02700c0029), (20,0x1c00b1038018005c02c), (28,0x155038809e04e00b0052018), (32,0x5540e203c013c09c01680a403e01d), (44,0x5540e203c013c09c03f00b405201d), (47,0xe046af2aa05fc0c203e01d807c03a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5690022c21ac008b0e8b0022c339c008b08550022c0bbc008b18130022c2784008b08650022c0e3c008b0e810022c0e5c008b002b0022c13ec008b17f70022c04ec008b11a50022c5bec008b006d0022c023c008b14990022c012c0a6900418b8880106001200418bea801062fa600418188801061d2600418000801062fbe00418bb6801061d8e00418190801060ade0041826d801060b7a004182b6801060ad6004182b4801060052004183e98010600320041818e801060916004182af8010606320041824e801060ab6004182ab80106004e00418bdf801062c2a0041818a80106008200458808801161af6004583968011630320045820a801160b260045822b801160aaa00458003801160a9a004582ac8011629d6004582ae801160c3a00458b9380116187e004585c980116110600458807852fa008317110020c15bc008304db0020c15ac008305bd0020c0024008303110020c0004008317d30020c009c008317bf0020c5854008303150020c006400830ec70020c5f7c008300290020c5f540083176d0020c134c00830a490020c0f34008304230020c162c008305a90020c1574008305590020c1554008305510020c5cec008304610020c13e4008312f90020c4bec008303330020c18fc008303270c0a4009e2e22002780008009e2fbe002787638009e2e9a002786fd8009e2022038c8004c5c44001317df0004c000400130e130004c5db400130e290004c3b1c001300090013c140c004f0e150013c5c8c004f09c90013c013c004f173f0013c0064004f00270020c4044008302170020c352400830d7b0020c31ac008310590020c10dc008304390020c155c008300110020c074c0083055b0020c570c0abd00278b888009e0012002780008009e2fbe0027870a8009e2e46002787638009e0a06002784e48009e009e00278b9f8009e00320027874e8009e0aaa002782ac8009e0aba002782d48009e0f3a002785188009e0642002782b68009e1492002783fb8009e2ff6002785b48009e00be002782af8009e0ab6002782ab8009e2616002780088009e004e0041853b80106008a0041803a80106007200418af3801062ee6086a801cc5c4400730661001cc19ac00730525030e4009e2e22002782b48009e0942002780278009e1d8e002781908009e0ada002780268009e2ce6002782e78009e1b1e002780ce81c7a00331711000cc5f7c00330e9d000cc155400330559000cc1574003305a9000cc000400330ec7000cc1f4c0033058b000cc157c00330a49000cc156c003305570635400262e2200098000800262eda000981a1800261c52000982b58002600120019801380066065a0019801a80066003200398186800e6000e0039804c800e625fe003986cb800e60aaa00398520800e62c62003981a3800e60ab200398524800e60aba003983b8800e60b520039863f800e626f6003982b3800e6025200398a23800e62a3600398a12838b200331711000cc009c00330009000cc5f7c00330001000cc384c0033054f000cc5db400330ec7000cc0c8400330e29000cc336c0033056d000cc15ac00330569000cc00e400330041000cc404400330d49000cc35ec00330019002cc272400b317bb002cc0fa400b303eb002cc153400b30a31002cc074c00b3013d002cc164c00b30557002cc156c00b3055f002cc400400b301bd002cc06fc00b301c1002cc512c00b3126d002cc01bc0de100198b888006609160019801a80066000200198bef800662eda001981a1800661d8e00198190800661c52001982b5800660ad200198008800660032005984e5801662e5e0059820d801660a9a005989778016603a6005982c98016615b6005982ab801661d32005982ad801660abe00598afb849b200331711000cc0044003317df000cc1cb400330555000cc15640033055d000cc122c00330001000cc5db400330343000cc3b1c00330321000cc15b40033056b000cc15a400330a31000cc5d0400330019002cc01640107013d0041c020c010b05710042c2c1c010b076d0042c157c010b17310042c156c010b006d0042c155c010b07cf0042c164c010b054d0042c5d0c010b17350042c52fc010b00850043c12140a3100838b888020e003200838ba08020e0022008382458020e0ad20083824e8020e1d26008387638020e0642008387148020e19b6008382b68020e2b72008380b28020e02be008389778020e033600838b398020e172a00838a258020e0b76008389838020e090a0da0802cc1cb400b30555002cc156400b3055d002cc117400b3045b002cc159c00b30165002cc057c0ec100418b888010600720041824580106004e0041801a80106001200418bef80106000200418709801060a9e0041876380106064200418714801060ada004182b480106149200418bfd801060082005984e4801660bca00598bdd8016607fa005981fd801660a9a00598907801661a2a005982a8801661dde005982be801660aaa005982ac801660aba005982d48016600b2008384358020e2cd60083809e8020e1f56008380358020e02be008382f78020e034e0083874c8020e26de008380078020e037a144a8035c5c4400d705690035c38a400d712ef0035c122c00d7049d0035c3b1c00d703210035c15b400d7087b0035c5cf400d7071f0035c4c5c00d713cf0035c1f3c00d701bf033f401662e2200598020801661392005982a6801660aa2005982aa801660ab2005980048016606120059818c80166063a00598763801660c8200598000801660fee0059801380166006a0059819080166301600598bb98016607e20059809d80166115a0059802485b4a008317110020c5fec008300010020c29240083048b0020c009c008300350020c002400830ec70020c0c8400830e290020c15a4008300110020c010400b309cb002cc109c00b3054d002cc154400b30555002cc156400b3055d002cc016400d712ef0035c066c00d701d30035c56e400d707c50035c3eac00d7074f0035c3a6400d706370035c057c173d) (ReplayFast.packedGroup 3 0xc7f0006c157c001b055b0006c155c001b012f0006c0114001b004b0006c511c001b17250006c1704001b08030006c13e4001b12f90006c4bec001b03330006c18fc001b06510006c0c9c001b03950006c00342ffd004b8b888012e2fbe004b80008012e1c26004b82a78012e1d8e004b84328012e041603c08022c5c44008b00090022c0004008b07f70022c157c008b055b0022c155c008b012f0022c28c4008b0ec70022c5f7c008b17610022c1554008b05590022c1574008b0c7f0022c16a4008b079d0022c000c008b031d0022c5c8c008b03190022c0104008b00350022c5f54008b17d30022c384c008b054f0022c5db4008b03430022c0c84008b056f0022c136c008b0cdb0022c15b4008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4586fd801162022004586a4801161af6004584338011610ca00458b9280116288e03928006c5c44001b0ec70006c5f7c001b17610006c1554001b05590006c1574001b05a90006c1e74001b00010006c5c8c001b00030006c122c001b00410006c00d4001b00090006c5f54001b176d0006c0d0c001b056b0006c134c001b0e290006c1fdc001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd8004800362faa000d8bef800360002000d8709800360a9e000d8bb6800361c52000d8763800362ec2000d82aa800360ab2000d82ae800360b52000d83ce80036001a) (ReplayFast.packedGroup 0 0x362e22000d802080036006a))))))
def a11 : List (Nat × Nat) := [(4,0x2aa071013c09c), (6,0x2aa071013c010), (12,0xe203800c0028), (19,0xe203800c0010), (28,0x2aa04400a0030010007c02200c), (32,0x2aa071013c060), (37,0x1c40780260030010), (53,0x702357955038807f03c81a00c202d014808003e011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b0006c134c001b164d0006c4ac4001b00010006c5f7c001b0ec70006c0efc001b020d01e6400262e2200098000800262fbe00098bb6800261c5200098763800260012000d8bea800360082000d801a80036001e000d880880036042e000d86a4800361af6000d8006800f60a06003d81db800f60872003d8a23810da001b17110006c5db4001b000f0006c35ec001b0d490006c3b1c001b02130006c4044001b000d001ec0104007b0009001ec5f54007b17df001ec0004007b0e13001ec153c007b0321001ec38a4007b056d001ec15a4007b003d001fc272c007f0861001fc1064007f0407001fc106c007f054d001fc4bbc007f01d3001fc027c007f0593001fc2b6c007f15e5001fc155c007f1001001fc157c0ab5003d8b88800f62eda003d8007800f61af6003d86a4800f61d8e003d8109800f62022003d8006800f60082003d801a800f60012003d8bea800f60002003d8bef800f60686003d8190800f61c52003d801e800fe007e00458022801262dfe00498a23801260a9a00498583801260b26004982af801260ab605568022c5c44008b00410022c00d4008b000f0022c4044008b0ec70022c084c008b176d0022c3524008b0d7b0022c00f4008b003f0022c5f7c008b072d0022c1554008b05590022c1574008b02170022c2904008b000d0022c0c24008b00010022c0d0c008b0c690022c159c008b045d0022c157c008b17330022c156c008b055702c9400fe2e22003f8bef800fe1c52003f8220800fe288e0442801ec5c44007b0a31001ec5db4007b000f001ec35ec007b0d49001ec4044007b000d001ec0104007b0009001ec5f54007b17df001ec0004007b0e13001ec3b1c007b0321001ec38a4007b0cdb001ec15b4007b056b001ec15a4007b09d5001ec5dac007b03c5001ec0f0c007b054d001ec04f4007b01d3001ec164c007b0557001ec156c007b055f001ec4004007b01bd001ec06fc007b01c1001ec512c007b126d001ec01bc0de1000f8b888003e001a000f80208003e006a000f80048003e2faa000f81888003e0002000f8bef8003e2eda000f87638003e0642000f82b58003e09a6000f82b48003e0fee000f82af8003e0ab6000f82ab8003e001e003d8716800f6082e003d8281800f61396003d81d6800f604b6003d8669800f6093a003d8708800f61c1e003d8003800f6007a003f8b97800fe09f2003f897c800fe25f6003f8199800fe0c7e003f833f800fe064e014c801ec5c44007b0569001ec15b4007b003d001fc027c007f0009001fc003c007f0051001fc1554007f0559001fc1574007f05a9001fc0004007f0425001fc3454007f057d001fc5f7c007f0ec7001fc140c007f000d001fc5f54007f03ad001fc001c007f07f7001fc157c007f055b001fc155c007f09cb001fc3844007f0a49001fc0104007f0035001fc0c84007f0e29001fc074c007f0129001fc546c007f15e1001fc3eac007f15e5001fc1854007f0061001fc069c0bdd003d8b88800f60002003d8004800f6001e003d8028800f60aaa003d82ac800f60aba003d863f800f62fbe003d8763800f60a06003d8006800f62faa003d81d6800f6000e003d83fb800f60abe003d82ad800f60aae003d84e5800f61c22003d8020800f6006a003d8190800f60852003d8673800f63026003d8bb9800f60252003d8210800f6115a003d80a6800f6006e07228007c5c44001f00010007c1fdc001f055f0007c156c001f05570007c0034001f00410007c00d4001f00090007c5f54001f17df0007c5db4001f03430007c3b1c001f03210007c15ac001f04d30007c38a4001f05690007c003c007b0e15001ec3a74007b130b001ec2754007b0c95001ec1554007b15f1001ec1564007b0577001ec1574007b05a9001ec31fc007b079d001ec00f4007f0567001fc511c007f05c1001fc2da4007f04f9001fc4bec0ca1003d8b88800f61462003d8006800f60082003d801a800f60012003d8763800f60642003d82b4800f63026003d8bb9800f60b0e003d809d800f61946003d83b5800f60f72003d802481de2001f17110007c0034001f00410007c00d4001f00090007c5f54001f0e930007c5f7c001f0ec70007c0c84001f056d0007c15a4001f03190007c003c007b003d001fc1564007f0555001fc1544007f07d7001fc1534007f1739001fc0c74007f048b001fc53ac007f061d001fc5c9c007f0c3f001fc2e4c007f0149001fc0534297d003d8b88800f61d8e003d8190800f60ad2003d8518800f6001a003d8007800f60082003d8003800f61946003d8000800f60fee003d801a800f60012003d8bb6800f60686003d82b5800f609a6003d8714800f60aba003d82c3800f60b52003d863f800f63026003d83ce800f60ace003d8a23800f60b82003d85b4800f609f2003d897c800f625f6003d8199800f60c7e003d819386052001f17110007c15a4001f049d0007c0c64001f00010007c1fdc001f055f0007c156c001f05570007c2924001f000d0007c0104001f00090007c5f54001f17df0007c384c001f176d0007c0d0c001f0ec70007c0c84001f056b0007c134c001f09d50007c5dac001f03cf0007c178c001f054d0007c383c001f0d150007c483c001f05510007c15f4001f0eef0007c1554001f05590007c1574001f00450007c0f4c001f000f001ec0f44007b05c1001ec13e4007b12f9001ec4bec007b0333001ec1944007b03c7001ec002c007b145f001ec01940cfd000f8b888003e0082000f809e8003e0b52000f80068003e006a000f87638003e0642000f87148003e0ada000f82b48003e03a6000f80358003e1f56000f80af8003e0bde000f80d38003e007a000f874c8003e26de000f801f8003e001e004d80df852fa008b17110022c0024008b17d50022c2754008b054d0022c1544008b05550022c1564008b0ec70022c5f7c008b00010022c384c008b176b0022c1fdc008b000d0022c0104008b00350022c0c84008b18130022c5dcc008b03cb0022c22b4008b013b0022c01242da5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16790002c003c000b0005000cc1f3c0033166f000cc00ec0033007509514003e2e22000f80068003e00ae000f87638003e0642000f866d8003e1952000f8a4f8003e00e2000f8242859ba001b17110006c0024001b00130006c5db4001b05bd0006c15ac001b04d30006c5934001b00010006c5f7c001b0ec70006c0034001f03e50007c083407e5000d8b88800360012000d80068003e2eda000f82de8003e0ad6000f82698003e2c9a000f800c8003e0002000f87638003e2fbe000f80148003e0916000f80138003e0642000f82b68003e0ad2000f80088003e00a6000f82418003e2836000f88558003e0fa2000f834e8003e00d2000f803c8003e116a05d28006c5c44001b176d0006c16f4001b) (ReplayFast.packedGroup 2 0x3e2e22000f82d48003e1d8e000f81908003e1c52000f82b48003e25de000f80cd8003e03a6000f8adc8003e0f8a000f87d58003e0e9e000f874c8003e0c6e000f80af817ba000b17110002c0034000b00570002c0044000b0ec70002c0c84000b056d0002c5dcc000b06c50002c04c4000b))))
def a12 : List (Nat × Nat) := [(2,0x3581a1cb4e5540e203fc15e02d014809003a011), (4,0x155038809e), (6,0x1550388060), (7,0x7403811abc38807f03c818405a029012008003a00c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x198524800660fee0019800c800b60ee2002d82af800b616d2002d89bd800b6026a05768013c0474023d00198b88800660032002780008009e149200278bef8009e000600278b918009e0012002780098009e1c2a002784e48009e000a002780088009e1d3a002782aa8009e0ab2002782ae8009e001a002789588009e15e6002781898009e2016002787148009e0ad2002789778009e03a600278adc8009e284a071e800cc5c4400330001000cc5f7c00330003000cc3a7400330555000cc15640033055d000cc31fc003307f7000cc002400330313000cc38540033100b000cc004c003309c9000cc120c00331723000cc00340033176d000cc0d0c00330ec7000cc0c84003305bd000cc15bc0033056d000cc15ac00330567000cc3a2c00331631000cc5e8c00331773000cc009c0033057f000cc22fc00330131000cc161c00330c6d000cc2b4c00330337065a400162e2200058bef80016000200058709800161d8e0005882c800162616000583fb800160aae000582af8156a000717110001c0034000700090001c004c000700010001c5f7c0007176d0001c0d0c00070ec70001c0c8400070e290001c15a4000700050001c2904000710110001c0c54000700190001c000c005b002d001dc5bf40077054d001dc164c00770557001dc156c0077055f001dc31a400770b07001dc4b3400770129001dc3eac0077014d0b3f400b62e22002d8001800b60032002d8bb6800b6000a002d86bd800b61a92002d8763800b60426002d8808800b6001a002d8004800b60026002d82de800b60ad6002d8269800b62c9a002d8bef800b61c52002d8220800b607be002d8398800b60886002d80e9800b60b26002d8a12800b60aae002d8ade800b60abe055a8001c5c44000700190001c5f7c000700050001c40440007072d0001c1554000705590001c1574000705a90001c1e7400070a410001c0c540007176d0001c35ec00070d490001c37ec0007000d0001c0024000700130001c4ac4000700010001c384c0007054f0001c3b1c000703210001c336c0007056d0001c15a4000700030016c21a4005b0c650016c0e44005b17250016c0e4c005b048b0016c5be4005b002d001dc34540077019b001dc074c00770129001dc027c007710ab001dc05940077015f001dc1fbc007708a9001dc16c400770073001dc06e400770e4b0415400662e22001980028006614820019818a800662eda001986bd800661a920019876380066042600198808800661bf60019818c80066001a001980048006600260019895880066062600198bef80066000200198709800660a9e001981a180066064200198714800660ad2001984ea800662f7600198bb580066078a001981a9800660786001982a6800661512001980088006603a6001982c9800660aae001982ad800660abe00198afb800661e3a15be8002c5c44000b05690002c1274000b03190002c0034000b00090002c004c000b176d0002c16f4000b056b0002c134c000b164d0002c0c4c000b00010002c5f7c000b0ec70002c0c84000b07f70002c157c000b055b0002c155c000b0005000cc002c00330019001dc026400770007001dc155400770559001dc1574007705a9001dc1e740077003b001ec2724007b0e2d001ec3844007b0e0f001ec096c007b003d001fc2da4007f170d001fc04d4007f012b001fc0fb4007f0a51001fc049c007f0333001fc05340cfd003d8b88800f60ad2003d82b6800f6007a003f804f800fe0002003f83fb800fe0abe003f82ad800fe0aae003f8bef800fe1d8e003f8004800fe0026003f801d800fe1392003f8708800fe0032003f8002800fe001a003f8005800fe0132003f82aa800fe0ab2003f82ae800fe241a003f82d4800fe1492003f8190800fe1c52003f8977800fe03a6003f83e2800fe1f56003f8af2800fe2bc2003f853a800fe00c2003f80d3817ba007b1711001ec0004007b07f7001ec157c007b055b001ec155c007b17df001ec3b1c007b0009001ec004c007b003b001ec2724007b0e11001ec0f9c007b05e5001ec0064007b0005001ec0034007b000b001ec0264007b0555001ec1564007b055d001ec31fc007b0007001ec0c84007b03ff001ec339c007b1773001ec1b14007b0129001ec0054007b014d001ec1c8c007b00370330400ee2e22003b8004800ee0026003b800c800ee000a003b8006800ee0016003b804c800ee0aaa003b82ac800ee0aba003b82d4800ee0f3a003b8000800ee1492003b83b8800ee000e003b83fb800ee0abe003b82b4800ee093a003b818c800ee2eda003b82de800ee0ad6003b8269800ee2c9a003b81a1800ee1d8e003b8190800ee19b6003b8241800ee004e003b8435800ee0076003d85b4800f626f6003d8b86800f6026a003d8095800f60aee003d8528800f6023a003d85bf800f61bda003d8199800f6008e003d8033800f62176003d870585b520077000b001dc074c00770129001dc50942a3500278b888009e001a002780048009e1d8e002781908009e19b600278bd18009e2ee600278a4f815fa00331711000cc003400330005000cc002c00330001000cc292400330009000cc004c003317df000cc384c0033054f000cc3b1c00330321000cc5d8400330003000cc155400330559000cc1574003316f9000cc4e3407cd000b8b888002e0002000b802a8406a000b17110002c0004000b07f70002c157c000b055b0002c155c000b0a490002c15a4000b049d0002c0c64000b000d0002c0024000b00130002c5db4000b05bd0002c15ac000b04d30002c5934000b12b10002c0c4c000b17df0002c384c000b054f0002c0d0c000b0ec70002c2754000b17bb0002c5dac000b05e30002c0f04000b004b0002c0f3c000b054d0002c383c000b00110002c015c000b0d150002c1544000b057d0002c1554000b05590002c1574000b05a90002c0014001703d30005c003c001703d10005c4dec0017170d0005c04d40017012b0005c0f1c00170a510005c04740017000b000cc0ccc2919) (ReplayFast.packedGroup 3 0x58000800162fbe000587638001613a60005810685d9a000717110001c0004000717df0001c5db40007056b0001c134c00070e290001c3b1c000705bd0001c0024000703130001c5934000700130001c0034000700030002c3854000b17230002c402c000b09c90002c001400331011000cc085c00330d49000cc35ec00330c6b000cc10e400330437000cc155c003301d3000cc156c00331425000cc56f40abd00058b88800161d8e0005819080016001a00058bef80016000200058001800162e46000580048001606260005870a80016201600058009800161392000582b480016093e0005800280066004e0019874e800660aaa001982ac800660aba001982d4800660f3a00198bb6800660686))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5bd0004c15ac001304d30004c0bf4001312df0004c2144001316110004c000c001300010004c5f7c00130ec70004c15b4001307f70004c2d84001317a70004c2d8c0013055f0004c00ac0013055b0004c155c00130ae50004c334c001312cb0004c5e1c001300070004c2fdc001307d70004c5c5c001305550004c15740ab100058b88800160006) (ReplayFast.packedGroup 1 0x1317110004c15a40013176d0004c214c001300050004c127c0013056f0004c136c0013))))
def a13 : List (Nat × Nat) := [(1,0xaa81c4), (2,0x710130018), (4,0x7101e00e1), (5,0xe20184042019), (19,0x3081240700300168074032011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80008003e062a000f8b2e8003e05b2000f817b8003e0aa6000f82a78003e0016000f82708003e2c62000f86b78003e1c5e000f80068003e0a9a000f82c88003e0aa2000f82ca8003e2d62000f80528003e174a000f89d38003e1f36000f803f8003e0136000f85028003e1e5e000f89eb8003e0b1a000f863b8003e092a000f81a081c5a001b17110006c0024001b02d90006c0bdc001b09e10006c3ebc208d000b80048002e000e000b80018002e2e22000b80008002e0a9e000b819f8002e062a000b8b2e8002e05ee000b82f68002e0eda000b83f68002e0102000b80bf8002e0aca000b87d88002e0016000d82a6800360b22000d82a88003609ba000d8b58800360aaa000d826b800362542000d86a9800362a52000d873a800361342000d8812800360326112c8005c0004001700090005c5c44001700030005c001c001704a30005c0cfc001703150005c5974001702f70005c2784001710470005c0844001716ab0005c4a8400170d530005c1cc4001703270005c154400170ff702aa400262c3200008003c585c0001000581a580002000703490000c5c44000305690000c3b1c00030e290000c0c840003176d0000c5f7c000300010001c384c0007054f0001c000c000b00090002c33c4000b00050003c127c000f000b0003c0034000f0dfb0003c2904000f10110003c084c000f02170003c3524000f0d7b0003c10b4000f0aad0003c2b8c000f0af70003c15c4000f166b0003c216c000f0f210003c001c001f16810007c511c001f0ac90007c019c001f07a70007c506c1d7d000d8b88800360006000d8000800362fbe000d8763800360012000d867880036000a000d8005800362422000d8bb6800360686000d82b58003609a6000d8714800360fee000d88dd800360abe000d82ad800360aae000d85728003619a6000d8965800360416000d8bc380036001a000f8bd38003e000e000f82458003e001e001185b0800460026001185b180046002200158a238005616d2001582e08005609f20015897c8005625f600158199800560c7e0015819385ffa002317110008c3b1c002303210008c15a4002300030008c00040023000f0008c2d84002300130008c2d8c00230a310008c5f7c002307f70008c157c0023055b0008c155c00230ae50008c082c002317a70008c001400230cd30008c5e1c002300070008c002400230cf10008c328c0023002b0008c5db4002312cb0008c003400230f210008c2b240023054b0008c46ec0023000b0008c0d0c002305670008c3a2c00230ce70008c604c002306c50008c13ec002309a30008c327c002300150008c00dc0cc1000f8b888003e0006000f80008003e2fbe000f83fb8003e0abe000f82ad8003e0aae000f85728003e19a6000f8bc38003e2eda000f89658003e001a000f82458003e1d8e000f81058003e2f4e000f80028003e000e000f80048003e19e2000f80058003e0ad2000f824f8003e0642000f82418003e0022000f8a0d8003e02da000f83e88003e2cf2000f80a5819a2000b17110002c000c000b17df0002c0004000b0e130002c153c000b00050007c5f54001f000f000cc4044003300190016c381c005b03db04e1400662e220019800180066000a00198007800661bf600198bef80066202200198556800661d8e001981098006615c600198790800661592001982a5800660e5a001982aa800660ab2001982ae800662eda001981a180066085a00198633800661a920019800080066001200198678800661af600198b358006625620019801a800660642001987148006600220019800c800b60abe002d82ad800b60aae002d82c9800b60a9a002d8805800b6289e002d84e2800b600ea002d84258573200331711000cc00140033000f000cc37ec00330003000cc5f7c00331011000cc2ab400330ec7000cc084c00330ae3000cc004400330f21000cc2b240033054b000cc10b40033176d000cc352400330001000cc002400330cf1000cc35ec0033166b000cc216c003312b1000cc00d400330e13000cc153c00330e29000cc570c2f05000f8b888003e0006000f80008003e2fbe000f87638003e0012000f86788003e2562000f801a8003e2faa000f89088003e2eda000f87148003e0ad2000f85248003e0fee000f85b08003e2ff6000f85b48003e16c6000f82af8003e0ab6000f82ab8003e15ca000f86698003e2596000f81058003e2f0e000f8bd38003e001a000f82458003e0022000f800c8003e10d6000f89778003e2b72000f80168003e0a9a000f82a88003e0aaa000f82ac8003e0aba000f89068003a005b17110016c000c005b00010016c3b1c005b17df0016c1fdc005b055f0016c156c005b05570016c2b94005b020b0016c5e9c005b176d0016c4b2c005b000d0016c3c84005b03210016c513c005b11430016c3ad4005b11a90016c46ac005b00770016c22641a6900198b8880066000600198000800661d8e00198bef800660fee001982af800660ab6001982ab8006615ca00198105800662f4e00198bb680066259600198006800661e4200198564800660a96001989588006616c600198bea800662ff6001989088006616d2001985b08006600120019867880066006a001982b68006619d200198c05800660d8a001984e2800662dea001982a6800660b0e001982a8800660ab205548006c5c44001b00030006c0004001b17df0006c3b1c001b07d70006c5c5c001b05550006c15740ab100098b8880026000600098bef80026000200098709800260a9e00098bb68002605fa00098428800260012000d880880036001a001987038006607b609c28006c5c44001b00030006c5f7c001b00090006c4044001b0ec70006c085c001b0af70006c084c001b0ae30006c122c001b056f0006c136c001b05bd0006c15ac001b04d30006c5db4001b02fd0006c4b7c001b0aad0006c214c001b00050006c3ff4001b03150006c0c84001b00110006c5d6c001b167b0006c506c001b03370006c0cec001b16790006c0ca40c9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x118b5c83c52001700070005c0024001717110005c0014001700010005c0c540017165d0005c0b64001702f70005c02040017000b0008c003c002305530008c155c0023094d0008c253c00230ac30008c3e7400230d9b0008c597c0023090d0008c1ce40023073d0008c3cbc002303af0008c02742ccd000f80008003e1396000f82a78003e0b22000f88288219a001700070005c0024001717110005c0014001700010005c0c540017165d0005c0bdc001705ed0005c1db4001700810005c0c44001700430005c00940017000f0005c155c0017094d0005c253c00170f9d0005c366c00170f2f0005c1ce4001705650005c002c002300a10008c599c0e79000f80038003e0012000f8b888003e000a) (ReplayFast.packedGroup 2 0x158b88800560002001580028005600120015818a800562cba0015817b80056046e00158008800560026001582a9800560aae001584a680056129e00158688800561c620d868009c0004002717110009c153c002705910009c1374002710510009c5844002704d70432400462e2200118002800460012001181898004613c2))))
def a14 : List (Nat × Nat) := [(0,0x1c4), (1,0x44), (2,0xc4), (3,0x4e), (4,0xce), (5,0x35895501fe0f007082c413c07903880bc0580290108074030010), (6,0x2e803fc1fa0e104f0270042010), (7,0xbf409e016008403c010), (8,0x17401c20d405f027c030010), (9,0xbf45d1080038417c09f0160084030010), (10,0x3fc1c209f0160084030010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58d0025c0274009707f10025c4f8c009701930025c222c0a9100498002801262e22004980048012600020049801b801260aa2004982aa80126142e0049848c80126128e0049818a801261e5e00498691801260abe004982ad801260aae004982a9801260a9e0049818880126001e00498020801262102004984ea801262d6205908020c001c008317110020c00040083033f0020c4abc008305630020c257c008309470020c02040083017f0020c0d1c008302f70020c4414008311470020c072c0083018f0020c0654008301a10020c06cc0083003d0020c010400930a2f0024c02a42be50041800080106000600418003801060eda004182518010602d2004182ac801060aba004180bf80106094e00418262801061286004184bf801062d5200418649801060f660041809680106019e0041879d801060b6a0041826082ff2007b0007001ec0004007b1147001ec05fc007b0567001ec02a4005900378000800de0a9a00378398800de20a209e08016c001c005b00010016c0cfc005b11030016c251c005b095f0016c072c2be5000b8b888002e0012000b80028002e000e000b80008002e062a000b81888002e0bda000b83e98002e0eda000b8005800b60ae2002d8180800b60026002d82ab800b60aa6002d82a7800b60032002d8a2c800b613aa002d8432800b620a20590800cc5c4400330005000cc001c00330009000cc0c5400330013000cc155c00330553000cc0c0400330999000cc348c0033002d000c4004e2e22001380038004e0002001380048004e000a001381808004e1332001384a68004e129e0fb68005c0004001717110005c0014001700090005c001c001700030005c17b40017076d0005c002c002705670009c0204002703150009c05fc002701690009c128c002701d10009c00dc002709bf0009c36ec002700450009c154c0027054f0009c00f4002700470009c1534002700410009c1644002700130024c1544009305650024c41440093022f0024c155400930d6f0024c2194009306090024c41ec0093005d0024c066c00930a8b0a944011e001200478b888011e0002004780038011e1b76004784df8011e062a004784f08011e13aa004780088011e20a2004785258011e2c26004786a98011e20f6004787d78011e0646004781178011e0e62004781938011e140a004782b28011e0b2a004782a88011e20ea058c801ec001c007b1711001ec0c54007b0081001ec17b4007b076d001ec002c007b0567001ec05a4007b04a3001ec00dc007b09bf001ec0114007b017f001ec0bf4007b003d0023c01040ac90045800180116000e0045800280116001200458b88801160002004580e88011602fe004582ab80116129e00458b53801161bb2004580e5801162d9607388020c001c008300010020c5c44008300090020c1534008305510020c1554008304c50020c26fc008305ed0020c1db4008305670020c0744008304a30020c05a40083033f0020c0204008303190020c0c540083017f0020c0c7c008305530020c153c008305910020c4144008308650020c00fc00830ddb0020c5a94008306090020c54ac008303230020c0174008311a30020c12341bfd003f8b88800fe0002003f8002800fe0006003f8003800fe09ae003f8384800fe0c4e003f8367800fe064e0ff6801ec0024007b1711001ec0014007b0007001ec0004007b02fd001ec26fc007b05ed001ec1db4007b0567001ec0c54007b09e1001ec2754007b0011001ec4144007b02cf001ec076c007b0323001ec092c007b0731001ec373c007b0035001ec1544007b0e73001ec31c40aa900378003800de000200378004800de2e2200378002800de0bda003783b6800de0ace0037818a800de06220037801b800f6007a003f817e800fe1332003f86b7800fe007e004182a9801060aae004184a680106129e0f2e801fc0024007f0005001fc001c007f0003001fc0004007f0315001fc2664007f0d23001fc1534007f0551001fc1554007f01d1001fc05fc007f054f001fc003c007f0591001fc5ac4007f107b001fc3d3c007f1529001fc39d4007f01cb0a81400f60006003d8003800f6000a003d8000800f60bda003d83b6800f60ace003d80e8800f6067e003d80bf800f60aca003d8262800f60076003d8007800f60aa6003d82ab800f61582003d8b53800f61e3e003d80d9800f603321662801dc001c007705ed001dc1db400770567001dc05fc007700a9001dc051c006900378003800de2e2200378004800de0bda003783b6800de0ace003780bf800de0622003784f0800de139600378823800de059e00378054800de028e0037801a800de05fa15fa801ac000c006b05ed001ac1db4006b0567001ac0744006b07ed001ac3144006b0565001ac065c006b0199001ac129c006b04c5001ac1f8c006b059f001ac5a84006b01a303af4002e2e22000b80048002e0002000b82f68002e0eda000b818a8002e0622000b817b8002e05b2000b8b2e8002e002a000b8005800d60ae20035800c800d6005a003582a9800d60aae003584a6800d6129e16b68016c0004005b054f0016c1644005b10510016c5ac4005b17110016c0014005b00010016c4c642d69001980048006613c20019816785a8a001700090005c5c44001700050005c001c001700010005c0054001703150005c5974001702f70005c17b40017076d0005c02040017017f0005c0c440017000b000cc581c00330323000cc08ac00330231000cc0064005b002b0016c154c005b073d0016c155c005b07390016c2534005b094f0016c2b0c005b0f2f0016c2434005b166702b2400ae0002002b8b88800ae0622002b82a7800ae001e002b82c8800ae09ba002b8b58800ae09ae0930800cc000400330009000cc5c4400330003000cc001c003304a3000cc0cfc00330315000cc5974003302f7000cc17b40033076d000cc278400331047000cc003400331051000cc5aac003312a1000cc354c00330565000cc3ec400330731000cc0c9c00330551000cc3fdc0aa9) (ReplayFast.packedGroup 3 0x4b80038012e2e22004b82a88012e0aaa004b82ac8012e0aba004b82d48012e0b16004b83b68012e16ba004b868a8012e12a6004b84868012e12be004b82af8012e0ab6004b82ab8012e0102004b80bf8012e0622004b81a38012e224e004b80c98012e0366004b85d28012e0f2a004b82ca8012e0646004b80548012e09a6004b8b0e8012e1d16004b82bf8012e098a004b80ba8260a009300070024c0004009300050024c0024009317110024c05a4009300370024c1544009305550024c4abc009305630024c33fc009309470024c246400930a170024c25740093055f0024c156c009305570024c0204009303150024c05fc00930f2f0024c0124009700150025c376c00970dd90025c16540097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b82af8012e0ab6004b80408012e02fe004b802580136009a004f87428013e2e0e004f80548013e224e004f80c9844b2009b17110026c0024009b00070026c0004009b05570026c0204009b05510026c1554009b017f0026c3e74009b0d9b0026c1634009b05950026c0284009b04910026c2e94009b14e50026c026c009b0bbb06244012e0002) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b82a88012e0aaa004b82ac8012e0aba004b82d48012e0b16004b83b68012e0c26004b85ae8012e1a2a004b819f8012e12a6004b84868012e12be004b848c8012e142e) (ReplayFast.packedGroup 0 0x4b80038012e0002))))))
def a15 : List (Nat × Nat) := [(5,0x35895501e007103000bc0580290108074030010), (9,0x32f83e41c20a0), (12,0x3e41c209e04e00b0042010), (21,0x5fa2e8840016009e016008403a010), (22,0x3b59ac0cba0fc04001fc0f2071037017807c030), (26,0x35883f81f807903881b80d005e01f00e006001d), (27,0x2fc00b0042010), (29,0x1ac41fc0fc03c81c40d003801800bc03e01d), (30,0x1dacd6065d07f03f010007903880c005e01f), (31,0x6b132e83e01e00a004c821410007d03700e0060029), (32,0x35819742020fc07081e40e202f014807c03a00e), (34,0xd6263706a028013e07f03c81c406002f), (35,0x76b31b17402000e104f82000fe0790160084030010), (36,0x35803840f207101780b005202100e806002000e), (37,0x1ac0bf255407001e40e206001780a403e01d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51801b801460aa2005182aa801460622005182a980146001e0051802e801460086005188a3801460152005186a98014620f6005187a7801461cea005188128014600a2150a8006c0024001b17110006c0014001b00070006c0004001b03150006c016c001b09990006c348c001b033f0006c17b4001b076d0006c0c44001b000d0030c155c00c3094d0030c253c00c3092d0030c2b0c00c30f9d0030c366c00c30f2f0030c597c00c3090d0030c1ce400c305650030c3ec400c3005d0030c511400c3073d0030c064c296d000d800480036000a000d8001800360002000d8003800362e22000d818a8003600b6000d84cc800361a46000d819f800360bda000d83b680036006e000d82a8800360aaa000d80bf800360622000d82a980036001e000d80218003600ba000d826b800361aa6000d883d800361e9e000d873a80036204a000d850280036122e000d8006801861f6200618a928018600c20065819180196014200658b0681632001b17110006c0c54001b000d0032c33542c8500618003801862e2200618012801860fda006182f6801860aa2006180bf80186031a006180c9801860cf600618344801861436006185a98018606160061818b801861d9e058c802ec000400bb054f002ec275400bb16b102c84016e2e22005b80008016e000e005b80028016e0006005b819f8016e0bda005b83b68016e02fe005b81a38016e05fa005b817b8016e0aca005b82b38016e098a005b802d801760aae005d8508801761586005d84a5801761582005d8b53801761ce6005d848680176032a005d80d0801760366005d8b31801762d52005d8b308243a00b70001002dc001c00b70003002dc002400b70005002dc5c4400b705ed002dc1db400b702fd002dc159400b704c5002dc129c00b702f7002dc159c00b70347002dc0cfc00b707ed002dc00dc00b70551002dc155400b7017f002dc154c00b7000f002dc010c00b71147002dc02a400b70049002dc348c00b70059002dc06ec00b701cb002dc073400b701cf002dc014400b714ff002dc317400b715b1002dc223c00b70485002dc11b400b70e31002dc232c00b7068b002dc0c9c00b70329027f40166000e00598000801660fda005982f6801662bea0059833e801661066005986e180166032e05b08028c000c00a300050028c001c00a317110028c009400a307ed0028c17b400a305510028c05fc00a301bd0028c070c00a301cb0028c19ec00a306890028c317400a316a70028c0c2c00a303170028c286c00a315330028c3b3c0b19004980038012600020049892480126039610ec8005c0004001700070005c0024001717110005c00dc001705510005c1554001705590005c1574001705a90005c0c540017017f0005c1eb4001700810005c002c0093055f0024c156c009305570024c285c009309190024c251c009309530024c24cc0093095f0024c2434009300490028c014400b3058b002cc184c00b31017002cc016400b70d0d002dc2b5400b70ddb002dc376400b70595002dc163400b7049d002dc017400b7009d002dc1fc400b70491002dc023400b7009b002dc318c00b7008b002dc12cc00b7030b002dc1e0c00b70633002dc1ab400b70237074240166000e00598b88801660002005980018016609b20059801b801660aa2005982aa801660ab2005982ae801660b52005982c5801660c26005985ae801661a2a00598486801660aae005982a9801660a9e005980408016606320059818a8016602fe0059818880166001e00598857801660086005980298016600aa0059874280166015200598896801662aae005988228016600fe0059804d8016609c20059827c801662c0200598aff80166143a00598b588016600ae005982ca80166044a005982c680166272e00598624801660662005980ae801661fe200598b5680166068216bc802bc5c4400af04d9002bc1cbc00af0033002bc5b5c00af0589002bc0b4c0f8d00558b8880156001200558003801560002005582ab801560102005582a88015602fe00558688801561f3a005586cd801562e0600558689801560b1a005582ca801560646005582528015609220055824e8015600ba005585d28015618c60055804d80156067a0055838b801560682063c8029c5c4400a700010029c001c00a705590029c157400a705a90029c162c00a706130029c0be400a702f30029c411400a700a9074240146000e0051800080146001200518b8880146006e005182a8801460aaa0051849980146128e0051848c801460abe005182ad801460aae00518040801460ab2005182ae80146062a005180bf8014606220051869180146009e0051818980146002a0051856a801461bb6005186ec8014625ba005182ca801460b1a0051802d80146093a0051802e80146013a005183f880146094a005182488014600fe00518046801460136005186318014601160051826180146061600518259801460ca6005187b7801460b2e0051823980146061e00518356801462272005182b382ff2009f00050027c5c44009f00090027c0004009f00370027c1544009f05550027c285c009f09190027c251c009f03150027c3cbc009f055f0027c156c009f05570027c154c009f054f0027c003c009f00190027c0134009f141d0027c5ac40779004d8b8880136000e004d8000801360ab2004d82ae801361266004d82b8801360eda004d84c7801361896004d8957801360ac6004d84af8013612ba004d82d48013602fe004d81a38013605ee004d88828013616de004d80e580136015215b48024c0004009300070024c0024009317110024c00dc009305510024c1554009309530024c2434009309470024c24640093055f0024c156c009305570024c154c009300810024c0c540093017f0024c05a4009304a30024c0124009b004b0026c4b74009b000f0026c016c009b0ddb0026c3764009b05950026c1634009b005d0026c0274009b07f10026c1244009b10530026c0234009b0c630026c022c009b019d0026c11cc0ca5) (ReplayFast.packedGroup 3 0x16610487401460006005182f6801460eda005182b280146098a0051825380146067e005183f680146034a0051846180146012a0051891e8014609260ba68006c0004001b00030006c001c001b00090006c5c44001b00050006c0cfc001b05ed0006c1db4001b07ed0006c0c54001b017f0006c016c001b09990006c348c001b000d0028c159c00a317070028c014400c305570030c253400c3094f0030c24b400c316a70030c38c400c30f2f0030c068400c301b30030c18d400c305650030c0c9c00c304a70030c131400c3088f0465401462e220051800480146000a005180018014600020051800380146067e005182f6801460eda00518b83801460ace0051818a8014600b6005184cc801461a46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5550028c0c5400a3017f0028c0c4400a305530028c003c00a3005d0028c010c00a300250028c451c00a300a90028c135c00a300590028c06f400a301c70028c072400a301cd0028c073c00a3067b0028c223c00a316a90028c0c2c00a30e270028c412400a316eb0028c165400a30df50028c014400b7058d002dc284400b70ac1002dc598c00b7) (ReplayFast.packedGroup 1 0xa317110028c000400a300050028c000c00a300070028c17b400a3076d0028c159400a304c50028c129c00a305670028c0cfc00a300370028c154400a3))))
def a16 : List (Nat × Nat) := [(5,0x15501e007103000bc0580290108074030010), (6,0x1ac4aa80f007082780f207101800bc0580280108074030010), (36,0x1ac4cba0f806a82000fe07d03881b807c030), (38,0x35819742020fc07c03840f007101800bc03e00e), (39,0x6b0070827813807803880c005e02c010806002000e), (40,0x1ac4c6c0fe07e02c013c08003c81c405e02c0108074030010), (41,0x65d08083e41e00e003000c005e01f), (42,0xcbc5f908003fc1f20e406a01c405e02900f807403400e), (43,0x1abcaa810007c83d01e00e407003501500a004c82100c005401b807c02e004), (44,0xd6265d0bf02000fe07d03c81b80bc03e), (46,0x17e813c09c04c00b0042018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b84a3801ae1232006b850b801ae0ab2006b82ae801ae0c1a006b8325801ae00d6006d8b54801b60f66006d82bf801b6064a006d85bd801b6137a006d80ec82b1200d717110035c002400d70d230035c135c00d701ab0035c06d400d7067b0035c184400d7030b0035c00cc00d705810035c1f6400d705890035c329c00d7059b032440186000e00618000801860aa2006182aa801860ab2006182ae801861896006188a380186067e006184a980186121a006182af801860ab6006184af8018612ba006182d4801860f3a0061867f8018602fe0061888280186031a006180e5801860326006180d9801862b6a006182a480186094e006182628018200c717110031c000400c705570031c154c00c700370031c154400c703230031c029400c700a10031c165400c7058d0031c37d400c70cd50031c278400c712e30031c41440e4d00618003801862e22006182a8801860aaa006182ac801860aba00618234801861e46006182ab80186121a006180bf8018614160061833d801860ce200618344801860b1a006181858018612f20061818b801860f1e0061803183b3a008f00050023c001c008f00090023c0004008f17110023c5074008f02f70023c451c008f03470023c285c008f09190023c251c008f0f2f0023c135c008f033f0023c157c008f055b0023c155c008f05530023c257c008f095d0023c1564008f017f0023c1594008f003d0023c159c008f04c50023c0c84008f00a90023c57cc008f0b270023c072c008f01cf0023c2784008f16a90023c163c008f05910023c1ecc008f057f0023c1344008f03250023c059c008f09bd0023c19dc008f01d90023c0cdc008f0acd0315400360012000d800280036000e000d8b88800360016000d818a800360622000d82f6800360fa6000d83b680036001a004782b88011e0602004780098011e003200478a2c8011e0aae004784ea8011e0aa6004782c78011e256a05908006c0004001b00090006c5c44001b00050006c17b4001b076d0006c1f4c001b000b0006c0c54001b033f0006c0034008f03130023c26fc008f00150023c4b74008f17070023c0184008f00470035c155c00d7094d0035c253c1e5d00478b888011e05fa0047800a8011e0ace0047818a8011e0aa600478023801ae19aa006b82c7801ae09aa16428030c000400c300090030c5c4400c300070030c0cfc00c305ed0030c1db400c300150030c5c1c00c305670030c26fc00c303150030c05fc00c305650030c018400d705570035c011400d7094d0035c253c00d70a110035c2b0c00d716bf0035c376c00d70e730035c243400d706090035c016c163d00618b888018600020061800180186002a006184df801860bda006183b680186006e0061818f8018600c2006b8033801ae00d6006d8561801b608e200648035c5c4400d700090035c000400d700070035c17b400d7076d0035c159c00d703150035c376c00d705950035c029c00d705650035c0cfc00d717070035c05fc00d7090d0035c01a400d700650035c253400d7092d0035c284400d7005b0559401a600060069825e821c200cf00090033c001400cf17110033c0c8400cf05530033c153c00cf04cb0033c5ae400cf04c70033c219400cf09e10033c2cec00cf0a35065940196001200658b8880196000e006582b280196094e0065819f801960aa20065818a801961bb6006586ec801960b2a006582c680196092216dc8030c000400c300030030c001400c300090030c5c4400c300070030c0cfc00c305ed0030c1db400c300150030c5c1c00c305670030c26fc00c300370030c0c5400c3017f0030c018400cb094f0032c284400cb16a70032c376c00cb0e730032c072c00cb0b1f02ca40186000600618004801862e2200618003801860bda006183b6801860aca0061825380186067e0061800a801862e0e006182b380186137e0061801b801860aa20061818a8018602fe006180308019600ca006780288019e060a006782388019e1bb6006786ec8019e0b2a006782c68019e092216dc8032c5c4400cb05530032c26fc00cb00370032c154400cb03230032c029c00cb00a30032c004400cb05950032c163400cb0cd506fa40186000200618004801862e2200618262801860aaa006186e18018602e2006180b0801861bb2006182cf80186034a058c8028c002400a300070028c000400a300030028c131400a307ed0028c17b400a305510028c155400a3017f0028c014400c300590030c533400c300f50030c31c400c304ab0030c233400c301a10030c06cc00c3088f046540146000e0051800080146001200518b88801460aa2005182aa8014602fe005180e18014603960051865e8014629fe005186ed81652001b00010006c0024001b17110006c0014001b00070006c0cfc001b05ed0006c1db4001b03150006c05fc001b000d0028c0c8400a300510030c266400c316070030c348c00c303230030c018400cb05530032c155c00cb094d0032c253c00cb092d0032c284400cb0ac30032c38c400cb0f2f0032c243400cb06470032c159400cb0fb10032c0ca400cb00650033c159c00cf005b0a85401962e220065800080196098a006582a9801960aae006583f6801960bda006581158019604620065839c801960e7a00658a3480196151e006583f280196035e0baa8030c001c00c300010030c5c4400c300050030c002400c303150030c266400c30d230030c0c4400c3005d0030c00ac00c30d530030c41ec00c309e10030c414400c31429039340146000200518003801462e22005182f6801460eda005180bf80146068e0051817e8014605ee005182b2801460ace00518028801860aae00618496801861422006185618018612960061873980186121a0061802d80186163e006183cb801862a060061839c80186001e006186fa81cf200b70001002dc001400b70003002dc001c00b70a11002dc39cc00b70ac1002dc252c00b704c5002dc0cfc00b701c9002dc073400b701cf002dc5aa400b71663002dc5984121d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b8030801ae0642006b82ac801ae0aba006b8625801ae08ce006b83b6801ae0ac2006b88a3801ae0abe006b82ad801ae0aae006b84a9801ae121a006b8957801ae1266006b84ae801ae02fe006b818f801ae098a006b8035801b60b2a006d86fa801b60d8e006d82c6801b60a8e006d8562801b600da006f8b54801be0de6006f82bf801be191e05788036c5c4400db00070036c137400db01ab0036c06b400db01b10036c19ec00db04790036c00c400db04770036c041400db09d10036c19e400db00d50036c0c6c00db0b4502bf401ae0012006b8003801ae2e22006b8000801ae098a006b8268801ae2566006b8a0e801ae05ee006b88a3801ae068e006b826b801ae067e006b8957801ae1266) (ReplayFast.packedGroup 2 0x19c5c440067030b0019c00cc00db002f0036c1f6400db05470036c07640dc5006b8003801ae0002006b8002801ae0012006b8b88801ae09a2006b826e801ae0086006b82a8801ae0aaa006b850b801ae1232006b84a3801ae062a006b8797801ae283a006b81a3801ae05ee))))
def a17 : List (Nat × Nat) := [(6,0x1ac4aa80f0038818005e02c0108074030010), (25,0x6da35795501c20a9050026410805401b807c02e004), (35,0x1dacd6065d078038414009903c81c405e02c014007c03a010), (40,0xd626362fc95501a80a004f82000fe07d03c81c40c803e01e00c005e004), (45,0x1ac4cbe17f04001fc0fa07903881b803a00e), (48,0x1da8d605f92aa03f81f808003c81c407c030017807c03a01a), (49,0x65e04c80fc05e02c014008403e010), (50,0x76b32f18d8bf20fe07e035013e08403c809004201d), (51,0x63607082b813e08503880c4030010), (52,0x12101600a004a004), (53,0x1da8d605f92d395501e00e105682a413c09903e81e40e203e017808403e01d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c30027c0c6c009f0db90027c2cfc009f03170027c11dc009f12c10027c07640a8d00318003800c62e2200318000800c6006e003182a8800c60aaa0031818a800c6208a00318029800c609c200318aff800c62c020031866a800c6143a0031882882782005f00090017c5c44005f00010017c157c005f055b0017c155c005f05530017c00dc005f05510017c1554005f09190017c285c005f0d1d0017c01bc005f0a1d0017c3354005f105104f040066000a0019800480066000200198b8880066000e001982af800660ab6001982ab800660aa6001980078006606220019802e8006600c60019802180066006e001982a8800660aaa001984a980066121a001984af800661266001984a38006612320019850b8006612ba001982ac800660aba001982d4800660f3a0019867f80066062a001980bf800661e5e0019800c800be009e002f8a0e800be0ae6002f82b8800be0642002f81a3800be05ee002f8253800be0eda002f8625800be164e002f85b7800be228e002f82b0800be0fba002f81c5800be070a002f8475800be0a96002f8268800be037a002f80e3800be0392002f80e7800be0cf6002f8019800be0b2a002f86fa800be0d8e002f82c6800be0a8e002f80d2800be08f2002f8018800be012a002f8082800be13a2002f825a81b72002b0009000ac5c44002b0007000ac0004002b000d000ac157c002b055b000ac155c002b0037000ac1544002b0555000ac254c002b090d000ac257c002b0933000ac251c002b0919000ac285c002b000b000ac1564002b055d000ac16a4002b0315000ac05fc002b033f000ac00bc002b0313000ac376c002b0dd9000ac4b74002b0595000ac1634002b0069000ac1294002b009d000ac1244002b00150035c162c00d706130035c1db400d700650035c3a1400d717070035c1f3400d714e90035c01d400d701c50035c071c00d716c30035c4d5c00d7007b06cf401962e22006580028019600120065856a80196046e00658688801962736006586c3801961c8a035a800ac001c002b0001000ac0024002b0005000ac5c44002b0037000ac1544002b055f000ac156c002b0555000ac2464002b0315000ac251c002b0dd9000ac1634002b04a5000ac376c002b0d31000ac155c002b0595000ac0cfc002b0553000ac257c002b0a17000ac2574002b031f000ac0c44002b0f2f000ac005400cb06b30032c019400d7006b0039c0c8400e700710039c275400e706b50039c163c00e712ed02c8401c6001200718000801c6000a00718b88801c6142e0071848c801c6128e00718797801c60d66007186ed801c61bb200718698801c615aa00718686801c60abe007182ad801c60aae007182a9801c609ae007189ec801c61aca00718593801c60482007184f0801c60b1e007182c8801c609a200718b5d801c625da00718648801c6137a007180f1801c6168a007180ec801c61ede0071826782b1200d700070035c155400d705590035c157400d70c4b0035c124400d7009d0035c16a400d7017f0035c370400d714e50035c064c00d7009b0035c17bc00d7103d080f400be0012002f8b88800be000e002f8000800be067e002f8006800be0abe002f82ad800be0aae002f82a9800be006e002f82a8800be0aaa002f84a9800be121a002f84af800be1266002f84a3800be1232002f850b800be0016002f82ac800be0aba002f82d4800be062a002f80bf800be0622002f8007800be00ba002f8021800be09ae002f8031800be00d6002f85ae800be0b16002f8857800be1a2a002f8309800be0eda002f8038800be1d0a002f8b83800be00e6002f8270800be00ea002f8190800be164e002f8afe800be0712002f81c1800be09a2002f8017801de0b2a007786fa801de0d8e007782c6801de0a8e00778252801de2372007780de801de038e007786dc801de175e0077823c801de08ee00778624801de0b56007780cb81bba005f17110017c0004005f00070017c1344005f04d70017c0c7c005f060d0017c2c7c005f064b0017c06f4005f0cfb0017c36e4005f06cd0017c00bc00ef01d902a3401d6000e00758000801d60ab2007582ae801d616ba0075868a801d60b52007582c5801d612ba007580bf801d610820075861c801d61892007580c9801d6106e07148039c001c00e700090039c000400e7055f0039c156c00e705570039c154c00e700370039c154400e705550039c0c5400e710450039c190c00e703210039c00ac00e70b2704f0401c62e2200718004801c600020071801b801c60aa2007182aa801c60ab2007182ae801c616ba0071868a801c60b52007182c5801c60abe007182ad801c60aae007182a9801c6001e00718031801c600de00718190801c619aa00718036801c613c200718178801c6237a007188288287200df00090037c000400df17110037c135c00df055f0037c156c00df05570037c154c00df00370037c154400df05550037c0c5400df0b270037c278400df03890037c00ac00df04dd0037c08ec2bf9006d8003801b60002006d8b88801b60eda006d87d8801b60abe006d82ad801b60aae006d82a8801b60aaa006d84a9801b6121a006d84af801b61232006d80bf801b6220a006d80c9801b616a6006d850d801b60b1a006d82ca801b6047210b48035c001400d700070035c002400d700010035c5c4400d7055f0035c156c00d705570035c154c00d7000f0035c018c00d700430035c00dc00d705510035c155400d709530035c243400d7095f0035c24cc00d709470035c246400d70a170035c156400d7055d0035c16a400d7079d0035c0c5400d7017f0035c3cbc00d7141d0035c0d1c00d702f70035c451c00d700470035c1db400d705610035c018400d703210035c2c9c00d709e10035c1f7400d7058f0035c164400d7054b0035c134400d7006b0036c28bc00db15f30036c06f400db01c70036c19ec00db00330036c165400db0df50036c1b1c00db058d0036c151c00db13970036c11e400db04770036c1e3c00db015b0036c065c0ddd) (ReplayFast.packedGroup 4 0x1700010005c0024001700050005c5c440017031f0005c0c54001700370005c1544001705550005c15640017055d0005c16a40017000b0006c0034002b055f000ac285c002b0919000ac251c002b055b000ac155c002b0553000ac0054003300190018c343400630ad50018c376c00630dd90018c34c40063002f0018c135c00630d650018c00ac0063058b0018c184c006310170018c00c400870b270021c0e24008703830021c1374008704d10021c1eac00870c910021c1f2c008713e50b64400c62e2200318000800c619aa0031850e800c620a209e08017c0004005f054f0017c2754005f08650017c41440b21002b8000800ae0012002b8b88800ae128e002b848c800ae27b2002b86b2800ae0602002b8125801c200330009000cc000400330007000cc5c4400330015000cc00340033055f000cc156c00330557000cc154c00330037000cc154400330555000cc257c00330933000cc254c00330947000cc246400330a17000cc002c00330559000cc1574003305a9000cc0c540033017f000cc0c440033000f000cc017400330043000cc135c00330063000cc00640057058b0015c184c0057076d0015c405c0057002f0015c3a14005700310015c0c8400570b270015c2784005703890015c0e0c0057002b0027c1374009f04d10027c1eac009f03470027c1704009f096f0027c462c009f0b450027c06f4009f))
def a18 : List (Nat × Nat) := [(5,0xaa80f0038818005e02c0108074030010), (21,0x1ac0cba0f007082b814009f04c80b0050010), (23,0xbf40980160084030010), (50,0x1fe0e4070035014009f0420180030010), (54,0x3ab1c0cd605f92aa03fc1f80f803880f806002f), (58,0x6b032e838010007f03c81c40c005e01f00c005e00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f8b0985c4204fb12b30b88409ee2c221710813cc583c2e2102778b0685c4204eb06bf0b88409ce2c1617108138c58242e21026f835e85c4204db06b70b88409ae0a1e17108134c1404000d026783498002204cb050b0b884098e0c9a17108130c140c2e21025f828385c4204bb06bb0b884096e0a0a1710807cc001c01f300f9000440316018a00068063c031c000d00bf805f8001a04b3029300044095e05120008812ac0a440011025381478002204a3026b00044036e01b60006806ec0374000d00d5806a8001a019300c900034030601820006806bc035c000d00df806f8001a01b300d900034030e018600068127c12bc000500bb8001802ee01760004805ec0014017b00bd0001402e6000a00b9805c8000a049b047100014092e097a00028124c09d400110247826580012048b00050122c099c000500e380718000a048704bb000140906000a024181328000a047f04f50002408f6000a023d81348000a019700cb0001408ee097200028078c001c01e300f10004403ce000e00f380798002201eb0007007ac03d400110137809b8001a02870143000340516028a0006809fc04fc000d014180a08001a026701330003403fe001200ff807f8001a01f70009007dc03ec000d017980bc8001a030f01870003405ee02f6000680c2c0614000d018180c08001a030701830003403de001200f7807b8001a020700070081c040c001100fd8004803f601fa00068080c001c0203010100044005e002e00068010c0084000d002380118001a047302e50004408de04de0008811ac09b4001102338002808ce04c200028075c03ac000500e180708000a01cf00e700014039601ca00028074c03a4000500ed80768000a046302770002408be049a17108116c08fc2e21010d80868001a0273013900034041e020e0006808ac0454000d022b8003808ae054e00088114c001c045302a900044089e04fa00048112c09042e210223812c85c42044302530b884034601a20002810fc11ac0005021d82378000a043704b10001407c603e2171080f9c07cc2e21002580128001a0037001b0003404ee0276000680a3c051c000d001f800f8001a02fb017d00034086605f61710810bc0be42e210215812385c42042702450b884084604aa17108107c13dc0009020d826680012041704a9000140826053a00048103c0a5c000902058146800220407028b00044080604a2171080ffc093c2e2101fd827085c4203f704df0b88407e60432171080f0c07842e2101f7810d85c4203eb024b0b88407be0486171080f6c096c2e2101eb812b85c4203d302490b884079e047a171080f2c13642e2101e3818085c4203bf02ff0b88407760586000880edc1b9c000d00b18001802c60162000480ecc000c03b3025d00024075e08da000280eac12ac000501d382568000a015f00030057c02bc000901d180028074604c600028056c000c015b00ad0002402ce000a00b380598000a015700030055c02ac000900b58002802d6016a0002805bc000c016f00b700024073e050a000480e6c0a04000901cb813d80012039304e300024071e09ca000480e2c13ac000901c380028070e04be000280e0c13a40009010580828001a037f02a10002406f60536000480ddc0a54000901b9827380012036f000700dbc1a9c001101b58003806d6056a000880d9c0024036702bb0003406c6001201b181578001a035f000900d7c0ae4000d01ad8004806b60566000680d5c001c035702ad00044069e05c6000880d2c0774001101a3816580022034302c700044067e058a000880cec0b440011019b813980022033302710004404460222000680cbc0024032f02c1000340076003a0006808bc045c000d010f80878001a022701130003406260312000680bfc05fc000d0195810685c42032702050b88406460416171080c7c08b42e21018d826985c420317066d0004405de000e017781588002202eb000700bac0af4001101738003805ce0556000880b8c001c02e302bf0004405be0012016f815b8001a02db02d90004405ae0cca000880b4c581c2e2100cd80668000a019f00cf00014059e03f2171080b2c07d42e21016381648002202c303030b884057e03fa171080aec13fc2e21015b81668002202b302cf00044055e05fa171080aac07ec2e2101538b0285c4202a316030b884053e2c02171080a6c07dc2e21014b826b85c42029302e10004404f605ce0008809ac0bc42e210131817a85c42025f02350b88404b6046217108095c08dc2e210129817b85c42024f023b0b884048604561710808ec0bcc2e21011b816d80022023301e90b884042e03be00088084c07ac2e2100ef80ed8002201a7022f0b88402a6046617108053c07b42e2100a580f385c42014701ef0b884028604521710804fc0a1c0009009d826380012013702090b8840266042a1710804bc085c2e210095826a85c42012702270b8840246044a17108047c136c2e21008d813f800120117028300024022604f200048043c13c40009008580858001a0107010900034020601de0002803fc13f40001007d814c8001200f702a30002401e6053e0004803bc13240009007381528001200e304f30002401be041e17108035c084c2e210069810385c4200c702110b884013e09ba17108021c57fc2e2100318afe85c4200330007000cc002400330001000cc001400330003000cc5c4400330553000cc153c003304d7000cc02040033017f000cc0bdc003302d9000cc597400330d53000cc41ec00331025000cc3d3c00330015000cc219c003309e1000cc1644003304dd000cc57fc0033162f000cc421c00331711000cc001c00330319000cc0c7c0033000d000cc1904003304dd000cc58bc00331601000cc165400330323000cc2e940033007d0617400562e22001580048005600020015800180056000e0015816c8005605ee0015825180056067e001582f6800560eda001587d7800562d56001582b2800561f620015819383fda001b17110006c1534001b07310006c084413c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12b50b8840b4e0d3e00048168c14fc000902cf831785c42059b08a3000340b2e0dd600068164c1ba4000d02c782a18000a058b053b0b8840b0e0d5e00068160c14e4000102bf8b0a85c42057b0537000040aee118a0006815cc343c001102b7856380022056b052b000040ace0d5600068158c1a6c001102af834c80022055b052d0b8840aae0d5200028154c14c4000d02a782938001a054b0529000340a8e0a5e00008150c18b42e21029f834b80022053b0533000340a6e0c561710814cc1a542e210297868680022052b05130b8840a4e0a2a17108148c148c2e21028f829085c42051b05170b8840a2e0a3a17108144c147c2e210287828d85c42050b05110b8840a0e0a1a17108140c1b042e21) (ReplayFast.packedGroup 2 0x5eb05450b8840bce0dda00068178c1ac4000d02ef86898002205db065f000240bae0cba00048174c1a8c000502e783508001a05cb0541000240b8e0cb600048170c3444001102df832c85c4205bb06c30b8840b6e0a7a0000816cc195c000902d7832a85c4205ab))))
def a19 : List (Nat × Nat) := [(6,0x2fc02c4058010), (10,0xd6265d07f83c01c20cc064026412207903881b8060029), (11,0x4401e00b), (12,0x6b132e98d8aa80ff078038414009e04c81e40e202f01600a4040010), (13,0x7c02200f), (14,0xbc02200f), (15,0x7c01e00b), (16,0xbc01e00b), (17,0xbc01e007), (18,0xbc03e00f), (24,0xbe05e02e01600a0), (33,0x10005e02e01600a0), (39,0x17a0ad), (49,0x2c415a091), (52,0x2c415e0ad), (53,0x3c41620ad), (55,0x2c415a0a9), (56,0x1da0e5), (57,0x3b419a08d), (59,0x11a085), (60,0x34419a08d), (61,0x37419a08d), (62,0x33419608d), (63,0x9a049), (64,0x1b409a00d), (65,0x1c40a204d), (66,0x14409a011), (67,0x1d20e5), (68,0x3a41920c7), (69,0x3a41b20c9), (70,0x3a41a20c9), (71,0x17a0bb), (72,0x2fc1760b7), (73,0x2fc1760af), (74,0x1720a9), (75,0x3c41620a9), (76,0x2c4152091), (77,0x2c415e0a9), (78,0x112085), (79,0x3a4192089), (80,0x2fc17609f), (81,0x38414209f), (82,0x2fc14209f), (83,0x28413e091), (84,0x2fc15e09f), (85,0x9a049), (86,0xaa049), (87,0xca049), (88,0x92005), (89,0xaa04d), (90,0xca04d), (91,0x9a005), (92,0xca055), (93,0xaa005), (94,0xca005), (95,0x15c092047), (96,0x19c092047), (97,0x12408e007), (98,0x19c0ae047), (99,0x15c08e007), (100,0x19c08e007), (101,0x1a4092047), (102,0x1a40b2049), (103,0x164092009), (104,0x1a4092009), (105,0x2fc16e09f), (106,0x16c09a04b), (107,0x1ac09a04b), (108,0x13409600b), (109,0x1ac0b604b), (110,0x16c09600b), (111,0x1ac09600b), (112,0x17409a04b), (113,0x1b409a04b), (114,0x13409600d), (115,0x1740a204d), (116,0x14409a00d), (117,0x1b40ba04d), (118,0x17409a00d), (119,0x27c12208f), (120,0xa204b), (121,0xa2047), (122,0xbe051), (123,0xa200f), (124,0x96047), (125,0xde04b), (126,0x9600f), (127,0xde05f), (128,0xbe00f), (129,0xde00f), (130,0x5380dc05e028012808c00e), (131,0x1840a204d), (132,0x28413e099), (133,0x2bc13e08f), (134,0x1840a2049), (135,0x1c40a2049), (136,0x144092011), (137,0x1c40c2051), (138,0x1840a2011), (139,0x1c40a2011), (140,0x28413e09d), (141,0x3fc1be09f), (142,0x4041fe0f9), (144,0x3fc17e0bb), (147,0x4041fe0bf), (148,0x4041fe0e1), (149,0x3fc17e09f), (150,0x3fc17e0b7), (151,0x3fc17e0af), (152,0x4041fe0f1), (153,0x1840be05b), (154,0x4041fe0fd), (155,0x1840be057), (156,0x1fc0c205f), (157,0x1840be01f), (158,0x3fc1de0af), (159,0x1fc0be05b), (160,0x17c0b601f), (161,0x1fc0be057), (162,0x17c0ae01f), (163,0x1fc0be01f), (164,0x3fc1e20ef), (165,0x172099), (166,0x284132091), (167,0x10005f02f01700a0), (168,0x10005f02f01700b0), (169,0xe105f02f01700b0), (170,0x384142091), (171,0x4041fa0e1), (172,0x3841a2091), (173,0x3c41c20d1), (174,0xe106f03701b00d0), (175,0x4041c20a1), (176,0x4041e20e1), (177,0x3841a20c9), (178,0x38414209d), (179,0x384142099), (180,0x8002f81600a0), (181,0x1920b0050026412208e), (182,0x3fc1c20df), (183,0x1be0c7), (184,0x1be08f), (185,0x1be0d1), (186,0x1de0df), (187,0x1be0cb), (188,0x1c40de06b), (189,0x1c40de067), (190,0x1fc0e206f), (191,0x1c40de02f), (192,0x1fc0de06b), (193,0x1bc0d602f), (194,0x1fc0de067), (195,0x1bc0ce02f), (196,0x1fc0de02f), (197,0x2000fd07883b819a0b0), (198,0x1720b7), (199,0x2fc16e0af), (200,0x2c415e091), (201,0x2fc1620af), (202,0x3c41620af), (203,0x1de08f), (204,0x39c1ae0c7), (205,0x35c18e087), (206,0x3c41a2091), (207,0x3841a20cd), (208,0x34419a091), (209,0x344192091), (210,0x2bc12208f), (211,0x3c41de0af), (213,0x1de0d1), (214,0x1de0cb), (215,0x1de0c7), (216,0x1a208f), (217,0x18e08f), (218,0x19608f), (219,0x2e008003881b00be030), (220,0x1ba0d5), (221,0x37419a0cb), (222,0x3741a20cd), (223,0x3b41ba0cd), (224,0x1ea0d5), (225,0x1aa0c9), (226,0x1aa095), (227,0x1b20d5), (228,0xe406a0330190084), (229,0x32418e089), (230,0x344192089), (231,0x364192089), (232,0x1aa0cd), (233,0xba055), (234,0xb2055), (235,0x1a005), (236,0x19a0c9), (237,0x2fc07f03b01c40c203e), (238,0x1dc0de068032818c08e), (239,0x4041f20f1), (240,0x2c4142091), (241,0x4041f20e1), (242,0x1f20b9), (243,0x2fc17a0b1), (244,0x2fc1620a1), (245,0x4041720b1), (246,0x4041620a1), (247,0x2fc1720b1), (248,0x28413a099), (249,0x28413a091), (250,0x40417e0b1), (251,0x4041e20b1), (252,0x3c4162091), (253,0x17a09d), (254,0x1fa0bd), (255,0x2f41620a1), (256,0x40417a0b1), (257,0x3ac19a0cb), (258,0x33419608b), (259,0x3b419a0cb), (260,0x3b41a20cd), (261,0x28806402a0130090004), (262,0x14a085), (263,0x1ca0a5), (264,0x2e41620a1), (265,0x2fc1720a1), (266,0x40417e0b9), (267,0x4041fa0f9), (268,0x4041fa0f1), (269,0xaa015), (270,0x2a005), (271,0x12005), (272,0x40417a0a1), (273,0x4041720a1), (274,0x40417e0bd), (275,0x3641a20c9), (276,0x1a20c7), (277,0x1a20cb), (278,0x2fc17a0a1), (279,0x40417e0a1), (280,0x3641920c7), (281,0x192085), (282,0x39c1920c7), (283,0x32418e087), (284,0x3fc1de0eb), (285,0xd2065), (286,0x1ca085), (287,0x1ea0e5), (288,0x1ca0d5), (289,0xda065), (290,0x1aa085), (291,0x12a085), (292,0x39c18e087), (293,0xca025), (294,0x4a005), (295,0xea055), (296,0x35c1920c7), (297,0x3ac1b60cb), (298,0x36c19608b), (299,0x36c19a0cb), (300,0x3ac19608b), (301,0x2c413c09801600a003c018), (302,0xa10300078038018), (303,0x16209e03800b005001e), (304,0x16209e03800b805001e), (305,0xa104f8180038018), (306,0x10107881f80f8078), (307,0x1fe0be04f826812c08e), (308,0x5c010007103701b009a030), (309,0x2020ae03e01e00c002e), (310,0x4e826412c088), (311,0x9f04c8258128088), (312,0x8002ec15e0a9), (313,0x7082ec15e0a9), (314,0xb705782a815208e), (315,0x10007082f8176099), (316,0xe105f02e015e0ad), (317,0x2000e105f02f017009f), (318,0x7082f815a0a9), (319,0x8002ec13e099), (320,0xde05b827c13208e), (321,0x2020ae03f01f00c002e), (322,0x2020a803f01f00c0028), (323,0x20209e03f01f00c001e), (324,0x20209e03f01e00c001e), (325,0x2020ff04f01e00c001e), (326,0x2020ae03c01c00c002e), (327,0x20209e03c01c00c001e), (328,0x20209803c01c00c0018), (329,0x2020a803e01e00c0028), (330,0x2020a803c01c00c0028), (331,0x37c1a809f), (332,0x1a00c9054828012208e), (333,0x7602b415208c), (334,0x58010006102e013404001f), (335,0x1f20e706c0340192088), (336,0x7e83e81f20dc), (337,0x19a0c9), (338,0x5c0100071034012406002f), (339,0x5c0100071034018406002f), (340,0x5c0100071036018406002f), (341,0x4600d204901c0080032014), (342,0xf405d82dc148094), (343,0x2000fd07883b81d00cd), (344,0x1fe0ec07583281760aa), (345,0x5f80fe076037016c07c03b), (346,0xac04f021405801e), (347,0x2bc11e084), (348,0x3bc1c80af), (349,0xb603b017807c037014807c032011), (350,0x1ca0c9), (351,0x10005f02f016e0a0), (352,0x1ca0cd), (353,0x58010006102f0124040019), (354,0xbe05e02e0102031), (355,0x23803c0100074034005), (356,0x2fc07f03e81c407601f), (357,0x2c007f03881840b0020), (358,0x1fc0fa07403881b007601f), (359,0x6c0274132088), (360,0x10007c83d81ca0b8), (361,0x19a0cb05e028013a09a), (362,0x8002b41520a0), (363,0xf106682b415408c), (364,0xbc05802b4154085), (365,0x1980c804e0240038010), (366,0xff07e83b81bc0bb), (367,0xee05d82bc15a08e), (368,0x3fc1de0e4), (369,0xd0050024411c085), (370,0x10007c83941b00b8), (371,0x2e008003881b00d0030), (372,0x23807d030808003a005), (373,0xbc0500274134085), (374,0xdc05e0274134085), (375,0x3fc1be0d4), (376,0x4780fe03e010007c034011), (377,0x2c007f03e818403a011), (378,0x6e0274134099)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b8c3004000d056f85ff8001a0adb09390002415ae0002056b84be8001a0ad3097700004159e12ca000082b2c246c0001056384ab800020ac3093b00024157e1282000882aec2df42e21055b8b1685c420ab313550b884155e127a000482aac24c42e21055384b385c420aa3096d00004153e126e000482a6c24542e21054b80038152e12c6000082a4c2e94000d054784918001a0a8b091700034150e127e000482a0c4aec2e21053f86af800220a7b08f30003414ee10220006829cc23b400050537846b800120a6b08e90b88414ce101e00028298c23ec0005052f84838000a0a5b08f10003414ae121200048294c4d4c0009052780018149e121e00048292c242c2e210523857e800220a4308ff0b884147e12020002828ec23dc0005051b84f385c420a330b790b884145e11fa0004828ac238c2e210513840985c420a2313510b884143e27ca17108286c000c0a1b155900034142e182a00008284c35742e2105078469800120a0b00090282c356c2e21050380038140e185200028280c2434000d04ff86ac85c4209fb0ba30002413ee11b61710827cc355c2e2104f7847a8001a09eb08d90003413ce17f600068278c3554001104ef8b88813be1aa600088276c001409db00090276c2f742e2104eb84708001a09d308ef00014139e120600028272c2414000504e3847c8000a09c300010270c3544001104df80028137e11a21710826ec353c001104db846a8001209b30aaf00034135e11420006826ac4d3c000904d3857d8002209a30af900044133e001204cf85d085c42099b08e700024132e2e2204cb86a68002209930d4b00044131e182600028262c237c000d04c384048001a098308b70003412fe113e0008825ec201c000d04bb86a385c4209730d450004412de1a860008825ac000c096b14670003412ce101a00068258c202c000d04af85fc8001a095b0d410b88412ae0fce00068254c5194000d04a783f98001a094b089d00034128e113600068250c2f6c000d049f869d80022093b07e100034126e17b20006824cc2bc42e21049784ef85c42092b0aef0b884124e15da17108248c2f5c000d048f85cd8001a091b00090246c000c091b0d3700024122e0f6200008244c001c091307c300014121e0f7600068242c1f24000d048383db800020903079f0003411fe0fb61710823ec22fc000d047b8003811ee14720000823cc1e94000d047784498001a08eb07bd0003411ce117a00068238c2ddc0011046f83eb85c4208db07b30000411ae110200088234c002408d3087f0b884119e0f4200088232c22c4000d046383e08000a08c307a900024117e0f5e0006822ec1d9c0009045b83ba8001a08b30009022cc2b74000d045783bc8001a08ab0003022ac1dec000d045385cc8000a08a308af00034113e0006044f83c88001a089b077700034112e0f0200068224c1dac000d044783b78001a088b08ad00034110e0efe00068220c2e5c000d043f8001810fe0f160006821ec1da4000d043b845d8001a087308ab0003410de0f9a0006821ac1d940009043383c98001a086307850003410be0f3200088215c1df40011042983b180022084f00070213c30cc0005042586138001a08470b5100034108616b20002820fc000c083f0789000341076169e0006820dc534c000d041983a88001a082f07570003410560ea600088209c1d64000d041183aa8001a081f08b90003410360eb600028205c1d24001104098b1585c42080f070b00004101616aa00028201c1c4400110401843e85c4207ff0621000040ff6179e000681fdc4b942e2103f9800480fe615b2171081fbc1c4c000503f583868001207e70627000040fc60e12000081f7c20cc000d03ed84188000207d70707000440fa60e3a171081f3c185c000103e5830c8000207c70629000240f862c52171081efc1c64000d03dd830f8000207b7070f000440f66000a03d983728002207af16270b8840f560e2e000081e9c1d14000103d18b1285c42079f06e30b8840f360e0a000481e5c188c000103c9830d8001a078f0847000140f16138e000681e1c002407870d2f000240f061032000481dfc588c2e2103bd83a1800020777000501ddc1b84001103b983058001a076f084f0b8840ed616b6000681d9c58842e2103b1856b80012075f000301d7c229c000d03ad82f38001a075706df000240ea60c06000081d3c34b4001103a586958001207470d29000440e86104e000681cec17ec000d039982f880002072f0607000240e560bfa000481c9c17cc0001039182f580012071f05ff000140e360bee000081c5c17d400010389869380022070f000901c3c34942e210385836d800120707000701c1c211400050381856a8002206ff0889000340df60d72171081bdc1b642e210379843c8002206ef000501bbc1b5c2e21037582fc8001206e70d23000440dc60012037182f48001206df05c9000340db61072000681b5c172c000d036986078001a06cf0805000340d960bb6000481b1c2324000d036182ec8002206bf171101afc1c040001035d82eb8002206b705cd000440d660bc2000081abc17740001035582ef8000206a7171101a9c21dc0009035182e085c42069f06ff000340d3616ae000681a5c1bf40005034982d78001a068f06f7000340d160b8e171081a1c170c0005034186128001a067f05bf000340cf60c1a0000819dc001c06770bcd000440ce60da21710819bc17142e210335897185c4206670887000440cc60d9e00048197c1684000d032d86908002206570ad1000440ca60b5a17108193c169c000d032582d18001a064700070191c169400110321868f85c42063f12e10b8840c762c361710818dc21d400110319843985c42062f12b90b8840c56256e17108189c4b7c2e210311836585c42061f17110187c34740011030d856785c4206170d1b0b8840c26179200068183c208c000d0305841a8001a06070601000040c061a2e0008817fc2b2c001102fd82cc8002205f70bc5000340be610420006817bc2214000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bf8003816fe12e6000082dec001c0b7b09350000416ee1806000282dcc3064000d05b784a6800020b6b09110000416ce1296000082d8c00140b630ba90b88416be123e000682d6c305c000105ab8003816ae12ba000082d4c24cc000105a784af800020b4b095300004168e128e000082d0c24640001059f8a6b8001a0b3b09710b884166e128a000682ccc4fa40001059784b08001a0b2b092500034164e1292171082c8c38042e21058f86b0800220b1b095100024162e12d6000682c4c5474000105878aa28001a0b0b14d500034160e13d2000682c0c00040b030c2b0003415fe12b2000082bec30e40001057b8000815ee12f6000682bcc2f7c000d057784b7800020aeb0aff0004415ce28d2) (ReplayFast.packedGroup 2 0xbbb098f00034176e180a000682ecc26e42e2105d78b888175e131a000882eac58c42e2105d384d785c420ba3162f0b884173e129e000082e6c24b4000105cb848e800020b93000102e4c256c000d05c78497800120b8b095500034170e1702000882e0c4ba42e21))))
def a20 : List (Nat × Nat) := [(379,0x23c07f017808003e01a), (380,0x58010007f0308160092020), (381,0x2000fe076017808003e01a), (382,0x1e20ec07383401600a9), (383,0x24411e084), (384,0x3c41de0e4), (385,0x17603b), (386,0x3f81f407602f016808003e01d), (387,0x440092030014808002200e), (388,0x1fc06002f015008003e01a), (389,0x74108081f80e4070), (390,0x3fc1f20ee07203781a80be), (391,0xff07c83901a80be), (392,0xec06682b415209d), (393,0x10005f02f0170091), (394,0x5f02a413a091), (395,0x5f02b4132091), (396,0xfd06682b4154091), (397,0xff07583341760ad), (398,0xf105f02f01700a0), (399,0xbe05d82a4140091), (400,0x1cc0e406682ec15a0a9), (401,0x4981e683400bc050), (402,0x3761b0c0be01f), (403,0xeac70307201fc0de064), (404,0x4e826813208c), (405,0x2000ff072035017c0b7), (406,0x1e20e406682ec15a0a9), (407,0x3a01c5c0de02f), (408,0xd805c0280132085), (409,0x1ec0ee073832416e0a9), (410,0xbe05d82a4132091), (411,0xc805c822410c084), (412,0xd806482a413a099), (413,0xfe07d03880ec05e02d), (414,0x16e037), (415,0x5c0100071037013406002d), (416,0xfa07903881b007803201800a4048014), (417,0x58010006102f0170092020), (418,0x1e20ec07403841a00b0), (419,0x2e0080038813405e02d), (420,0x75638181c40de064), (421,0xfa079030812403a019), (422,0x9701c80c803e01b80c005e02a0090038014004), (423,0x25c03e01800bc054026), (424,0x3b584040f8078), (425,0x648274132096), (426,0x1f80e006603200f8060), (427,0x1f80f806603200f8078), (428,0x1f00cc06402600f0018), (429,0xbe05802bc1540a6), (430,0x17c0b705782a8152091), (431,0xb705902bc14c096), (432,0x1dc0e8073835c16e0a6), (433,0x8003f81f40ec03b010007c03a00e), (434,0x1c80d406602a4122089), (435,0x35881840be054), (436,0x6b106a01f40f206102a013405a020), (437,0xfe07d03c8134076037), (438,0x3f81f40f407902e00f8078037), (439,0x3f81f40f407902680f8078037), (440,0xf107203501a2084), (441,0x3841be0d4), (442,0x10007083781aa0d0), (443,0x788384122085), (444,0xff07883b01d00e1), (445,0xfd07c83a01c20c9), (446,0x7e83e41d00d8), (447,0x23c06101f007c02c011), (448,0x27c11e084), (449,0x2aa04401080500180080022008), (450,0xd505e028013a09a), (451,0xd405f027c13a084), (452,0x1a80be050027c13a084), (453,0x1980c804e0260038018), (454,0x1980c804f027003c01c), (455,0xeac70303881b40cc02d), (456,0x720330190095), (457,0x1980c805702a005c028), (458,0xfd07a8330190084), (459,0x2000fd07d03d019a0bc), (460,0xca04d), (462,0x75638185c01000710320134060029), (464,0x4780ae03e010007c03200e), (465,0x3901bc0d0065031815e084), (466,0xe406b03501900bc050027c13a094), (467,0x1a80be050027c13408e), (468,0xfa05f02ec154095), (469,0xc80540240112086), (470,0x58010006102c012404001f), (471,0xaa8110018008002200f), (472,0x548244114089), (473,0x7f83f416e0b0), (474,0x1d58e065540bf04781c808404001fc0c805701f008003e004), (475,0x7402b41520a6), (476,0x5c00e206b034014006002d), (477,0x7f83c41c20d5), (478,0xd5c065), (479,0xbe05c02c013e09d), (480,0x2000e106f036019a0a0), (481,0x2000f10740350160084), (482,0x5d008f02780ae03e011008003200e), (483,0x12f04001c40dc04901c00c0052024), (484,0x35883540c205f), (485,0x3fc1ce0be05c02dc164096), (486,0xb8050026412c085), (487,0xd8050026412c088), (488,0xf907082f817809f), (489,0xd5c085), (490,0x4e80f403e01e00ec06e01a), (491,0xf907082f817609d), (492,0x8003c41ca0b0), (493,0x2000f107603401600af), (494,0xd5057024005c010), (495,0x5f810007f03b017806e02f), (496,0xf907882f81780af), (497,0x10007c83a01aa0b8), (498,0xe006a82700c001c), (499,0xd5054027005001c), (500,0xd80648274132091), (501,0x1dc0de068032812e087), (502,0x3fc1d00e705f02dc1600a9), (503,0x5f810007f03e81ac0bc03e), (504,0x19a085), (505,0x192085), (506,0x15f81b00b8050026412800b), (507,0x2f008003c81d80aa038), (508,0xd405f027c12c091), (509,0xbe05c02bc13a091), (510,0x1c407c02f0150080022008), (511,0xf00700354120051), (512,0xe806482a4148091), (513,0x2000fd07083781b00cd), (514,0x1c08d5e16006a02000fa06102f0140092020), (515,0xf00380130090023), (516,0xff07882f016e0b0), (517,0xe105f027c12c091), (518,0x5f010007d03a013407800d), (519,0x3f81f40e203b010007c034011), (520,0x70235781840be054), (521,0x70235781fc0be054), (522,0x1c20de06e0324140099), (523,0x4780b603e01d808003e00e), (524,0x2200300100044018008), (525,0x6e01f00ec06002f016808003a00b), (526,0xeac7030bf02000fe07d032017807c03b), (527,0x2aa044009a030010004400c004), (528,0x3811abccba16006a032010007d03081780a0020), (529,0xe0617e07202000fe07d03301900bc03e), (530,0xaa814e037015c0a004900f806c02e004), (531,0xe046af08882000dc06102a013404000e), (532,0xf1074033415e0ad), (533,0xf1075837019a08c), (535,0xf9078838415e0a9), (536,0x74037681fc0de064), (537,0x2aa004401e004), (538,0xec05e02b4154085), (539,0x6af07001fc0be054), (540,0x4b80dc03e01b80bc052011), (541,0x2f016009203e01b807c032011), (542,0x17e04001fc0e603e), (543,0x2aa044009a0300148080022004), (544,0x25c07f01b80bc052011), (545,0x2c00c005202000c805002200c), (546,0x155022005001680a4040011), (547,0x4400a00300148080022007), (548,0x4780bc03e010007c02c011), (549,0x440092030010006402200e), (550,0x2200490180080022007), (551,0x1550220050018008002200c), (552,0x155022004901800b4040011), (553,0x2f808003f81f40ca03b), (554,0x2200300168080022005), (555,0x4400a0030016808002200b), (556,0x1920c705d82b413a084), (557,0x4b807c03b01800bc05a026), (558,0xf907b03a01aa0b8), (559,0x76a35781c40de064), (560,0x1e80bc05c02c8132085), (561,0x7203201680ac0540260120024004), (562,0x1fc0fa07101d807c03a011), (563,0x1d80e1066832813a08c), (564,0x5b82bc1540a9), (565,0xf906b832416e09f), (566,0x3581974098048), (567,0x31a02c405c02c), (568,0xc905782a412c087), (569,0x3b51abc2e008003e81c4092030), (570,0x1550220049018008003a011), (571,0x2e2076038819c092026), (572,0x155022004d0180080032011), (573,0x1ab8aa81100180080032011), (574,0x2aa014007603000e8064022009), (575,0x3801500a103000a003c018), (576,0x5f810007f03e81b80b603e), (577,0x1e009e038013009001e), (578,0x5c010007f03881b0060011), (579,0xd6217e04001fc0fa07a037015007c037), (580,0x155029c11004201b80bc04d0180080022004), (581,0x1ab8098048), (582,0x1c20de06b032413a099), (583,0x2fc07f03e818407602f), (584,0x1fc0ce04901b80a4048008), (585,0x2e8028403c018), (586,0x2e8028403c01c), (587,0x5d20508078038018), (588,0x2e80284038018), (589,0x18407c03000f8058022008), (590,0x5f80fe07a037015c07c037), (591,0x10007c83c415a091), (592,0x1fc0d604d01d80b404800c), (593,0x2c007f03e818409a020), (594,0x2fc07f03e81c40b603e), (595,0x5c0100071034019c0c2030), (596,0x4001f40e203e01d80bc05a011), (597,0x58010007103081700b6020), (598,0x4001fe0e406f02bc15208e), (599,0x2800dc06001f00c8050022008), (600,0x5c010007d03881a006002d), (601,0xe800e003881bc0c8060), (602,0x12405a0290100074032011), (603,0x1c80be05782a814c09f), (604,0x1c80be05782a814c084), (605,0x1fe0f907203781a80af), (606,0x4400920300178080032011), (607,0x1920b70578258110087), (608,0x440092030014808003e011), (609,0xeac71707503980e206f), (610,0xe2a0fe07e01f00e206f), (611,0x16104001f40e8061026808003a014), (612,0x2000ff07c83501760af), (613,0xe405f02bc15a084), (614,0x1700b605802b8152085), (615,0xcd0548274122084), (616,0x1920b00568280122084), (617,0x1a00b00500244118084), (618,0x1f20e505b02c015c0a9), (619,0x220049018007c032011), (620,0x75638185c010007d0388190092030), (621,0x8003e41e80f006c03201700a8), (622,0x10007c838419a0a0), (623,0x68833415a0a9), (624,0xcd05f02dc1600af), (625,0x6af0b803f8100071036014006002f), (626,0x2e008003881940a0030), (627,0x2e008003881b80ca030), (628,0x25006501c00c0052026), (629,0x6af07f01c40de064), (630,0xfe07c838413c099), (631,0x1000708350192099), (632,0x1a80be05b828013e084), (633,0x4001fc0ec07102680bc05a01f), (634,0x3700f806e02f01680a4032011), (635,0x702357858010007d0308140040019), (636,0x3fc1f20e406f035016e036), (637,0x2000e106f0360192091), (638,0x2000fe070835414009e), (639,0x2000e106f03601ac09d), (640,0x2aa00bc01e004), (641,0x55408802100a00300168080032011), (642,0xe405f02bc152084), (643,0x10007c83c01c80cc06402e0150084), (644,0x3b81c80be05782a411c084), (645,0x6b10be01fc0fa07103501980ac03c), (646,0x6342bf04d825c12805b02b815008403700f8070030), (647,0x3bc1c80b605702b41560a9), (648,0x1d00e605b02b815a0a9), (649,0x6e027413208c), (650,0x1dc0eb05f02bc15a08e), (651,0xd0058024411c085), (652,0xee05b82bc15208e), (653,0x5d006e0230038018), (654,0x2c008003081540a0020), (655,0x2c008003081780aa020), (656,0xbf45d107602a8058028), (657,0x19a0b00568280122084), (658,0x7602b41540a9), (659,0x197c098048), (660,0x2000f907b03241600a9), (661,0x1b20c9058028012208e), (662,0x39f1c540fe06f), (663,0x17f04001c40dc06102f0134060020), (664,0x17f04001c40dc06102f0124060020), (665,0x25806c01e00c005a005), (666,0xdb0668274132091), (667,0x4001fc0f907283841700b6), (668,0x25003801800a404c005), (669,0x37601fc0be054), (670,0x37601840be054), (671,0x1c80b005782b414c08b), (672,0x8002f815a0a9), (673,0x1a20cd05e02c015a0a4), (674,0x358817c0a801f), (675,0x6b103781a40c802f), (676,0x25c07101b80bc05201f), (677,0x1ab822002f014807c032011), (678,0xf906482a4148091), (679,0x1920b805802a414c0a4), (680,0x1980c804c0240030010), (681,0x31a02fc06c02e), (682,0x4001780b8058008403e01d), (683,0x19a0cb05e02c015a0a4), (684,0x19a0ba04e826412208a), (685,0x10007082f817009d), (686,0xf9070833413e091), (687,0x1e20ec07403401600af), (688,0xf107703941a00b0), (689,0xd5c0e5), (690,0xd5c005), (691,0xd5c055), (692,0xd5c0d5), (693,0x1ab80a2011), (694,0x1a20c905c02c01520a4), (695,0x4001840bc04901800bc032011), (696,0x3c819c09203e01b80c005e00e), (697,0x4001e40e807103380ec06e02f), (698,0x37817c0bb050027c132084), (699,0x35819741980c8), (700,0xec06e02f01680a403e008), (701,0x1ab82e008003881b80d8030), (702,0x3ab1c0cd6065d0b802000f2071037014006002f), (703,0x6b032e85c022008003881b80a002f010007402200e), (704,0x7563819ac0cba17004001c4060029), (705,0xba0090037014007c03701780a4040019), (706,0x71034014006e02900f806402200e), (707,0x381839010007f03901c40c805e02800f805e011), (708,0xd5c0b6037013007c03001780a404800e), (709,0x63405b02b815008003f81e40bc016), (710,0xf907b03941c20b8), (711,0x1fe0f907203841a80be), (712,0xfd07c83b01d00c9), (713,0xff07e83d01b80bb), (714,0x3381600a004901800bc052008), (715,0x44009a030016804401c008), (716,0x3541780ac0500274120084), (717,0x35885801000790308150092020), (718,0x76b07603700f8078), (719,0x7102f00f806e029010007c032011), (720,0x1ac0cba0d5), (721,0x1ac0cba085), (722,0x1ac0cba005), (723,0x1ac0cba065), (724,0x1ac0cba055), (725,0x35819740e2051), (726,0x70232e858010007d03081780a0020), (727,0x1c40ca03e01d80bc05a00e), (728,0x5d006a82ec13e01c), (729,0xcbe0d5), (730,0x2000f907803541700a8), (731,0xcbe0e5), (732,0x6b103c81c40c806102a0124060020), (733,0x4001840aa05001e008003a00c), (734,0x35819740c2051), (735,0x1ab80c2051), (736,0x10005e02a4140091), (737,0xf6073832415e0a9), (738,0xeac7030b8039010007903881b809a030), (739,0x8003f41d80e40660320178084), (740,0x35819740a2011), (741,0x1ac010a065), (742,0xcbe065), (743,0xcbe085), (744,0x10007f82f016e0a0), (745,0xff07083781aa0a0), (746,0x7f83f416e0a0), (747,0x7f83c41d8091), (748,0xf107082ec15209f), (749,0x3e81d00e206102f017005a019), (750,0x702357817c0a801f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13fd0004420f629c20002841dc31ec00010839867a85c42106f0c490000420d6189a00008419c335c2e2108318a3f8001a105f0cd10b88420b618a600008415c324c000108298003820a618ba00028413c326c0009082589bc8002210470cb100044208619560008840fc33cc0011081d865780022103713010004420662e220819866280022102f0001040bc31bc0011081580038205618ae00088409c3214000d081186278001a101f1539000342036198e00068405c332c000d0809866685c42100f0cfd000442016193217108401c32d42e210801865285c420fff164d0b8841ff619f2171083fdc5c440ff712fd000441fe6000207f9864b8001a0fef1371000041fd619aa171083f9c333c2e2107f1863585c420fdf13fb000441fb6255e000083f5c32dc001107e989b6800220fcf0c8b0b8841f961922000483f1c31d4000907e1800381f8626d6000083efc31cc000907dd865d8001a0fb7147b000041f6628f2000083ebc4a7c000d07d5800281f56258e171083e9c00240fa70bed000241f46000207d18589800220f9f0d87000441f36167e000683e5c2e44001107c985a485c420f8f0b3d000441f16000207c58593800220f871369000241f0626ce171083dfc4fe4000d07bd800081ef6162e000883ddc5374000d07b98b2485c420f6f0bf3000341ed6164a000083d9c2c7c000d07b185e185c420f5f000703d7c000c0f5f1523000241eb61676171083d5c51dc000d07a986068001a0f4f13f7000341e96000607a58a9b8001a0f47000103d1c2c6c000d07a185f78001a0f3f1365000041e76162a000883cdc00140f370d85000441e661682000683cbc360c001107958594800120f270b2b0b8841e461b02000883c7c35fc0011078d8598800220f171669000441e261696000683c3c591c2e21078585a385c420f070b210b8841e0600020781858c800220eff0b23000241df627ea000683bdc2fc4000d0779800081de6169a000683bbc2c74000d077585df8001a0ee716450b8841dc60002077185e08001a0edf0b2f0b8841db62c86171083b5c00240ed70b330b8841da6000207698587800220ecf0c3d0b8841d962c82171083b1c2cb400090761859b85c420ebf000103afc2c440011075d85528001a0eb70bbd000341d66000a0759800181d661582000683abc2eec00010755861b8001a0ea70d77000441d461846000683a7c001c0e9f000303a7c54840009074d800081d361572000683a5c30840005074985f5800020e8f1473000341d16000a0745855a85c420e8714db000341d0615360006839fc2dc42e21073d86ba800220e7712c30b8841ce62c7e1710839bc00140e6f0a7d0b8841cd6155600028399c307c00050731800481cc6186200048397c2a8c000d072d85c785c420e570a7f0b8841ca6185e00068393c30740001072585598001a0e470a99000341c86157a0008838fc2a3c0001071d854a800220e370d730b8841c66000a0719853d85c420e2f0be9000041c5626be00068389c2a7c000d0711800081c46183600068387c547c0001070d8550800120e170a810b8841c2600120709800281c261ae217108383c00140e0f0d6f000441c1628e200068381c302c000d07018b1e85c420dff135d000241bf615621710837dc2a5c000906f98541800020def0b8b000441bd6176e00008379c2db42e2106f18b1d85c420ddf0b890b8841bb61ada00088375c35ac001106e98548800220dcf0d690b8841b96000206e589ad800220dc712f70b8841b86176a0008836fc2aec000106dd8561800020db70a93000041b66156e0006836bc2a1c001106d585d985c420da70abf000041b4626b217108367c2a9c000906cd800481b36176217108365c2aa4000d06c98523800020d8f0a71000141b16142e00008361c00240d87146f000241b0613ea0004835fc282c000d06bd800081af614660006835dc295c000906b9850f85c420d6f09f7000041ad6144e00068359c2934000906b1896085c420d5f13f1000241ab61ace17108355c4fbc001106a986b2800220d4f0a350b8841a96161a00048351c292c001106a1800481a8621e60004834fc5c440d3f12f5000241a7614d21710834dc27cc2e210699852885c420d2f0a630b8841a562c7217108349c00240d270a230b8841a4613fe17108347c299c0005068d85158000a0d170b87000341a260002068984fc8001a0d0f0b0b000041a16148a00008341c27ec000d068185048001a0cff0a010003419f6141a0006833dc2c2400110679851685c420cef0a4f0003419d614e600068339c2994000106718508800020cdf00070337c29640001066d8507800020cd70a250b88419a6147617108333c358c00110665800281996146e17108331c29b400090661851e800120cbf16370b8841976160a1710832dc00240cb70b0300024196614de1710832bc51b40001065586048001a0ca700010329c30d4000d0651800081946142a00068327c27bc2e21064d85b585c420c9709fd000341926175a00068323c294c000d06458a6c800020c8709ed0b8841906145e1710831fc28140001063d852a8001a0c770b010b88418e614060006831bc4ab4000906358b88818d613e200008319c2864000d0631853585c420c5f0a210b88418b6257e17108315c28a42e21062986168000a0c4f0981000141896132e00068311c2644000d062185f18000a0c3f0b8500024187613260006830dc26842e21061980038186628d60000830bc26cc0001061584db85c420c270c070b8841846135200088307c4af42e21060d8b1a85c420c1709a700044182627da00068303c267c0005060584cd800020c07098b0003418061756000082ffc2f84000d05fd8004817f6130e171082fdc4bb42e2105f984d28001a0bef09bf0b88417d6000a05f58004817d61332000682f9c2614000d05f184d58001a0bdf099d0004417b6132a171082f5c26c42e2105e984dd85c420bcf16330b884179627d6000482f1c4bac2e2105e18002817861312171082efc2e0c2e21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x68443c5494000d088586608001a11070cbf000342206191a0006843fc4e0c000d087d86518001a10f70005043dc32242e210879865e8001a10ef0007043bc40742e21087586618001a10e70c430003421c619c200068437c32e4000d086d8a0185c4210d7164f0b88421a618e200008433c31840001086586438001210c700090431c316c000908618002821861c7a1710842fc31dc0009085d80028217628020008842dc4ffc0009085980018216619ba0004842bc31e42e210855862a8000210a7137f000442146193a00008427c4df42e21084d862380002109700010425c3284000d0849862080002108f0c45000042116260600068421c4dec2e210841800382106208a0000841fc5c44107f) (ReplayFast.packedGroup 2 0x8a58004822961c8a00048451c37d42e2108a1870785c42113f0e110b88422761baa0006844dc39fc000d08998a038001a112f0ea9000342256000e0895873e8000211270ebb00034224600020891873c85c42111f0cdf0003422360006088d862f8001a11170cad00034222618b2))))
def a21 : List (Nat × Nat) := [(751,0xf107083701b0091), (752,0x668274134099), (753,0x10005e02c0132091), (754,0x4001f20f40648280132094), (755,0x8002c013a099), (756,0xd8050026412c094), (757,0x6c03201500a004c8250120084), (758,0xd00488238118088), (759,0x1f20f606f035c192096), (760,0x44009a030010007402200e), (761,0x3e813406002d010007402200e), (762,0x8003841aa0a0), (763,0x3841aa09f), (764,0x5c010007103701b00d004d), (765,0xf405902b4152094), (766,0xff07883b01a00b0), (767,0x1f40f206102f013405a019), (768,0x27407d03580ec06e02f), (769,0x4780c203e010007c03400e), (770,0x1bb00b4056), (771,0x580258080030817809a03c01800b4052020), (772,0x1fc0fa07a03c816007c037), (773,0x1fe0fd07883a01a00b0), (774,0xff07e82e014009f), (775,0x8002a413a091), (776,0x1fa0ec06d834019a08c), (777,0x7c03841bc0db0680334190098), (778,0x4001fc0fd07a037c1b80ba), (779,0xfc06603200f8065), (780,0x1ab80fe07d03c80ec06e019), (781,0x10005e02e007e021), (782,0x58010006102e0124040019), (783,0xd505d828013e09d), (784,0x1b809a03b01b80bc05a029), (785,0x2c008003081700b0020), (786,0x2c006102e015c032011), (787,0x2f808003e81940b803c), (788,0xc680b605602a009203e01d80c005e00e), (789,0xe805b82bc1520a4), (790,0x7f838415e091), (791,0x1f20f107703b01d00af), (792,0x1dc0b005782a813e08e), (793,0xd5e11e07003500a803e010007c02c00e), (794,0xd5056028013a090), (795,0x2b01500a5), (796,0x5d004f027012006102e016007c03b), (797,0xba00a104f00dc038017), (798,0x16c07602f00f806e026010007c02c011), (799,0x197c1980c8), (800,0x73f08083840fc07c), (801,0x35884040fc070), (802,0x6b032e81f40f206102f014003a019), (803,0x1f40f206102f013405a020), (804,0x2e007d03c81c405a029), (805,0x6b108f01580a803e010007c03a00e), (806,0x7402b4152088), (807,0xd805b827c132094), (808,0x3581974aa81100180080022008), (809,0xeac70335819742e008003881b806002d), (810,0x3e81e40ec07103701a009a038), (811,0x35819740dc03b01b80bc05a029), (812,0xec05802b41540a4), (813,0xd0058028012208c), (814,0x17402000be05c02c003c01c), (815,0x10007f82f016e0b0), (816,0x1920b805802b41520a6), (817,0xe505e02c015a0aa), (818,0x3901a809d04d026412c084), (819,0x1fe0fa07b03901a80be), (820,0xfd07d03c41d80dc), (821,0xf106682b415208c), (822,0xf007281c0098048), (823,0x3581974aa811001800a4040011), (824,0xcbe055), (825,0x197c0b4056), (826,0x5f810007f03d01e407c037), (827,0x2480f806e02000f8068032014), (828,0xfd07c83ac1b80cd), (829,0x19a0a00488230110084), (830,0xeac7032aa04b80c803e01780b4052004), (831,0x75638181bc0c802f), (832,0x76a35781bc0c802f), (833,0xeac6af07801fc0de064), (834,0x5550540130090028), (835,0x1da8aaa0d5), (836,0x35819742c008003081780b0020), (837,0x6af07f01840be054), (838,0x23805501d808003e01d), (839,0x2f008003c81d80ca038), (840,0xcbc0bf05b80e806c02e), (841,0xff07083601a00a0), (842,0xfd07082f81700a0), (843,0xfd06d82ec13a099), (844,0x7e83e41ec0e8), (845,0xff07c83d01b00b7), (846,0xad055029012208c), (847,0x7c83c41aa0a9), (848,0x1c80d405802a4140091), (849,0x100070836013e091), (850,0x3a016e0b00548244114084), (851,0xb605802b8152085), (852,0x1a80be050027c132084), (853,0x3681a809f04e826410c084), (854,0xe606682b415209d), (855,0x3fc1fa0f907703781ae0a9), (856,0x5682a414c088), (857,0x10007e83941b80bc), (858,0x5c0100079038812406002f), (859,0x19742c00e004001780aa020), (860,0xf706b8280132094), (861,0xb805802a414c085), (862,0xeac70305702140e206f), (863,0x1da8d5e55409701c80c803e01d80c005e004), (864,0x10007c83941ae0b8), (865,0x3c41d80e80720350160084), (866,0x1ac0cba0e5), (867,0x6b103881a80d2029), (868,0x9a005), (869,0x2e008003881ac09a030), (870,0xf105f02bc154084), (871,0x10007e03c41dc0e706882c01580a9), (872,0x1fe0f907203781a80b7), (873,0x197c1f20b705802b4152099), (874,0x1fe0e405782a4122084), (875,0x1fe0be05802bc154091), (876,0xd625d004f021001e004), (877,0xd840d4), (878,0xcbe005), (879,0x1ec0be05c02dc1640a6), (880,0x2000ff07e83901a80be), (881,0xfd07c83bc1c80c9), (882,0x65f08003f41e20b0), (883,0x3e41e20ee072034019a0b0), (884,0x1f40ee07603ac19a0aa), (885,0x1f20e406f034019a0b005682a411c08b), (886,0x1fa0f907083781b40cd), (887,0xff07e83d01d80db), (888,0x17481700b0050827c02a010), (889,0x7e83e41d60dc), (890,0x1fe0eb05f02ec1640ad), (891,0xff07e83ac19a0aa), (892,0x1f40be05e02ec15409a), (893,0x1f20f10748350198084), (894,0xed60fd07b01c40d2049), (895,0x1780ba050027813a085), (896,0xbe05c02bc15a0a0), (897,0x4001fc0f2037017808003e019), (898,0x2f013407c03b018007c03a011), (899,0x2000fd07083501920a0), (900,0x2000f10720350152084), (901,0x1b20d606a0320142091), (902,0x1ec0ee07383641920a6), (903,0xcbe08003c81d00d006102f0124070020), (904,0x35819740fe07d03c81b8076037), (905,0x5d01fc0fa07101d80b403e01a), (906,0x23c07f01d807c03a011), (907,0x37419a0b00540280130091), (908,0xc904f8274132087), (909,0xe106b027412808c), (910,0x3b81c20d0065031815e09f), (911,0x197c0d4066), (912,0x1ec0de06b8324132096), (913,0x4b80ce03e01800bc05200e), (914,0xd6217e072035010007f03c81900a803e), (915,0x65f0b881fc0fa0790388124078038), (916,0xd6255408f02100a803e01b808003e004), (917,0xff06b02fc12e086), (918,0xe10508078030010), (919,0x4001e40ec07103601a00b0030), (920,0xfd07c83c41dc0e806a0340190084), (921,0x17808c02000f20740248080032014), (922,0x2f008003c81940b0038), (923,0xba05702b4122085), (924,0x10005f02f015e0a9), (925,0x8002b4132091), (926,0x1a80be05d828013e084), (927,0x5682a411e084), (928,0x5f810007f03d01ac0bc03e), (929,0x6b10bf035010007f03e81900a803e), (930,0x7e83e41a20c9), (931,0x3e81c40c205e02680c005e020), (932,0x197c2e007f03e81c40a0030), (933,0x7d03d01e40c205e0280134078020), (934,0x197c0c2051), (935,0x32f858010007f0308140040019), (936,0x8003f81b80c205902b80f803e011), (937,0x6362e8839017c08e04200b8058028), (938,0x1c08d8611e06d03580bc03e00f807403200e), (939,0x27406b01d80dc03e01d), (940,0x197c0e2051), (941,0x23e06702c015c06e01f), (942,0x31a04001fe0ee06f02d813c09c04c024007c03b), (943,0x65f08003e41e20b0), (944,0xfd06682b415208c), (945,0xd505e028013a08c), (946,0x10005e02e015e0a0), (947,0xba010005782a413e01c), (948,0x65f07e83c41c20b0), (949,0xe105f027c12c08e), (950,0xfd07082e01600a0), (951,0xe106482a413a099), (952,0xfe07803800de060), (953,0x10007882e015a0a0), (954,0x2e0080038819c092030), (955,0x5f80fe079038817807c037), (956,0x6ae0b802000f2071037014006002d), (957,0x5f810007f038816c07c03b), (958,0x5c00f207103701b009a030), (959,0x7203301900b80500264110084), (960,0x197c1a2091), (961,0xff07c83a01ae0c9), (962,0x1d80ea05d02b815a0a9), (963,0x10007882f01520a0), (964,0x4b80fe03e01800bc05400e), (965,0xee06b83401940b8050026412808e), (966,0x1d00d80680324132087), (967,0x1c80bb05802bc13e084), (968,0x1c80be05802bc15a084), (969,0xed60f905f02c014007c), (970,0x1a00b0050027c122088), (971,0x7202f81600af04200e806c02c), (972,0x3c817809203e01b807c032011), (973,0xe406f03501940c806302bc122084), (974,0x1dc0be05802bc14c084), (975,0x1f20e705f02dc1640a6), (976,0x5f810007f038815c07c037), (977,0xcbe17e04001fc07c03b), (978,0xaa808003e81e40e206e02680a4022008), (979,0x1f40e204901780a404c008), (980,0x3c81c40c205e02c00bc05201d), (981,0x2aa05200d00580248044014004), (982,0xb704f8264128088), (983,0x32f85800fe07d03081500a0020), (984,0xe060ad05002040fe07d), (985,0x5f810007f03c817806e02f), (986,0x19741fc0cc06402100e206f), (987,0x1fc0d003b01b80bc05a029), (988,0xf105d82e014009f), (989,0x6b109701b80c803e01780b405201f), (990,0x65f05802b4140091), (991,0x4b80dc06701f00bc052011), (992,0x1fc0fd07c832413e099), (993,0x1700b60500278132085), (994,0xd6065d0580280132091), (995,0xf10578244118088), (996,0xbb04e826411808b), (997,0xcd0500244116088), (998,0x4b80dc03e01780a804c01f), (999,0x3b81a80d005f028013e084), (1000,0x65f07e83c41c20a0), (1001,0x19a0cb0500264122084), (1002,0x2c415e0a5), (1003,0x1d58e066af072038016c08003f81900ae03e01c00dc064016), (1004,0x4001fc0fa06e02f00ec06e01a), (1005,0x3e81b80d603b01b80c005e00e), (1006,0x5c00f2071037013406002d), (1007,0xe505e02e0164094), (1008,0xf007002400e0051), (1009,0x10007e83e81aa0bc), (1010,0x7203301900bc05c02c8148084), (1011,0x1f40bb05902bc15403a), (1012,0x1fe0eb072035c1760b7), (1013,0x3fc1de031), (1014,0x1c58d6065d), (1015,0x4001fe0e406f035018e0be), (1016,0x63607882c405c028), (1017,0x38016209c03000b005001c), (1018,0x5fa2e882c4058028), (1019,0x1ae0be05c02dc1640a6), (1020,0x32e83c00a2011), (1021,0x5d82bc15a0a9), (1022,0x3581a1c15a0a904e81f40e206d), (1023,0xfd07082f817009f), (1024,0x1fe0d4050027c13408e), (1025,0xff07e83d01d80bb), (1026,0xe105b827c13208e), (1027,0xe105802b4132091), (1028,0x6c0274132096), (1029,0x35884780a803b01b808003e00e), (1030,0x44009a030016808002200e), (1031,0x155025c072037019007c03701800bc05a004), (1032,0x73f07f03c00de06b), (1033,0x5f810007f03e81d807c03b), (1034,0x2c008003781840b0020), (1035,0x6ae08003fc1fa0be), (1036,0xe405d82bc15a084), (1037,0xcd05802a4140091), (1038,0x3401600a004e824410c084), (1039,0x2000ff07d03b81a80be), (1040,0x17401a80be050021003c01c), (1041,0x37817c0b704f8268114084), (1042,0x2000ff07e83e41c20c9), (1043,0x1920c705c02c015a0a9), (1044,0x17004001c40ca030), (1045,0x38119740b4056), (1046,0x19741ac0d40308164098019), (1047,0x2fc02c4058028), (1048,0x4001c40d803e01800bc04c011), (1049,0xba40a10480078038010), (1050,0x1cf80d4066), (1051,0x65d07001a80cc060), (1052,0xec05802b414808c), (1053,0x1f40be05d82bc13408b), (1054,0x55408e016c07802000e8064022006), (1055,0xba00ff06a027410801e), (1056,0x32e83f81f80f0070018007c030), (1057,0xdda10103e01e00e4070), (1058,0xf005b02400a2036), (1059,0xae042813009002e), (1060,0x65d07801c00d4066), (1061,0xf00700330120051), (1062,0x19741f007103501a40cc04c), (1063,0x1fe0fd07703901c209f), (1064,0x1ca0bc05c02c015a0a9), (1065,0x1ce0e405782b415208b), (1066,0x66827c122031), (1067,0xfd07d03c419a09d), (1068,0x1978bf20af055829c074036), (1069,0x39c18c0a904b024411c087), (1070,0x1c80d405802b4140091), (1071,0x10007e83e81ca0bc), (1072,0xf10708330190091), (1073,0x4001f20f407383801900c7), (1074,0xe505e02c015a08c), (1075,0x1ce0c705f02e016e0b2), (1076,0x19741ca055), (1077,0xff07c82f81780b0), (1078,0x3b81c80af054827c11c084), (1079,0x4b80dc03e01800bc054011), (1080,0x25c07101f00bc046011), (1081,0x4b80dc03e01800bc052007), (1082,0x4b80dc03701800bc054011), (1083,0x174814202f011004801e004), (1084,0xd6255409701b80c803e01b80c005e004), (1085,0xf105b02b8152085), (1086,0x3080f806e03000f8064022008), (1087,0x2c007d030812403e019), (1088,0x23c05b01b808003e00b), (1089,0x5c010007903881b8092030), (1090,0x6af0b803e01000710370134060029), (1091,0xcba170066032010007903881b80c8030), (1092,0x1fc0f003801840be054), (1093,0xeac7030b80390100071037012406002d), (1094,0x35785801fc08003081600a0020), (1095,0x4780b603e01d808003e011), (1096,0x7f83841aa091), (1097,0xd5e11e070015007c03b010007c03a00e), (1098,0x6a82780c205f), (1099,0x58010006102f0160040011), (1100,0x1f40f207102c00e005a029), (1101,0xf006603200c2051), (1102,0xd60170066032010007903881b806002d), (1103,0x6362e882c405c02c), (1104,0xc6c5d105882a005c025), (1105,0x5d82dc160021), (1106,0xe406a0344122084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad58b8882b561e8a00008569c001415a700090569c3be42e210ad1800082b46295217108567c3cac2e210acd800382b361fbe00008565c3cc42e210ac987c285c42158f00010563c529c2e210ac5800282b161f3617108561c3d6c2e210ac187e68001a157f0fcb000342af62a7e0006855dc50cc000d0ab987bb8000a156f0f0f000042ad61f5a00008559c4eac2e210ab187a485c42155f0f710b8842ab61d9e17108555c0004155714ed0b8842aa61e0e17108553c3bb42e210aa587ca85c42154717110551c3bac00010aa18a5285c42153f0f0d000042a761f760004854dc3c2c00010a99800282a66264e1710854bc5c44152f0f65000042a561ea600008549c3b6400010a91877a8001a151f0f5d000042a362e220a8d800082a361f2e00088545c3d9c00050a898a9e8000a150f0fd7000342a16275217108541c3ee400010a8187bc8000a14ff1711053fc3e0400090a7d8b88829f6264a0004853dc3f7400010a7988748001214ef16590b88429d61f4a00088539c3d8400090a718a1885c4214df00010537c528400110a6d8b88829b6264600048535c001c14d70f3b0001429a6000e0a69879c8000a14cf0fa90003429961f7a00008531c001c14c70edf0000429861faa0006852fc404c00050a5d87c585c4214b70f130b88429662a760002852bc3bfc2e210a5587b985c4214a700050529c52742e210a5187a885c42149f17110527c526c00090a4d879685c4214970fc90003429262e220a49877180012148f142f0b88429161f4200008521c5c4414870ee90002429062e220a4187b680012147f0f470b88428f61dc21710851dc4c842e210a3987d980022146f0fd90b88428d6000a0a35878485c4214670f3f0b88428c61f4600008517c3ca400010a2d87938000a14570f410003428a61e6600048513c0014144f0f570b884289600060a2587ed8001a14470ee70000428861ed20000850fc50b400010a1d87d38001a143713a500004286628560000850bc3f9400010a1587c985c4214270f430b8842846274600088507c0024141f0f9f000242836000a0a0d87bf80022141700050505c3c1400110a098b2b85c42140f0f870b8842816000a0a058a4b85c4214070f190b8842806263e171084ffc4c742e2109fd87b785c4213f712d30b88427e61ec6171084fbc3f142e2109f58002827d61f9e000884f9c001413e70f4d0b88427c6000a09f187f085c4213df000904f7c5254000909ed87d78002213d7000504f5c3edc001109e98000827a62636000884f3c002413cf0f890b88427962e2209e5878a8002213c7000904f1c001413c714290b88427862e2209e1877e8002213bf171104efc3e44001109dd8002827762e2209dd87978002213b7000904edc4e842e2109d9800482766000a09d989cf85c4213af000904ebc3e742e2109d5876885c4213a7171104e9c509c000909d187c185c42139f0f250b88427361ed6000084e5c3cf4000d09c9875c85c42138f0d9d0b88427161c8e000484e1c37342e2109c1871f85c42137f171104dfc4c64000909bd875385c4213770e6f0004426e61b56000884dbc3944000909b586e885c4213670ec90000426c61d6e000284d7c3694000d09ad8002826b61ba6000884d5c38dc2e2109a986e780012134f171104d3c508c000109a58a1085c421347000904d1c39842e2109a18002826861c66171084cfc0024133f0e490b8842676252a000484cdc5c441337141f0000426662e22099989ce80002132f171104cbc376c00110995875f85c42132714930003426462caa000084c7c4e6c2e21098d86d78002213170dbb0b88426262e22098989cc80012130f000904c3c0004130f141d0b88426160012098586cd85c42130714910002426061cb2000484bfc523c0009097d8000825f61d62000684bdc3a542e21097986ca85c4212ef0e0d0b88425d61bbe000084b9c38e40009097187298002212df14190004425b62e22096d87178000212d70da90004425a6000a0969871d85c4212cf13150b8842596282e171084b1c001412c714150b8842586001209618002825861cee171084afc000412bf0dbf0b88425761cae000484adc370c0001095986e38001a12af0e690b88425562ca6000084a9c002412a714130b88425461b8a000684a7c0024129f0de30002425362822000884a5c4c4c2e210949896785c42128f000504a3c37ac2e21094586db8001212870de90b8842506000a094186da85c42127f1711049fc38d40011093d872085c4212771711049dc376400110939875780002126f0e9f0b88424d61d6600088499c393c2e2109318b88824c61c8600048497c37e42e21092d87568001212570e5b0001424a61d0600008493c503c2e21092586f8800121247140d0004424861bce0004848fc0014123f0e550b88424761d8a1710848dc37242e21091980028246629ce1710848bc4e542e2109158002824561c6200088489c002412270e6b0b884244600120911875185c42121f0e230b8842436272600088485c00041217140b000442426272217108483c0014120f148b0b88424161cea00008481c000c120715290003424061b620000847fc36cc000108fd873d8000211f7138f0002423e6000208f987508002211ef0e6d0003423d61b5a00028479c367c000108f1872e8000a11df0def0003423b61bae00068475c36e4000d08e986cc8000211cf0eab0001423961d2e17108471c3774000d08e1876585c4211bf14e30003423761d4a0006846dc37dc2e2108d9876685c4211af0ebd000342356290e00068469c39cc000d08d1872680002119f0dbd00004233620ca00088465c4e2c000908c9873180012118f17110463c4c3c001108c58b2885c4211870e9b0b88423061d161710845fc399c000108bd8732800021177130d0b88422e6000a08b98a4285c42116f0dcb0002422d6281200008459c0014116700090459c397c2e2108b186f280012115f13890002422b61ce217108455c37842e2108a989c380002114f17110453c37cc0001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7058bc3b5c00010b15800182c561e9e00048589c3d2c00010b1187ac8001a161f00050587c50ec2e210b0d89948001a16170f5f000042c2600060b0987e380012160f00050583c52b42e210b0587e98001216070fc3000342c06276a1710857fc3e6400050afd879b8000a15f713b3000342be61fa20006857bc3b542e210af5879a8002215e70fe3000042bc6000a0af1876e85c4215df17110577c52ac00010aed89d885c4215d70edb0b8842ba600020ae9877b85c4215cf00010573c3dd42e210ae5800082b96275e17108571c000415c714390b8842b8600020ae1877985c4215bf0001056fc4eb42e210add87bd85c4215b714370b8842b662e220ad9877d8002215af0001056bc50d42e21) (ReplayFast.packedGroup 2 0xb35800282cd620fa00088599c4ee400110b31800082cc6296200088597c000c165f14ef000342cb61efa00088595c3ed400090b2987728001a164f0ef10b8842c961da600028591c52bc00050b218aa48001a163f1551000142c761e220000858dc3c5c00010b198aa38000a162f))))
def a22 : List (Nat × Nat) := [(1107,0x1fc0fc06d02ec16e09a), (1108,0x1f80f805e02e0164085), (1109,0xda0648274132091), (1110,0xdc0568274128091), (1111,0x1aa0bc05c0274132091), (1112,0x4e824411a086), (1113,0xb004e8244110086), (1114,0x2f01700a004e8264122085), (1115,0x7203501a00b0050027412208e), (1116,0x3c41c80d404e824411c084), (1117,0xd006482b413a091), (1118,0x1e00e006603200e0060), (1119,0x1fc0f006603200fc070), (1120,0x3b584040fc07c), (1121,0x1dac2f010103c81a00b0037), (1122,0xed46ed08082f016e0b003f01e00e0011), (1123,0x35702f815e0a9), (1124,0xe505c02c0152088), (1125,0x2000fe07c835416c0a9), (1126,0xf107603a015e091), (1127,0x76b07f03f01f008003700ec06e01a), (1128,0x65d0bf03941c008003f81e40dc03e), (1129,0x35881fc0be054), (1130,0x3f81f40c205001d80bc04001d), (1131,0x6af07f017c0a801f), (1132,0x5f80530220058028), (1133,0x17401b00a004f025006e017), (1134,0xc680b6057027813809802f00e0040008), (1135,0xb601d80e006e026010007c03a016), (1136,0x32e04d81740b805b02b814c08801f00e0058016), (1137,0x1c009e03000bc01e004), (1138,0xe04555050808803c018), (1139,0x220030010004401c005), (1140,0x6ec2aa04780bc03e010007c03200e), (1141,0xd5e11e07003500a803e017807c034016), (1142,0x2e804b80e406e03200f806e03001780b4024004), (1143,0x10007f03c81d00ae03e010007c03200e), (1144,0x23005501c0080032016), (1145,0x4e807c03c01d80c805401a), (1146,0x6b109b02d80b405901f00e006e032), (1147,0x70236183800be01f), (1148,0xd6065d05f028013e09d), (1149,0x1600ae0500278122085), (1150,0x3580330190005), (1151,0xcc0640270038005), (1152,0xcc06402700aa01c), (1153,0x65d0b8033019008003c81c40dc030), (1154,0x32e8330190065), (1155,0x3c41c80e106a02bc152084), (1156,0x1e20e106f035019209d), (1157,0x2000fd07883501920b0), (1158,0x2000e106a032414009d), (1159,0xdd06d0274132088), (1160,0xe405b82c015e084), (1161,0xff07202bc15a084), (1162,0xe407083501a2084), (1163,0x1c80bb05802bc15a08e), (1164,0x8003c41c80e106a02bc15a084), (1165,0x76b07203841bc0be05781f40f603b), (1166,0xba40a10480070030010), (1167,0x8003e41ca0d7), (1168,0xd705c0280132085), (1169,0x3741b20d405f028013e091), (1170,0xfc07c03901a80cc06402f01700b2), (1171,0x2e816e0b005782b011c087), (1172,0x3d81ce0be05c02dc164087), (1173,0x702357858010006102e014004001f), (1174,0xcc056024011a08a), (1175,0x1b00a004c825011a08a), (1176,0x3d01dc0e405f02f01700b0057825011c084), (1177,0xdb050027412808c), (1178,0x1a80be050027c134084), (1179,0x1f40bc05d82dc13403a), (1180,0x1f40be05e02ec16409a), (1181,0xd405d828013e084), (1182,0x3b81bc0b0057828013e084), (1183,0xd4057827c13a084), (1184,0xfd07d03d01e20e6), (1185,0xfd07a03c41b80ad), (1186,0x7a03901a80cc06402f01700b2), (1187,0x7c83c41ce0d5), (1188,0x7e83e41ce0d8), (1189,0xe705782a4148088), (1190,0x3fc1ce0e406d83501760b7), (1191,0x58028012208f), (1192,0x7f03d01b80b005702300f806e016), (1193,0x1c80cb05f02c015e084), (1194,0xde051), (1195,0x5f0280102031), (1196,0xb50090017804801e004), (1197,0x197410a065), (1198,0x1780ba05802b815a085), (1199,0x32e835413e060), (1200,0x7f83841aa0d0), (1201,0x1fa0f10770390192091), (1202,0x17401fe0fd07703901a801e), (1203,0xfd07c83c41c20bb), (1204,0x3f41e20e5070035019809c), (1205,0x1fa0f9078839019a0bb), (1206,0x7f83f41bc0bb), (1207,0x3fc1fa0f907703ac1ae0d4), (1208,0x2000fd078839019a0b0), (1209,0x8003f41ca0e006a033017809c), (1210,0x1ac0cba12f04001c40dc06801c00c0052024), (1211,0xba00b704a022003c018), (1212,0x17401bc0d805f02dc03c018), (1213,0xba40a10480078030010), (1214,0x1ab8aa811001680a4040011), (1215,0x8003c41dc0ec06a02c0122084), (1216,0x10007883b81ca0d0), (1217,0x7c83c41c80e106f0350140084), (1218,0x10007f83901a80b7), (1219,0x6b032e84001c2099), (1220,0xfd07c83bc1c80cd), (1221,0x3841be09f), (1222,0x3fc1f20e106c028013c097), (1223,0x1fe0d404f826411c084), (1224,0xa200f), (1225,0x35881f40f206102a0124052020), (1226,0xba457f050808803c01c), (1227,0xd405b828013e084), (1228,0xd405d82dc13a099), (1229,0x1a80bb05b828013a099), (1230,0xb705802bc152085), (1231,0xd405b827c122084), (1232,0xd0058027c122088), (1233,0xd406802a413e091), (1234,0x3fc1a80be04f827411c084), (1235,0x1980c805d82dc13a099), (1236,0x7203501a00b0050026412208e), (1237,0xe80548290132091), (1238,0x3901a80d00580280132091), (1239,0x2aa007c01e004), (1240,0x2aa005c014009), (1241,0x6b107c81bc0c802f), (1242,0x1fe0e106e03501a00a0), (1243,0x2000ff07883b01a00b0), (1244,0x1fa0f907883901b60cd), (1245,0x7703ac1bc0d6068032011c08b), (1246,0xbc05c024410203f), (1247,0x7c83941c2099), (1248,0xff07203301600af04e023811a084), (1249,0x3f81f20f407403981c20b6), (1250,0x1ca0bc05802b4122086), (1251,0xfd07d03e41c20d6), (1252,0x1fa0e605802b41540a4), (1253,0x35881fc0de064), (1254,0xf007003541a2090), (1255,0x1fe0f907203841a80af), (1256,0xed60df06a02e00f8078), (1257,0x1c80df06a0274132084), (1258,0x19701be0d405e0274074036), (1259,0x10007f83901a80bb), (1260,0x7c83c41a80a9), (1261,0xaf054027c122084), (1262,0x1fa0e40708350140084), (1263,0xfd070835019a099), (1264,0xf1072038415e09f), (1265,0xcc06402a4132091), (1266,0xba00d405f021003c018), (1267,0xe405782a413e084), (1268,0x6882440e0060), (1269,0x4001f20e40708350140084), (1270,0x2000fd0708378132091), (1271,0x4001fe0f106a02c015a084), (1272,0x10007883b01a00af), (1273,0x5782b4154085), (1274,0x10007e83c415a091), (1275,0x4001e20e406802bc13e084), (1276,0x1fe0d404f827411c084), (1277,0x5b82bc15208e), (1278,0xde04f826812c08e), (1279,0x5d005b823803c018), (1280,0xb7050027c13208e), (1281,0x3781a80be04f826411c084), (1282,0x3501780ad04e8264122084), (1283,0x2e803781a80be04f823810801c), (1284,0xfd07882f81700b0), (1285,0xf10770394160091), (1286,0x580280122085), (1287,0x1c80d4058028013a091), (1288,0x1fa0f1066827411808b), (1289,0xc680bb057829011802c), (1290,0x17481b80900460070030010), (1291,0x1ab82000e106f034014009d), (1292,0x4e80fe05b01e00ec06e01f), (1293,0x1fc0e0066032013c05f), (1294,0x2e8044013c09c0480134060020), (1295,0x3301900ba05b02780fe03f), (1296,0x35884b00cc04d01d80c005a024), (1297,0x1da8cba07f03d81980c8056), (1298,0x5540880140060027010007402200e), (1299,0xed60fa07883980f2075), (1300,0x2000fd07a03981b80bc), (1301,0xba009c04c00e006002000b0044018008), (1302,0x6b103e81840ba056), (1303,0x1ac0cba07203501980b4056), (1304,0xf006a81c0098048), (1305,0xed60e703e01840b2019), (1306,0x4001f20e50700350190098), (1307,0xfd07c83c41d80c9), (1308,0x2000e106a0324140099), (1309,0xc9056827412208e), (1310,0x1dac1920b803f81f00ee037), (1311,0xb705782a4148088), (1312,0x3941900b00548260120084), (1313,0xee05d82bc15a03a), (1314,0x3e81d60be05e02ec13408b), (1315,0x1ac0cbc5d104700e805c02c), (1316,0x18d8ba20ee05d80e805c02c), (1317,0x4b80fe03e01800bc052007), (1318,0x1fa0e106a034017809d), (1319,0x3f41c20de06a033017809d), (1320,0xfc07003501980bc050027412808c), (1321,0x3fc1fa0e106a033017809d), (1322,0x2ec16e0ad04f821810803a), (1323,0x2ec1640ad04f821810803a), (1324,0x1abc2c00fe07c03c0100070030814009a020), (1325,0x1d58e0617007603701000710370140092030), (1326,0xba009a04c80b402200d), (1327,0x15500dc05e01f00c005e02000f803801a009), (1328,0x2aa044009a0300168080022004), (1329,0x6b032e8440060029010006402200e), (1330,0x3b51ac0aaa0e5), (1331,0x35885c0100071032013406002d), (1332,0x5380dc05e025012401c009), (1333,0x5380dc05e02c812809200e), (1334,0x7e83e41d40d8), (1335,0x2f81600af05302100fc070), (1336,0x18d8bf20d705f02ec14c036), (1337,0xe505c02c01520a6), (1338,0x1920b7053026411c087), (1339,0x7e838417c099), (1340,0x10007f83e41ca0b7), (1341,0x31a035c17c0b805902b8150027), (1342,0x7582b4152085), (1343,0x500274134085), (1344,0x6b10bf05c02c00fe078038010005001f00c0052020), (1345,0xf006a82b00e002c), (1346,0xc680ec05d82b414802e), (1347,0x6802480e0060029012008002200e), (1348,0x155026c12e09402d80dc03e01b80c005e029), (1349,0x2f008003c81a00aa038), (1350,0x1fe0fd078039015e084), (1351,0x55507f033019007e), (1352,0x5f810007f035817807c03b), (1353,0x65d0bf03f810006e02f00f806e005), (1354,0x1aa085), (1355,0x1fe0fd07283801a809c), (1356,0x7e83e41ca0e1), (1357,0x1ac01ca055), (1358,0x10007c83941c2099), (1359,0x1fc0e006603200fc060), (1360,0x3b583fc1dc0e406f035017c07c), (1361,0x3b583b81a80bc05d82740fc07c), (1362,0xed60f406e02ec0fc07c), (1363,0x73f08083c40fc07c), (1364,0xff078827c122060), (1365,0x3b59ac0cba10007c83bc0f8078), (1366,0xc6c5f905d829812c036), (1367,0x5d0047014401a009), (1368,0xaf04f8244118088), (1369,0x1dc0e405782a413e084), (1370,0xf006603200e0065), (1371,0xe006603200ca060), (1372,0x25006501c00c0052008), (1373,0x2000fe07601800bc04c01f), (1374,0x174013003f01b80c005a029010007402200e), (1375,0xc6855409702b81580a803f80f801c004), (1376,0xc6c554057027801e004), (1377,0x2bc10a03f), (1378,0xe105b0278132085), (1379,0x2ec16e0af04f8214074036), (1380,0x4e826411e084), (1381,0xfd06e8274132088), (1382,0xf804801e005e00f), (1383,0xcb80fa07b0210074036), (1384,0x1dac1a80be05d82700fc07c), (1385,0x65c01d00b803c01c), (1386,0x1dac1dc0d405f02ec0fc07c), (1387,0x1fe0fd07002ec13c09c), (1388,0xba00d405f021003c01c), (1389,0x1978bf20be057827c074036), (1390,0x1bc0d405b827c122084), (1391,0xde05e02ec13e09d), (1392,0xba00d405d827c13a08e), (1393,0xba00de05e02ec13a01e), (1394,0x5d005d823803c01c), (1395,0xba00de05e02ec03c01c), (1396,0x7d02ec16e09a), (1397,0x3f41b60bc05d82dc13a03a), (1398,0x1d80bb05802bc15a08e), (1399,0x3e81ec0e705e02ec16e084), (1400,0x7e83e41780bb05b82b413203a), (1401,0x4001fa0f9073835c1760b7), (1402,0x72035019a0cb05f02dc108036), (1403,0x65c07b0258074036), (1404,0x5d008f027813005701f008804000e), (1405,0x2fe07f03381600ae016), (1406,0xbc046010007903b0124040019), (1407,0xed46af0b802000e206e028012406002d), (1408,0x1a00cd0578264122084), (1409,0x5802b80f807002000f806402800e), (1410,0x10007c83d01e20e80720330132084), (1411,0x3901980c804c824410e084), (1412,0xfc06603200f8055), (1413,0x1ab81980c8), (1414,0xf006603200a2011), (1415,0x1a00ad0540274130091), (1416,0x1fc0cc06401f80a2011), (1417,0x1f00cc0640260072029), (1418,0x32e8330190055), (1419,0x32e83800a2011), (1420,0x31a04d825c12805b02b815006e01f00e0060029), (1421,0xea05b82bc14e08a), (1422,0xe006603200c0055), (1423,0x756381955025c110037019007c02f016808002200e), (1424,0x35784b80e406e03200f805e02d014808803e004), (1425,0xbc04a010007902480f4060029), (1426,0xa804c02400b0038012006802800c004), (1427,0xbf00e8048822005a025), (1428,0x2800dc06002900f8064028011), (1429,0x3741ac09b), (1430,0x1a80c704f8274136084), (1431,0x2e805840a0030016808003a011), (1432,0x1ac0cba0e104f8274132084), (1433,0x1fa09f04e826410c084), (1434,0x1fe0bc05d828013e09d)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x106a9c45bc000d0d5188b68001a1a9f000906a7c45cc00090d4d800383536000a0d4d8a2c800221a9711f90b884352627b2000886a3c4b642e210d4580038351622ae000086a1c00041a87114500034350623be0006869fc001c1a7f11910000434f600060d3d88e58001a1a770001069dc457c000d0d3988e2800021a6f0001069bc458c000d0d3588d8800021a6700090699c458400010d3189ea85c421a5f11b70000434b6000e0d2d88f0800021a5700010695c4794000d0d29889b8001a1a4f114d00034349600020d2588fe8001a1a471543000343486231a0006868fc515c00090d1d800383476223e0000868dc456c000d0d1980018346600120d1988ae8001a1a2f0007068bc47dc00010d1588e9800221a2711d1000443446224600088687c447400090d0d8a67800021a1713d3000243426229600008683c45ec000d0d0588898001a1a0700030681c446c000d0d0188c38000219ff11890002433f622e20006867dc000c19f70005067dc51542e210cf98003833e62e220cf98a9a8000219ef0003067bc4774000d0cf58002833d6247600088679c465400010cf18a298002219df00050677c473c00110ced8004833b623de00048675c4f442e210ce9896b85c4219cf150d00014339628a200008671c4444000d0ce1889a8001a19bf153300034337623160006866dc5504000d0cd98a858001a19af14cd0003433562d8600008669c453c000d0cd188908001a199f00070667c451c00010ccd88a9800021997116500034332600020cc988f68001a198f1119000243316226200048661c00241987111500024330600120cc1888780012197f13cd0b88432f623d61710865dc4cec2e210cb98000832e629960008865bc4f2c00110cb588be85c42196700010659c542400110cb18002832c6279200088657c44bc2e210cad88ea8001a195715310003432a62a0e00088653c4f1c2e210ca588da85c42194717110651c471c00110ca180028328629921710864fc4ce400110c9d88d08001a1937117500034326623020006864bc467c000d0c9580038325623ce00008649c45e4000d0c91800083246231e00068647c001c191f11b900004323600020c8d88ff8001a191711f100004322600020c8988fd85c42190f11f50b8843216236617108641c00041907112700034320600020c8188bf8002218ff11250004431f600120c7d88b58001218f7105b0b88431e621660000863bc513400110c7588128000218e700070639c408c00010c7188318001a18df00050637c002418df14490003431b600020c6d886f8002218d700010635c410400110c6989e28001a18cf14c7000043196000e0c6588338000218c700030631c4014000d0c61887a8001a18bf0007062fc4cdc00010c5d899a8000218b70007062dc42f400010c59800083166218e0006862bc000418af109b0004431561ff200088629c417400090c51800083146298a00088627c40d42e210c4d8b888313621ee00048625c41bc00050c498a618001a188f1505000043116298200028621c436400010c41800283106207e0008861fc0024187f109d0002430f6211e0006861dc0004187715010003430e621fe0000861bc0004186f152f0003430d62aaa17108619c001c186710830000430c6288a00008617c439400010c2d8000830b6214a00068615c434c00010c2987f380002184f00010613c53fc000d0c258a7e8001a1847133300044308600020c2188568001a183f0003060fc428c000d0c1d800083076206e0006860dc4cc400110c19886b80002182f1093000043056265e00068609c3fec00110c11800483046210a00048607c0024181f10f900024303620c217108605c432c00050c0988778001a180f00010603c510c00110c0588448001a180700070601c54b400010c01885b8000217ff10b1000042ff62212000685fdc41dc00010bf9800082fe620be171085fbc510400010bf58a5e8000217e7143f000042fc600020bf1880a8001a17df000905f7c5b3400010bed88458001217d7154d000342fa621c2000685f3c42e400010be58b8882f9629f6000485f1c002417c7000505f1c52ec2e210be1881c8002217bf1095000242f762042000485edc42a400090bd9882685c4217af102b000242f5620e6000485e9c40b400090bd1881480022179f104f000242f3620f2000485e5c001c1797109f000042f2600120bc9884080002178f000105e3c52e400110bc587f7800021787107f000042f062066171085dfc3ffc2e210bbd800182ef6200e000685ddc3fac00010bb9800282ee61fea000885dbc0024176f14f9000242ed62202000885d9c3fcc00090bb189e180002175f10bf000442eb621c6000885d5c424400110ba98b2e80002174f1075000342e962142000085d1c40ec00050ba1800182e8621fa000685cfc001c173f14f7000042e7600020b9d88688001a173714f5000342e66218a000685cbc554c00110b958828800021727000105c9c43ec000d0b91886d80002171f000505c7c41a400110b8d8824800121717132d000442e26000a0b898a7980022170f000705c3c429c00010b85800382e162096171085c1c4f0400110b81800482e0600060b818a1e8001216ff132b000442df620d6000885bdc410c000d0b7988368001a16ef000105bbc4374000d0b75800082dd6215e000685b9c439c000d0b7188668001a16df170f000342db620b2171085b5c430400050b6988838001a16cf10c9000342d962186000285b1c000416c710ed000342d86000e0b6188788000216bf000705afc552c00010b5d800082d76220a000685adc001c16b71103000042d662e220b598a5a8000216af1097000042d5600020b55884c8002216a7110b000242d462cb6171085a7c42d42e210b4d883d80022169713bf000442d261fda000085a3c41542e210b45887585c42168714b3000442d0600120b41883880012167f13bd000442cf621aa0008859dc423400110b39800282ce627761710859bc0024166f0005059bc53c4000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd958a898000a1b2711cd00034364600120d91899f85c421b1f000906c7c45dc00090d8d88cd8001a1b17119700034362600020d8988ec8001a1b0f000706c3c456400010d8589ee8001a1b0711f3000043606000a0d81896d85c421aff000106bfc46f400110d7d889d800221af711bf0000435e6000a0d7988e1800221aef119d0000435d62252000086b9c4664000d0d718003835c62326000086b7c45a4000d0d6d8a88800021ad7110d0003435a622a2000686b3c001c1acf118500004359622aa000086b1c476c000d0d61899e800221abf000106afc478c00110d5d80008357627b6000886adc00141ab711d70004435662292000086abc00041aaf1117000343556000e0d5588b3800021aa7) (ReplayFast.packedGroup 2 0x1b57000106d5c4a4c00110da98002836a624e6000886d3c5c441b4f12310004436962aca000486d1c469c000d0da188e08001a1b3f000706cfc44ac00010d9d8004836762266000086cdc00241b371183000243666000a0d998905800221b2f000506cbc4d0c2e21))))
def a23 : List (Nat × Nat) := [(1435,0x4001c80e106a0274132084), (1436,0xd505d027813a091), (1437,0x1e20e406682bc15a0a004f0274128084), (1438,0x1fe0e405b82c015e084), (1439,0x1c80be05782a4122084), (1440,0x3c41c80d40548280122084), (1441,0x72032c1740b005782b0152084), (1442,0x1fe0d405d827c122084), (1443,0x3781a80bb050027c11c084), (1444,0x2aa83c01aa070), (1445,0x1fe0af050027c108031), (1446,0x2000e106f0334140099), (1447,0x31b17e425c0d405f02ec0dc03e01b00c005e00e), (1448,0xbc05b82c014009f), (1449,0x1780ba050027813a085), (1450,0x35819741c20b7057828013a099), (1451,0x35819741f20b7054828013a099), (1452,0x1dac1fe0d405d82dc0fc07c), (1453,0xed66b032e85c01f80f804001c40dc030), (1454,0x6b032e85c01f80f804001c40dc030), (1455,0x19742fc0fc07c03501980c804001fc0dc03e), (1456,0xcba17e07f03f01e00e404001c00dc03e), (1457,0x32e85c01f00d504001c40dc030), (1458,0xd6211e08e018407c03b010007c03a00e), (1459,0x1d00dda55409701b80c803e01d80c005e004), (1460,0x3a01bb4c6812e05701b80c803e01d80c0024004), (1461,0x8e01b40c204d01e008003a014), (1462,0x5fa07882c4058028), (1463,0x6af08f03800a803b017808003e01d), (1464,0x6af070017c0a801f), (1465,0x357974023c0e006a027813005401f00dc05e020), (1466,0x32e83800be01f), (1467,0x32e85801e00e004001c0040019), (1468,0x65c09702e816c0ae05602a007c030), (1469,0x18d016c0ae05401b807c038018009003e008), (1470,0xf1054828013a091), (1471,0xf1054828013a091), (1472,0xe106482dc13a099), (1473,0x1e20ad050026412208e), (1474,0xd5e6342aa03c01c00cc06402fc15008003f81900c005400f8074034004), (1475,0xcba55408f022807c02000f8074014004), (1476,0x7203501980a00488230114084), (1477,0xc905b82bc132087), (1478,0xd505c0280132096), (1479,0x2e014009f04d026412c08e), (1480,0x1f80f805e02e0164085), (1481,0x65d07c035410007103080c0040019), (1482,0x2b4122021), (1483,0xfd07203781a80d006482bc1580a004e8264120084), (1484,0x4780c203e017808003e01a), (1485,0x55408f02100c203e01d807c032004), (1486,0x32e85801e00800380184040019), (1487,0x38119742c00800308140040019), (1488,0x1ac42c008003081600a0020), (1489,0x230037010007c032005), (1490,0xcba55409701b807c03701800bc05a00e), (1491,0x4001fc0fa07902c00f8076037), (1492,0xff0708354140010), (1493,0xff07e8384132091), (1494,0x2000ff072035017c0bb), (1495,0x2000ff072035017609f), (1496,0x2000ff07703781760b7), (1497,0x2000ff07083601a00a0), (1498,0x1fe0fd07203841a80be), (1499,0x8003fc1c80e106a028013a084), (1500,0x3fc1c80de06c83501a00cc050027012208e), (1501,0xaaa0fe07803900fc070), (1502,0x6af0b803f81e008003f01b00a0030), (1503,0xe7e10107f01f80f8078), (1504,0x2f01760b205782a813403a), (1505,0x1e00e003801a80cc060), (1506,0x65d06603200d4066), (1507,0x1ac0cba0e106602dc13a099), (1508,0x1ac0cba1000708378140099), (1509,0x32e83c00de02f), (1510,0xdc05e028013a085), (1511,0x4001fa0f906e035c1920bc), (1512,0xaf0548280132091), (1513,0xe505802a4132091), (1514,0xd50548280132091), (1515,0xe505b82c015e0a9), (1516,0xf405902b4152094), (1517,0xbb05b82b4152091), (1518,0xe805c02c0152085), (1519,0x6c032016e0a80500264128090), (1520,0x1ce0d80680324152088), (1521,0x1980b8054826412208e), (1522,0xb003f41f208003081780a0020), (1523,0x1ca0bc05c02c8138098), (1524,0x1d58e0617007202000e206402800c005a029), (1525,0x3ab1c0c2e00cc06402b010007d03881b80a0030), (1526,0x4001f20c90500264128091), (1527,0x3841a80c904f8270130091), (1528,0x6b032e9550220030010006c02e011), (1529,0x1974ba009c00f806c032017), (1530,0x32e97400b401f00c805c014004), (1531,0x1974ba001f00e806c032017), (1532,0xe405d82bc15a09f), (1533,0x2000fd07a03c41aa0a004e8250120084), (1534,0xd625d008f027813005401f00ec04000e), (1535,0x32e955025c0e003701900c003e01800bc05a00e), (1536,0xcba5d008f02700bc03e010007c03200e), (1537,0x70232e955029c06e028007c036017), (1538,0x75638197e8aa812e05602a00c803e01800bc01c004), (1539,0xd6065d0580244118088), (1540,0x4780bc03e017808003e01a), (1541,0xe046af03081680b2019), (1542,0x1dc0e405782b413e084), (1543,0x3b81a80d005f028013e091), (1544,0x3901bc0dd066831815e084), (1545,0x3e41ee0e406f036c17c0bb05b827c10803a), (1546,0x6af070017c0a801f), (1547,0xd504f013009001e), (1548,0xf004281c0098048), (1549,0xe10688130090010), (1550,0x2aa04782300b602a00e005202000f8074036019), (1551,0x357955023c11807f00ec07002000f8064014004), (1552,0x6af2aa04782300e004280f807002000f806401c00a), (1553,0xff05782a814c09f), (1554,0x7023578580100061028008003a019), (1555,0x32e85c010a08003c81c40dc030), (1556,0x2aa83c010a070), (1557,0x980428130090018), (1558,0x65d2aa047810a03e010007c03a004), (1559,0x2aa8214098048), (1560,0x197c2e008003e81c40c8030), (1561,0x1ac0cba17e04001fc0fa07903701a807c03b), (1562,0x6b132f174417e0a803f81f40e206e03201780a8050), (1563,0x65d0bf033019008003f81f40dc03e), (1564,0x37c1a80be05e02ec1700b7), (1565,0x35819742e008003c81c405e02d), (1566,0x35885c010007903881b809a030), (1567,0xcb80b005782b4074036), (1568,0xb0056828013a091), (1569,0x8003f41e80f007203541780ac), (1570,0x35885c0100071037014005a029), (1571,0x6b12aa04b80dc03e01780b405200e), (1572,0x4001c40dc04d01800b404801d), (1573,0xd5e170078038010006e03501980c0030), (1574,0x10007f03841aa0a0), (1575,0x5b82bc152091), (1576,0x1ac0cba0e10640274132086), (1577,0x1c20d605d8274122086), (1578,0xf9078838413e09d), (1579,0x32e83c41a2060), (1580,0xf007001bc0c002f), (1581,0xcba5d0070018005e00f), (1582,0x5550700330190060), (1583,0x7f03c00de02f), (1584,0x1b0c1fc0f007002780e005f), (1585,0x35785801fc08003081700a0020), (1586,0x1e00cc06401fc0e005f), (1587,0x32e84d80b403e01c00dc04601f), (1588,0x2e007903881ac09a030), (1589,0x19a0a004c824411808a), (1590,0x1ac0cba0cc05802a412208c), (1591,0x100070834013a099), (1592,0x6b006603200a2011), (1593,0xcc064024003e00f), (1594,0x32e8330190005), (1595,0x3fc1ce0e406a031c1760b7), (1596,0xcba0f007001c00be01f), (1597,0xf605d82dc14c036), (1598,0x4001c80e106a0274122084), (1599,0x1fe0e405d82c015e084), (1600,0x3781760b7056827c134084), (1601,0x32e85c01c00800388180060029), (1602,0x1dac1e20e406a027c0fc07c), (1603,0x1bc0d4057827c132084), (1604,0xd6065d07883841bc099), (1605,0x2000fd072838017809c), (1606,0x35819742fc16007002000fe07901f00ec04001d), (1607,0x6af32e85f81c80e004001fc0f2064030015007c03b), (1608,0x3811bb4cba1600700200040019), (1609,0x1abc1fc0e004e017c0a801c), (1610,0x7803800a2011), (1611,0xcb80ba05b02b81580a801f00e0060016), (1612,0x1ac4bf412e05602a013c06401f00c005e004), (1613,0x3ab1c0cbf455409702b015006401f00c005e004), (1614,0xc6c5d109702b81580a801f00ec06e030), (1615,0xff07e83c416e09f), (1616,0x3f41e20ee072035015a084), (1617,0xfd0708350192099), (1618,0xfd070834013e099), (1619,0x1fe0fd07203841a80af), (1620,0x6b032e84001fa0f9070837816e0a9), (1621,0xeac7030b803900fa07903881a80cc030), (1622,0x6b109701980c803e01d80c005e011), (1623,0xb605702a4122085), (1624,0x10007e83c4152091), (1625,0x7c839017c0bb05b82bc14c084), (1626,0x3b81c80bb05802bc11c084), (1627,0x1a80bb057828013e099), (1628,0x3fc1a00cd05d82dc13208e), (1629,0xd0056826412208e), (1630,0x1c20be04f826411c084), (1631,0x1fe0e106a034019a099), (1632,0x1c80d405782a4140091), (1633,0x1c80d405782b4140091), (1634,0xe505782a4132091), (1635,0xe505b82bc152091), (1636,0x3b599741fc07d01f00f0076037010007c03a00e), (1637,0x1abc2fc0e004001fc0f2064030017807c037), (1638,0xcba0fe03c81dc0b4037), (1639,0x32e83f80be01f), (1640,0x6c307f03800be01f), (1641,0x6af07f01bc0c802f), (1642,0x32e955026c0fe05b01e407c03b01b8074036004), (1643,0x35885f810007f03e81900a803e), (1644,0x6b10bf035010007f03c81900a803e), (1645,0x1d00e046af0bf03c010007f032015007c03b), (1646,0x1abc2fc0e407002000fe07d03201800a803e), (1647,0xeac7032aa04b80c803e01d80c005e004), (1648,0x31b155025c0ae04f01b807c03b01800bc00c004), (1649,0x5c010007d03881b809a030), (1650,0x197425006a01c00c0052005), (1651,0x17c09602000fa07402680c005a029), (1652,0x5b82bc15209f), (1653,0xd6065d07882bc15209f), (1654,0x4001e20d406802bc152084), (1655,0xb705802bc15209f), (1656,0x1ac0cba0f105782b4152099), (1657,0x19741e20d505c02a40fc078), (1658,0xbe05b82c015e0a9), (1659,0x35885801f80e0040014004001d), (1660,0x35885801fa0f904001840a0020), (1661,0x10007c83941c0098), (1662,0x35899742c00cc06402000f206102f015004001f), (1663,0x1e20ed06a032015a084), (1664,0x6b132e955023c0d406603200bc03e010007c03a00e), (1665,0xd5e17007f033019008003f01c406002d), (1666,0x1d58e0665d0b8033019008003e81c40c8030), (1667,0x3589974aa80cc064021010007903081780a803e01b808003e004), (1668,0x1974afc05a01b807c02e00a), (1669,0x1ca0b805b02c015c0a9), (1670,0x6b82f816e0b205702a0132086), (1671,0x1ba0cd058028012208e), (1672,0x3fc1c80d4068033418c0bb05b8238108036), (1673,0x15502740f107203341740ad054821007c03c01d80dc03a004), (1674,0x1dac2f00f1077033415a0a904001f40b0038), (1675,0x1cf825c03e01d80c005e00e), (1676,0x18d0aa813609704a023c0b605702a007c038018008003e004), (1677,0x12e01f00c005e023), (1678,0x23c0e006a82e013208801f008003e00e), (1679,0x3241700b00548298132096), (1680,0x1abc1fc0e0057017c0a802e), (1681,0x1c08d5e55408f015007c02000f806401c004), (1682,0xd6065d0b002000f2071030817804001d), (1683,0x55408f017807c037010007c014004), (1684,0x58010007103081600ae01d), (1685,0x6b132e85801f80e0040008003a011), (1686,0x70235819742c00e0040008003a011), (1687,0x1c08d6065d0b002000c205e028008003a011), (1688,0x1fe0f907703901c209f), (1689,0x1ac0cba0b0056824411004c), (1690,0xe006a8180098048), (1691,0x1abccba5d02aa85801c009e04001e4098020), (1692,0x1da8d5e65d0b802000e206e028013006002d), (1693,0x6b032e85801000790308178098020), (1694,0x2aa04400a0030014808003a011), (1695,0x1da8d5e65d2aa05381c0064017807c036017), (1696,0xe046af08f015007c03b010007c03a00e), (1697,0x32e974023c09c04280f804001f), (1698,0x32e955023c08501f008003e01d), (1699,0x5b82bc13e099), (1700,0xd6065d080038413e099), (1701,0x1dac1f20f1072035013e07e), (1702,0x10007c838413e099), (1703,0xb0056827c13a091), (1704,0x6b135785f02f011e070035010007d03c815007c03c01c008003e00e), (1705,0x76a3579974ba00f8070027813008002800f804001f), (1706,0xed46af32e98d8ba011e07f02b813c09802a00f8040004), (1707,0x1974ba016007c038013c09804001840a0020), (1708,0xaa80be05d82dc15a08400f8074036004), (1709,0xb705782b4152099), (1710,0xfd05782b4152099), (1711,0xd6065d05f02c015e0ad), (1712,0xf105b82bc15a09f), (1713,0x6af2e815542c00fe07e038003a011), (1714,0x32e84b02500e403c80f007003001680a403a005), (1715,0x1da8d5e65d09700f806002f01680a404401f), (1716,0x2aa04b80dc03e01780b4052004), (1717,0x1dac2e00fc07c01c405a029), (1718,0x6b109703e40c803e01780b405200e), (1719,0x74038b955025c03e01780b4052004), (1720,0xcba55409701b807c03001780b405200e), (1721,0x6803380f807003001780a404800e), (1722,0x17c0bc05d82dc15409a), (1723,0x19742000f907a035416e07e), (1724,0x2000ff07c82f816e099), (1725,0x4001fe0fd077037817c0b7), (1726,0xdb46af07f83e81c80d405f02dc0ac054), (1727,0xd6065d08003fc1fa0be), (1728,0x3f41f20d5), (1729,0x1aa0b80540280132090), (1730,0x2c0080030813403e01d), (1731,0xd5e0fe04f01bc05e01e), (1732,0x5d02aa83c00a2011), (1733,0x1980c805701840a202e), (1734,0x65d06603200c2051), (1735,0x3fc1c80d4068032416c09e04c024411c089), (1736,0x6482dc1600af), (1737,0xd5e17007c02000f00710320134060029), (1738,0x17c09602000fa07902680c005a029), (1739,0x7f83c41ca0af), (1740,0x10007c83c41600a9), (1741,0x4001e20d406802c0152084), (1742,0x3e81c00de06d83501980be05d82c813808b), (1743,0xe0465d2aa05841c00d403701500a003e017808003e00e), (1744,0x4b80e203e01800bc04c00e), (1745,0x47c09a02a00e806801c00b), (1746,0x2000fe07e835417409d), (1747,0xf107202ec15e084), (1748,0x7883b01c80d406482b4152084), (1749,0x7203781a80d005f02ec16e0af04e8210074036)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p24 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x50710c49ac2e210e1f89f085c421c3b0007070ec497400010e1b80008386e2b020006870cc00141c33156d00044385e2aea1710870ac001c1c2b126100014384e255600068708c4a2c2e210e0f80028383e2aba00088706c00141c1b15730b884382e243600008704c4a942e210e078ad7800221c0b129700044380e2b3200088700c494c00110dff8004837fe000a0dff8acd85c421bfb171106fec4a8400110dfb8000837ee2ab6000886fcc55ac00110df78a8a800221beb000906fac00141beb157d0003437ce000e0df3893f800221be3000106f8c516c2e210def8b88837be2b52000086f6c48842e210deb8001837ae2b2e000686f4c00241bd3159500004379e000e0de7892c800021bcb000106f2c558c000d0de380038378e2afe000086f0c00041bc3127500034377e000e0ddf8928800021bbb000106eec4804000d0ddb80038376e24be000086ecc00141bb3128f0b884375e000a0dd7891b800221bab12870b884374e29a2000886e8c00141ba3171106e8c49f400110dcf890c800221b9b000506e6c518c00110dcb80038372e2ade000086e4c00041b93158f00034371e000e0dc78915800021b8b122f00004370e24b6000086e0c51742e210dbf8002836fe2ac2000886dec000c1b7b12630003436ee00120dbb894d800021b7312810004436de00020db78a3085c421b6b13df0b88436ce00020db389268001a1b6315930003436be000e0daf8acf800021b5b000706d6c56940001) (ReplayFast.packedGroup 3 0x68734c55ec000d0e6780028399e248e00088732c4a3400010e638a8c800221cc300090730c557c00090e5f80008397e24ee0006872ec001c1cbb122500004396e2ae20006872cc5644000d0e57894c8001a1cab122300034394e2a2e00068728c4d242e210e4f8abb8001a1c9b00010726c559c000d0e4b80008392e249e00068724c4914000d0e478934800121c8b126700004390e2ad200048720c4aa400110e3f8aa7800221c7b15ab0b88438ee24660000871cc48b400010e37890a800021c6b12270000438ce243a00008718c485c00010e2f893c800021c5b12650000438ae249617108714c001c1c53129d00004389e24e200088712c00041c4b158d00034388e00060e23892b8001a1c43))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe8b891485c421d1313450b8843a1e268e17108742c4d2c2e210e83800083a0e241200088740c00141d0300090740c4a0c00050e7f895385c421cfb12130000439ee00060e7b891a8001a1cf315a30001439de00020e778ace8001a1ceb0001073ac4a44000d0e73890f8001a1ce312890b88439be250a00008736c000c1cdb12550003439ae2472) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1710874cc001c1d33126f000043a5e000e0e978ad0800021d2b0007074ac481400010e93800083a4e248600068748c480c00010e8f800383a3e248200008746c49ec0011) (ReplayFast.packedGroup 0 0x1d3b0003074ec569c000d0e9b800383a6e247e))))))
def a24 : List (Nat × Nat) := [(1750,0xe066b035799742f017007002000f207102800e0060019), (1751,0x32e85c01f00d504001c40c8030), (1752,0xb803f41f20f4072038417608003f81c4060011), (1753,0xd6065d0bc01f40f206102f00b4052020), (1754,0x1fe0f107203781a80bb), (1755,0xd6065d07883841bc09d), (1756,0x7703a01ce0de06803241780b005682a411c084), (1757,0xe406f03501a00bb05b82bc13a084), (1758,0x6b10b003fc1c00bb04001c404001d), (1759,0x1fa0f107203501760b704f8210074036), (1760,0x3fc1fa0e006a02ec13803a), (1761,0x6b032e85f02f011c08c02000fa07901e008003a019), (1762,0x3580354098048), (1763,0x35802140a2011), (1764,0x76a32e85c0100071032014006002d), (1765,0x3b51974c6c5d007f02b813c09801f00c0040011), (1766,0x1e20e405d82bc15a0a9), (1767,0x1f20f107082bc15a011), (1768,0x100078835015a084), (1769,0x7883501920bc05802b415209f), (1770,0x3c41c80be05782b411c084), (1771,0x7883901a80bb05682a4132084), (1772,0xcbc63507702bc15a03a), (1773,0x3b519742e00fc07c03c0100030), (1774,0xe046b032e85801fc0e0040008003e01d), (1775,0x3811ac0cba0fe070020007c037010007c03a00e), (1776,0x1c08cba1600700200040019), (1777,0x7023581974ba055404f02600dc03e01800bc040011), (1778,0x38103800be01f), (1779,0x32e85c01fe0d505d82000e2030), (1780,0xbf00fd05780b0050018), (1781,0x3ab1c0c2e008003881a00a0030), (1782,0xff07c838416e036), (1783,0xff06a02f81760b7057827410803a), (1784,0x1fe0d405d82dc13e036), (1785,0xaa812e08f014407c030017808003e004), (1786,0xff07e838413e09d), (1787,0x10007f83901a80ba05b02c015e09f), (1788,0x2000ff07203501760af), (1789,0x1ac0cba0e105b82bc13a099), (1790,0x80038419a099), (1791,0x1fa0e106f035017809d), (1792,0x7e83e41c80bb05b82bc10803a), (1793,0x6b831c17c0b805b82c814e036), (1794,0x31a03841a80b7057827c13a01c), (1795,0x2000ff07d035017c0af), (1796,0x10007082f815e091), (1797,0x3fc1fa0ee070837817c0b7), (1798,0x1fa0f107203841a809d), (1799,0x3f41e20e40708350160084), (1800,0x1fe0d4057827c13a084), (1801,0x17403b01b807c03a019), (1802,0x6b10b004041fe0e0040014004001d), (1803,0x4001fe0ee07203781a80b7), (1804,0xeac72d08003fc1fa0f907883901c00d706a032015c086), (1805,0x6b032e9550220030010006402200e), (1806,0x32e83540a2011), (1807,0xba00fd04e8230110018), (1808,0x3c41ca0c80548260120084), (1809,0x2aa04400a00300100074032011), (1810,0x1c08d6065d2aa02000c20500180080032011), (1811,0x3f41a80c904f8274132084), (1812,0x32e955022008501800a4040011), (1813,0x31b17e425c0d405d81b807c03001780a403e00e), (1814,0x32e84b02500e0037818007803801800b4052024), (1815,0xe50700180098048), (1816,0x2aa8394098048), (1817,0xd50480130090010), (1818,0x32e8354098048), (1819,0x2aa8354098048), (1820,0x3580214098048), (1821,0x32e8214098048), (1822,0x4001fa0f906d035c13a099), (1823,0x7e83b81c80de06a03401760b704f8210074036), (1824,0x2000ff07d03b81a80b7), (1825,0x10007f83f41f20f1072035013a084), (1826,0x2000fd072838017609c), (1827,0x10007f83f41ca0bb), (1828,0xcba5540880330190030010007402200e), (1829,0x3b51ac0cba0fe070020007c037010007c03a00e), (1830,0x6b032e97402200e006f035015209f04e8238108030016808002200e), (1831,0x6b108f015007c03b010007c03200e), (1832,0xf105b82bc152088), (1833,0x6b10bf039010007f032015007c037), (1834,0x1d00e046af0bf02000fe06e032015007c03b), (1835,0x76a35785f810007f032015007c03b), (1836,0x1cfcd5e17e07f03c0100070032015007c03b), (1837,0x1da8d5e5d008f027813005401f0080022004), (1838,0x32e955025c0e501f00ec06002f), (1839,0x32e84781c003e017808003e01a), (1840,0x3e41e20ee0708350160084), (1841,0xd406382d814009f04e826011c084), (1842,0xe003001680ac005), (1843,0x8003f41f20f10740390132084), (1844,0x4b80e203701800bc054011), (1845,0xaa811e03f80f806e02000f8074022004), (1846,0x2aa04400a00300100074022006), (1847,0x65d0320150098048011002800c004), (1848,0x5d00478210038018), (1849,0x2000f207103701240700300100064028011), (1850,0xcba57e08f018407c03b01b808003e011), (1851,0x1c08cba5540bf81b80bc05001f008003e00e), (1852,0xe046af0b002000fa079030814004001f), (1853,0x1ac4ba011e08802780c203e018008003a011), (1854,0x70232e847023007901e00ec07002000e8064022008), (1855,0x100078827c132091), (1856,0xf105d82bc15209f), (1857,0x1ac0cba0f107702f814009f), (1858,0xe1057827c13a084), (1859,0xe105d82bc13e084), (1860,0xe1057827c132084), (1861,0x1dc0e105802bc13e084), (1862,0x1a80be04f8274132084), (1863,0x32e9550220085018008003a011), (1864,0x1f00e005c0280132085), (1865,0x1ac4cba5d007282000c205e018008003a011), (1866,0xd6265d2aa03901aa08404001fc0bc05401f00dc04001f), (1867,0x35819742e008003c81c40d6030), (1868,0x3811ac0cba16004001e40c2020), (1869,0x17401c20d405d821002200f), (1870,0x35885c0100079038814006002d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<3095 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<3095 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<3095 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<3095 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<3095 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<3095 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<3095 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<3095 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<3095 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<3095 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<3095 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<3095 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<3095 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<3095 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<3095 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<3095 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<3095 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<3095 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<3095 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<3095 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<3095 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<3095 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<3095 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<3095 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<3095 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<3095 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<3095 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<3095 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<3095 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<3095 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<3095 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<3095 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<3095 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<3095 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<3095 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<3095 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<3095 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<3095 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<3095 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<3095 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<3095 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<3095 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<3095 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<3095 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<3095 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<3095 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<3095 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<3095 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<3095 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<3095 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<3095 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<3095 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<3095 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<3095 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<3095 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<3095 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<3095 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<3095 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<3095 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<3095 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<3095 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<3095 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<3095 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<3095 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<3095 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<3095 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<3095 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<3095 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<3095 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<3095 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<3095 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<3095 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<3095 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<3095 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<3095 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<3095 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<3095 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<3095 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<3095 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<3095 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<3095 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<3095 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<3095 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<3095 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<3095 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<3095 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<3095 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<3095 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<3095 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<3095 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<3095 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<3095 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<3095 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<3095 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<3095 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 34, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<3095 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6114) : outRef i%2≠0 → outRef i/2<3095 ∧ newAt (outRef i/2)=i := by
  by_cases he0_48 : i<3072
  · by_cases he0_24 : i<1536
    · by_cases he0_12 : i<768
      · by_cases he0_6 : i<384
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := routePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases he6_9 : i<576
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
          · by_cases he9_10 : i<640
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
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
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
        · by_cases he18_21 : i<1344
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
          · by_cases he21_22 : i<1408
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
    · by_cases he24_36 : i<2304
      · by_cases he24_30 : i<1920
        · by_cases he24_27 : i<1728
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
        · by_cases he30_33 : i<2112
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
      · by_cases he36_42 : i<2688
        · by_cases he36_39 : i<2496
          · by_cases he36_37 : i<2368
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
          · by_cases he39_40 : i<2560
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
        · by_cases he42_45 : i<2880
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
  · by_cases he48_72 : i<4608
    · by_cases he48_60 : i<3840
      · by_cases he48_54 : i<3456
        · by_cases he48_51 : i<3264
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
        · by_cases he54_57 : i<3648
          · by_cases he54_55 : i<3520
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
      · by_cases he60_66 : i<4224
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
        · by_cases he66_69 : i<4416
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
    · by_cases he72_84 : i<5376
      · by_cases he72_78 : i<4992
        · by_cases he72_75 : i<4800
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
          · by_cases he75_76 : i<4864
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
        · by_cases he78_81 : i<5184
          · by_cases he78_79 : i<5056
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
      · by_cases he84_90 : i<5760
        · by_cases he84_87 : i<5568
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
          · by_cases he87_88 : i<5632
            · have h := routePg87 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_93 : i<5952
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6114 → wantedMask (newAt (0+i.val))=get4 s25 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6114 → wantedMask (newAt (64+i.val))=get4 s25 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6114 → wantedMask (newAt (128+i.val))=get4 s25 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6114 → wantedMask (newAt (192+i.val))=get4 s25 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6114 → wantedMask (newAt (256+i.val))=get4 s25 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6114 → wantedMask (newAt (320+i.val))=get4 s25 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6114 → wantedMask (newAt (384+i.val))=get4 s25 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6114 → wantedMask (newAt (448+i.val))=get4 s25 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6114 → wantedMask (newAt (512+i.val))=get4 s25 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6114 → wantedMask (newAt (576+i.val))=get4 s25 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6114 → wantedMask (newAt (640+i.val))=get4 s25 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6114 → wantedMask (newAt (704+i.val))=get4 s25 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6114 → wantedMask (newAt (768+i.val))=get4 s25 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6114 → wantedMask (newAt (832+i.val))=get4 s25 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6114 → wantedMask (newAt (896+i.val))=get4 s25 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6114 → wantedMask (newAt (960+i.val))=get4 s25 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6114 → wantedMask (newAt (1024+i.val))=get4 s25 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6114 → wantedMask (newAt (1088+i.val))=get4 s25 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6114 → wantedMask (newAt (1152+i.val))=get4 s25 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6114 → wantedMask (newAt (1216+i.val))=get4 s25 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6114 → wantedMask (newAt (1280+i.val))=get4 s25 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6114 → wantedMask (newAt (1344+i.val))=get4 s25 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6114 → wantedMask (newAt (1408+i.val))=get4 s25 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6114 → wantedMask (newAt (1472+i.val))=get4 s25 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6114 → wantedMask (newAt (1536+i.val))=get4 s25 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<6114 → wantedMask (newAt (1600+i.val))=get4 s25 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<6114 → wantedMask (newAt (1664+i.val))=get4 s25 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<6114 → wantedMask (newAt (1728+i.val))=get4 s25 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<6114 → wantedMask (newAt (1792+i.val))=get4 s25 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<6114 → wantedMask (newAt (1856+i.val))=get4 s25 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<6114 → wantedMask (newAt (1920+i.val))=get4 s25 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<6114 → wantedMask (newAt (1984+i.val))=get4 s25 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<6114 → wantedMask (newAt (2048+i.val))=get4 s25 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<6114 → wantedMask (newAt (2112+i.val))=get4 s25 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<6114 → wantedMask (newAt (2176+i.val))=get4 s25 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<6114 → wantedMask (newAt (2240+i.val))=get4 s25 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<6114 → wantedMask (newAt (2304+i.val))=get4 s25 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<6114 → wantedMask (newAt (2368+i.val))=get4 s25 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<6114 → wantedMask (newAt (2432+i.val))=get4 s25 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<6114 → wantedMask (newAt (2496+i.val))=get4 s25 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<6114 → wantedMask (newAt (2560+i.val))=get4 s25 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<6114 → wantedMask (newAt (2624+i.val))=get4 s25 (2624+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val)<6114 → wantedMask (newAt (2688+i.val))=get4 s25 (2688+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val)<6114 → wantedMask (newAt (2752+i.val))=get4 s25 (2752+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val)<6114 → wantedMask (newAt (2816+i.val))=get4 s25 (2816+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val)<6114 → wantedMask (newAt (2880+i.val))=get4 s25 (2880+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val)<6114 → wantedMask (newAt (2944+i.val))=get4 s25 (2944+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val)<6114 → wantedMask (newAt (3008+i.val))=get4 s25 (3008+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 23, newAt (3072+i.val)<6114 → wantedMask (newAt (3072+i.val))=get4 s25 (3072+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<3095) : newAt i<6114 → wantedMask (newAt i)=get4 s25 i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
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
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := newPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
