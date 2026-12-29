import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x92fe4b092384b912ce4af9236478430831742f831542f10bb92324773e24f810690f7f068cf7e2980bfa19a4602338868c288cbc91968ce312a04ac12964759170af52bca45b0a188e1235419706588d109bc26d12b849e12581730ef00e70eb03ab0b4c2cf0b3828a09dc2760598163 else (if page < 2 then 0x933c49213084c613043ca5955651593831f0a5c29a595011e593564b937a4c292ce49191f2463354ce2d4b14e0b3834e1254f0e144add38d4861492483d38c935a4cc93064b291ecac72b24b054328b0052550c9932e4c092c489e227c8ed3e3c8e64edcf8e41c51fc416d05a1bbd13f else 0x638e51293ae4d1931e4b792557d8639e43e6439225489922748f57aa48e17a448e97a693fd16f45f572745c972045e972542250935b2508e4221090423e51193aa47f5f357cf6194d1734a5820305d717308cc1630717163084a912a898052a74a8f1cc57135ac97801c8d6b65c3d70e)) else (if page < 5 then (if page < 4 then 0x6e29b897209c816e11d087405bee725dc877219a636f7dbde6e55b8f6b79add579189a57d989f64cd5f262755f7628253794d652b93ba4d4932a53694d24ed938e4d361514ac52b94bb61214ad52e94bf63ee53393b24e2936e4d293224b89292496920646963bd3d14f1d3d04f4d826 else 0x87edfd085f62577f4e1f2519946b798d3634db13668251e8777fe0e5772e1467789ded835613c8231c9d7081c1f7079c1d7071b1f6c79b1d6c6db1a80b9dae7bb1eba7ef9d937b55f627445d107249e437241c077cf9f3b7ce9c047a01b086c1de766c19b0579cde726e59c8e6e1dd07) else (if page < 6 then 0x83e60f884064068e3e38b8efdfe88df63b77e69faa7e99fa57c623357c55f1e8cc5e17783de137849e157851e0e78457565d5d75e5d6d7588bee2f96ebdbae8bddbad8bd62f48bb5b246c89b21598d66259ad66a59a1ff256c562b58b561d58a162f587962958c562a58b162e7f61fca else 0x13f55cd8ba963f65cd97165b5962657994c6521937646190763f18f163918cb629186d616583a609d80e5f797285b2d5594c512f3491d17f43450943e60f3e396cd2c3090b0a2a948f421d073a13343ce0c9029f06c81278b6a2db8b7e2dc8b822dd8b862e58f6a393864a19985a20fa))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x46bd19444bd12d44a1125447911a446510f443910c43850e0437d0de43750dc436d0da4365018404d0084018ffe3fe8ff83f14fa93b0cea13a6ce9339f8ca43244c583140b502d109c026bc9ac26a09a1267097725a095a255894a24f87d21f347b31eb87a91e6c5ae168059d154052c else 0x23c47e41f6d84a1f6580b0308c0f51eca87506ca8641e10743cf48664c4c86a3cd530e3cc8f2e0448f2c3a24863216c7781dac76a0c1c2e00b542cd05d416505840e803740d70bd419005ac0c7620572f5bf16e65a5d6945a1d43550c53324cc51de47611cd46e51b546d11b346c91b1) else (if page < 10 then 0x894223b7c1a0ed87b9e31794e068791de4c818de4b818a1d88755a7f7905e3e7031bf56fc9be56f89bdc6c31b096bd5af06b95ae36b81adb6a69a8069a9a5d6ba180c651593e64ed93a433d8f943398f53e558db597965d59718c062f8ed863e8ed76388ed66310b0761108f023c9821 else 0x8d36218145cacc73be36d8ce48958ca5b4078c91f356a4f5654b15254a6949e75062d05ad21268d32125905e124904e097825a40790160658c223078c1a4088ff63f97d49f4f7d463488f3a3478f31e8f8c65e8e8ee23187a363b479423048c0e3028e7e3b58e8a39e69222957e36150)) else (if page < 13 then (if page < 12 then 0x95a80080009af48cf5bd26f51bc66b4874e39c4e6f39b875d008001b004c012006884020d537e47a1138409d5c951d58985de0bb627398bb60017ff5c2d932014d6ae6569954656e24d51e61ec4e0d97065a657195a2567959a564958e5629586560957e55e95700397a9c109077a216 else 0x95d018d3c1d3e26bc5e23786407a352950f8775e4a533516a47c1c5b41a1978513a1622b3898c3f3445c5c898aa95b5e4f40c09ca623195273d804f00cc5d5661a3712f69c4f754dc306699a7765e5951454a2b45cb923116dd28853a13b162ac8b45e816f13a914ef5cb552e7125176) else (if page < 14 then 0x8081c4585c21728a3daba6ef5ac074d9b6a6d99bd6843815188d222e88b22b28a41b47092234e8705fb47ed83958071b7e6cddb2870c5b276cba01a86ea1bc6d2e2ae8ac5cc972f5cbe7365ad680ea0a5829e0a3829231d718199d84ae1296d59bcf884daac619d7dd2e94b434ea548a else 0x8f2a2487cd9ac56b1239c7424d5270ac138203866f23bc5d80c482f73c3082772d9f8c6b5d11704bd72c502952f53a834a5cd845a0114ddc3798dda3bb4f090e0824108f43895499528104c4304a652a34a7129d11a01e406fc32f08287f00d248150d41a9169b5d8e6d65b4e789a16f)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x53b1d590d6520a2b5d3f469d1aaf40b5a8258cc18c3c00898538421b70b4f533d14f4661b94b8451c81309100f93ba53fb3de50ad05f21496c64fdd7c95a7b6ff1bfa3a5d99270dda88364c21a75dd5a123e03912db097f2601f4c8b545bd6d41ac287a5acc6b35bcc6f361e86f1624a else (if page < 17 then 0x9955135e397ef62c426445e16925a4d4f208f0ee527d6572080d4ee6ff572462a05d301d17df3b8cf5703ac7e965025755f917f00f1978a0e7002d7b3601b10c54b17b39e2d0951ab25fb978d61c4d1362658bc44e51e95c3170d44e90295de984051dd38047a96b03ec96ec5f8d7ed else 0x10dccf004cc82403dc2f33c48f10458d03b84223e249c9c4d7631f87455536e7d19c4b751d78b08b5e185481235616c8a50be830d6cf192f04192810371d4462a4f064a3c463099e56e3b907ea22b488c63614e207dcdec528a1535fcd0310928f913e40263432c5ce43994ce7b09896)) else (if page < 20 then (if page < 19 then 0x4174369228905e067c67118f86dd5cd186f3be4ef80bad4bc52ac80a041cd1c28c5db557790993d2d03f8529174795c24b0441afc659192b1460531140893126fc91a1f81ec847911e664a5e0a7f89f11477534c4d35e0b869d3033b98f023d0843211f8311096038c34f8f010bd0426 else 0x1d31810769438e0645ffe0294a1a5741ff3434a24227edda3488db4448d0d68575d8ca2118456694d8c90bc63aa828407f7655cb93c0c39249d423847bd61141b8f433e65ce1756d26a80f541f48be09f62b8a6560a83882f7d04e02346400a9d02c0cd038106d08a9291049b428109c) else (if page < 21 then 0x32d101a27417e23320bb839d4e7630a198389b8f5d62c9fde7fd1b6485c523e7055e1a7509fb947f939182886b441559410e1448675192d276c5b2b781d2d46cbdbc76cfd3eb102e3ac62b2000654231e3d818cc5e1a4044a1c1da2010128885d54551a625b6ac14d4501e0414b5e249 else 0x69e9ea138a044b6c3921a45d53ab07fce18735e0473ba9ce470e5ffd7b1dd337fd4387223e2de3bade658a059318ed903e3774124124dfff629a058581e0eb56e8d0e863628c07386bf789136790083e50d440b81620d5e38a94f0000445b2a5839488521ff74c4d5f5c045cf23ed136))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x8e65bb767e59990145a136e0407d35c59a701411373954b4c246c93232609c447711d544ad9d57531cc7665db8067461f687d5c2e674c769674997a6fc5634548a2c6544551d4fd55ae306607b878405a5ded09128d8c4c77ecf3f61c176b7cba28d69f59935dc09b47110e20385d123 else 0x40f5f5f7515e0857811772805e04734ca0952a10604f15883656544f75719247b89882621dfa0016408e6f68dff48745ec4bb92cc6d29fe31b0c8be38f8e4107403580dbdc562b4c0bd6d09cc86445d621b65d4e36c520b33aa22d0865a2f17645e26d059916cb19a167cd9876485c38) else (if page < 25 then 0x42542453030a7e29006151815ff711fc45028190c5093045f1fc45de34059886874215051c13f2915038207e2ab486433547e838f28e0ce96b041cd5e7527a30088164208aad89119fc0614efc71683f348d833c8b2086033ad6257eb039329b86de1a48dfb6be9e5f5114a9f718418b else 0x64b80f249908fc04ea2828a0048478ddd5a4a0a130603da3c3f3d927654d7764b192742015b6b83f5c6a67c99c54b582144abdd7e49dd50708d561829e93ef95ad3bc61d812b738dd7c38ec1aa633dbc151e9eaa7a5c4d2455c433499446041ac9ff1b60a4a2b7436434dc4754855056)) else (if page < 28 then (if page < 27 then 0x6560ed53334e864ddcc1a083068d4fb4e2953758ad428c343500150c8371ec37960cfb3d4989e7e7d17c86764227574e2c7c591f83d612906c2974b66885616601ae96be01f658056224608d728901cda6c59cc6518d72b7fc48ee6055a2c05119ec71c1afd6cf929e4971dcd5241930 else 0x691239b866219781f1e2a68623767a32086646a15a8e0993964723f67faa3838eba3be848e1917f923978fd4ade03e995503d87152c88ac4840d31595e1bfb64d4a337621a6f211d92c280e13684d507319499197804b267825a857b2dc3e68a07eb49a5daf33e1cd22aa05f11a38e87) else (if page < 29 then 0x4989eb622e1a84874ce0485b5468042c3276ee935c5d65aa41734ac8394d8b362d055877c4cd88b31de70a90fbc3945cf568a99c368917488b922886730deb7acdee35d719cb68cda2161d200f68ec506629e3f07635d837e91c587154def8fca4267db5f657c8002f672a1d47dcde1b else 0x95ece033804e0238c00ad02b0e2e02b8e4201f9a224cb9a2540f1cd05dc409511f5e7b390dce00e41ffa11ad23f0184e4438f59e6499d9956809cb272a8f142b14f6669ada016704e396701aec112806a69158c8490d89449153657f81266)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x6bd04358c565c976654744ca5a2497265c94b540b747fe5c903019c797265c9436163a48d25c96a9867e97265c973a1f5b20ec15097265c91ba995697242b574fd28997243dd393a1a16c41b375801b951f3c04d000096b33fc062001d9610f7865324f90a30511601418c96c41c06e9 else (if page < 2 then 0x3c8125a97265c99725639506c88d0e9de7659aa5c97515e516071bfc56f4a744a1de32776036511d42186661b217225d3727d619f0d8e5c970016206fd52331115b362b5564601449014a225c997265c997265c93995aa758fe5c908725c997265c997265c90dedf7a972421f03c6222 else 0x410047097265c997265c997265c997265c997265c975065c997259ae9725af7521e5c997265c997265c997265c997259d55db65c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c949f154a0bf904e9725abf41b0f0060ccd4b)) else (if page < 5 then (if page < 4 then 0x97265c997265c997265c997265c997265c997265c997265c949499f397265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9086da2e97265c997265c9679e5c997265c96f965c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c9809e5c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997259ab97265c997265c997265c9972447c97265c997265c997265c997265c997265c9) else (if page < 6 then 0x9725d9f97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c97ef65c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9) else (if page < 10 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9)) else (if page < 13 then (if page < 12 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9972439597265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c9972575d97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c99725c70) else (if page < 14 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else (if page < 17 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9)) else (if page < 20 then (if page < 19 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9) else (if page < 21 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9) else (if page < 25 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9)) else (if page < 28 then (if page < 27 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9) else (if page < 29 then 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9 else 0x97265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c997265c9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x4bc25b2f094cbc23bbc05e02b007de02b013803e5a1299684765a119d603b01780afb01780ac017ac07602d015f602d015802f580bc05a02bec05e02d015ca423b2908ce701b80bc04f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f08104042019c204101080770808403a0118403a019008e1020808403f8404201f008c1010807c0338404201f00ec201f00e80470817c04201fbe01f00b803ef808403e00f8403e017007c742331d088db01d8074037d807c03a01b8c8446100c805c0135c06e01f00bd701b806402f5c032017003ee01900b801f700f806402f4402200f004c20110078026780bc03e00f9e02f008803ef00f804401f7804401e0079a02d00e8036680b401a0059a01d0088036d00e804401b6807401a00bb402200d005f402200d005c9014806401324032011004d20190088026900c802400f48044012007,0xa5f0a490a330a1d09ef09c209ac099609800952092508f708ca089c086f08590843081507e707ba078c075f0732070406d606a8067b064d061f05f105c305960568053a050c04df04c904b3048504580442041503e703b9038b035e0331030302d602a8027a024d022001f201c401960169013c010f00e300b50087005a002d0000) else (if page < 2 then (0x14f097d3819c06e02f014009e04a0075f027811c01f7c0a204f007d1027811c01fb409a045006ed02e813408b740a204d022d1026812c08b3c09a04b005d1024811401344092047004e2815409a045c5024811400b8a0650248117140aa049022d0427741096d042534108ed0423341088d0010004101f00f0070030010608204082021c1040810406382041018808704082039010e0810407a021c1040810407f8204101f80870408203f018ff01f80ec06ffc08203f017ff02080fc0770407e03b017c101f80ec06f3b09bcec25f3b096cec2533b08cce817403e01e00ec06402a00d4e817407a01e00ec06402a00d5d81ec07601bbb03d80ec0577603b015806eec0f603f01ddd80fc07602b9b84be6e12d9b84a66c07601f00e006e032013005a6c0b601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e07701f80dedc07e037013f102080c4053c4082031017f101880bc0530406202f014e202f0168046080c405e02d,0xb710b5b0af70ac90a9b0a6d0a3f0a1109e309b509870959092b08fc08cd089e086f08590843082d0817080107eb07870758072906fa06cb069c066d063e060f05e105b3058505570529051304fd04e704d104bb045703f303c4039503660337030802f202dc02c6026201fe01cf01a001710142011300e500b70089005b002e0000) else (0x3f81e40ee067b8853ee2141b884bee212db884a6e211de206f0348147881bc0da069b78426040fe071037ef033813c05fbc0d604f017f1037813c05ffc0e206f017ff03881bc09fc40de067017f1037819c09fc40de06b017f103781ac09f6d0a3f1036813405bf40e206d016fd03881b409bc40da065016f1036819409bc40da06b016f103681ac09bc40d2049014f903881a4053e40e2069024f90348194053a40ce049014f9034819c053c40d2067014d8429f610a0d84233840ba059028e102f81740a30207f030817ef816c09e01ffe06102f807ff81840be057fa05d0268077e81740aa04dfa06102e80770817409a01dc205d02a8077081740aa04dc205d02d8077c8164092019f206102c8067c81840b2055f205902b8066c815c092019e20610288047881840a204dc20510268127881840a204fa204f02480478814409e049e205102781370814409e04d,0xa7a0a4c0a360a200a0a09f409de09c8099a096c0956092708f908cb089d086f0841081307e507b7078907730745071706e906bb068d065f0631060305d505a70579054b051d04ef04d904c304ad047f0451042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0xd1048823c1136209104782274412208f046d8824411e08d910478234113a20cf048823f3c13e091047cf824411e08bcd056827411b9a09d0488236b413a091046e6824411a085ad04882341173a091046822f24152091044e48264122089a9048822410f32091044821e040f2061020c081e40e20618103e81e40830207d03c8186040fa079038c081fc0e20418103f81c40c30207f03c8106040fe079030dfc2f37f0b8dfc2c37f0a0dfc25f7f096df42f37d0b8df42837d09ddf425ff40f606d02efb035816c077fc0f605b01dff03d81ac077fc0f606b02dfd03d816c077f40f606b01dff03e81ec077fc0fa07b035de42e3790a0de42777909bde425f79096de42537908fde423b7908cde42230207903a81a7f81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057,0x98c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c604970481046b0455043f0429041303fd03e703d103bb03a503770349031b02ed02bf029102630235020701f101db01c501af01990183016d01570141012b011500e600b8008a005c002e0000) else (0x7f830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb0590268075ec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc16409601b7b02f81700b7053025806dee0bf05b829efc16e0b304bf88304162091f106082c4153820b10548247c41820b1056e082c415a091c105882bc123820b105782a7041620af056f782c415e0a7b105682ac11bd60af055822eec15e0ab045f582b415608bbb05682ac1175e0ad055822f9c16e0a7043f382bc14e087b7057829c10f6e0a9053821ebc1520a7043c041c20c1050f08304142091e10608284133820a104e8267841820a104fe0828413e091c1050827c133820a104f82777c13e09b047df827c13608fdd04e825411bba09d04d825674136095046dd827c13608bdb05d8274137b609f04e826eec13e09d04dcf827413608bd705b827c12fae09f04b821edc13e097043eb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c132097d10588244113a20b104882374412208d044e882c412208f,0xcab0c7c0c4d0c1e0bef0bc00b910b3b0ae50a8f0a3909e3098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x7883a41920a9e90738324153e20e907382a7e41e20e9073c041c20dd068f083741b20d1e106f83741b3fe0df067827ffc1c20df067ff83841be0d7fd06e833413bfa0e106e8277f41ba0db04ef083741b609df906c8324133f20e106c8327641ae0c904cf083641ae099e106c835c193e20e10688247841a20c9048f8834419a091e10688334123e20d10678247841a20cf048e8833c192091d10678334123bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e0276e834419a0c5dd066832c18bd20c90628227641920c5044f483641920c5d10648314113d20d10648317641a20c9062e8832418e0c5d7067831c10fae0c9063821f3c1920c7043f2831410a045d5062821408bca0d506281175419a0c5022ea832418a04580030417c0bc05c02c0141820be05e02e01600a00204041820b1020c041820b9020e082e4142041c105c82c40830106082f4083820bd05081070417a0b1020c041820bf020e082fc162041c105f82e4083820bf05e8107fc1820bf04fe082fc15e09f,0xcd70ca80c790c4a0c1b0beb0bbc0b8d0b5e0b2f0b000ad10aa20a730a440a1509e609b709880959092a08fb08cc089d086e083f081007e1078b073506df06890633060405d505a605770548051904ea04bb048c045d042e03ff03d003a103720343031402bd02670237020701d801a90179014a011b00eb00bc008d005e002f0000) else (0x4c02400e601800867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902ceb815f540aba2051cd026e48126fc07f66033b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fe0e1060c041fe0f1060c041fe0fd060fe83ec1ea0dd8083c41d20d1ef073833c15fe20ef07382bfc41da0eb056fc83a41920a9,0x71306d7068e06780662064c06370622060d05f805e305ce05b905a4058f057a05650550053b0526051104fc04e704d204bd04a80493047e04690454043f042a0415040003eb03d603c103ac03970382036d03580343032e0319030402ef02da02c502b0029b026b023b020b01db01ab017b014b011b00ec00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xce06402b809c0480176402e815c04801d00bbf01e00ac03e01c0059e00ac03981c0059f80e005601f00c002cf007002b00e006001678033815807002700b3e01980ac03c0130059e00cc05601c009802cf006402b00e004801670032015806002400b3301900ac0260120059fc0ae05601f805c02cfc05702b00f802e0167c02b815807801700b2b815807301700b3c015c0ac03800b8059c00ae056018005c02cce05702b009c02e0166602b815804c01700b32015c0ac02400b8059f80e005401f00c0028f007002a00e00600147c033015007802600a3c01980a80380130051e00c805401c0090028e006402a00c004801467032015004e02400a38015c0a803000b8051c00ac0540180058028f006401c0090023f805701e005c023c8057012005c023f005601c0058023cc0540130050023f006702780e004e00f66032013c04c024007bc015809e03800b003d5c0ac04f00b805801ef805602700f002c00e5702b013802e0160073c01300730380063c019c0980380138031fc0cc04c01f8098018f006602600e004c00c7803201300700240063301900980260120031900b604c012006c018c8057026009002e00c6402b01300480160062b815809801700b0031900a804c0120050018f004c01c0046018e00660180098013e00640180090013f805701e005c013c8057012005c013f005601c0058013cc0540130050013f006702400e004e0087803201200700240043301900900260120021980a804801300500109e04801cc03c010,0x1170112710de1095105910100fc70f7e0f350eec0ea30e5a0e110dc80d7f0d360cfa0cb10c680c1f0bd60b8d0b440afb0ab20a690a2009d7098e094508fc08c008840848080c07d00787073e06f506ac0663061a05de0595054c050304ba0471042803df0396034d030402c8028c0250021401d8019c0160011700ce0085003c0000) else (0x2c815c02fcc0276c027cc0b754027cc0ab4403201500980480228012080f403b0407a03bf203900cf902080e6080e403304072029e406e029ea0259402bd4067980573012f6037019e50168097280a404b4809400b680a404b5808ea807402bd00c80576013b804ea013ac03600bd803c01758034017e00d005dc01e007b802400fe009003c500680162802400b50048016600b9801ec00fc00bfc0f007001f80e0060f007003380e00600277803300e60700267003381980600270133e019c0c803c0138091c00ce064018009c048e006603200c004c02478032017407002400eb301900ba0260120075e00c805b01c0090036e006402d80c004801b7c02b80f00730177c03c015c07803800bbc01c00ae038018005de00cc05701c009802efc06402b80f80480177c032015c07802400bb2015c07302400bbc01900ae038012005dc00c8057018009002e,0xa5a0a390a250a1109fd09e909d5097e095d093c091b08fa08d908b8089808840871085d084a0837081707f607d507b507950782076107420730071e070c06ec06cd06ad068f067006510633061205f105d205c005ae059d058d054404fb04bf0476042d03e4039b0352030902c00277023b01f201a90160011700ce009200490000)) else (if page < 10 then (0x30417a0bbf906082e704172099c105c82a7041720b7f405e02e01640a404a7a8257d414b4a095b904adc8296cc12b660a5b9059dd82dc1673a095042ea826412b3a09904ae5826c1175608f045cd823c1175608d045cd82341171e08d045e3825c10f4e097043d3823c10f2e08f043e3822410f4e089043cb822410f1e089043e2829410b8a095042e2823410b8a089042c5821fc81d40abf40f2075f6073ee073ea073de06b015fb03781af681ac057bc0da06bd2067013ef034819fa819408bb40ca045d2065022f50348197681a40cbac047cc0d79c047cc0cf94047cc0cb740b601bf605d02dd7023805ef815c02fdc0be057,0x7a20780075e073c071a06f806af069a06850670065b06460631061c060705e505c305a1057f055d053b051904f704d504b30491046f044d042b040903e703c503a30381035f033d031b030602e502c402b0029c0288026702460225020401e301c201a10180015f013e011d010900f500e100cd00b900a500840063004200210000) else (0x10007e03841bc0da06c03501a00cc8003e41ec0e506282e38a0cc064027012001c0084e80f403e01e00ec05401aee05f02c015e0a60477141ca0cde283941931e02f016c07c03b010007c02dc506683278419a0b004e8244111e80c105d82dc148094b802000e2068030813c06002f8003841820be05e02e013e0409701b807c03001780a804d7e03f81e80ec071037018407d7e03f81e80ec06e02f00fae008003881b00d00500186082ec08203ba9050026412c094048f083781b80d806803078a04d024fd83ac157f60eb065f783ac157f60ef075f683ac157de0ed075f7839c14fd20e7053fb83a41cfde0e9073f2831414bea0e5062f6839418bd20e5062f5839fac1cbce0e5fb06d826f6c19609bdf06d826f7c1b60cbfb06e836f741b60cbdf06e836fdc1ae097f706b831f7c1ae097f706f835f7c1ae0c7d906b825fdc1b20d7d50628257d41aa0c5dd06a8317641aa0c5dd06c83576c1afb60d5d706af203501980c80628213f41820bdc105e82770417a0ad,0xbb50b440afa0aa30a4c0a0309e009bd0959093608ed08a4084007dc0785072106ca0673064405fb05b2058f056d054b0529050704e504c304a1047f045d043b041903f703d503b3039e0389037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00d900c400af0066004400220000))) else (if page < 13 then (if page < 12 then (0x6ec357f203881a80d20290110048014006002420090018008002400c004b805802a414808f043f5036819c0cc065ed03381980cb0457503681980cb0456d02e813c09b0456b03381900c70437203501980c805a02b0150044012b681c80d4066032008abe07203501980c8022ae81c80d4066032008a8e07202d01580a8012af808802400a00300128e022009002800c00487808802400a00300121a022009002800c004a2808802400a0030012f207401e00e006402400a4640e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed0700183581a1c19c04eb5057f04e0072d415fc130018e5870307201936d1ac41a8054db06af06a0153581a1c19804ceac74107801c2aa022810800a00268832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa80860420018009b80c104e82681331c02280f004001d00d00162007103080a40400110070022000f9072836018a0b8,0xd5b0d430cc70c700c270beb0baf0b730b370afb0a8c0a4209f809ae0964091a08d00886083c07f2079b0744071206e006ae067c064a061805e605b405820550051e04ec04ba04880456041703e503a603670342032c0316030002ea02c502a002880270025802400228021001f801e001c801b0019801800141010500ae004a0000) else (0x1d00e072e01f00dc06002f015004400f2c02680f006002d01500938a0b701bdc028013a099047821f5c18e0b80500264129b00b8050026412c094aa802f00f803c0094003f818408203c01c00c005e0208003f81f40dc06c02f016c09a03ee202cf8a0fa05f02ec154095e282ec077d58e06071036819808a02deac7030b802000e206c028011406002ff506e028013a08ceac7030b802000e20640278134060029c805402601120860427003301900ba03000ea000fd07a03c41b80ad9d02e80f403e01d80a8035980c805d0260074018e283301900ae05400b80512e01f00dc06002f01500a401dc50328137a01bb40d4066032702358f203301900c504acb80dc03e01b80c005e02a014f141f00cc06402600f0018e283f01c00cc06401f00c1c507e03e01980c803e01e3b817c0b005782a811dc80b405401b80880320170050012aa002800c0048c018409203800c8050023a00cc050027012208e0450220109fc0e006f83681ac0ce8e01840aa03b00f8077701780a004e82681199a0bc04e8268132091c9058028012208e0466803201600a8050026012208c0426803141600a00488217201820b90448218109dac2020c103e01e2e008003881b809e04d01800b7880c105ff003380d4066032018009dd58e06071037819005fc009003501980c80600085c010007103701a009a030be02000fa07403601700797e04001fc0f407103380f806fd58e0606a03301926c06f03380f8070037019005bab1c0c0e206f032013eb807c03001740b40540264b80dc03e01800bc0477c04001f40f407103280f2bc07e030017c0ba0560275f810007f03981b807d8209d04d0264119d58e060e403881b40cc02d,0x136d135512f1129a1277122e11e5119c115d10ec107c1066101c0ff90fa00f200ee40e640e1b0dd20d880d310ce80c910c2d0c0a0bcb0bb30b770b130abc0a650a0e09c50956092408cd085d081407ca0781073806ef067f063605ed05ae054a052704d10485042f03d80381031d02de027a022e01d7018d013600df009500590000)) else (if page < 14 then (0x8003841bc0dc0680283701780a004e8250119fc0ef075039819c0aefe07803bc1d40e60574001fa0f407603701799c0ae04f023c114086ce057027812008f0456702b813c090047821bc01620ae05602a0121d00b805802a414c088e805c02c01520a40446502a813408e046022fe81dc0ec07583281554602b01380900470034001f20f607a03a01710007c83d81e80d805c4001f20f607403601710007f83e81ec0ee05f4001fa0fa07a0370179700a004c82581280889401a00600290130023f01c00dd06d03501990007883b81d80e80587f037c1b40d6067027bf81c00df06d035813d2c03600c005a02a0064001c20dc06c0340141d00d8068032418c088d0058028012208e04468028012208e0460223401600a00488238119600a00488238118088d0058028012208c0447083781b80d80680282000f107603a01a00b08003c41dc0e806802c3601700a004c82501110007f83d81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f028013e09a04b023b7817c0a004f826811d8c0a604b0238110087e805c02c01520a60527c03c01d20e406402a3e01e00e90730390151e00e907303901900a8f807483981c80c80547803801a20ce0660323b01780ad0550290119980ac04e0234114084fc07803b41c80cc0567803b41d40e406602b36018209d04c8223a81740ac055822a000f9074035418a0b8e2832410bac41aa07f030817f8a0f00700354120051e283801aa09c03000738a0d5054027005001cbf02000fe07a030815c07c037bf02000fe076030816c07c03b,0x124011f611ad1164111b10d11088103f0ff60fad0f640f1b0ed20e890e3f0df50dab0d610d170ccd0c840c3a0bf10ba70b5e0b150acb0a810a3809ef09a6095d091408cb0882083807ee07a5075b071106c8067f063605ed05a4055b051204c90480043703ee03a5035c031302ca028e0252020801e501a6015c011200c800640000) else (0xfe07e03ec1d40dafe07d83a81b40bada05d027813809bd605b027812e086d605b026012e086fc07c03d41c80d4df04c025c11f0007f03d01b80bc04101f00f007003001068032018a0c1050026012e0910470233901680ac02200e80540140068c01a409204501c008003201496010405a02a01200740237804001e40e805701c005e380610268074034014008cb80dc03e01800bc04c00b8e017007802000e80500172c03881b007602f01680923807b02d80f004001d00a6803241820a9050024411d0007e83d01d80e105d82773c1920a604b0238110087b601f00da06a03201300590e027007802000f005001abc07e030017c0b40560275e010007903b01d00b0038bf02000fe07a03b01b807d7c04001f40f407402e00f23805c01e00740340140065b80fc07003781a80cc04e9701b807c030017809801d0c026007002000d0050012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e01a0075c00e206e03601a00a0030b802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c016007002000c80580291c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800cc505e028013a09a042e803141400910470216000e106f033413a091d806082dc13e0990445c028013a09904b0223701780a004e8268129e00ef075039819c0ae,0x150414c8148c1450141413d8139c136d12e31266120411a0114910f2109b10440fed0f960f3f0ee90e920e3c0de50d8e0d370ce00c890c320bdb0b840b2d0ad60a7f0a2809d1097a092308cc0875081e07c70770071906c2066b061405bd0566050f04b80461040a03b3035c030502ae0257020001b7016e012400db009200490000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x5f010007d03d01e40b803cd8064830413a099048c7007802000e806803200cbf02000fe07602f013c06e02fe284e80f403e01e00ec06e01abc02000f207602a81140717609f04e824410bc506682165804d01e00bc05a02a014e282e014009904b0217880c1020ca00d006701800a40220079401c40ce03701800a40491e03f816c07602000f805af808003e81b00c205501e4600f20610208074032008e106782c013209104702325c04f01f00c005e02a0134a00d006501c00c00520269401c40ca03801800a404df00e003c01a80cc0640305f010007d03c81b00d603bb802000e204f02680bc05b1c02680f004001d00d00525003701800b40520260044b007803001680a802200594012407003001480980497804001e40ec07402480e2f207603701a00ce0460134b40f406e03601ac09402a9401a0060029007801f880ff07883041700ade805c02c01520a4043e6032016c0a801b00a35418a0bc0500274135e20e10628304122085bb05802b4148091045e802c014009b048822e5806c01e00c005a023c8054026011e08904268030415209904882336018a0b8050026410b4005d820008203b0104600b004100e8064011c20cd05e027413409180030417609f04c81030414206000f00700312c01d80bc05a0290066a82d813803600e6a82d813003600c7282d813003600c7e03ec1d40ba04dfe83e41d00d8060dd007002400c0010c104e826412c088b604f026012e086fe07b83981ac0b6e605702a014e086e605b02a014e086ba05702b015608aea05702b015608af807b83981ac0b6da05d027013608afe07e03ec1b40ba,0x1297124011f711a0113c10d81081104510220fcb0f820f5f0f080eb10e5a0e030dac0d560cff0ca80c510bfb0ba40b4d0af60a9f0a4809f1099a094308ec08a20858080f07c6077d073406eb06a20658060f05c6057d053304e904a00456040d03c30387034b030f02d302970258021c01e001a40168012c00f000b40078003c0000) else (if page < 17 then (0xaa802900880280137e04001fc0ce05702780fb5783800fe05f02a013f811abc0fe06102f8153ab1c0c0fe0710378192aa006402200a004f4037681f40da066016eb032e8714098048d5c1c50260122f808003e81cc0d803c9400e00600290118023a01bb40471c03e816c07602000e80679f1bb6300380100064026008be02000fa07a0348194079760ad050027412808beac70303e81b40cc04ded46af03501980c91802c012407002000c805002355005e01100780135783800c005a02b0153b51abc0472e02780f807603001780b404d1002800c00400110070017811abc027c08d5e073ed4703d6205a02b01535881fc0c205f02a5f010007d03a013408a03c006f0235781840be054027dfa2e884b01580a803e81340780300065601b008803c0170050018009c407f83c418209d04cff83841b80d806802823c07f03080f804001f00d003af808003f81f40d805c01df102000c104e8267841b60bb0500274129280388194070030014802357071410bac41ae05a02a6b106a01fc0be054027f4007001a80cc0640306af07003500be054027807f8a03800c1c501c8064ba60ac0165fb05700bb448330099ab819804cbf00ac0165f805400a357033809db6c1b405acb80ba01d63405b00db1a02b805da18190048bf40ac05400b0051a1c19c0cc0270133811abc0b405602a702357835c0b4054,0xfbc0f7d0f260eda0e8e0e420e030db70d780d460cfc0cb20c8d0c360c1e0bd40b7d0b340ae80aa90a450a0609ba0995093108da08b5089008780846080707a3075706d70675062b05e2057e052704ea04a1044a042503f303a7035b030202dd02b80293026e0249022401ff01da01b50190016b0146012100fc00bd007e003f0000) else (0x11e02f00f807602000f807401dc407002000e206001800bc03fc80d4066014809402400a0034700c205b01d808003a0149400e0060029013004400b2c01d80c005a024008802e5807d03580ec06002d0124b00e206b01d80c005a024be02000fa07403580ec05bb80d803b01b80bc05a029fe07d03c01d80eb067032815c0aafe07e03ec1d40dfb802000e206e036012408a030dc060827413208c80030417c0b8058027412300070830417c0b80580276e008003e81c40d004f01800b71a03d817c0b8059025806d740ae05602ac137b80bc050027413208ce106682f013a094048eb1030817c0a804f8c01840aa0380100064011c407c8247811abc38817e04001fc0dc05e02a00fba01bb40fe06f03200bfab1c0c38817e04001fc0e206402f71026c07f03380f807002900b47007602d010007403200b9600ec06002d0120074017b00b804e8264122088d620f00384a023803c01c00c00520260100074034005b802000e206e03381840920309600f006002d015002400bb80bc04e8268128091d6206a033019250071033810406e0290125c0100071034019c0c204f0184b80e206e01f00dc05e0290075540148064014009eae6b1d62023d62013e204d825c06701c00c005e02a00b6b10e204780c2054010007c034016eac70303e81c40da066be02000fa07a030815407955022005001800bc04001d00880238807f03e8082f808003e81c40b604d01df101f20f106082b7811a1c19c07f02f81525c07103700f806e02f01500a6fd17442500ac05400dc06002600463405702a006e027c6c5d105702a006e027aa802700680280138d015c0ac01d80aebf02400218d01820b101700b2000fe07d03981b80b803e01e7101b60c10550274133ac41c0060,0x140d13a9134512e3128c123511de1187113010d9108410140fd80f740f380ee10e8a0e260dcd0d910d480cff0cc00c690c460bc60b7a0b070aa30a4c09f509ac098708fc0898084107f807c6076f070b06a7066806500638062005af053c04f00499042603f6039f0362031602b2023f020001b401750136011100d2006f00250000))) else (if page < 20 then (if page < 19 then (0x17607f03c81c407603701780a67603001680a804001d00d00326c0b602080ec06e02600b5c0100071033814005e0299400dc060029012006400f2c03600c005a02400e80465003701780b4052019008ca00e204901b80bc052011f006701c00d4066032013bf81c007e03501980c80609401a006e03001780a40492802480dc06002f01480923803b0100074028011005df010007f03e81d00d803bbe02000fa074030816c0771802c015c06e02000c8053001680a804001d00d0017811abc0c205f02a007e3006102a80dc03e019e806483041520a4048de00fa07903b01600832c03e819406002d0154a00f206501800a404d2803400dc05e02d014f102000f106082e015b7c04001f40f4065016e4831418209d04c825a5003701780b40520089600c005a02a00e80178419a0b004e824410fcfc1fc0fc03f01f39f83f81e007e0385d204e0240038010ba409e048007802174813009000c0042e9027813001e00c55507002600c0018ba409c04c0070031da80d4066032004f841b60bb04e8266aa83f015c07c01755507f02b80fc02ee7e0fc07801f00e1c407f83f4182091e203c41c20c104ff101f20e10608267a083c015c0700177002d810a06001b70035416c06001b7102000c1048f101c20c10585d02d8166032e060239782000e206e02481140700300148092000fa07a038819407803801800a404de807c03c01d80c005e02a013006801d0007f038819c0bc05001f00c005e00e9d04b00f403e01d80c005a024005de025008003c81d80d00300148023400f007003001680a80520260065d02000f404101d80dc06002a0104001f40f206701b80c00520249700f8076030017809802200b8f015c09e03e010007c03200e,0x13c1135e12fa12a3124c11f5119e114710f0109a10440fed0f960f3f0ee80e910e3a0de60d9a0d500d070cbd0c730c290bdf0b950b4b0b020ab80a6e0a2509e609a70968092908ea08ab086c082d07ee07b20773073406f506b8067b063e05ff05c305870557052704f804e0046203e5036902ec027b020a019b012b00c800640000) else (0x1c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c0220096b032e87140ab0007083701b00c90500247700f807803701780b40540290064600b00380100064028007e203fc1c20c10505540e2047805e02b010007c0091803c815406e02000f80672018209f048823c098041ff07e830417c0b805802832e02e815c0ac015c001fe0fc07c83a81bc0d705f02ebc8124082030014809003a019f9078830417c0bc05c0280123ac40de069032013c05fd00c10548290122088d6207f037819005f7104001e40d005802080f8060020c6c17006082b811808003881b80d0050020cf824411e065b704001e40ca03c01b80c806002900a4b807c03b01800bc05a0260075b828013e099044021758071410a0659600ec05e02d0120044017ac0cba1c506af142000f907803541700a8aa804f017803c0090006082f81700ad04f8247641920c5058028012208e9401bc0ce03801800a40492c03600f006002d0148032e008003881940a00450184001a008203e01e00c005202601000235785c01fc08003881b00a004501800bfb81a00cf065031818208e020f5638185c010007d03881b80a0030014ca00ca04501c00c0052026c680b605702a004fb20d705f028013e08edb066830413a099048fd03a01c40dc05c0280134082030e807302e016c0b005702a4149aa0b604c0104073abc1fc071037819005f0007c83d01e00d806403141700a8eac70307303900cc064be82000f207403400f00640300148090033d58e0617807201fc0f207103501900b10007103701b00a003c01800b404800ce205f023808003e818404a02000ed5404001c40ca05001e00e005a029aa812e01f00dc05e02a0148044009c08d5e118030816806e02900c8046aa04a007003001480980480110056e03600f807803701780b4054029dc03e01d80c005e02d01200380190004101d80e005e02d012008001955023005801b808003200a00471010007903a019c07c02900b4001e40e204901800a4040019e204b025002f01680a402200f9701c40ce03e01b80c005e02abe04b00fa07a038810405a02a,0x17f1172316f1169a162b15d41597153114da1484142e13ef137e131c12b9126d122411e5117410e710b8103b0fd70f8e0f5c0f050ed30e7c0e3d0de60d900d390ce20c8b0c0e0b8e0b2b0aab0a540a1509cc0983091408b10875082907b8076c06e1066105e405730500048d041a03a7033802c9025901f3018f012c00c800640000)) else (if page < 21 then (0x15541c009e030007aaa83801500600145d004c0063b5169c0b405602a5d004f007ae80270039740b4e022ba45a90115d22d3827804401ebb04f826c10c084ff07e83d01c20dc05ddf809402a013009003c81c4060026fe06702b80e206f03270835418209ff9070830417c0bc0580283e01e00e406402e01600a90520223f81e00ef06702bb5787141fc0cc06401c40de02ffc07803901980bc05802b41560a4045ec030414009904b0253601700a905002641280918003041760b8058028013f7e815809002080c405f9741980c803f81f40f205e02080ec06ff20f007203841aa0c8062830415174013809801080465c07f03580ec06e03001780a75881ce000e206e0280134078030016809001997025c0ba05702b00dc03e018003bf419a0a004e82501237e01580a802080c7901a80cc06283041520a60520247401820910470230111fe0f1076033c182091c680ae0540104063e20d0060828012208c0446f82e813c09b0456803341820b004e82441110007d03d01e40ec06c03400f00711e01f008003e0130076ae0e283579f01a80cc064e204001820a0ed60ec06e03040f8078d6065d0e283301913605b01d807c03b01c00dc04dac0cba1c5032eb032e87140e2051027eae0e28397ab1c0c2e00e404001e40e206e02781340611002800c003a01100700223005802480a404001900a6b032e871400bf20f6072838418a0b8d505b02b808203ffa05f02ec15409a01d7f83f41e80dc06082ef58197438a085be02000fa07a03c813408a03cbc02000fa0790340160071a20c906282e01600a905263405702b0082031fe07d83bc1b40ba,0x12ad126e122f120a11cb11a61181115c113710f810bc107310000fb70f880f320ec20e860e200da30d5a0d040cad0c610be10b710b320ace0ab60a3909c6097d093e08ce0885083c07fd07a7076b071506a5065b0636060405d40588054904e504b30467044203b5035e030702d5028c0250020701be018c012800d1007b003c0000) else (0xc506082e815c0ad0488217801be0d906a032013174813809803081040432e01f00c005e02300764831418209f04e826410f97016604101f80bfb51abc0e4071036819805b7e03f81e80f206102f00f806f2801b80bc05202400880238019809e04c0130082021de05b828013e09a0477603041600ad0550292000e206e03401340700300148098049dc0c105802bc15409f0476082b41540a40488233880fe07e03e01c00c10507e836c1820bb04e8267880c105702b01500a00487101820b00504001c40d806802800f006002d0120033811abc23c06102a00f807601f00e805bf41f20f60740306000e206e03401400700300148098049c507b02e016e0b2053025a000fd072837018a0bce060f00387102000ff07e83781af2803c819406e02f01680a75885801f008003081780b405001071409a005d6214e06701b80c805e02a014009e04d0077101e20c105070303901a80cc064e406282b01500a5ed60fe07e0204083f20f106a83141820b8054fe83841820be05c0280081c401f807e000ff07d03d81d60c1057c001fa0f407583701798d016c0ae05600ec05200c0044b00d604d01e00c005a024008fb835c1820a004c8253d817c0b7053025806dac0cba1c5072c400c2049018006402200e8e017008202000e8050019d58e06554097019009e03e01780b4052004ba411c04f027012006102a80ec021e40c205e02c014008203e01e00c004174813c09c0308104043d58e0617c04001f40f40740388198079d58e0606f032013c05fd58e0614e06701b80c805e028013c0560270077030bc03f01f00f003901240330007103701b00a003c01680a40190007c83941ae0c505c7f83e41e80d806082df8a0d506082b014009d0485000f206102080f807803001055507803300e004cba00900085d2060828403c01c00c55507e02b00f802c,0x152014ca1481143513eb1395135612fd1299124211ec11a3115a10dd1087103e0fe70f9e0f470f170e9a0e1a0dde0d610d0a0cc00c9b0c510bfa0b870b640ad70aa70a680a2c09ed09970941091e08c7087d081707b3076a072106ef0698064105b4054104c5047903f903ad031302ad023d01f301aa015300ef00b0008b003f0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x1f60df06b0353601700a004c825011a08aee06802f81600af05002441098a0b0054828013e0910460228109740130037011005c014004de06782f81760a004f8264109920910450227c015c090038007c01e004fc07c83c018204101800834019e0b00500244118084afc03700c805c014004aaa0fe05601f80597401380980308086b013806a033019005801cba00c105080700317401820a100f0062aa832013c04800f5d22aa83c013007000c6362aa83c015c07001755507002b80c002eaaa0e005601800595e09f04782135019e0c105f027c12c091f7070035017c0a004f825811dbc0be050027c12c0890426282a412208a044cf824411e0848003fc1fa0f506782f816f0007f83901a80cf05f02df4019a0a9050024411c08ccf048823c1095f8aaa012af048823c109140860425e028013a094047822f2f8304083ac438a17e08083040f0064030815007dfa0f9068832418a0c1d6217e072035010007f03c81900a804f01f6b10bf035010007f03c81b80c805e02a00faf008003c81940b004501c6082f81700af05682800816004001840bc0580280077d81dc0e706c832418a0a68003fc1f40f806f035817c0b6eac70335817e438a12e05b02b80e404f01f00c005e02d0090038009c507f83e409dd00dda07103501a4053c408f01840b601f00cf101fc0c105801f80c202900f7101820b0048dfa2e882b0150025d5e0e003501980c8060ff07c830409dc507d02f81780bb055026a000fd07c83ac1b80bcc505e02e814009e04e825010bd00c805c02c0148098048022410997438a0ce066032009dc5067033019009802700636c1780a004e8250119c5070035413809803001040437481c00c804f0260090041010f1419c0cc06402b009c02c,0x140913da1384132112b1125811f511c61170111a10c4107810390ffa0fa40f650f260ee70e9b0e4f0e100dd10da20d4c0ce90c930c570c280bd10b7a0b240af50ad00aa10a7f0a360a110991094808bb082e07d70781072a06d4067005950565051904cf046b043b03fc03b00381032a02e0027d020d01c1016a012100bd00570000) else (0x12802480dc05e02d014ea83141760a004f82777015a0a004e8250123e20e106e0360182091be01f40f206c02e01075783f00e206d03300b63006102480a403a019fd07083781920c1048ed830416e09f04c823a3806102d80ec03a019be01fc0fa06102a80ef8812e03881ac05e029bc01f40f206102b80dfa083c01c007003073f07f03e00fc078cc06402e80ca03afd0668274132091e7e0f807801e00e1c4070833c13e099aaa0f007001c00c1abc1c00730304001c20de06c034013b2e03901b80c803e01b80c005e02d0090038009d58e0655409701b80c803e01780a4022004c105d827413208c045f6b0e203f81f8020e200fc05f8d03880c105702b015003000f80600238d015c0a804800c6fc02b0120041018e082dc13e09904a0223880ff070830413f55025812801d80e005a02901300472e04d81740b605702a007c03800b5d004f0260082021ba009e04e01040439701740b605702b015000c00465c05d02d815c0ac05400f807001600665e2e882e815c0ac05400f807803700d00335418a0bc05002741198d8ba20fe06703041740b1054024408a03e01e00ec070037018006bab1c0caa812e05702100dc06402780f807603001780134018a0b0050027c122088db05f028013e09604765d0e283f81980c804201c40dfaa0c505c02a4140099048cb80dc06702780f806002f0148047581a00b00500278130097048eb10e20204082020bf02000fe07902f013c06e02fd6212e037019009e03e01800bc05a02900ffc83d81e80f106c02e230061024810403a01900477033c17c0b005782981090007d03a01b009a02000e8050023740aa81c408f04601820a102c00f8038016008e802c015a0a004f82441117809f04e826412208c0448213501780b705202741320910460223a018a0b705802a412208a04272035019e0c505802a41400910426783341400910460220109ac438807c03c01c34019e0c5058028012208c,0x163515eb15a21559151014c6147a143013e7139e1354130a12c01276123711f811bc11801141110410c5109310490fb10f240edb0e9c0e790df90dba0d7b0d320cf50c820c0f0bd00b910b2b0aab0a1e09d508fa084607f007a7074106eb067a061705d8057404e7049e044703f1038102e70291022e01be015b00eb009500560000)) else (if page < 25 then (0x10007903b01c40ca03c01c00c005a02afa071027812406002f01480980110007d03d01e40ec06803080e003bc50a082d80f205702080ec06e0199404600a204902280c005202000cca023003701800a404c01f00c8046c014009204101800b403a019008fc83d01e20d8068830417c0bc0504001ec0e206b02800f806002f0077103701a008203701780a404800efa079024811408203e0180074033d00dda1c40bf01fc0c805e01780ae000fa07103701a007002d0148022b80d003b01b80c005e02d014803a000f207603a016004001900b00525011801800a404c02000c80580237e04001fc0f206e03080dc03fa00b704e826412208e0440213b81bc0be05802bc14009f0425b00f806e030014808c02c008aa81c409704a005e029008801aaa04b00d803b01800b4018006a804001e40920300148080033b809a04501d80dc05e02d014fd03c813408202d01000740290007f83f41dc0e406f035017d7e41e80c1052025008203f017ee01f00ec05e02d0148038019c40bf04b810007f03380c005fa007803701780b40540290064001e40920300148090040019e204d80f205701c009803fc407d02f013e099048821be81e40e202d0148030011c507f03c01c006f030013ee0080038819c09e0490184b00d804d01800b405201d8e01f40c202000e80680297003c81c40dc05002080a63806102a80f004001d00d7f03f41f20dc06d0304175fe0e406082bc15209104271023c02000f80740220079401e40ce03001780a40490007e83b01b80a004e82322006102680c003a01100771507f03c019c06f03200be2005002080a40320110067e83e41d80e806a03241832c01800b405401d00d80565c07102780dc05e02900fed830417c0bb05902a80830007f03841aa0c5050027a5807d02680c005a0290064a00e204901800b40520199701fc09e03701780a4023c409701ac05e02900f8047b587101e20c10568082e013e09d04c824410ffe0db05d828013e096ce066032017404e01d6af07001e40b405900cfe833415a0aa05202325006801780a4022007,0x17bd174016d1166115f0157f150e149f142f13bf135012e1126e11fe118e111e10ad10490fe60f830f200eba0e540df10d8f0d2d0cc90c630c010b9d0b3b0ad80a810a2a09d5097e092708d00879082207cb0775071f06c80671061a05c3056a051304bd0466040f03b90362030b02b4025d020601ba0171012800df0093004a0000) else (0x3b51abc1e00708e00ec04001f00e804400b0007f03d01c40dc06c02f014007c030cbc57f050810004401c00c5540e204a023003801800a4040019005001a000fd07d039418a0bc8003f41f40d506282f3ab1c0cd6065d0e283380f207102f013c08203e017803b9418a0bc05c02c8129c20c90608274132091b801e40e206e0308124061d80e505e02e81600ae056e5d0e283940abc80cf05f02dc1600af042636078830416202e0146b10e201f80f8070ed61c407881f00f197438a0e5067013b8197e01c80be05782b011c08402080c6e0080038819409e0450185c0230080038813c09204501c00c005e02000c8053a01600a90530223e41ec0f40740360153d80b005682a8119e20e406803041600af04f8244109dc0e406082c015e0a904f82381098d8ba20ae056010406374023009c04c00e004001600463605b02b815804101b00c73413e09d048dc01fc0ce05702000e206f02801140619781740ac02080f72f174438a0ba05b02b81580a803d00f807801a0047f03e41e80e8073030417e0b804f810680080030810407c03c0180067b583f81f808003c81d80dc06802f00f8071da8e826afd5e65e2e883f01740ae05602a00e206602780df2e87141c006a03301832e02e816c0ae05602a00980450180078038010004001b041600af055029813e08ecd06082a413e09d048dd204f0270130041010cb80dc04f01f00c005e029003e5d0e283c00e006a0337503841bc0d406803301960c805002601157c04001f40f205f02d80f0077c20da066830417409e04e82678a10007c03841a80d0066830413a098b505550480048021d58e066b032e87142e008003881b809e030016e3405d02b00dc03e01d80c806002f00d003b1a02d815007f03c81c40dc05e02800f8061978ba20ba05b02b00d003801800bc05200eeac703358197438a17004001c409e030014f02357955038811c08c018407802900e8066aa04b825006501f00ec06e03001780a40238008003c815c08203e01e00dc040019c680b605702000fe07d037017807601aba01f00ec06002d015008003a01a0064001840bc04d022810407c02d01480831a02d81580a803400ec070030017803ba01abc2fc07f03e81900c205401f00bf8817e09702000fe06e02f00c005e029,0x19f219c0196918ec1893180617bc177216be1675162c15d5157f154d14f714ab146c142d13ee136e13171272123611ed11b1114110d11085101f0fc60f970f190eda0e330db60d520cc50ca00c060bba0b060ab00a670a1b09b7096b08e1087d081a079c075d06c3063605a9051c048f0402037502f8027801fb017e00fe007e0000))) else (if page < 28 then (if page < 27 then (0x3b5871018207e03c6af0e20304102061011f1010007f02d80a804001f940124070030014808f8a0d705f02e016e0b205300db5783800fa05d02b015003b2801b80c005e02900a8022e807101c209e048008403e011e205e40ec06e034019c0bc05802b80f807174813c09803081040437c04001f40f407902680f35887100f60700330192fd17442580ac05401340780300155540e204b825011001800bc0520200088032f008003c81d80b005501c71007bc406082bc153c407e83041780ad04e82676018209d04c825afc07f03d01e40c203e01b807ef012804001e40ec07102080a404ddac3880ff04081c40c30007e03dc1c20dd06a034013ba1c1f80f006601c00da02de204001820be05e02e0161ac43880fe07e03e01e1c404e82641237403880610208087681b20c904cf40376871025c07903b81b80c8030017f1025c06e01800bc05a026d6265d0b8033019008003c81c40dc06402780c3a01600a904b821f7819e0ca064824411c0870276f033c17c0b704f8268114084e203c015807803800b0021a00cf058028013a0910430212c014e0a0048823010fa00b0050025c12208788014006002d0100074022008dda0f80780380102041c105682a40839781740b605700cc05d0107c83c01820410180082000ff07e03d81dc0ea06a02f8175fe0d4060828013e09a0477141ec0be05b829813e087c105d827c13a0960477203041760b005782b411c03ad0e0f007003381980510277f83841820bc05d82e01600a0ba009e04c00dc02fc08cba1c502d015b901980c806282f01700b20520212aa04700b604501e008003a01900a004400dc506e83341780b0054028013a0910427283141780b00568232e016e0b00548290122087f106782c014009d0488223ab1c0c2e008003f81e40e206c02800c2000fa07403881a00c204d01e00c3880c10548246fc08003f81d80e206b01f00efb51bb41e0070,0x15da159b154f14f814ae144a13f1139a133412a9125d120611ba114710ba1063104d101d0fc60f8a0f260eb50e690e050dac0d550d090cd90c9a0c6b0beb0b940afa0abe0a5b09f809a1093e08f508ac084807fc07cd0781072a06b90663060c05c30560050704a40465042603b6032902ab0262020c01b6013600c6009600320000) else (0x4001e20e806a033c18a0b00427f83841be0d4ff077839015fe20ef07202bfab1cb41ec0ee07503a01c80c60537203581a80c806282f014009f04e82535019e0c105f027c13a084e106f835019fbe0dd06a025fa81c80b7054829fa0840418207e03901c3b41cc0cd056f883bc1c80cfeae072ed473f07801c80e1fe0f10778393fc1be0d404fff83bc1c80cffd07083741adf20e106d0367bc1d20e4055f7839019e0afdf06a033c13fb40d606a7503981c9c409d01b40d603e00d55409601b0076030016804400bac438808103f01e25003701800a404c011002f100e2031008dd00e203fc18209d00f0073d01b807c03c01d80c005e02d013006be41d40e9054f10067da0e7f760b0056828013a091045eb10e20384102079038eb10e2038418008003c81c408201f00cf083341780b005482741239c0ae04f023c10bc404001e40ec07103280a4029c0c3880c105801c3811abcaa81c40bc818405201d00cf101fa0c105802bc15bc407603041600af056eaf2e807101e00c101880a7811abcba05540e2030414207d03c8184038011ed46ed08083f018207c03c01c80e1e20e106803301900c50608246e807101980c100f0073c41d80e80708304123780b7052828013a099042f101ea0d50608274133c407f83b81bc0d4060828013a09904a0233880ff067828013e084dd8013c681c409404601c20c105f02b41420400187101820a1048d550e203c01c00ae040018006001fff067830416e09f04c823a3c06102b80f806e01f00e806a3803c016808003a01a00c80465c03e01800bc04601f008ca00f207101c00c0052023,0x127b121711e811b9118a1117109a104410150fe60faa0f5e0f2f0f000ee80ea90e7a0e4b0e1c0ded0dbe0d8f0d600d310d0f0ced0ca30c3d0bfe0ba70b770b1e0aa20a730a5d0a4509ef09a3092308cd0891082d07ee077b073106e7068e05f40581051e04d20489043303e9035e031402fc026f023f01cc0176011200ae00570000)) else (if page < 29 then (0x75632e87141fc0fc07803800c004f01f00c38a0d406082ec16e0a004e82675883781b00d706082d814009e04e826411808b042018008203b01b805b141700b60500278132097042fa03901a80cc06403141780b80596b108083c418206e032013c08a0410158087c41ca0d006703141600aecbc63507d02f01640aa04d00eb8a0cc06402700380058800bc05202000c804401c00cc105d02dc1600af056029811c08ad006082ec16e0b0050024410e036d6068706f03401940c6047013b8a0fc07c03501780b80590217589748aaa09000871427403e01e00ec06402a00d5d00e202400c2021bf20fe05701c40de064d620fe03881bc0c9c407e8304140071037819005a02b0087101820af048f6b3a01c08d5e1c408f030414007903081700b4050026808003fc407f83f419e0cd060f101820ad048e342e8071023c0c105680a404001f00d00380157e03880c101600a2e902781380900308087fc1c80be05802bc15408ee406782ec1600af04f8213781a80be05d828013e08e0426a033c17c0bb050027c109fe0e406a033c192091042013b880ff07c8306000fd07a037c1b20d405e77039017c0b705802bc11c084ed61c408083040f0020e2027c13a099e2038413e099ee07203781a80d0067832411c04eee072030417c0af0568238109c80cf06082f815e0a90426a033c17c0b7050027c109c00ce05701c40de0640304001f20e10678334141c80cf06082f815e0ad0425d00e20078038010e065d02aa81a80cc064e203f41f20e180038419a0bb04e82475819a0bb0500274123c20dd06b02777c1b80d605e028013a08ce106b02ec14009d0467101fc0f903e8083880ff07c8387880ff07c83c7880e104f8277880cf06082b413e09df906d0364133abc0e406a033019004400a0030013c41c80be05782a411c084ba05b02ce000e106f03501a00c905002777c1a80b8050026c132094,0x15af152214be13d6137313031276122011ba1170110c109c102c0fc60f620f230ebf0e800e340df50d770d470c790c2f0bff0b650b260ada0a840a2e09cb0975091208e2088b082807dc07ac077c070c06a9065305fd05a7055d050704c8047c044c040203b9038a033402eb02ae027e024e021e01d401a5013200dc00ba00560000) else (0xeac70336c9ac0d5e65d0e285f82e00e406a03141820b805802a414009d0488210100064027810406002f0168087ab1c0cd6065d2e884bc1a80c104c01b8082029010f563819ac0cba5d109783c41a00c104e823c09004101780a4043d58e066b032e84bc1a80c105401c40dc04101780a4043c80d4067830413e0840208087ab1c0ccba55409703801a80d106081b80c806002080bc042004eac70332e955025c0e006a030416006e032018008202f0108012e8030413a08f0420104043d58e066b032e9744aa812e06a030415206e032010405e0210026a0304138041010f002780c004f017803c009a80cf06082dc14009f0425f907003501820bb050027c11c08402080db5019e0c105d828013e084e206e03580f807803701780b4053c507003501820b7050027c13208ed601c5067033019004eba012e03901b80c804f01f00dc06002f0168048009ac41a80ce04001fc0e206402a014009e04d01f00c005e00e8003fc1dc0de06a02f8136097cba0f0072835019c0c105f827c082021de06e83641a80be050027c11d8d8bf20db05f02f01760b8059029812c06e01f00f007402f01680a4019fe0e106e03501a00c105065e2e884b81820ae05502a013406e01f00c005a00ecba1c506703200e206f017eaf09701c80dc06401f00c005e02d014808801c004d406082bc082021ba41c5072838013c0980208087e01ca0e006a032018a0c105b028013a09904882132e87141fc0f807803941a80ce04000f8061ca0c506082d814009d04c8244112084f107203501a20c50488213901a80d006282c014009d048823b901a80d106283041600a004e826412208ed6065d0e282c014009104702000e206e02801200780300168093b587141fc0c105f02d81600a004001b80c205e01e00ec06e02600d76b07f03e016c06e03081780760370136282c01400910470217901c20d40688314122084de06b82f814009f04e8238109820900208087fc1a80c105f028013e09d0470213841a80c105f028013e09d047021f81974425c0c1039019009e04101d80bc04200ee806ed2aa04b80dc06401f00ec06002f0070012000f907b03601a80d10660314170084cba1c504281972e871419c07f03780bf2e87141aa0c104f8183b5197438a0ce03780bf1b17e417c0b8059029812c036e106f830413f97438a0fe07e03c01c00de068032818c08e033018007c030,0x1b3c19d2192b185d17a91746167815aa15511483144713f1139b130e12b8124911d8118c10e510240fc00f400edd0df50d9f0cf80c9f0bf80bbc0b560ab20a2509a8095208e20858078a06af062f05e60590052d04fe048e041e038402ea026c023a01ee01a2015600f000c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1910 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9595 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000002000000000180000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000400100000000000000000000000000000000001000100022010102012002001100000010000080020001a00200000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9596 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9596 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9596 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9596 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9596 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9596 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9596 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9596 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9596 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9596 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9596 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9596 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9596 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9596 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9596 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9596 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9596 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9596 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9596 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9596 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9596 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9596 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9596 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9596 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9596 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9596 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9596 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9596 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9596 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 54, refAt (1856+i.val)<9596 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1910) : refAt i<9596 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
      · by_cases he18_20 : i<1280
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
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9596, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1910) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9596, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1910
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaed0180c220406030bd70180c172406030de50180c2b340603064f007540bf61a8e07fc8175c016405d705990175c055405d7015f0175c04ec05d708710175c201405d70ad30175c0424110101a3815d8068e0a7606a480bec1d1402fb071f00bec016402fb0067045b4051e0ae6014782818051e1092014781bd8051e06f2014782758051e09e20147855e8051e1a360147866a8051e0b4a014781b08051e06020147817e8051e0b5e014784d18051e02fe014780a3805f60e4a017d846f805f606ca017d82d1805f6062a075880a3c071c028f01a100a3c1fd4166500ef82e8803be0b9e00ef858c803be152200ef8332803be00b200ef809d82b4a01d7058d0075c3a6401d700cd0075c034401d700c90075c0cdc01d70b390075c165c01d705930075c1fac01d709cd0075c3ad401d70ed90075c174c01d7061d0075c051c01d705cf0075c03ac01df034b0077c068c01df00ef00bec0d3c02fb02eb00bec07ec02fb01eb00bec2c6402fb0ea502e84051e0b1a0147859c8051e0b2e014783f58051e139a0147875a8051e0ba60147830e8051e1db2014782818051e0382014784fe8051e142a014785538051e1416014782cc8051e0b3a0147874c8051e019a014780688051e018a0147819b8051e0b26014782c78051e06f6014786968051e04be0147876d8051e170e014782e88051e0b8e0147864d8051e143e014780be8051e09a2014782838051e195a014780f68051e1b66014780a3816f61d5205bd83d7816f6064e05bd86b6816f60e8a05bd838f816f6152a05bd8412829fa028f0e9900a3c3b64028f01ed00a3c140c028f033700a3c1fac028f037b00a3c0afc028f08d900a3413460fd604d182cc81346154e04d184e6813461d3204d185058134604be04d181bd81346066e04d185c3813460b8e04d1850f81346167204d182cb813460b2604d18696813460ba204d1827c813460b1a04d1875a813460ba604d1830e813461db204d180e081346142a04d180668134601a204d1806481346069604d180d18134605ae04d1815881346140a04d183fe81346067204d180a38134616960ea480d1c1fac0347034b00d1c21c403470eb500d1c2ce40347059700d1c1634034705d300d1c18740347068d00d1c15cc0347059900d1c3a64034700cd00d1c0344034700c900d1c0cdc0347059300d1c0dec034701a30268c173c09a304f90268c34b409a3025f0268c2e1c09a301e30268c1d6c09a305d10268c171c09a306bf0268c287c09a303250268c13440b7b0a4702dec2cf40b7b033902fc4068e038201a3875a8068e167201a382cb8068e0b1a01a382e98068e0c3a01a382c88068e0fd601a383468068e0ae601a3876c8068e1d3201a380668068e018a01a3819b8068e0b2601a381bd8068e01de01a387548068e064e01a383a28068e0e3e01a384588068e00b201a382ea8068e0c2601a380338068e00de01a382e88068e0b9601a386dc8068e1cd20b3c8077c0cf401df07eb0077c0d2c01df08710077c3ad401df0b390077c165c01df058d0077c174c01df061d0077c0da401df08490077c15bc01df05730077c166401df0e990077c033401df00d10077c032c01df00c90077c031401df05930077c0de401df025b0077c0a2401df02990077c2c6401df05d10077c055401df04930077c268c01df06130077c14e401df00670077c3b3c01df06950077c359c01df05d50077c05dc01df0c930077c1c9401df06630077c171c01df03610077c051401df00ef00d1c2d1c034705af00d1c1f14034705a500d1c307c034701a302d14124e00b20493809d82b9a05d701c10175c1fac05d7034b0175c21c405d70a150175c3ad405d70b390175c165c05d7058d0175c174c05d7061d0175c164405d7068d0175c0cf405d705990175c3b6405d70e990175c033405d700d10175c032405d703370175c164c05d7037b0175c0b5c05d702cd0175c0ac405d702b50175c171c05d707fd0175c324c05d701750175c05dc05d701470175c2d2c05d706c10175c096c05d70b190175c174405d70d670175c019405d700670175c172c05d706130175c22d41da50147859c8051e0b2e014782c98051e0b1e014786b68051e1dc20147849b8051e008e0a7e8075c3ad401d70b390075c165c01d7058d0075c174c01d707eb0075c288401d7061d0075c070401d70a150075c2a9c01d70a0b0075c167c01d705990075c167401d70ed90075c140c01d70e990075c0cdc01d705930075c163c01d7037b0075c141c01d705b50075c331401d701ed0075c03ac028f02d300a3c0afc028f08d900a3c35b4028f0ee100a3c24dc028f0047053f403ae028e00eb874c803ae03da00eb830e803ae067a00eb8424803ae122e00eb8281803ae019a00eb8068803ae019600eb8062803ae066e00eb859c803ae0b2e00eb82c9803ae0fd600eb81bc803ae0b7a00eb812d803ae053200eb858c803ae0ba200eb8175803ae064200eb80758124e0d8a049385698124e064e0493802c8124e1d6e049382498184a05d701470175c1cd405d70c670175c05d405d705a30175c239c05d702eb0772c0d94184d05bd80f6816f61a2205bd846c818aa03830eb500e0c2ce40383059700e0c1634038305d300e0c1fac03830a2100e0c164c038301c102dec173c0b7b05bd0772c2b341dcb061d0772416f6167205bd82cb816f60b2605bd80e0816f60b9e05bd875a816f60b1a05bd82e9816f60fd605bd8553816f6141605bd8510816f60b3205bd876c816f60a0605bd874c816f6066e05bd81bd816f604c605bd8755816f61d5205bd85a1816f61dce05bd82e3816f6069605bd854b816f60a0e05bd8774816f603da05bd8688823920383017900e0c07040b7b0eb502dec2ce40b7b059702dec16340b7b05d302dec16640b7b059d02dec1fac0b7b09fd02dec16f41dd70aa70775c282c1dd70a210775c3b641dd70e990775c03341dd700d10775c0cdc1dd705930775c0dec1dd704f90775c34b41dd7025f0775c2e1c1dd705d10775c3bac0b8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d185d78134616460b268180c1634060305910180c1654060305990180c1674060305ff0180c0334060300d10180c032c060300c90180c0cdc060307eb0180c17c4060306690180c0dc40603077f0180c244c06030ebd0180c220406030bd70180c172406030de5007540b9e053202e7874c80b9e04b602e7813180b9e0fd602e781bc80b9e06f602e7814f80b9e1db202e7828180b9e0ade02e782b980b9e066e02e7817380c060cc20301861380c06156206948173c163405cf05910173c165405cf05990173c167405cf05ff0173c1fac05cf03790173c0dec05cf029f0173c3b6405cf056f0173c3a6405cf0b390173c165c05cf05930173c163c05cf02e90173c0b9c060302fd0180c35b40603) (ReplayFast.packedGroup 2 0x301875a80c061d320301812d80c060f0e0301859c80c060b2e0301844780c060fd60301833c80c0605320301814480c060b26030182e780c0606620301827480c060b1a030182c880c060b2a030182cc80c060b3a0301806680c0601960301806480c06018a030181bc80c06060204d1828681346183204d18299813460a5e04d182e581346196a))))
def a0 : List (Nat × Nat) := [(117,0xeac7033581974ba20c10388190082021), (119,0x3ab1c0cbf45d105602a0100071037014008a03c01c00c005e00c), (163,0x7563819ac438a0e106a03241820bb05802b014c0a5050027411008003881b80c804f01f00e006002d), (190,0xd6212e037019007c03001780b405200e), (209,0x1f00f00748314150089), (224,0xeac7033581974ba212f06a0304082021), (371,0x5d107e83241820b104f0230082021), (373,0x32e87141c00ce06602000e206d033812007003001780b4052024), (382,0x1b40c90608274132091), (384,0x5d107e03a81b80d406803381820b1054027813609504501f40e2066030010406e021), (585,0x100071037019c09a03801800bc052024)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14980ca80526140e05a28023c2204008f07eb0023c0de4008f037b0023c0a7c008f0ed90023c140c008f0eb50023c1a34008f05730023c3a64008f03370023c2ce4008f05970023c1664008f0a210023c2854008f059d0023c171c008f05ff0023c2f5c008f05c90023c3794008f01490023c3aa4008f0b4b0023c3b74008f058d0023c0704008f05d30023c2a5c008f0edf0023c29fc008f004701e3c24dc078f04fb01e3c1374078f067701e3c2cec1679014982cc805260b3a014985eb805261bca014982ff805260b9201498440805260fd6014985108052606f2014981bd80526053e0149876c805260a0601498346805261d320149819b8052604c60149814480526159a01498075805261dba014980a480f1e064a03c7836280f1e16e603c780f080f1e177603c7810c80f1e0c6203c7835780f1e1bde06aa80a4c22040293059900a4c171c029307eb00a4c1674029305ff00a4c172402930e9900a4c098c02930acd00a4c287c0293037900a4c0dec0293029f00a4c3ad402930a2100a4c38ac0293025b00a4c097c0293034b00a4c21c4029300cd00a4c0344029300c900a4c0524078f03c70300c0f740c0304510300c05541339014983f5805260d1a014981bc8052606f60149814f805261db2014982cc805260b3a014985eb805261bca014982ff805260b92014984408052614420149874c8052604c6014985668052601d60149876e805260b8e0149850f805261d6a014987158052605120149812d8052604be01498424805260696014984388052613fa0149850a805260ae6014980668052601a2014980658052601920149806280526066e01498331805261d2e014982d28052610f6014980a48180613920601853e8180616ae0601822881806092606018300826720293090f00a4c32cc029301490334c31bc19f5066382cc8198e0b3a066385eb8198e1bca066382ff8198e0b92066384408198e0fd6066385108198e01d6066384248198e0b8e066384fe8198e142a066381bc8198e06f60663814f8198e1db20663874c8198e018a0663876b8198e17760663853b8198e0ffa066384128198e05c606638678816ba058f0df1070140aa60fd602a981bd80aa6066e02a9874c80aa60ae602a981bc80aa6053e02a9876c80aa61d5202a9814480aa61d6a02a9859c80aa60b2e02a982e980aa60b2202a9828180aa60d1a02a9806480aa6018a02a9826e80aa618ba02a9817e80aa60baa02a984fc80aa6067e02a9803280aa60b9602a9810f80aa60e0602a9829582c4a02b70e9900adc2dcc02b707eb00adc1a3402b70b3d00adc164402b7059500adc166402b7037900adc0dec02b7029f00adc3ad402b70b3900adc165c02b705d300adc15bc02b7057300adc0d9c02b7015f00adc056c055301650154c198405530b430154c3b8c055302cd0154c3904055302a90163c1d5c058f0e330163c0b1c0cc70df10331c14840cc7052d0367419860b8e06618402819860c9e08b680a3c3354028f036100a3c1fac028f037b00a3c15cc028f056f00a3c0de4028f029f00a3c3a64028f0a3f00a3c1a34028f0b4300a3c2d2c028f032700a3c1644028f059500a3c1664028f0eb500a3c2ce4028f059700a3c174c028f0ed900a3c0d2c028f00cd00a3c0344028f00cb00a3c0324028f00c500a3c0cdc028f098f00a3c172c028f05bd00a3c1274028f015500a3c21c4028f080500a3c2bb4028f064b00a3c22b4028d05bd8398816f602ee07248299c1fac0a6703790299c0dec0a67029f0299c15bc0a6705730299c2ce40a6705970299c164c0a6703390299c28fc1631030183f580c060d1a030181bc80c0606f60301814f80c061db20301876e80c060b1a030182c880c060b2a030182cc80c060b3a030182ff80c061d6a0301859c80c060b2e030182e980c061d32030185a180c06064e0301828180c060ade030182b980c0601920301806280c06066e030182c980c0611b20301837e80c060c620301827780c0609da0301827480c0609ae0301859e80c0616e60301826580c0609920301851f80c060b9e0301826880c060d7e0301851b80c0604b60301814480c060602053382e8814ce163205338742814ce1d0e0533865b814ce19fe05338767814ce16420c6c8268c2ce409a305970268c164c09a3058f0268c35b409a3058d0268c164409a305950268c166409a3059d0268c17fc09a307eb0268c0de409a3037b0268c0a7c09a3056f0268c1a3409a305730268c3a6409a302d70268c3aac09a30aed0268c220409a30bd70268c172409a3064f0268c379409a300eb056640c060b460301859c80c060b2e030182c980c060fd60301834680c0606f2030181bd80c06053e0301876c80c061dba030182b980c060ade0301819b80c060a060301837e80c0609de0301874c80c060c620301826b80c06167a0301826580c06147e030182e780c0609920301827480c0609da030182c780c0611b2030186b680c060b1a030182c880c060b2a0301875a80c060ba60301819380c06019a0301806880c06018a0301813180c0604b60301814480c0605320301810080c06060204d1858c813461d0a04d181b181346111e04d18268814ce09d605338659814ce13f605338701814ce05b60e188275c22d409d7015f0275c01f40e8904d182cc813460b3a04d182ff81346159a04d18653813460b9204d184828134613f604d18170816ba06030b390180c165c060303370180c1fac060303790180c0dec0603029f0180c3b64060305030180c1bf4060304ed0180c1a34060306310180c135c06030b3d0180c132c06030edd0180c1634060304e90180c1324060302890180c3a14060305930180c3a640603025b0180c1744060302010180c15cc0603056f0180c13bc06030a3f0180c173c0603058f0180c236406030d6d0180c1644060305950180c166406030eb50180c174c06030b430180c0324060300c50180c373c0603035f0180c0c0409a308c10268c329c09a30d510268c171c09a301670268c019c1321) (ReplayFast.packedGroup 4 0x5260b2a014982c8805261d320149812f80526102a0149812d80526102e014982288052605320149814980526051201498131805260fd6014983468052606f2014981bd80526053e0149876c805260b1a0149876e805261d6a01498405805260a06014982b780526019a014980688052601960149806480526018a0149819b80526109201498566805260292066385dd8198e1d2e066382d28198e02c6066381e38198e0c020663810e8198e0432066386e88198e167a066385b98198e1d36066384d88198e042a066381558198e0a3e066383628198e0d52066387478198e069e0663819d8198e0b5e066380a282b4a0c0306310300c1abc0c030def035540f1e0b2a03c782c880f1e102e03c7840a80f1e101603c7828180f1e064a03c780f280f1e167a03c781e3818061a42060183578180616a2060184078180613d606018198818060f42060184fc8180601660601846e81806068e0e6081e3c1654078f059101e3c205c078f081501e3c202c078f032d01e3c0854078f021301e3c3744078f080d01e3c2ed4078f021d01e3c27e4078f0e4501e3c0cfc078f0b7f05894052604c601498566805261092014982ca805260b220149812d80526102e0149812f80526102a01498405805261296014983fe8052603c20149817e80526065a014981aa80526056201498171805260d8a0149862e805260b5e0149819280526101a014980a280526176a014984a88052615be))
def a1 : List (Nat × Nat) := [(35,0x65d070034019c0c90608180082021), (163,0x5f906483041600ac054829813008f04401c40dc041016809004200c), (164,0x38199701c00c906082c4082021), (173,0x5f9064830414c08a03881bc082021), (340,0x5f9068032418209904702200dc04101680a404200c), (355,0x8003841a80d0067832414009d), (384,0xfc06e032418209e0478230082021), (483,0x65c0e283801a80c105f02e015c0ac054028013e09d048823811a08403700f8078038), (616,0x2e883441920c104f0260082021), (629,0x1c40ce04101f00dc06002f014809804800e), (665,0x2e883241820ac0530244082025), (734,0x10007103701b00d003c01800b404800c), (768,0xd405f02f014009f04e826811c08c), (816,0x1a1c38a0ce06601a80cc04e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed85a5803b6066e00ed859c803b60b2e00ed82c9803b61d2e00ed874a803b602fe00ed8029803b614f600ed8076803fe067200ff858c803fe09f200ff812f803fe140a075a8076c1fac01db01490076c0de401db037b0076c0a7c01db068d0076c15cc01db0ee30076c0cdc01db0ed90076c3a6401db0b4b0076c3a5c01db0eb50076c2ce401db05970076c079401db0b3d0076c2bdc01db0e950076c05fc01db00530076c29ec01db058d0076c174c01db00fd0076c164401db01eb0076c164c01db05d10076c2dcc01db03250076c06ac01db05990076c167401db05ff0076c219401db056f0076c0d2c01db00cd0076c034401db00cb0076c032401db00c50076c163c01db00ed007fc173c01ff04f9007fc097c01ff075b007fc281401ff09c5007fc0d3c01ff02b3007fc13c401ff00ff0157c34fc055f0cd50157c2e24055f0d210157c2ea4055f06af0157c1ac4055f0b510157c0cec055f05d50157c172c055f0dd10157c0cc4055f03590157c334c055f0dc10157c3a84055f01af0157c0d4c055f0849068b406ae04c601ab875583aa201db05990076c03b403570d1d00d5c04040357010901d3403b60b3200ed82ce803b6035600ed8460803b6159a00ed81d5803b6075a00ed81cb803b6074e00ed85ae803b6144200ed850a803b613fa00ed8076816da0357037900d5c267403570a4700d5c12740357014b00d5c0bac035708b70438403fe128200ff852380ea201fb0e8b007ec16941d0d00ed8420803b6139200ed8076803f61d6e00fd807f803f202ff014900bfc166402ff059d00bfc17fc02ff07eb00bfc0de402ff037b00bfc0a7c02ff068d00bfc15cc02ff034b00bfc3a6402ff00cd00bfc034402ff00c500bfc220402ff004700bfc2f5c02ff05c900bfc27f402ff087100bfc171c02ff0eab00bfc379402ff084900bfc2b3402ff0c3b00bfc39fc02ff05a500bfc2cd402ff087b00bfc16bc02ff0a1b00bfc071c02ff072f00bfc1cb402ff017f00d5c060403570cb300d5c06ac10a9014983f58052606f2014981bd80526053e0149876c805260a060149875a805260d1a014982b9805261d32014980668052601a2014980658052601920149806280526066e014982ca805260b2201498405805260b1a0149876e80526029202af875480abe0c5a02af816b80abe1d5602af816680abe1d4e02af819280abe03d602af85dd80abe14f602af840b80abe00a602af841180abe055e02b5827280ad609ee02b5814380ad609f202b5840680ad61d2e02b5840a80ad6056a0421819f8108613d6042184458108604360272815ac27e4056b0c45015ac126c184502af81bd80abe066e02af82b980abe06f202af814f80abe1d5202af816b80abe104602af834680abe0c5a02af80f280abe167a02af82ca80abe0b2202af80f580abe102e02af82c680abe1d4e02af853d80abe064a02af815780ad6056a0421815981086059a0421875581086069e04218405810860ade042182108161e1ba20587810a8161e1a42058783548161e101e058784f58161e0676058782c38198e0506066382958198e12b20663819c8198e0e6e066380bb8198e00fe066382b28198e10a206638661810920b0f037b02c3c15cc0b0f037902c3c0a7c0b0f0ea902c3c0abc0b0f068d02c3c18b40b0f01e502c3c2cf40b0f02b502c3c1aa40b0f033b02c3c07ac0b0f0d2102c3c27ac0b0f080f02c3c16540b0f059102c3c205c0b0f032502c3c0acc0b0f02cd02c3c3aac0b0f02d702c3c1abc0b0f033102c3c161c0cc709590331c2e240cc703390331c20340cc707370331c11640cc700b307304161e1d2e058782ca8161e0b22058780f58161e102e058781928161e1016058781bc8161e102a058781e38161e12120587824d8308a084308230210c079408430b3d0210c07ac084303250210c16540843080b0210c140c084303370210c087408430d250210c0b8c084305270210c22e4084304ef0210c27840843052b0210c0f1c08430c230210c30ec0843064f0210414ae04fa052b813b814ae176a052b801782eda05c70aeb0171c1aac05c706ad0171c09dc05c7032d0171c34fc1769014983f5805260d1a014981bc8052606f60149814f805261db2014982ca805260b22014982c6805261dba01498281805261d6a014982b9805261d32014980668052601960149806480526018a0149819b8052604be0149812d8052605120149814980526102a0149840b80526157a0149822880526029202e385dd80b8e09ba02e384a580b8e0ffa02e380f080b8e05fa02e3819680b8e056202e38171814ae160e052b862e814ae064a052b8406814ae1366052b85da814ae0cce052b810f814ae15be052b82c3814ae0eea052b82958198e09ea066385078198e068e0663819f8198e012e0663804e81cda0293029300a4c16540293059100a4c1634029307eb00a4c0de40293037b00a4c0a7c02930ed900a4c140c0293068d00a4c3a640293033700a4c05240cc700530331c29ec0cc704dd0331c302c0cc702fd0331c2cf40cc701e5058340526066e014983f58052606f2014981bd80526053e0149876c805260d1a01498144805260b2a014982c8805260b1a0149876e805261d2e014982b9805261dc601498149805261d320149812d8052604be01498131805261d6a01498405805260a06014982b78052601960149806480526018a014980a48198e0d56066383008198e1d06066381e38198e1046066386118198e18760663832781082029307eb00a4c0de40293037b00a4c0a7c0293068d00a4c15cc02930ee300a4c16540293059100a4c3a640293025b00a4c205c0293025f00a4c20540293028900a4c3b640293058d00a4c3b7402930eb500a4c202c0293034b00a4c0334029300c900a4c03140293033700a4c08740293021900a4c086c02930dd100a4c2cf402930b7300a4c27ac0293021500a4c0aac02930e9500a4c1aa4029301490331c0cec0cc705c90331c17fc0cc7086f0331c204c0cc707ef0331c01fc0fb9) (ReplayFast.packedGroup 4 0xb580a4802d60fd600b581bc802d606f600b5814f802d61db200b58281802d61d6a00b58346802d60ae600b5874c802d6019a00b58065802d6019200b58062802d6066e00b5859c802d60b2e00b582c9802d6169600b58771802d601da00b58316802d604be00b5812d802d6051200b58149802d61d2e00b58300802d6066200b5810e802d6043200b5810d802d61ba200b5817e802d6167a00b585b9802d6042a00b58155802d61d2a00b58354802d616a200b580bf802d6067600b58029802d614f600b582c6802d60ba200b582c8802d60ba600b582e5802d601fa00b58032802d6175e00b582b2802d60baa00b5805a803fe04d600ff81a38398201db07eb0076c0de401db037b0076c0a7c01db068d0076c15cc01db0ee30076c3a6401db0b4b0076c052401db0ed90076c3ad401db00cd0076c032401db00c50076c0cdc01db0b390076c165c01db05930076c0c9401db01eb0076c079401db0b3d0076c2dcc01db0af70076c03b401ff0283007fc09f401ff0289007fc09dc01ff0287007fc3aa401ff02d7007fc0acc01ff017f007fc014c01ff0a7b007fc163401ff05d1007fc164401ff05d3007fc175401ff05cb007fc03f401ff0065007fc27e401ff05cf007fc281401ff0cd5007fc0ce401ff033b007fc1cdc01ff007f02b2403b60fd600ed81bd803b606f200ed814f803b61db200ed8346803b61d3200ed80f2803b6167a00ed857b803b603d600ed82b9803b61dc6))
def a2 : List (Nat × Nat) := [(90,0xc9060827c082021), (126,0xcba1c507f03380de02f), (164,0x65c0648304082021), (213,0x1e20e406a03141820a004e824411c084), (369,0x19701d00de06082c015c0ac050027c13408e04380f807000c), (661,0x32e030417e0ae05602a013e03e01c008403200c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb50112c15cc044b00cd0112c0314044b03370112c0894048b04ed0122c0a5c048b04f70122c2cec048b0e030122c1754048b0b730122c1474048b02150122c0d840d91022582818089614c6022582c9808960ba20225816d808960b1a022582e980896064e022584718089606360225811280916048a02698447809a60e8a0269803e809a6112602698190809a60d7e02698364809a603ca0269815582cf2048b05d50122c3a14048b02690122c13a4048b05230122c2cec048b0b730364408960b1a022581b0808960d460225810a808960a8a022585548175202ff02db00bfc02d402ff07eb00bfc1a3402ff037900bfc0dec02ff029f00bfc3b6402ff0edd00bfc3a6402ff050d00bfc0bf402ff04d100bfc163402ff032700bfc140c02ff0eb500bfc15cc02ff00cd00bfc031402ff033700bfc2ce402ff059700bfc164c02ff026300bfc097c02ff025b00bfc0a2402ff029300bfc0a6402ff01f900bfc07f402ff05cf00bfc174402ff0e0300bfc27ec02ff02e700bfc148402ff051d00bfc147c02ff0dfd00bfc1b2402ff036100bfc05fc044b0b3b0112c2cf4044b04cb0112c0854044b0aa902ea408560b26021582e7808560b1a021582e980856111e021584a88085600fa074480bfc0d8402ff059700bfc174c02ff059100bfc13a402ff04f300bfc089402ff06e100bfc1a8c02ff053900bfc151c02ff08e900bfc3a1402ff0c6500ad4059e0fd6016783468059e06f2016781bd8059e053e0167876c8059e01da0167876e8059e016a016780a48059e066e0167859c8059e0b2e016782c98059e0b1e016786e88059e02ce017f810a805fe09ba017f80bf809161ada02458268809160532024587018011a042b07eb010ac0de4042b037b010ac0a7c042b0eb5010ac2ce4042b0597010ac1a34042b0ed9010ac03b4042b0edd010ac1634042b05d3010ac1644042b0327010ac02d4042b0149010ac140c042b0e99010ac0334042b00c5010ac0cdc042b0593010ac163c042b0b3b010ac2c1c042b0b3d010ac2dcc042b0325010ac07ac042b01fb010ac132c042b04c9010ac1744042b0533010ac1e4c042b098f010ac35b4042b05cb010ac20c4008d017f8076805fe02ce017f83f5805fe06f2017f81bd805fe053e017f86e8805fe1d6a017f859c805fe0b2e017f8346805fe1db2017f876e805fe0b1a017f82e9805fe0b22017f8193805fe016a017f80a4805fe0a06017f874c805fe0192017f8062805fe066e017f82c9805fe0b1e017f8277805fe09da017f8274805fe09ba017f86b6805fe09a2017f8023805fe1742017f870d805fe1c06017f835e805fe17e2017f8145805fe0572017f815b805fe0602017f84f0805fe064a017f80f5805fe03ca017f82e7805fe0ba2017f859e805fe1892017f8265805fe1d7e05ca80b3c1fac02cf037900b3c0dec02cf029f00b3c374402cf0eb500b3c2ce402cf059700b3c1a3402cf0ed900b3c3b7402cf058d00b3c174c02cf059100b3c0c9c02cf050300b3c3a6402cf00cd00b3c032402cf00c500b3c0cdc02cf059300b3c2dfc02cf052f00b3c149c02cf070300b3c386402cf04ef00b3c13b402cf04e900b3c0c9402cf01eb00b3c079402cf01f900b3c174402cf0b3d00b3c132c02cf05f900b3c14cc02cf05cf00b3c263c02cf05cb00b3c39c402cf015b00b3c0cfc02cf027500b3c27e40ba900ed805a803b6029200ed82cc803b60b3a00ed82ff803b610ca00ed86dd803b60fd600ed81bc803b606f600ed814f803b61db200ed8281803b61d6a00ed82b7803b60d1a00ed82b9803b61d3200ed8066803b601a200ed8065803b6019200ed8062803b6066e00ed859c803b60b2e00ed82c9803b6035600ed80768059e1d3a016786768059e0eb6016787548059e1776016782e78059e04b6016781448059e05260167814c8059e0b1a016782e88059e1c06016782c88059e0ba6016781ac8059e1bfa0167852f8059e01fa016780338059e06aa0167815c8059e05c20167816d8059e05e6016783628059e1ba2016785bf8059e064a016780f28059e0a5e016782968059e167a016783818059e09d2016782798059e1c7a0167834b8059e02b6016782ae8059e00ca016783d08059e0f12016784fc8059e037e016780cb8059e0dce016782ea8059e1b9e016781228059e1652016781b68059e0e5e016784a18059e12ae05b280adc09c40b95006781bc8019e06f60067814f8019e0d1a006782b98019e1d3a006787018019e1bfa0067807e8019e06b2006782e88019e0b32006782ce8019e0bfe006784328019e0ade006781a58019e13f6006781748019e1c36006786a98019e06a60067828e8019e00ce015b84608056e159a015b84a08056e1aa2015b84958056e10e2015b83368345a00cf0b190033c174400cf05cf0033c166400cf059d0033c17fc00cf034b0033c0dec00cf015b0033c212400cf0cb70033c192c00cf0a210033c21c400cf05c70033c124c00cf07d30033c193400cf01770033c019c1acd015b82d18056e02a6015b807f8056e0642015b815d8056e18ce015b836f8056e028a05ae807fc1b1401ff06c9007fc0c9401ff036102de403b601da00ff83f5803fe06f600ff819b803fe1d3200ff82b9803fe0d1a00ff81bc803fe053e00ff876c803fe035600ff805a803fe029200ff82cc803fe0b3a00ff82ff803fe110200ff8023803fe17ae00ff82e4803fe144200ff8158803fe1bca00ff8566803fe0ffa00ff807582eea01db07eb0076c0dec01db03370076c3a6401db05730076c1a3401db03790076c0a7c01db0ed90076c06ac01db00b50076c052401db05030076c3ad401db0b390076c165c01db05930076c163c01db004b0076c35b401db0a770076c137401db094b0076c1ff401db01e10076c0bf401db058d0076c271401db02b10076c146c01db0b070076c174c01db025f0076c096c01db0c5d0076c1de401db03250076c079401db05cf0076c174401db04cd0076c0aa401db015b0076c0ee401db01670076c05a4194d) (ReplayFast.packedGroup 3 0x22582e88089602ce022580a480896016a022582868089605fa02258268808960b1e022586b680896008e022580bf8089606a6022582c6808960b32022582ce808960bfe02258432808960ade022581a58089601a20225806280896066e022581128091609f2024580f18091619aa02458471809160d7e0245817f80916062a0245818880916064a024580a380916118202458566809161282024586a8809161256024584fe8091610e20245844b809160cda0d168112c1fac044b068d0112c0de4044b037b0112c0a7c044b0ed90112c3b74044b0b390112c165c044b05930112c1744044b017f0112c0b6c044b00b50112c3a64044b050d0112c0bf4044b04d10112c1634044b03270112c140c044b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86500a3c15bc028f034b00a3c0344028f00c500a3c0cdc028f01e300a3c3354028f06bf00a3c0bfc028f032500a3c051c048b08c10122c2b34048b09410122c3544048b092b0122c21c4048b066d068b408961d32022583f5808960d1a022581bc8089606f60225814f808961db202258076808961dba02258299808961672022582cb808960b26) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37b00a3c0a7c028f0ed900a3c3b74028f053300a3c2ce4028f059700a3c164c028f05d100a3c02d4028f04d100a3c1634028f014900a3c1664028f059d00a3c17fc028f) (ReplayFast.packedGroup 0 0x28f0e9900a3c1fac028f068d00a3c0de4028f))))))
def a3 : List (Nat × Nat) := [(51,0x1974bf45d10e284001e00e106c03381920b805602a014009d048823810003e01e00e006002f), (118,0x19c0c90608238082021), (127,0x6c03401920c6050024411c08804001c40dc06c01e00c005a024), (163,0x3f81f80c906082c01580a9053026011e06e02f0158082021), (173,0x32f18d41f40be05e02c813403a), (179,0x35819c0c906081b8082021), (191,0xe106b83241820b104781b8082021), (266,0x18d8ba20ae05401b80d003e01b80c005a00e), (274,0x19c0c906082f81580a604b01b8082021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22581318089605120225814c80896016a0225837f8089617aa02258384808961c3602258172808961bb20225828c808960a0e02258757808960a6a0225835a808960a6e070080f1c163403c7059100f1c165403c7037b00f1c0de403c70ea900f1c1b1c03c706c300f1c39cc03c7035d00f1c15d403c70aa700f1c337403c70b4d00f1c0c9403c701eb00f1c192c03c708ad00f1c230403c70a9700f1c03bc03c7010300f1c041403c7081b02da405fe1d32017f819b805fe0fd6017f81bd805fe0e16017f8023805fe198a017f8283805fe0a7a017f829d805fe03c2017f8144805fe0516017f835d805fa03c30e9b00f0c1aac03c3021d06e8405fe008e017f874c805fe066e017f83f5805fe06f6017f8385805fe198a017f8283805fe096e017f875a805fe0d8e017f8361805fe1a66017f8190805fe169e017f85a6805fe064a017f80f5805fe1a42017f813e805fe1d860bb68075c3a6401d703370075c1fac01d7037b0075c1c2c01d70eb50075c011c01d703790075c0df401d701490075c2cf401d700eb00bfc3b8c02ff0df300bfc374c02ff053500bfc14dc02ff053b00bfc0a0c02ff028900bfc0a2c02ff0dff00bfc1be402ff06c700bfc131c058500eb874c803ae066e00eb83f5803ae06f600eb8385803ae008e00eb80a4803ae167a00eb81bc803ae06fa00eb875a803ae167200eb82cb803ae0b2600eb82c7803ae01d6017f829a805fe0a6e017f82ba805fe0a7a017f829d805fe1d66017f86cd805fe1be2017f8652805fe0592017f8162805fe055a017f837c805fe1c360ebc80a4c12dc029301e500a4c34dc029306c500a4c097c0cb900eb874c803ae066e00eb83f5803ae06f600eb8385803ae008e00eb8754803ae0a0e00eb80d5803ae053200eb805a803ae1c520c9e805ac2eec016b058d005ac1644016b0595005ac1664016b059d005ac17fc016b0b39005ac165c016b0593005ac163c016b0d6d005ac011c016b07eb005ac0dec016b0379005ac2c0c016b0bd7005ac1724016b0881005ac038c016b0de5005ac03ac15990047874c8011e066e0047859c8011e0b2e004782c98011e0b1e004783f58011e06f6004781bc8011e0ae6004783468011e0ade0047814f8011e1db2004780a48011e0b32004782ce8011e0bfe0047805a8011e008e017f81be805fe1686017f8166805fe0356017f8754805fe0532017f8163805fe028e017f85dd805fe1ada017f8576805fe17ae017f82e4805fe1102017f8327805fe1bca017f807582b32028f02cd00a3c2d0c028f050300a3c1374028f094b00a3c1ff4028f01e100a3c0bf4028f0c5d00a3c0b7c028f077900a3c03b4028f0d3d00a3c14c4028f05290381403b60a5e00ed829381c0a008f00b50023c1fac008f03790023c0dec008f029f0023c3b64008f068d0023c3a64008f00ed0023c3b74008f004700a3c0ac4028f07fd02684011e0fd6004780a48011e06f2004781bd8011e053e0047875a8011e1672004782cb8011e0d1a0047876c8011e01da0047876e8011e0b1a004782e98011e028e0047807e8011e016a0047874c8011e066e004782c98011e0b1e004780bf8011e167a004785b98011e0992004783c98011e1ada004780238078e062201e386fe8380a02ff07eb00bfc052402ff037900bfc0dec02ff029f00bfc3ad402ff0b3900bfc165c02ff068d00bfc3b6402ff00ed00bfc3b7402ff058d00bfc174c02ff014700bfc03f402ff00b500bfc140c02ff0e9900bfc0cdc02ff059300bfc163c02ff04d700bfc079402ff063100bfc180c02ff0d6d00bfc011c02ff0e1b00bfc0c4402ff02ed07014059e0a060167812d8059e03d60167835f8059e16e60167859d8059e09b20167827782b8a028f07eb00a3c1a34028f037900a3c0dec028f029f00a3c3b64028f00ed00a3c3b74028f00b500a3c0524028f050300a3c3a64028f033700a3c2ce4028f059700a3c164c028f058f00a3c059c028f050d00a3c0bf4028f0d6d00a3c1344028f004700a3c05fc028f014700f1c07ac03c706bf00f1c2dcc03c70b3b00f1c136403c704ef05714051e01da014780b38051e02920147805a8051e0fd6014783468051e06f2014781bd8051e053e0147876c8051e1dba0147874c8051e0a1a0147817e8051e09a20147859c8051e0b2e014782c98051e0b1e014786b68051e008e014780bf8051e1d6a014782c68051e0ba6014781938051e019a014780658051e018a0147819b8051e028e01e3819d8078e099601e383a28078e167a01e3803e8078e03ca01e3835f8078e064201e380f1808960b9e0225858c81cca028f014900a3c02d4028f07eb00a3c1a34028f037900a3c0dec028f029f00a3c3b64028f00ed00a3c3b74028f0e9900a3c059c028f050d00a3c0bf4028f04d100a3c2ce4028f059700a3c164c028f058f00a3c35b4028f004700a3c140c028f033700a3c051c044b07730112c1324044b0e030112c2cf4044b07910112c0a2c044b02970112c2cec044b06790112c13a41aed014783f58051e0d1a014781bc8051e06f60147814f8051e1db2014780768051e1dba0147859c8051e0b2e014782c98051e0ba2014780b38051e02920147805a8051e1d32014782868051e05fa014782688051e0b1e014786b68051e008e014780bf8051e05b6014781a98051e1d6a014782c68051e0ba6014781938051e0a06014780668051e018a0147819b8051e044a014781438051e0516014787018051e13f6014781ac8051e0a3a0147828f8051e1bfa014781748051e028e024582e780916048a02698364809a60642026985b9809a609ae0269859d809a609b202698274809a61d7602698568809a600fa026984a481752048b0b390122c165c048b05930122c1fac048b068d0122c0de4048b037b0122c0a7c048b0ed90122c3b74048b05cf0122c3ad4048b058d0122c174c048b05910122c0c9c048b0e990122c0334048b00c50122c0cdc048b03610122c0aec048b02150122c1afc048b05d50122c0c94048b02750122c31240b95) (ReplayFast.packedGroup 3 0xf5807a809a618460269840a809a611da08168122c0a64048b02930122c3a64048b025f0122c098c048b05030122c011c048b00cd0122c0344048b00c50122c0cdc048b07eb0122c0dec048b0bbb0122c02d4048b058d0122c1644048b05950122c091404d305070134c1e9c04d30e1f051a409161bfa024581bd809160a7e0245875780916134a024585478091605e60e188112c2cf4044b01e50112c1b14044b06c30112c097c0cb9017f8075805fe1d32017f819b805fe0fd6017f81bd805fe0e16017f875a805fe008e017f8066805fe01a2017f8065805fe0192017f8062805fe1672017f82cb805fe0b26017f825b805fe02fe022585dd808960b1a022582c8808960ba6022582ca8089603c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf58199803d6065200f58066803d601a200f58062803d606f200f58362803d60ede00f58190803d6098a00f58122803d6066a00f58662803d61bbe00f58741803d61a4200f585a8803d61a4600f58283803d60afa00f581ae803d6143a00f58757803d60bfe00f582ca803d6176e00f58407803d6196200f582d0803d60b2200f58405803d6101a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf58144803d61d3200f5812d803d604be00f58131803d6066e00f58023803d60fd600f581bd803d60e1600f58112803d602fe00f5825b803d6063e00f58075803d61d6a) (ReplayFast.packedGroup 0 0xf5814c803d60526))))))
def a4 : List (Nat × Nat) := [(35,0x648304082021), (90,0x3c01c00c104f0260082021), (117,0xd4068033c18209d04c0238082021), (118,0x1be0db05e028013a094), (122,0x1a80d006082c413a0980470230082021), (163,0x33c1920c5060828013c09d04c824410804e), (164,0x34019e0c8060828013a0980488238116084), (179,0x6803241820ad050027412208f), (191,0x1bc0d4068030413a098047021c082021), (240,0x6f035017c0a004f827411c084), (241,0x17e8ba21c506a034019c0c805802b814009d048823811408001e00e006002f), (274,0x1a00c8060828013a098048823810c084), (290,0xdf06a03381820b104f027413008c0450210082021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb50082c0334020b00d10082c0314020b02870082c041402ff06a700bfc26ac02ff027f00bfc099c02ff0a13075740416051601058143804160fd6010582ba804160b1a010582c8804160b2a01058023804161d320105816780416161601058553804160c960105875a804161672010582cb804160ba6010581ae80416115a0105854b8041605b2010584608041606f60105829e80416069e010580668041601a2010580658041601920105806280416066e010582c98041606f2010582e780416020a017f813c805fe04fe017f82e5805fe0baa017f80bf8071e19d201c78192803ba02ff0d0f00bfc1b0402ff05d100bfc0c8402ff006500bfc191c02ff007d04a440416154e01058325804161092010582ba8041616160105846080416115a010586738041606f60105829d804160a7a0105829f80416069e01058757804160b4a010581b780416134a010583718041610520105817a8041606da01058513804160e5e010580e3826da01eb07eb007ac0dec01eb0337007ac3a6401eb0e9f007ac03ac01eb0eb5007ac140c01eb0047007ac0de401eb0cc5007ac141c01eb0535007ac14dc01eb053f007ac150401eb053b007ac041401eb04b7007ac03d402ff037d00bfc0b3c02ff02d100bfc37cc02ff0ed100bfc3b5402ff0dd300bfc0a0c02ff028700bfc0a2c02ff0cbd00bfc381402ff06f900bfc33bc02ff017f00f1c1b0403c704c300f1c131c03c706ad00f1c0b0403c7021d02f9405fe0fd6017f81bd805fe0a7a017f8281805fe19d2017f829d805fe1d32017f8662805fe008e017f8065805fe018a017f819b805fe064a017f8113805fe0446017f8171805fe159e017f8512805fe19ce017f8325805fe1102017f8424805fe00a6017f82d2805fe0b5e017f82d1805fe0caa017f83cd805fe108a0a50807ac0cdc01eb0e99007ac011c01eb0eb5007ac1fac01eb037b007ac3a7c01eb0cc5007ac141c01eb0535007ac150401eb053b007ac041401eb053d007ac14fc01eb035d007ac14dc01eb00eb007ac140c01eb00cd007ac034401eb00c9007ac031401eb0b39007ac165c01eb0593007ac0de401eb00f500bfc2c2402ff0a7b00bfc163402ff059100bfc174c02ff059500bfc289402ff0ce700bfc192c02ff08ad00bfc212402ff0a9700bfc05fc03c701e100f1c3a5c03c70e9500f1c0d6403c706fb00f1c169403c7069d00f1c2bf403c706d300f1c31c403c701e30134c0a5c04d30e750134c191404d303250134c07ac04d307bf0134c2cc404d305d10134c2c6404d301bf039b4078e008e01e3874c8078e198a01e383f58078e01d601e3819b8078e1d6a01e381bd8078e1d3e01e382838078e0a6a01e382a08078e0a7601e380828078e01ea01e3853d8078e0b1a01e382c88078e0b2a01e385128078e0c9601e384248078e02fe01e3874b8078e0b4a01e3874a8078e19ce01e382df8078e096e01e382818078e019201e380628078e167201e385bc8078e1a1e01e3869a8078e0d8201e381908078e098601e386908078e0caa01e383008078e175201e385a88078e066201e384088078e1a4601e380d7832fa02ff07eb00bfc0dec02ff053b00bfc14f402ff053700bfc14d402ff0eb500bfc0a0c02ff028b00bfc3b0c02ff06fb0369404160a060105859e8041603ca0105810c804160d8201058300804160c4e0105832e8041604fa09aa807ac014c01eb07eb007ac011c01eb037b007ac0cdc01eb0e99007ac3a7c01eb0cc5007ac141c01eb0a1d007ac17fc01eb05a1007ac14ec01eb053d007ac150401eb053f007ac0d7401eb0537007ac14d401eb0335007ac3ad401eb0503007ac0ccc01eb0329007ac033401eb00d1007ac032c01eb00c5007ac0de401eb031f007ac03d4020b01e10082c0a0c020b027d0082c09dc020b02870082c0a2c020b0cbd0082c1bec020b09ab0082c33a4020b06d30082c3abc020b05950082c14ac020b080f0082c1644020b080b0082c2034020b03250082c2054020b08170082c308c020b0c510082c1b04020b03210658403d60fd600f58023803d606f600f5819b803d61d3200f5874f803d6198a00f58283803d6143a00f582ff803d60a7600f5829e803d60a8200f581ae803d60a6e00f5829a803d61d6a00f58281803d601a200f58065803d6019200f58062803d606b200f586ef803d61d0600f5837d803d60d3a00f58440803d617ae00f582e4803d606d200f58369803d6154e00f58765803d61bca00f5833f803d6051600f5814b803d6062600f586f5803d60b2a00f583df803d60c8600f58405803d6152e00f5807a804161a6a01058360804160c02010582618041606620105810d8041616a20105832d804161a460c8a807ac07ac078d00eb875a803ae008e00eb874c803ae019a00eb8068803ae019600eb8064803ae018a00eb819b803ae167200eb82cb803ae0fd600eb81bd803ae0e1600eb8075803d6044a00f5825b803d602fe00f5807a804161d5201058363804160d8601058699804160642010585a680416098a010581928041603d6010580828078e14f601e385dd8078e00a601e387418078e1a4201e384408078e154e01e382958078e176e01e385a88348a020b05930082c1634020b01e302e9403d6066e00f5874c803d6008e00f583f5803d606f600f58385803d6044a00f580bf803d601d600f5875a803d6019a00f58068803d6019600f58064803d6018a00f5859c803d60b2e00f582c9803d606f200f58131803d604be00f5812d803d6051200f58149803d6053200f5807a80416064a010580f6804160a0e010581ae80416143a010582ff804160b42010581348041617760105805a804160b1a010586fe804160b22010582e9804160b2a0105861180416144a01058585804160c96010584568041611820105807780416020601058082809ae103605b48134c0dec04d301ed0134c141c04d30a1d0134c17fc04d305a10134c0d7404d30ddf0134c3a0c04d30afd0134c160404d30eaf0134c165404d303c70134c308c1015) (ReplayFast.packedGroup 3 0x105807a804161776010582c6804160b22010582ca804161d6a0105859c804160b2e010582e98041601d60105828180416008e0105874c80416019a0105806880416018a0105819b804160b26010582c7804160fd60105829a804160a6e010581ae804160aea0105875980416154e010581678041605b20105832580416115a01058460804161616010583808041610920105854b80416020a017f8531805fe1d5e017f82d7805fe0622017f86fe805fe1a82017f8470805fe0d6a017f80ba805fe0342017f827b805fe09f2017f81b6805fe0baa017f82e7805fe111e0d568082c3a64020b02d90082c0b3c020b07eb0082c0dec020b053b0082c1504020b05350082c1634020b05910082c1654020b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x778325801de109200778456801de06f600778283801de0c9200778746801de0dfa00778174801de0b46007784db801de02a6007780ba801de02ee007780bc801de0e72007780be801de173600778550801de00ee010583e582d7a01eb00eb007ac3a6401eb0337007ac1fac01eb037b007ac3a7c01eb00f50082c041402ff01ab00bfc3a740169) (ReplayFast.packedGroup 0 0x7780b2801de144a))))
def a5 : List (Nat × Nat) := [(59,0x65d0e283901c20d406603201780a004f0274118080038814009e03e01e00e006002f01680a4048004), (117,0x6a034018209d04c0238082021), (122,0x6a030416009d04c0238082021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb854b8314201cf0e990073c1fac01cf037b0073c01dc01cf0b4b0073c0cdc01cf009f0073c18a401cf034f0073c12ec01cf05030073c12f401cf06fd0073c0d5c01cf00470073c0de401cf02a70073c37d401cf03530073c20b401cf05ff0073c219401cf0eb50073c1fcc01cf0aff0073c1c3401cf02290073c0cc401cf09ef0073c039c01d705570075c276401d701f30075c331401d703270075c033401d700d10075c032c01d700c90075c031401d70b390075c1a7401d70a630075c0ba401d702f70075c238401d704f70075c13e401d701c70075c29ec01d700eb007ac2b3401eb092b007ac0f3401eb0403007ac105401eb0419007ac0fb401eb0801007ac015401eb01a9007ac0194122100eb82ab803ae01ea00eb8075805661616015986038056607fe015981e480566083e015982ca80566028a0c84807ac155c01eb00f500acc02dc02b30a2500acc192c02b3084900acc168c02b305af00acc12cc135900f58203803d6081200f58259826b201d7037b0075c0de401d700e70075c155c01d701650075c057401d701590075c0efc01d706530075c101401d7038f0075c0ff401d703d70075c101c01d704090075c34ac01d705ed0075c226c01d704510075c051401d704b304d04027e0fd6009f81bd8027e1d32009f875a8027e00ee009f85a58027e0fe6009f857f8027e0a06009f819b8027e0e1a009f81148027e0456009f81988027e0976009f825e8027e0dfa009f85838027e008e009f81bc8027e054e009f86fa8027e13de009f82ab8027e13b2009f80f98027e198a009f81938027e019a009f80688027e0192009f80628027e04c6009f812f8027e0526009f814c8027e0402009f804f803ae00a600eb8584803ae14f600eb81d2803ae021201c6804fc0de4013f037b004fc0a9c013f009f0075c03ac01eb0367007ac1ad401eb0c4d007ac354c0da900eb81ab803ae01d600f5805b803d6144a00f58585803d60c9600f58460803d6110200f58081803d6109200f585ea803d605d200f582d1803d61bb200f584d6803d6096605ae8075c0dec01d703790075c039c01d705570075c202c01d704010075c100c01d703ff0075c0ff401d703d70075c165401d70bd50075c0ba401d706230075c289401d70dd90075c102401d701bb0075c20ac01d704070075c06a41411009f81ab8027e0aae009f804f803ae109200eb8566803ae0b4a00eb8533803ae01d600f58200803d607fe00f581fe803d607ae00f58174803d602aa00f58311803d60b4600f580dd820d201d7037b0075c0de401d700e70075c02dc01d70a250075c2c2c01d701030763402de0b2a00b78407802de13d600b78522802de0b2200b7864c802de00fe00b7840b802de08b6067a804fc20b4013f05ff004fc0de4013f037b004fc0a9c013f0821004fc192c013f05c9004fc282c013f0bd5004fc0ba4013f0595004fc203c013f0dd9004fc202c013f0e65004fc308c013f0347064c401de1d6a00778281801de008e0077874c801de019a00778068801de019600778064801de018a0077819b801de0fd600778075801de069e0077807a801de04c60077812f801de04b600778144801de05260077814c801de040a0077803b8027e198a009f83008027e0662009f810e8027e0436009f86e88027e038e009f853d8027e00a6009f81118027e04ce009f80f08027e0d62009f818e8027e105a009f81968027e042e009f82ff8027e016e009f82d08027e059e009f80b08027e0c96009f84258027e109a009f85058027e1d96009f84e88027e0b2a009f85de8027e0b22009f84058027e101a009f804f8089e102e0227861183b2202c30cc500b0c180402c3033100b0c086c02c301e100b0c1ac402c3032d00b0c087402c30dd100b0c085c02c300b700b0c0b3c02c3084900b0c2b3402c305a500b0c089c02c3016300b0c058404d3080b0134c2c2c0b29026786e98099e1d06069c8113c2124044f05a50113c2b34044f06010113c0874044f0dd10113c26c4044f021b0113c236c044f02190113c0cc4044f0cc50113c0d3c044f037b0113c0de4044f01e10113c1ac4044f02a70113c12f4044f032d0113c085c044f05250113c1bf4044f0e050113c0d5c044f0e770113c0dac044f00b70113c0b3c044f02e90113c17d4044f06970113c1e04044f05a30113c3994044f08eb0113c2214044f06df0113c373c044f0de50113c0d84044f035f0113c1c8c044f08a30113c06ec0c2d00b78440802de0cb600b78490802de141600b7822c802de13d600b785de802de016e0e608111c140c044706010111c087404470dd10111c086c0447037b0111c0de404470ddf0111c3a5c044706b10111c0a9c044704bd0111c085c04470ec50111c1494044706fd0111c3814044706b30111c39dc0447054f0111c0c2c0f3101e381b38078e02c601e382d28078e1bbe01e3876281ac2038f0eb500e3c011c038f0e9900e3c0334038f00d100e3c0314038f0b3900e3c165c038f059300e3c1fac038f037900e3c1634038f05cf00e3c1744038f0b1900e3c1644038f05d300e3c1654038f05cb00e3c1664038f0a2500e3c1674038f064b00e3c22b4038f08c100e3c0414038f036700e3c2974038f0eb900e3c377c038f0ec505a94041600ca010580bf8041602ee010580bc804160ebe010582b28041600b20664803bc3a6400ef00eb003bc03d400ef0205003bc096c00ef025f003bc098c00ef034f003bc3ad400ef0503003bc011c00ef00cd003bc034400ef00cb003bc032400ef00c5003bc0cdc00ef0b39003bc165c00ef0593003bc163c00ef07eb003bc0de400ef0bbb003bc02d400ef058d003bc173c00ef05d1003bc2c6400ef02cf003bc0b4c00ef0591003bc174c00ef0595003bc2c2c00ef0a25003bc192c00ef08ad003bc230400ef0165003bc03bc00ef0435003bc01dc020b035d0082c05fc020b01750082c05e40209017f8390805fe12f206648082c0594020b08ad0082c192c020b0b9b0082c2a84020b09390082c304c16bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe784608039e0f720b42804fc01dc013f0327004fc3ad4013f0503004fc011c013f0e99004fc0334013f00cb004fc0cdc013f07eb004fc0dec013f0379004fc2ce4013f0cc5004fc2d2c013f01f3004fc27bc013f09d9004fc12ec013f082d004fc12f4013f070d004fc1fcc013f0557004fc2c1c013f06fd004fc08a4013f0aff004fc027c01cf00e7007ac1ee401eb06d5007ac0c4c01eb08e3007ac13dc01eb04f9007ac03ac01eb0053007ac2c2401eb0a7b007ac195401eb039f007ac0e7401eb0399007ac0e8401eb058d007ac325401eb0c51007ac164401eb09e3007ac282c0b2900eb82ff803ae17ae00eb82e4803ae0cb600eb820e803ae080200eb81e5803ae07d600eb8209803ae1bca) (ReplayFast.packedGroup 2 0x1fe008e007f82c6801fe0b22007f82ca801fe0fd6007f81a6801fe144a007f8524801fe115a007f8325801fe0c9e007f859c801fe0b2e007f82c9801fe0ba2007f8032801fe064e007f874c801fe019a007f8064801fe018a007f81bd801fe0b9e007f86b3801fe00fe00e780be8039e1d2600e7830e8039e1616))))
def a6 : List (Nat × Nat) := [(59,0x35018209d04c0238082021), (63,0x17441c20c105602a011e04d02080ec05e021), (79,0x35018209f04e8260082021), (91,0x32e02e815c0ac037013407c03c01800bc03400e), (117,0x1abc1c00ce06603201740b605702b01500640300134090045), (130,0xeac70304001c40dc05002280f807603001780b4052024), (191,0x3ab1c0c2e008003881b80a004501800bc05a029), (241,0x1dac2000d405f028013e09b04701c40de02f), (307,0x78037c1a80d1066032018209f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f814b8027e062a009f818c8027e069e009f81018027e0b46009f80a98027e1522009f84ce8027e0b9e009f819c8298200ff07eb003fc0dec00ff0379003fc01dc00ff02a5003fc140c00ff0337003fc2ec400ff0513003fc144400ff050b003fc142400ff0e99003fc2ce400ff0597003fc164c00ff058f003fc07ec00ff0b4b003fc3b7400ff0d6d003fc163400ff0591003fc165400ff09cd003fc220400ff06bd003fc20e40da100778281801de008e0077874c801de066e007783f5801de06f60077875a801de00ee007f804f801fe00fe00b58696802d604b600b580f5802d61a1e00b58073802d61b6200b583d8802d602ba0506803fc027c00ff0bbb003fc163400ff0591003fc165400ff0eb5003fc2ce400ff0597003fc174c00ff0593003fc163c00ff0d6d003fc01dc00ff0327003fc140c00ff0047003fc3a6400ff00cd003fc034400ff00cb003fc031400ff0337003fc1fac00ff037b003fc0de400ff05d1003fc01fc016b00f5005ac36c4016b00b50070c13bc01c304ed0070c038402b30a2500acc2c2c02b3050700acc192c02b308ad00acc220402b3053500acc0d7402b3053d00acc14ec02b3067f00acc366c02b305b900acc056402c3025f00b0c26ac02c30d1b00b0c09d402c30a630757405660c960159845680566152e015982e8805660b1a015982c8805660b2a015982e7805661632015980be8056602f20159848a805660cbe0159840d816d201c300b50070c13a401c304ed0070c01dc01c3009f0070c2eec01c30b390070c165c01c305930070c163c01c30d6d0070c174401c300f50070c01fc01c303270070c3ad401c305030070c3a6401c303370070c387401c300e100acc1e9c02b30e1f00acc135c02b3029900acc25140de900e181a980386177600e182c6803860b2200e182ca803860b3200e182ce803860bfe00e1875a80386167200e182cb803860ba600e182c9803860b1e00e186b680386008e00e1806680386018a00e183f58038606f600e181bc80386160600e184408038617ae00e182e48038601c600e180728038601c2015982e3805661bca0159854b8056610aa015980e08056608f6015985928056617a6015983a28056604ea0159819d835da016b009f005ac01dc016b0eb5005ac2eec016b0b39005ac165c016b0593005ac163c016b0d6d005ac1744016b00f5005ac36c4016b007f005ac0c9c016b0503005ac3a64016b0337005ac2cec016b06f5005ac1304016b0159005ac0584016b08d7005ac28cc016b02d5005a405861672016182cb805860b26016182e8805860b1a016182c8805860b2a0161875a805860ba601618023805861d320161806680586019201618062805860fd6016181bd80586144a01618585805860a0e0161832580586115a01618524805861102016181ae805860a7e016182a0805860a7a0161829d805860cfe0161854b805860ad6016186cd8058613c2016182dc805860baa016182e780586163201618447805861d9e0161827582afa02b3007700acc140c02b3033700acc2cec02b3009f00acc3ad402b30bbb00acc2ce402b3059700acc164c02b3058f00acc35b402b305d100acc03d402b30db100acc01fc02b3058d00acc164402b3059500acc011c02b30e9900acc033402b300d100acc031402b307eb00acc0dec02b3026300acc0a2402b3029900acc080402b301f900acc091402b300b500acc2c1c02b30bd500acc1c2402b30e1700acc376402b3051900acc141c02b30eaf00acc14d402b3053700acc1c040d6900f582c6803d60b2200f582ca803d61d6a00f5859c803d60b2e00f582e9803d6064e00f58281803d61d3200f58066803d6018a00f5819b803d60b2600f583f5803d606f600f585a1803d603ea00f58073803d60fe200f5825c803d6097600f5825e803d61d1a00f58505803d6146e00f5812f803d6053200f58583803d60dfa00f58325803d6115a00f58440803d6118200f582e7803d606ae00f58174803d6109200f586f8803d60c3a00f582d1803d60afe00f580be803d602a600f586ec803d6036a00f585fb816ba00ff009f003fc2eec00ff0b39003fc165c00ff0593003fc174400ff058d003fc164400ff0077003fc140c00ff0e99003fc0cdc00ff07eb003fc0dec00ff05cb003fc01fc01eb00f500acc2d0c02b304bd0587403d602b200f5804f803d600ee00f58193803d61d6a00f58281803d6008e00f5874c803d61b6200f583d8803d601ea016180f68058602ba016181318058605320161805a805860e12016183d38058609ae024480aec3a6402bb01ed00aec011c02bb033700aec18ac02bb056d00aec0b5401690159804f805661776015982c6805660b22015982ca805660b32015982ce805660bfe0159875a805661672015982cb805660ba6015982c9805660b1e015986b68056600ee01598193805660a0601598023805661d320159819b805660fd6015981bd8056606f20159812f8056601ce015986d88056601ea015986d9805661606015984408056617ae015982e48056601c6015982e3805661bca015980e083a4a01eb0bbb007ac163401eb0591007ac165401eb0eb5007ac2ce401eb0597007ac174c01eb0047007ac3a6401eb00cd007ac034401eb07eb007ac0dec01eb0379007ac289401eb081b007ac2bb401eb0b0b007ac141c01eb064b007ac22b401eb0a49007ac16d401eb035d007ac14f401eb053b007ac3a4c01eb0a97007ac366c01eb0179007ac230401eb08e7007ac30e40cc9007f85dd801fe1672007f82cb801fe0b26007f82e8801fe0b1a007f82c8801fe0b2a007f875a801fe0ba6007f8193801fe008e007f874c801fe019a007f8068801fe066e007f82c7801fe0fd6007f81bd801fe069a007f82ab801fe0c9e007f8512801fe1606007f8325801fe115a007f8524801fe00fe00f5812f803d601ce00f586d8803d6161600f58283803d61d2600f5854b803d60a7a00f5829d803d602f200f58311803d61b3608c08073c2d0c01cf01f50073c12ec1701) (ReplayFast.packedGroup 3 0xd6d004fc17c4013f058d004fc1744013f0591004fc1654013f09cd004fc192c013f08ad004fc2204013f067f004fc2124013f0bf9004fc16e4013f009f005ac09e4016b0839005ac2834016b034f005ac0814016b05a3005ac346c016b0a63005ac054c016b04f9005ac16bc016b05cf005ac2c64016b0145056c4027e1d32009f83f58027e06f6009f82888027e0a26009f85fc8027e0b1a009f82c88027e0b2a009f84e68027e115a009f83258027e0cfe009f82dc8027e1092009f81928027e06f2009f81518027e054a009f81508027e0a16009f82848027e008e009f80668027e01a2009f80648027e066e009f859c8027e0b2e009f82c98027e174e009f83688027e182e009f82ac8027e0532))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb58638802d61bc200b58187802d611c600b5827b802d609f200b582ea802d6176600b5831f802d60aee00b58348802d60a9a00b58121802d60d3e06d2804fc0c94013f07eb004fc0dec013f0515004fc144c013f0511004fc142c013f0e99004fc0334013f00d1004fc0324013f0337004fc2ce4013f0597004fc164c013f058f004fc2eec013f) (ReplayFast.packedGroup 0 0xb582c6802d603ca00b580f5802d6064a00b58281802d60b2e00b5834e802d6040a))))
def a7 : List (Nat × Nat) := [(59,0x1a80c104e8260082021), (63,0x33818209d04c023c082021), (79,0x6a83381820bc05602781360980468228082021), (90,0x1978ba20ff07a03901c00d806883381980c806082f81740a004e824411c08d04380f807801a), (115,0x19e0c5058028012208f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16181688058606b201618178805861d46016185d38230202bb0e9900aec033402bb00c900aec031402bb0b3900aec165c02bb07eb00aec13e402bb025f00aec38bc02bb00b500aec174c02bb0e0500aec175402bb006500aec13d402bb045900aec0ce402bb0e6100aec02cc0e6d002f8532800be145a002f82ff800be06f6002f828a800be0a2e002f81bc800be0546002f8152800be0542002f8744800be17ae002f82e4800be0cb6002f82ca800be1bca002f82c8800be0b1a002f840b800be14f6002f80178057609f2015d812f805761c5e015d84f580576016a015d848f805761c0a015d822c8057609ea015d8730805760672015d805981cda016b0679005ac08fc016b0213005ac3434016b04e70136400be0b2a002f82c8800be102e002f832d800be066e002f81bd800be06f2002f855e800be102a002f8228800be013e002f84f5800be005e00b5839b802d609ee00b58059802d61a2a00b581a3802b2013f0591004fc2054013f0849004fc19fc013f0b43004fc0964013f0ce5004fc3754013f0b95004fc3814013f0b7b004fc316c013f0ae5004fc0cec013f04f5004fc0d3c013f02d1004fc0d64013f02f1004fc0cfc013f0909004fc13f4013f0be5004fc1694013f049b004fc16bc013f0877064b401fe0fd6007f81bd801fe06f2007f803b801fe054a007f874c801fe0a06007f819b801fe1762007f80f2801fe167a007f83dd801fe0662007f80f5801fe064a007f8150801fe0a16007f8284801fe008e007f8065801fe018a007f803f8027e013e00b58532802d617fa00b5805a8057614f6015d8029805761d12015d80848057602b2015d80ae805860c6a0161835880586065a0161810980586099a016185da8058604b20161862d80586195e016182a881a4202bb0e9900aec140c02bb033700aec1fac02bb037b00aec2ec402bb01eb00aec165402bb059100aec205c02bb081500aec114402bb037900aec0a8c02bb0abd00aec0a8402bb004700aec014c02bb065b00aec0a9402bb01e500aec2cf402bb07bb00aec0cc402bb032500aec145402bb051100aec142402bb00cd00aec032c02bb00c900aec031402bb015d00b0c058403770d1500ddc0d1c037701b500ddc27ac0377073700ddc02cc1cc101b5812c806d61bf60b7a80b0c3a6402c300cb00b0c031402c3033700b0c13dc02c3029300b0c00bc02c30dfb05bd4057603ca015d80f580576064a015d828180576066e015d834e80576040a015d8638805761bc2015d81878057611c6015d827b80576005e015d82bb805761c92015d8121805760d22015d83c2805760aaa0ab28017c1654005f05910017c2054005f0bb50017c00bc155d0159827c8056604be01598070805660d3a015984718056602ba01598187818d2021307eb0084c3a24021305950084c1644021308170084c0de40213037b0084c0a84021300470084c29940213065b0084c0334021300c90084c03140213027d0084c0a04021300f50084c247c021309eb0084c0ce4021304590084c1cdc021300b30730402d60fd600b581bd802d6066e00b5803b802d60a0600b585d8802d60f7600b5874c802d603d600b580f2802d6013e00b585fe802d614ca00b5803f802d606f200b58152802d6167a00b58198802d6064a00b58150802d606a200b58285802d60a1200b58023802d6019a00b58068802d6019200b5859c802d60b2e00b582c9802d60b1e00b582c6802d60ba200b582c8802d60b2a00b582e5802d6139a00b58585802d61d1200b58325802d6115200b58455802d611aa00b58029802d6109200b58538802d60b8600b585a0802d6016a010982d2804260c6a01098084805660d3a015981028056602b20161827c805861572016182d78058602ba0161813e8058605020161807a805860baa016182e9805860672016185ce8058600ca016180df81cda02bb04f900aec1ac402bb08e300aec0c241a7d015982c6805660fd6015981bc8056606f60159815180566008e0159806480566018a0159819b805661672015982cb80566157a0159807a805660d620159810980566099a015982ea805661766015986fc815da02130a650084c142c021305090084c18d402130b390084c1634021305910084c172c021307eb0084c0dec021303790084c0a9402130b3d0084c0a8c021300470084c3a64021300cd0084c032c021300c90084c0314021303370084c165c021300e10084c2af4021300f50084c1ac4021302130084c34cc02130baf02ea403d60fd600f581bc803d606f600f58151803d6054a00f58150803d604fa00f58143803d61c0a0d148070c097c01c30b4d05d5402d60fd600b581bc802d606f600b58150802d6008e00b582c6802d60b2200b582ca802d6161600b5819b802d617fa00b58532802d6054a00b5874c802d60a0600b585d8802d603ca00b5859e802d60f7600b58198802d60a2a00b58151802d60a2200b58064802d6018a00b5859c802d6050600b5805a8038601c200f5812f803d6169a0baa8070c1fac01c3058d0070c164401c305950070c273401c308ad0070c192c01c30e890070c3a6401c305030070c0cdc01c3037b0070c2ec401c301eb0070c0c9401c300cd0070c034401c300cb0070c032401c30b390070c165c01c305930070c0de401c300e1007ac098c01eb0259007ac230401eb05d3007ac042401eb01650077403861d3200e1828180386066e00e183f58038606f600e185d88038603d600e1859c803860b2e00e182c980386163200e182e780386050600e182c6803860b2200e182ca80386139a00e18456803860c9600e187448038617fa00e182e5803860ba200e181bc80386054a00e180f280386167a00e183dd80386066200e1819280386054600e180668038601a200e1806580386019200e1806280386175600e182628038601c200f58460803d6021200f584cc803d60c1e00f58082803d60ba600f586fd815da01c302830070c163401c305970070c333c01c3030f0070c2ecc01c308e30070c13dc0ba9) (ReplayFast.packedGroup 3 0x2f828a800be0a2e002f81bc800be0546002f8152800be0542002f8023800be1d32002f8066800be0196002f8064800be018a002f859c800be0b2e002f82c9800be005e015d80298057614f6015d832a805760b1a015d82e8805760b22015d82ca80576139a015d80ae805860b9e0161855e8058602c201bf827b806fe1a2a01bf81a3806fe037601bf82e9806fe04b20ce480ddc0194037707a100ddc02cc1cc1016183f58058606f60161855e805860c9601618424805860b1a016182c8805860b2a01618023805861d32016180688058601920161806280586066e0161859c805860b2e01618702805860baa0161827a80586176601618149805861baa016185ca8058616f60161862d805860676))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7bb0017c0cc4005f01eb0017c0c94005f02a10017c011c005f00cd0017c0324005f00c50017c2ce4005f05970017c164c005f0bfd0017c00bc00a7027d0029c0a0400a700f50029c042400a703390029c014c02bb0a7b00aec195402bb079d00aec163402bb05d100aec116402bb05d300aec019402bb073700aec02cc1cc1002f83f5800be06f6) (ReplayFast.packedGroup 1 0x5f007f0017c1fac005f037b0017c0de4005f00770017c0a94005f0e990017c140c005f03370017c2ec4005f01e50017c2cf4005f))))
def a8 : List (Nat × Nat) := [(23,0x18209f04e8260082021), (63,0x19c0c104e8260082021), (79,0x1d58e0663407a03901c00cf06082f81780ba05782a01480a004f8250122084030011407c03c01c00c005a00c), (90,0x1c505f02e016e0b0054827c122087), (112,0x6803141820a9050027c12208a), (122,0xd5064030417e0bc05d029013e041), (172,0xe006d035819c0cc06403141820be054828013e09d0488238114087), (218,0xff07203401820be0578280122084), (221,0x38a03e01e00ec06402f01680a403400c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d829d8027619de009d8406802761016009d84f080276068e009d8702802761122009d840a80276012e009d856f802761262009d804d80276013a01a98321806a617fe01a9860a8106a02bb012d00aec163402bb0edd00aec01d402bb032d00aec1fac02bb037b00aec0cdc02bb0e9900aec140c02bb002f00aec13ec02bb007700aec3ad402bb04dd00aec011c02bb00cd00aec032c02bb00c500aec01fc02bb0b3d00aec180c02bb08e500aec2c1c02bb0bcf00aec086402bb04db00aec380402bb0dd100aec29dc02bb0aab00aec19d402bb051b00aec084402bb004b00aec295c02bb069300aec3ab402bb0e0500aec2ed402bb050700aec06ac02bb0abd00aec13d402bb059900aec2f7c02bb0ca100aec344402bb02bf00aec167402bb077500aec220402bb028900aec0a6402bb0bd700aec1b7c02bb0e6700aec379402bb06a100aec39fc02bb053904f4401d6025a007582c6801d60fd6007581bd801d6066e0075874c801d60a0600758017801d609f60075803b801d61d6a0075826e801d6008e00758064801d6018a007583f6801d60f26007586ad801d60ab6007580ee801d6102a0075803f801d6167a00758301801d6160e007585c6801d6179e00758198801d61ba20075853b801d605ba00758025801d611020075803a80576144a015d8283805760cb6015d82ca8057619de015d840580576068e01ba803ac04b400eb058d003ac140c00eb0e99003ac00bc00eb0793003ac0cdc00eb04fb003ac1fac00eb037b003ac1fb400eb01dd003ac01fc00eb0b8d003ac29dc00eb004b003ac356c00eb0077003ac137400eb0b07003ac374400eb02dd003ac19d400eb0aab003ac382c00eb0603003ac380400eb0b3d003ac136c00eb0bcf003ac239400eb055b003ac205400eb0451003ac0c8400eb0edd003ac3ad400eb00cd003ac032c00eb00c9003ac031400eb0575003ac2f7c00eb0d11003ac0afc00eb01ab003ac2af400eb0775003ac0a2400eb0299003ac13d400eb0e05003ac19e400eb0aa9003ac0cec00eb078d003ac1ccc00eb0539003ac0d7c00eb0549003ac01d402bb0d2700aec1cdc02bb0e8104f5404b60fd6012d81bd804b6066e012d874c804b60a06012d8017804b609f6012d803b804b61d6a012d826e804b6008e012d8062804b61672012d82cb804b606f2012d82c8804b60b2a012d82cc804b60b3a012d82ff804b60ba6012d80ae804b60352012d83f6804b60f26012d86ad804b61dba012d80ee804b600fe012d859e804b60c06012d8472804b6160e012d85c6804b609b6012d8700804b61ba2012d8705804b614ee012d81a9804b60cea012d816e804b60096012d8440804b617ae012d82e4804b6154e012d8512804b613fa012d86f2804b60cfe012d8424804b60356012d815f804b610aa012d85f2804b60b5e012d8733804b6025a01b781be806de003e0cf080d4c2ce40353059700d4c1fac0353037b00d4c0cdc03530e9900d4c140c0353002f00d4c13ec0353007700d4c3ad4035305d300d4c16440353059500d4c16640353059d00d4c13740353004700d4c0324035300c500d4c0cb40353016100d4c37440353035300d4c04240353020f00d4c146c0353052100d4c08440353020b00d4c3b740353007f00d4c2cf403530a5700d4c1a4c035305d500d4c29dc0353060300d4c2f3c03530ead00d4c012c0353033100d4c172c0353050700d4c06ac0353006500d4c39ec0353045900d4c2f7c03530ca100d4c3984035309fd00d4c06ec035303d500d4c02cc035301b700d4c2154035303d300d4c06a41301016183f58058606f60161819b805861d320161828180586005e0161827d8058600ee0161826e80586008e0161858380586135e0161825d8058600fe01618512805860a0e0161860580586041a016186778058614ee01618702805860096016184988220202bb0b3900aec165c02bb07eb00aec0dec02bb033700aec3a6402bb050300aec00bc02bb04fb00aec01dc02bb0eb500aec174c02bb059100aec165402bb04dd00aec011c02bb00cd00aec032c02bb00c900aec031402bb059300aec057402c304bb00b0c079402c301ed00b0c01fc02c30b7d00b0c289402c3050700b0c077402c30c0b00b0c192c02c3054100b0c14ec02c30cef00b0c1c1402c3084900b0c278402c3034700b0c0cb402c3051b00b0c083402c305cf00b0c246402c30dd100b0c175402c3005500b0c2b7c02c3093100b0c025c02c305a300b0c220402c3009b00b0c027402c3004b00b0c2ffc02c3083f01db405760fd6015d81bd80576066e015d874c805760a06015d80178057609f6015d803b8057609ba015d8583805761ba2015d80848057602ba016185e780586167a016180ee80586041e070480aec00bc02bb04dd00aec0cdc02bb07eb00aec0dec02bb0e9900aec140c02bb04fb00aec01dc02bb0b0700aec374402bb0aab00aec180c02bb033100aec2ce402bb059700aec3ad402bb05d300aec164402bb00cd00aec032c02bb00c900aec031402bb059300aec172c02bb015d00b0c1e4c02c3055b00b0c0c8402c305cf00b0c2c6402c30bb300b0c06ec02c307a100b0c175402c3034700b0c01d402c30ad100b0c0cec0e65015d82cb805760a36015d81088057614ae015d85d981752021307ad0084c146c0fd9007f825d801fe03ca0b3c803bc137400ef0511003bc2ec400ef01e505be4014e09720053825d8014e097e005383f68014e17160e788017c140c005f0e990017c0cdc005f0b390017c165c005f05930017c163c005f07eb0017c0dec005f03790017c01dc005f05110017c144c005f0bb10017c0a94005f03250017c07ac005f01e50017c2cf4005f007f0017c2d0c005f002f0029c2eec00a70d6d0029c163400a705d10029c164400a705950029c273400a7064b0029c22b400a708810029c19fc00a708490029c2fe400a702cf0029c16e400a706cb0029c0a6400a703150029c0c6400a706c70029c168c00a705af0029c0c8400a701df0029c30f40b9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12d8662804b611ae012d8317804b611ca012d86e8804b614ee012d8700804b6057e012d815e804b60cea012d8025804b60d8a012d85a2804b6078a012d81fa804b607ee012d8440804b616ae012d81f5804b60642012d80ee804b6142a012d8733804b60b12012d802b831f2013b037b004ec01dc013b04dd004ec0de4013b02a7004ec014c013b010906fa401d600ea009d819680276025a009d82c6802760fd6009d81bd80276066e009d874c802760a06009d80178027609f6009d803b802761d6a009d826e80276008e009d8066802760196009d80628027602ba009d80ee802761816009d810680276041e009d853b802761ba2009d802580276135e009d80b0802760a0e009d82ca802760a82) (ReplayFast.packedGroup 2 0x12d840b804b60b22012d82ca804b60b32012d83f5804b606f6012d819b804b61d32012d8281804b6005e012d827d804b600ee012d875a804b61672012d82cb804b60ba6012d8023804b6013a012d82c9804b60ba2012d876e804b609ba012d8066804b60a0e012d80d5804b603da012d84d7804b617be))))
def a9 : List (Nat × Nat) := [(23,0xc104e8260082021), (41,0x1a80c505e02e014009e04e8264122085), (58,0x6082b013a08402080b404200c), (59,0x6a83141780b80500274132091), (63,0xc504e824411a086), (78,0x1c506402f01700a004e8264122085), (132,0x1ae0c505c0280132085), (150,0x3901820ac04e8104058021), (176,0x32e97401b60c104e825c082021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d00d4c096c035301e700d4c06fc03530bb900d4c06a40383058d00e0c07fc0383059100e0c012c038309cd02ca406fe1d3201bf812d806fe0a0201bf83f5806fe06f601bf81bc806fe005e01bf876c806fe054a01bf827d806fe066e01bf8288806fe0a2e01bf835b806fe03ba01bf859e806fe037e01c18333807060f6e01c181248070609ce007480dfc1fac037f037b00dfc00bc037f0ed900dfc145c037f051100dfc13ec037f033700dfc19cc037f020900dfc3a64037f050900dfc142c037f037900dfc0a84037f02a500dfc0a8c037f0ba500dfc1adc037f01dd00dfc0584037f050100dfc0cb4037f032100dfc011c037f00cd00dfc032c037f00c500dfc2ce4037f059700dfc04b4037f0e0500dfc3454037f033900dfc06dc037f005100dfc29d4037f068500dfc1e7c037f088f00dfc25ec037f009b0399406de14ca01b78744806de123e01b782ca806de177a01b78448806de0b2201b7804d806de0e66081480d4c1fac0353037b00d4c0de40353002f00d4c3b64035302a500d4c3a64035304fb00d4c0cdc0353051100d4c145c035306b700d4c077403530b3d00d4c079c0353025b00d4c1b0c0353034f00d4c14240353050b00d4c0a84035302a300d4c2e940353067300d4c05840353050100d4c0c8c0353032100d4c144c0353004700d4c0334035300d100d4c032c035300c500d4c2ce40353059700d4c164c0353058f00d4c2a6c03530bb900d4c1de40353058d00d4c173c0353059100d4c174c0353059500d4c28940353064b00d4c22a4035308ad00d4c29240353088100d4c19fc0353084900d4c1f7c03530bf900d4c293c035305b900d4c17bc03530b0b00d4c16bc035306a500d4c051403530eb900d4c276c0353017500d4c05e4035301a100d4c1b5c0353073500d4c20bc03530ca900d4c242c0353033b00d4c01640353033900d4c23ec035305c100d4c0db403530ae300d4c34540353036300d4c37dc03530a5b00d4c0994035309ed052f40586167a016180f38058604b60161859f80586048e01618668805860192016180ae805860ef2016183bd8058604f60161871d805860dd201618713805860a9605f680aec082402bb0ae500aec32bc02bb054903c5404b6005e012d876c804b61672012d83f5804b6101e012d82e5804b60b22012d82c6804b614ea012d85dc804b600a20e888064c199c1a3d00758536801d604ee02728025c1fac0097037b0025c0de40097002f0025c3b64009702a50025c144c009705110025c142c009705090025c3a64009703370025c2ce4009705970025c164c0097058f0025c2db4009706c30025c2d2c00970a9b0025c2204009705590025c20e40da1002f8023800be1d32002f819b800be0fd6002f81bd800be0a06002f80178012e09f6004b826e8012e00ee004b804e8012e009600758696801d604b6007580f5801d617f600758687801d61a2205068025c1fac009703370025c3a64009700470025c140c0097002f0025c13ec0097009d0025c0dec009700770025c13740097012d0025c01d4009703250025c2c1c00970dd10025c012c019308c30064c146c0e09004b874c8012e0a06004b80178012e0fd6004b819b8012e008e004b827d8012e013a004b80968012e00ea004b81928012e11ca004b81bd8012e00ee004b80ae8012e0a0e004b815f8012e0f5e004b86888012e0532004b81448012e04c6004b855e8012e057a004b826e8012e11ae004b86628012e17be004b85838012e1ba2004b833a8012e1556004b83018012e1c02004b875a8012e019a004b80658012e018a004b859c8012e0b2e004b81908012e03ba004b80fe8012e167a004b85e78012e0192004b81968012e0a36004b81088012e1c0a004b827a8012e0eea004b836f8012e06c2004b83508012e0a72004b81af8012e0a86004b84f48012e1372004b80d48012e1d02004b80b08012e009601b7853b806de0b1a01b78447817520353059500d4c2ef40353059100d4c20340353080b00d4c026c03530951040a40326005e00c983f580326066e00c9874c80326008e00c982818032609f600c9804e80326025a00c9803a80326064a00c980ee80326167a00c985e78032611ca00c981bd8032600ee00c980ae803260a0e00c9815f803260f5e00c986888032603fa00c9819080326053200c981448032604c600c9855e80326057a00c9826e8032611ae00c986628032617be00c98583803261ba200c9833a80326155600c98301803261c0200c98198803261d6a00c9806680326019600c98064806a6018a01a9859c806a61ab601a98705806a60eea01a9827a806a6068e01a98702806a60cf201a98554806a6067601a983c6806a60a7201a981af806a60a9201a98693806a6137201a980b0806a60b2a01a98407806a613d601a982c8806a61cc201a9840a806a6016201a9822881cca02c3059700b0c164c02c30e8100b0c012c02c30a7700b0c163402c305cf00b0c2c6402c3059100b0c174c02c3073300b0c172c02c300fd00b0c01f402c3006502b240576005e015d826e80576066e015d83f58057606f6015d874c805760a06015d827d8057600ee015d8583805761ba2015d85558057611ca015d802380576013a015d875a805760a6a015d829b805760aea015d80ae805860a36016187058058605ba016183c9805860ab601618758805860daa016180ee805860cf20161873e805860f1a016185548058605160161813f805860efa0cf48096c1fac025b037b0096c0cdc025b0e990096c140c025b002f0096c13ec025b00770096c1374025b0b390096c165c025b05930096c1744025b08170096c1644025b05950096c04b402c30aa700b0c06a402c30dd100b0c2c1c02c3016100dbc01fc036f01dd03c9406a60fd601a9819b806a61d3201a98023806a60a0601a98017806a609f601a9804e806a61dba01a981bd806a600ee01a98286806a602ba01a98705806a605ba01a98758806a6110201a98766806a600960a7680aec1a4c02bb0d5b00aec08441d59) (ReplayFast.packedGroup 3 0xed90025c1444009705170025c1adc009700470025c0de4009702a10025c2ee40097058d0025c1644009705950025c2894009701bf0025c2ce4009705970025c164c00970e990025c2e94009705cf0025c0c84009700cd0025c032c009701a90025c2c64009702a30025c144c0097058f0025c2a6c009708810025c2fe400970a4f0025c192c009708490025c16bc009708c10025c0514009707350025c05d4009708ad0025c03440097004b00e0c1f7c0383034f00e0c2c2c03830c3300e0c26fc0c1d01bf874c806fe03ee01bf80fe806fe03fe004a80d4c1fac0353037b00d4c0de40353002f00d4c3b64035302a500d4c3a64035304fb00d4c0cdc0353051100d4c145c035306b700d4c07740353))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58f0025c2a6c00970bb90025c1634009705d10025c173c009705910025c165400970a250025c192c009708810025c212400970bf90025c293c009705af0025c2304009700d10025c012c02eb029900bac081c0d9500d1819080346064a00d1810180346187a00d1836580346062a05a28025c13ec009703370025c1fac0097037b0025c00bc0097) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37b0025c00bc00970ed90025c1444009705170025c1adc00970e990025c2e94009703790025c0a8c009702a10025c144c009700470025c2ce4009705970025c164c0097) (ReplayFast.packedGroup 0 0x9701a90025c13ec009703370025c1fac0097))))))
def a10 : List (Nat × Nat) := [(23,0x608274082021), (37,0xc104f0264082021), (58,0xc105e02ec1640aa04f821810803a), (100,0xe283901820bb05802bc15a08e), (150,0xc105d0104074021), (174,0x1820b005782a815009f04c825c11c086), (176,0x7141c80da06b03301820af05682a013809904b824410c084), (212,0xc10568264082021), (219,0x7141aa0c105d02d815c0a804f818007c038018009002c008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2781528009e0542002782888009e053e002781a88009e005e00278013800ae04fa002b82b5800ae0cb6002b8062800ae068e002b801a800ae00c2002b8038800ae0056006b82eb801ae0e6a006b8399801ae0b46006b824f801ae06c2006b8251801ae0f2e006b858b801ae0b5e006b8035802ae031600ab8621802ae0cf6041a801ac0d44006b07eb001ac28b4006b0379001ac0dec006b029f001ac0a84006b02a5001ac0a8c006b0a65001ac3a24006b0595001ac1644006b058d001ac1a1c006b0817001ac2054006b0a41001ac2af4006b0027001ac09f4006b0517001ac1454006b056b001ac196c006b00c5001ac0d1c006b0451001ac29ec006b044b001ac11c4006b05ff001ac1724006b0917001ac29cc006b058b001ac11a4006b002f001ac3324006b07a9001ac218c006b047f001ac2d04006b0855001ac00d4015700cb0055c1cd4015707330055c126c015704a30055c1dac01570b170055c106c0157006b0055c06c4015700170055c25f4015500cb83f58032e06f200cb81bd8032e054200cb814f8032e14ca00cb832d8032e006a00cb87448032e0b2a00cb82c88032e102e00cb82c68032e14f600cb82258032e08e200cb85168032e0bfe00cb82e48032e122e00cb85398032e0b1600cb81528032e005e00cb80318032e016200cb84638032e0ff600cb83ae8032e1b0a00cb82c28032e0fa200cb80558032e0b6e00cb81928032e111200cb84f78032e13d600cb825b8032e046200cb812c8032e0cba06c08062c13dc018b07eb0062c19e4018b04510062c29ec018b04690062c00bc018b037b0062c0de4018b0d150062c1414018b06430062c00ac018b0cc90062c1ea4018b032d0062c11fc018b026d0062c2154018b033b0062c219c018b00630399400ae08a2002b8030800ae00e2002b839a800ae0e66002b8479800ae0936002b825182c5a004f04510013c1fac004f0a650013c1a1c004f0a2d0013c17fc004f05c90013c245c004f0e890013c1654004f05910013c1634004f0a730013c162c004f0a7b0013c11a4004f03790013c0dec004f02a30013c0a94004f02a10013c0a7c004f050b0013c1424004f002f0013c247c004f00270015c2524005707cf0015c1cd40057080b0015c0cec0057005d0015c126c005702810015c2d5400570b170015c00ac018b0cc90062c01c4018b00510062c2224018b02310062c0964018b004b0062c15dc018b07770062c3754018b0df90062c1a741a65005183b480146094e09748015c2994005707cf0015c0174005707eb0015c28b4005703790015c11a4005704510015c1cd40057049b0015c2c5c0057037b0015c0a9400570e890015c1654005709490015c202c00570b550015c0cec005709770015c112c005704710015c17fc005705c90015c245c005705910015c163400570a730015c162c005702a30015c0a840057029f0015c0d440057050b0015c14240057002f0015c111c0057032d0015c00ac00a30b410028c215400a3004b0028c1e5400a30d130028c00dc00a300390028c01cc00a30d310028c31dc00a30aad020d4012e0502004b81188012e04b2004b83588012e0aee004b86fd8012e1baa06348013c1fac004f0e890013c1654004f05910013c1634004f0a7b0013c2994004f06870013c112c004f04710013c28b4004f05ff0013c1724004f09170013c29cc004f058b0013c11a4004f037b0013c0de4004f02a50013c0a84004f029f0013c0d44004f002f0013c018c004f00610013c02c4004f0cc90013c218c004f032d0013c00ac004f00270025c2d04009708550025c344c0097075d0025c2224009702310025c2d2c009700470025c196c009700350025c02e40fed004782388011e005e004783f58011e06f20047813b8011e0d5e004781988011e0442004782c28011e0e2600478007816da005f0b390017c165c005f05930017c163c005f07eb0017c00bc008f0ed90023c011c00970cab0025c2bec00970a6505824011e0fd6004781bd8011e005e0047876c8011e0a2e004781bc8011e0546004781528011e0542004782888011e008e004b874c8012e019a004b80658012e018a004b819b8012e1672004b82cb8012e0b26004b82c78012e09f6004b85d28012e0d6e004b83398012e0642004b80ee8012e065a004b80d48012e157a004b8025801460412005180968014600a20175853a805d61cde01758342805d60f3e017582c6805d60ba20175862c805d60b2201758538805d60b2a017582e2805d6144a01758454805d61682017582c4805d600b60175804b805d6068e0175822c805d61a2a0175827f8172a025b01750096c1fac025b037b0096c00bc025b0ed90096c145c025b05110096c13ec025b03370096c19cc025b004b0096c0824025b03790096c0a94025b0e990096c1adc025b01dd0096c2cf4025b01f10096c2994025b02a30096c2e94025b01a90096c2af4025b032d0096c0c84025b02a10096c011c025b00cd0096c032c025b00c50096c3a24025b091f0096c1654025b05910096c205c025b08150096c1144025b01bf0096c3454025b04ff0096c0a14025b012d00e0c06dc0383045900e0c05740383009700e0c093c038304d500e0c0cec03830dcf00e0c1b0c0383057700e0c0c1403830307034e406fe0b2201bf840a806fe068e01bf8702806fe012e01bf819d806fe136601bf8126832ba012f07cf004bc026c012d017583f5805d606f601758017805d61db20175828b805d60a220175827d805d6066e01758339805d6009601758104805d614ca017581bc805d605460175874c805d6174a017580d4805d6157a01758196805d60d6e01758190805d6054a01758150805d6008e01758066805d6019601758062805d61672017582cb805d604b201758146805d61a2a017581a3805d601a201758028805d61d120175848f805d60b2a01758448805d6012e017582c8805d610160175804d805d6102e017584a48205201a305930068c29d401a3079f0068c223c01a308930068c026c012d) (ReplayFast.packedGroup 3 0x58b0013c29ec004f0bd70013c3794004f037b0013c0de4004f02a50013c0a84004f029f0013c2054004f0a410013c1144004f00270015c0c84005700050015c0024005708890015c106c005703930015c08c400570b4b0015c193c005700170015c2d04005708af0015c0c8c005706990015c18dc005706c10015c0d3c005702630015c0964005702930015c0a6400570acd0015c272c00570d2f0015c202c0057061d05234009e0fd6002787448009e0b2a002782c88009e102e0027840a8009e08a2002781bc8009e06f6002781518009e157a002785208009e0b1a0027853d8009e14ca002783438009e0896002782388009e08d2002785168009e0bfe002782e48009e10920027828a8009e0a2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7eb001ac0dec006b0513001ac1444006b002f001ac2ae4006b0b6f001ac34a4006b0505001ac1e5c006b0b1106df400ae047a002b8140800ae04ae002b866a800ae0aee002b86eb832ba004f07eb0013c3a24004f05950013c1644004f08170013c2994004f06870013c11c4004f0a2d0013c17fc004f05c90013c245c004f058d0013c29cc004f) (ReplayFast.packedGroup 0 0x1ac13e4006b))))
def a11 : List (Nat × Nat) := [(19,0xd506082b015009f04e02600c0041), (21,0x72030415e0a904f8238110087), (23,0x304082021), (26,0x1f20d506082a4082030), (35,0x55408e03041760a004f825811c08402080b403a014), (37,0x3901c00da06b030415e0a604f825812208e), (40,0x9601ac082030016809003a011), (75,0x2d807c03801b80c806002d014809802c008), (104,0xc6c0d505b02b81580a804e00f8070032018007002c008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacd0045c02f40117008b0062c3b2c018b00ab0062c16bc018b09870062c0514018b041b0062c193c018b061d0062c1864018b01730062c05ec018b07d10062c034c018b03310062c0d24018b00bb0062c02fc018b0af50062c2844018b080f0062c1694018b02730062c0bc4018b0249069d402ae005e00ab83f5802ae09fa00ab86948272a011705950045c202c0117044b0045c11c4011707eb0045c28b401170bd70045c3794011705ff0045c1724011703790045c0dec011702a10045c0a7c0117002f0045c02ac011500bd83f5802f6145a00bd82ff802f606ee00bd8697802f609fa09ca8055c16540157080b0055c0594015707eb0055c28b4015705ff0055c1724015708490055c0dec015705150055c145c015703790055c0a84015705130055c14440157029f0055c02ec015700bf0055c28440157080f0055c169401570a8d0055c28340157056b0055c16bc015706430055c0ce4015709e70055c12cc0157041b0055c040c0157012704d64022e08d2008b80698022e01ae008b80bd8022e19ae008b866c8022e0cbe041a8039c1fac00e70e890039c165400e705910039c34b400e708150039c28b400e705ff0039c299400e705c90039c212400e708810039c0de400e7037b0039c0a8c00e702a50039c0a8400e7029f0039c0d4400e7002f0039c095400e702810039c389c00e70b550039c3b2c00e700c90039c38c400e7065b0039c0d9c00e70dfb0039c37e400e705a50039c2b3400e7087b0039c02f400e701d10039c022c00e707710039c034c00e701ad0039c06bc00e7017b0039c070c00e708550039c336400e7087d058b400a60fd600298744800a60b2a002982c8800a60b1a0029853d800a614ca00298343800a6089600298516800a60bfe002982e4800a6122e00298539800a60b1600298234800a6109200298440800a606f2002981bd800a6054600298152800a605420029814f800a6005e0029840b800a6004e00298035800a6006a00298014801ce0b5e007381ca801ce0836007385a0801ce01ca0073808c801ce00e600ab83ca802ae002200ab842c802ae000e00ab8639802ae006200ab8083802ae0d1200ab838d802ae1d9600ab8130802ae064e00ab842b802ae1bce00ab86668202a00e707eb0039c28b400e705ff0039c299400e705c90039c212400e7006b0039c00d400e705af0039c13e400e70e890039c165400e705910039c205c00e703790039c0dec00e702a30039c0a9400e702a10039c0a7c00e7050b0039c142400e7002f0039c08c400e7025f0039c01c400e7080b0039c01cc015703490055c0a0c0157027d0055c09dc015702850055c0a2c01570c6b0055c16940157091f0055c196c015709eb0055c168c015701cd0055c241c015703710679401ce0fd600738516801ce0bfe00738532801ce0b9200738424801ce0b5e00738238801ce17ae007381bc801ce06f600738151801ce05420073814f801ce00e600ab8055803160b4a00c5805f8031618d600c582d1803160a0a00c5818980a7201570a650055c1fac015703790055c0dec015702a10055c0a7c015709ed0055c0c3c015706430055c295401570c6b0055c02ec0cb5007382e4801ce1092007382d7801ce0232007383f5801ce06f6007381bc801ce01c600738234801ce1bca00738017801ce159a00738697801ce0c3a00738039802ae0b4a00ab84f6802ae0c8600ab8549802ae02a600ab80d08239a00e7061d0039c050c00e700bf0039c034c00e709dd0039c067c00e708e70039c052c133d0071812f801c6169600718118801c6185a00718140801c61c5e00718703801c60c6a0071834e801c60d56007183da8038200d707eb0035c3a2400d705950035c164400d70a2d0035c17fc00d70a650035c172400d703790035c0dec00d702a30035c0a9400d70bc50035c280c00d70b4b0035c0a0419b5002983f5800a6145a002982ff800a614ca002982e4800a6122e00298744800a60b2a002982c8800a60b1a00298539800a60b16002981bc800a606f60029814f800a60aae002981c9800a616820029827c800a6102e0029853d800a6089600298424800a60a2a00298151800a6054a00298150800a60a26002981a8800a6005e0029801a800a60b5e00298627800a60b4600298282800a600d60029819c800a608c60029868a800a600520071837b801c61562007186e7801c60d2a0071817d801c604c200718375801c60d4e00718586801c61bda00718118801c614aa0e048014c1fac00530a2d0014c17fc00530a650014c1724005308490014c00bc0053044b0014c313c005305a30014c245c00530e890014c1654005305910014c163400530a730014c162c005303790014c0dec0053029f0014c155c005303930014c2d04005300170014c193c00530ac50014c11c4005304690014c2f5c00530de50014c2204005302a30014c0a94005302a10014c0d44005303770014c0a64005303130014c0c3400530acd0014c1694005301550014c21dc005300710014c1b34005300290039c036400e701730039c034c00e70a1b0039c02f400e700bf0039c3b2c00e7080f0039c391c101500298225800a60fa200298387800a6088600298244800a60c760029842a800a6180a00298014801ce03020c628038c01cc00e301770038c1c3c00e300f10684401ae0bfe006b82e4801ae1092006b82c8801ae102e006b8017801ae0896006b8627801ae0b46006b800b801ae0fd6006b8327801ae158a006b8238801ae08d2006b85eb801ae1bca006b81bc801ae00d6007181bb801c6062600718186801c6159a007182d2801c602aa0071843b801c60e62007184ce801c600e60071807881c3a00d705050035c164400d708170035c005c00d704f90035c112c00d706f70035c2ac400d703650035c373c00d706950035c1cc400d702fb0035c098400d700730035c01c400d707d10035c1c3c00d704890035c215400d70c050035c258400d709f70035c1c5c00d7080d0035c162400d703210035c08fc0dd9) (ReplayFast.packedGroup 3 0xe30081c0024020709a30081c01640dad00cd80dc8033601b200cd82258033608e200cd80eb80336096600cd862980336083600cd80938033610860aa28065c0da40197044b0065c11c4019704690065c00bc019707eb0065c0de4019703770065c37ac019703170065c02fc019705af0065c31ac019700d30065c12cc0197041b0065c0364019701b90065c210c01970127038740316062606588045c34b4011707eb0045c3a24011705950045c11a4011704710045c01cc01170a390045c202c011705910045c2054011705010045c112c01170a2d0045c17fc01170a650045c1724011708490045c2f5c01170de50045c22040117037b0045c0de4011702a50045c0a840117029f0045c00bc0117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd833f80336109200cd806580336089600cd8238803361bca00cd828a80336054600cd828880336005e00cd806c8033601b600cd80668040e0b5e0103827e8040e1732010383478040e06c2010382a28040e02060107820d8041e0726010783278041e024e010785a08041e1346010783b08041e00b20107845781b5a0207037b0081c0de40207) (ReplayFast.packedGroup 1 0x3360fd600cd81bc8033606f600cd814f80336054200cd85168033617ae00cd82ff803360b92))))
def a12 : List (Nat × Nat) := [(20,0x6a830415809f04e02600c0041), (53,0x3541820ac04f8180082031), (56,0xe407003681ac0cc06403141820af054827c122084), (57,0xd506082bc15a09f0300104078038), (69,0xf006a830415a09f030010403a019), (85,0x3e41e00d506082a0082030), (94,0x3c01c00d506082a0102041), (98,0x1fa0f407883701820ad), (101,0x3b59d042020f107003301900c103e81c80c004101800bc03a019), (102,0x15f82820f107003541820a803e818008203001780a403a019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5854480356022e00d582d180356033e00d580dc80356038600d58597827fa019707eb0065c0de40197037b0065c0a7c019702a10065c205c019705910065c165401970a250065c192c019708490065c2ce4019705970065c164c019708070065c00bc019700bd0065c02ac019708c10065c32ec019705af0065c261c019701370065c045c019703e90065c04340e8100b983f5802e606f200b981bd802e6054200b9814f802e606a200b98017802e6167200b982cb802e60b2600b98040802e6017200cb84718032e04c600cb805e8032e013e00cb84078032e0b9600cb832a8032e144a00cb82c88032e197600cb84608032e102a00cb806d8032e182600cb86438105a01730081005cc00bc01730b39005cc165c01730593005cc1fac01730379005cc0ddc0173009f005cc203c017305cb005cc195401730be1005cc289401730591005cc32ec01730815005cc070c01730c87005cc2cdc01730c53020b4027e0102009f80328027e0116009f80568027e0b9e009f806f8027e19760a7a8014c09f4005304f70014c097c016900098532800260fd6000981bc8002606f60009815180026054a0009815080026053e00098285800260a1200098744800260b2a000982c8800260b1a0009853d8002608d200098004800a60a0600298116800a617fa002985d8800a60f760029832d800a6064a00298198800a6043200298237800a6167a002980148027e102e009f80358027e1516009f804f802e6102a00b9827c802e604be00b98038802e6101600b984f5802e6017600b9805c8032e04fa00b4805cc196c0173091f005cc381401730459005cc3454017300ad005cc0ce4017300b3039b4027e0fd6009f81bd8027e06f2009f81528027e1696009f80358027e1d12009f82ca8027e0b22009f840b8027e167a009f81508027e053e009f85328027e0cb6009f82378027e145a009f85eb8027e1bca009f82ff8027e0b92009f828a8027e0a2e009f81518027e067a009f855e8027e01ea009f80398027e0116009f84058027e04b2009f80668027e123e009f87028027e0172009f868a8027e013e00ca8066c09041cd500cb83f58032e14ca00cb84408032e06f200cb81bd8032e053e00cb81508032e1d9600cb81518032e067a00cb855e8032e01ea00cb85168032e0bfe00cb82e48032e109200cb828a8032e054a00cb82898032e06a200cb82858032e0a1200cb814b8032e09fa00cb827b8032e0b5e00cb848f8032e019600cd81b3803361bf600cd86fc803360b4a00cd850080336159a00cd805e8033610f600cd80c1803360db600cd80a2832e201970b3d0065c316c019705770065c2b94019706350065c090c019706910065c155401970785036e4022e08de008b805d806ea00e703470039c116400e70d150039c13dc1019002983f5800a606f2002981bd800a605420029814f800a614ca00298116800a617fa0029832d800a608de00298281800a6176200298192800a608d200298744800a60b2a002982c8800a60b1a00298017800a61a5a002980f5800a600e60029840a800a60f2a002985e3800a610160029805d800a60052008b805e8022e0d12008b80698022e01aa0c208014c1fac00530e890014c1654005304690014c01cc0053080b0014c164400530d2d0014c205400530a2d0014c17fc00530a650014c1724005309170014c163400530a730014c162c005308490014c0dec005305150014c0de4005302a10014c144c005305110014c0a7c005305090014c00bc0053025d0014c0314005306430014c00a4011705af0045c13f401170b990045c0c5c0117007b0045c0a74011702830045c09f40f1d002980eb800a60052008b86298022e07260b40803dc0c5c023100298234800a603ae00298069800a618a60029806a800a6083600298736800a6158a08568004c1fac00130e890004c1654001305910004c163400130a7b0004c2994001306870004c00a40013008b0004c0974001307eb0004c0de40013037b0004c0a7c001302a10004c299400130a2d0004c2f5c001305ff0004c17240013067f0004c212400130e890004c1654001304690004c11c4001300730004c202c00130d2d0004c28e40013008b0004c144c001305150004c0314001306430004c032c001305910004c2054001309170004c163400130a730004c162c00130de50004c00bc0013007b0004c0e540013041b0004c2d04001300090066c0464019b05af0066c075c18a500098004803360fd600cd81bd8033606f200cd80728033601c600cd82258033608d200cd815180336145a00cd81a880336005e00cd84d180336020e00cd802c80336027e00cd86ba803360dae00cd80888033600c20a16803dc299400f707eb003dc28b400f705ff003dc172400f70917003dc3a2400f70595003dc164400f7058d003dc29cc00f7058b003dc34b400f70815003dc11a400f70471003dc01cc00f7080b003dc28e400f7008b003dc0de400f7037b003dc0a8400f7029f003dc144c00f70515003dc031400f70643003dc033400f70bd7003dc19fc00f70849003dc032c00f7044b003dc379400f70881003dc0a8c00f702a5003dc00bc00f70557003dc2b1400f7064f003dc049c00f70393003dc2d0400f7012d003dc373c00f709a3003dc041c00f70303003dc016400f70321003dc001400f708af003dc040c00f70889003dc01ec0287023100a1c2e3c028702d100a1c3b2c02870a9700a1c1d8c0287034900a1c2844028704f704e3404b608e2012d8424804b6005e012d83f5804b606f6012d81af804b610ba012d808c804b60b5e012d80eb804b60966012d8069804b61726012d81a4804b61422012d8444804b609ee09c6808cc13f4023302f903474041e0fd6010781bc8041e06f6010781518041e054a010780178041e1b9e010784d18041e06060107802c8041e0206010780318041e0dae010783998041e06c20107819c8041e0da6010782a882ba2020704710081c2a8c020707610081c0c94020705b70081c092c19a1) (ReplayFast.packedGroup 3 0x8ad006ac212401ab0a73006ac169401ab058b006ac0bc401ab0a8d006ac2d0401ab0b0b006ac16bc01ab0a97006ac314c01ab0117006ac105c01ab0ac5006ac040401ab09c9006ac1d0401ab01390561402e60fd600b981bd802e606f200b9814f802e60a0600b98150802e6054a00b98151802e6157a00b9868a802e6068e00b985d8802e6064a00b98545802e6167200b98660802e606a200b98017802e60b2e00b982c9802e6017200d582e880356102e00d584038035614f600d582c88035608ce00d58042803560b2a00d58512803560c9600d5845480356115600d58524803560cfe00d5842480356019600d581b48035604c600d584f280356053a00d582d78035606ee00d58189803561bd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa65005cc145401730517005cc0a8c017302a1005cc14440173029f005cc0d440173002f005cc13dc0173027d005cc084c017306b1005cc0d6401730029005cc2af401730d15005cc02e401870c4b0061c030c018f00c7006ac02ec01ab00bf006ac2bd401ab058d006ac205401ab0655006ac2f8401ab0a25006ac192c01ab08a9006ac22ac01ab) (ReplayFast.packedGroup 1 0x5cc1fac0173037b005cc140c0173022d005cc2ec401730a8b005cc01fc01730379005cc0a9401730b4b005cc00240173))))
def a13 : List (Nat × Nat) := [(4,0x1aa0c104f82600c0041), (20,0x7141820b7054827c122087), (57,0x18d01c80cc06403141820bc0520210076033), (61,0x1f20f1073835418a0c1), (69,0x1c502080ec06402f01680a403400c), (79,0x2fd07141740a804c02000c204101f00f007603201780b403400c), (92,0x3541820ba05b82b013e09d04c010405e01a), (101,0x1e00e006a83041580a8030817808203e01e00c0058019), (102,0xc105d02dc1600af0560238114087)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x379004fc0dec013f02a1004fc0a7c013f0351004fc165c013f0593004fc1634013f05d1004fc173c013f0b19004fc1644013f05d5004fc027c016305950058c172c016300550058c1164016304350058c2894016300650058c22a4016308ab0058c02b4016300b10059c02cc01bb0969006ec25dc01bb09b5006ec1fbc01bb05db02394036e068600db82cb8036e0b2600db82c78036e126a00db853d8036e0caa00db83ce8036e018600db82e88036e0b9e00db822c8036e002e00db80328036e074600db80568036e01620bfe8067c0d0c019f0a110067c02e4019f050b0067c1e0c019f00810067c0cc4019f0b390067c3304019f00090067c1fac019f03790067c0dec019f02a10067c0a7c019f002f0067c165c019f05930067c00d4019f00cf006dc29ec01b70655006dc191401b7079d006dc174401b70a89006dc116401b70065006dc037c015900cf805c8033e0a1600cf83c18033e010200cf801a8033e068600cf85088033e09ae00cf82698033e064600cf81988033e167200cf86608033e001200cf83f58033e06f200cf81bd8033e054200cf814f8033e06a200cf80178033e0b2e00cf82c98033e019e00db82c88036e0baa00db82ca8036e0b9600db822c8036e144a00db83258036e109200db82d78036e151200db806c8036e01be00db863c8036e015a00db84238036e00ca00db85f68036e0ba20a748067c00d4019f0a110067c26a4019f0b390067c3304019f00090067c00bc019f07eb0067c0de4019f058d0067c205c019f0a750067c0224019f044b0067c0c84019f04330067c02bc019f09cd0067c203c019f09eb0067c3224019f00110067c2a14019f025f0067c08c40d8100af8325802be115200af8455802be109200af8539802be0b5e00af82c5802be151200af808b802be168200af806b802be13ee063a8044c2844011309a90044c28b401130a750044c0214011305af0044c2124011308530044c192c011309cd0044c16540113080f0044c27ac011305910044c2034011308170044c11640113095f0044c02b401130b770044c02bc1991008585448021601ae07e08040c135c010304d30040c12dc010303430040c0024010307eb0040c0dec010303790040c0a94010302a10040c0a7c010303510040c2ce4010305970040c164c010303450040c033c01030a030040c0204010b0a530042c021401130089006dc332c01b70595006dc08c401b706c1006dc1ed401b70807006dc29ec01b70a75006dc289401b70321006dc189c01b7034f006dc192c01b708c1006dc212401b70ab9006dc0b4401b705af006dc2c0401b70117006dc1f8401b708d5006dc04d4165500b98198802e6068600b98004802e614ca00b983f5802e606f200b981bd802e6054600b98152802e6054200b9814f802e606a200b98285802e60a1200b98017802e6167200b982cb802e60a0600b98116802e6176200b98545802e6043200b98192802e6169600b9803f802e6017200db87028036e011600db827c8036e04be00db85a68036e01c200db868a8036e069e00db819c8036e01b600dd806780376140600dd804080376011200dd866580376198e00dd82ca8037614f600dd8512803760c9600dd846080376109200dd855c803761a1600dd82d780376160200dd80ac80376022e00dd846a80376050600dd83a0803760b4a00dd80e280376030607f8806dc0d0c01b70a11006dc26a401b70b39006dc330401b70035006dc036c01bb0a7b006ec027c0f3900db81a18036e142200db859c8036e198200db83f58036e06f200db81bd8036e054200db814f8036e005e00db82cb8036e01b600dd806a803760baa00dd840680376102e00dd82ca80376131a00dd85128037603b600dd8325803760b5e0848806dc2ce401b70cc1006dc1fac01b70379006dc0dec01b702a1006dc0a7c01b70351006dc00bc01b7080f006dc172c01b70be1006dc289401b70591006dc192c01b708ad006dc205c01b70849006dc16bc01b701db006dc2a2401b70117006dc037401b70137006dc05ec01b70a9d006dc1cc401b70737006dc1cf401b7068b006dc235401b70365006dc129c01b700f3006dc169401b70b0b006dc28ec01b70613006dc105c01b708c1006dc057c117900d585088035606a200d5822c80356018e00d584e6803560b2a00d584f5803560b2200d5805680356102e00d5805981cda018f064b0063c2124018f05af0063c076c018f0a890063c045c018f00df0063c04dc018f0c790063c1fdc018f073d0063c121c108d009f82cb8027e0b26009f82c68027e0ba2009f82c88027e0b96009f80328027e08b2009f80568027e016607368045c3814011703430045c2844011709a90045c2ce401170cc10045c0024011707eb0045c0de40117037b0045c0a8c011702a50045c0a840117029f0045c2af401170d150045c13f40117009f0045c030c0117008500454030e14f600c385d981e72013f0cc1004fc165c013f0593004fc2054013f0807004fc1ef4013f0591004fc1654013f05cb004fc2894013f0459004fc192c013f009f0061c2124018701db02d74022e0fd6008b81bd8022e06f2008b814f8022e0542008b81528022e0546008b87028022e157a008b868a8022e09fa008b80618022e03b6008b82d78022e1092008b83258022e139a008b82ca8022e101e008b82c88022e00e6008b80458205a018707eb0061c0dec018703790061c0a7c018702a10061c0a94018702a30061c381401870abd0061c3454018704fd0061c0a5c018700f50061c0d0c01870a110061c2ce401870cc10061c0d440187050b0061c14240187002f0061c034c018700dd0061c037c018701370061c031c01870a250061c192c018708490061c16bc018700c3006ac0d6401ab068b006ac235401ab06b1006ac169401ab0b0b006ac133c01ab0ddd006ac2c9c01ab02c1006ac154c0be500c782ca8031e101e00c784f58031e00e600ac8061c314c018701170061c2a740187073f0061c03c4018703e90061c1e84082d) (ReplayFast.packedGroup 3 0x89853a80226054a0089825b802260cba00898284802260eee0089826b8022609a60089800480226005e008982cb802260b260089836080226150a0089800880226102e00898403802260baa008980028022600aa008980448026e09fa009b859c8026e0b2e009b840b8026e0baa009b82c98026e100e009b83f58026e06f2009b81bd8026e0546009b855e8026e14ca009b828a8026e054a009b81508026e0a22009b814f8026e1a2a009b81488026e050a009b83588026e06b2009b80658026e1732009b83478026e06da009b81b08026e1446009b804d81b5a002300650008c0044191100b183f5802c606f200b181bd802c6054600b18152802c6054200b1814f802c6051a00b1814983452013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7eb004dc0de40137037b004dc0a8c013702a5004dc0a840137029f004dc0a3c01370295068a402261c0a008983f58022606f2008981bd8022605460089806780226157a008980588022601720089859c80226198200898198802260a16008983c180226064600898040802261352008981a18022614220089814f8022605420089806d80226013e) (ReplayFast.packedGroup 0 0x137))))
def a14 : List (Nat × Nat) := [(8,0x17403e01d80c005e02d0100074034011), (64,0x3541820ac04f8270136098045810406202f), (66,0xf206102080f80780300100074032008), (68,0x6a83041740b6056028013e09b04c010407602f), (69,0xd506082f01740b605602a014009f04c023811408702080bc03400c), (77,0x1aa0c10590290142041), (79,0x32f174438a0d505d02d81580a801f00f0070030017806803200a), (87,0xd625d007c018408203e01e00e006002000c8050014004), (88,0x1aa0c105902c4148041), (92,0x1aa0c105d02b013e09d04d826008202f), (97,0x65e06a82e816c0ae05602a013003e01e006803000c), (99,0x35887141f00b603081500a004101f00f00760370180080034019), (103,0x3541820ba05b02b015209f04d826008202f), (106,0x7141f00d505d02d815c0ac030814008203c01d80dc060024010006803200c), (109,0x19781aa0cc06402e816c0ac054027013003e01e00bc034018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b0065c180c019708d90065c137401970bcf0065c087c019700bf0065c380401970dd10065c365401970aab0065c08440197026f0065c1b64019702530065c1524019704c503c6402fe09ba00bf82d6802fe09fe00bf82d4802fe1b2e00bf8287802fe0ad600bf852c802fe1b3200bf810682cf2017704fb05be402b6065a00ad852c83462013f002f004fc0cdc013f04ff004fc13dc013f0275014d402260cce0089827f8022604ea008982718022604e200898139802260aaa077e8040c1dd41ced007d8236801f61202007d8089801f60302007d80c981d3a00c70a9705d6400de0de20037825b81bca002701210009c004c006f0c25001bc00dc15450031831c800c600620aa48030c130c0cb9005983f58016606f2005981bd80166053e00598142803d200af0b39002bc330400af0009002bc1fac00af037b002bc145400af0379002bc0a8c00af02a5002bc0a8400af0513002bc144400af029f002bc142c00af002f002bc165c00af0593002bc163c00af0331002bc02e400af0783002bc0c8c00af04b7002bc134c00af04d7002bc020400af0063002bc016400af00bb002bc022400af0abd002bc197400af009f002bc019400af00570030c24d400c30a7b0030c004400c305cf0030c24ec00c3046700564015e00ca005783f58015e06f2005781bd8015e05460057855e8015e01760057859c8015e1982005781508015e053e005780178015e0b2e005782c98015e0b1e005782348015e015a005780598015e0b1a005782e78015e1632005782c88015e0b2a005785128015e1152005784558015e14e20057803e8015e0af6005787318015e12be005786448015e115e0057831d8015e002e0057802b80186070a006183998018600c20bf2803ec0de400fb037b003ec0a8400fb029f003ec004400fb0e6f003ec171400fb0b41003ec18ec00fb0857003ec015c00fb0993003ec01f413a900b3853a802ce00220a848056c2994015b002f0056c1fac015b02310056c1b04015b02630056c02c4015b00bd0056c0d1c015b00d30056c037c1cc1009f859c8027e1982009f80178027e0b2e009f82c98027e0fd6009f82e88027e102e009f84038027e14f6009f853a8027e0b22009f82338027e0896009f82ca8027e144a009f83258027e1152009f84558027e1092009f85398027e0b16009f85a08027e115e009f80428027e0b5e009f85468027e0b4a009f86178027e0cde009f82d18027e01b20c348044c0164011300bb0044c018c0113027d0044c13dc011307eb0044c19e4011300b90044c142c011307830044c0204011303230044c2ce401130cc10044c0024011303790044c0dec011302a10044c0a7c0113002f0044c165c011305930044c00d401130089004fc1744013f0817004fc29ec013f0a75004fc1644013f0469004fc112c013f0595004fc2894013f00af004fc2b14013f00e501f440226006a0089805d802260a16008983c18022609ae0089826980226064600898198802260012008983f580226145a008982ff8022610ca008981bc8022606f60089815080226053e008981a880226005e0089859c802260b2e008982c9802260b1e008980328022600720089849a8022614f60089832280226002200898644802260b1a008980ed8022608d6008985448022612760089800b802260b220089806c8022601be0089809b80226033e008981188022604be008981d1802260b2a00898056802260cae008983da80226144a0089822e8022608be008983ae80226069e008983e480226108e0089824082b1a00730065001cc02ec00730335001cc00bc007307eb001cc0de400730469001cc00e40113058d0044c1644011305950044c28940113064b0044c22ac011308490044c16bc011301db0044c045c01130a890044c035c011300df0044c067c011300ad0044c11740113045f0044c1c5c011309f70044c1c54011307670044c10cc107900398234800e600ca0039805d800e6005e003983f5800e614ea00398225800e60022003984af800e6191200398542800e6015e0039800b800e604620039812f800e60b7600398360800e6101200398190800e6172e00398042800e600720089806b80226186a00898337802260c82008984f682f8a00b30063002cc09f400b304f7002cc02e400b3050b002cc1e0c00b30081002cc135c00b304d3002cc0c8c00b30331002cc2ce400b30cc1002cc002400b307eb002cc0de400b3037b002cc0a8400b3029f002cc203c00b305cb002cc195400b30a25002cc164400b3064b002cc22a400b308ab002cc163400b30817002cc212400b30a73002cc29d400b3058b002cc2d0400b300590044c00d4011305af0044c0224013f0321004fc21d4013f0a85004fc08c4013f025f03604022608960089801780226010a008983f080226017e0089801c802260b4a0089861a802261b0a008982d180226150a0089828280226061a008981188022604be029c802cc1fac00b30379002cc0dec00b3029f002cc0a8400b3080f002cc289400b308a9002cc2ce400b305cb002cc164400b3058d002cc22ac00b30a73002cc162c00b30b41002cc192c00b30849002cc22b400b30be1002cc13dc00b30515002cc0a8c00b30513002cc144400b3050b002cc00bc00b30815002cc114400b308af002cc022400b305af002cc02ac00b3007b002cc2a3400b30317002cc268c00b305a5002cc30bc00b30abb002cc1a3c00b30059004fc02fc013f036104de402260896008984f3802260fc20089820b80226007207d08031c02e400c7050b0031c1e0c00c700810031c135c00c704d30031c12dc00c703230031c0cc400c70b390031c330400c703430031c1fac00c703790031c0dec00c702a30031c0a9400c702a10031c0a7c00c7002f0031c26a400c70a110031c381400c700cf0031c2af400c7065d0031c036c00c7009f0031c29d400c700b10031c026c00c706c10031c022400c70a850031c172c00c705910031c203400c708170031c205400c70d850031c018c12e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x10782ca8041e0b32010782dd8041e0c96010784248041e0716010781dd8041e1036010782cd8041e0b2e010782c98041e0b9e010785398041e0b16010785a08041e079e010780cc8041e032e010780c98041e031e010780cf8041e0322010786b08041e0b5a010782d58041e0b52010782d38041e0f56010782e68041e1b5a010785608041e181a010780728041e068a010786718041e100e010781c18041e1796010780328041e0cfa010783e68041e0c76010784818041e139e010780488041e08c2010784b382e4202070d610081c2284020707e30081c125c1ad10101840a804060b22010182ca804060b32010182dd804060c96010185668040607a2010185c1804061c220e148079c04541ac5000b86e28002e021e000b84278002e0e32000b8005818ea01e30b9f0078c358401e305ab0078c169c01e30c8d0078c36d401e309f10078c211c01e307e50078c15c401e30ca30670403961b1a0ac08071c16ac01c705a70071c12cc01c701d50071c2f9c01c7096304234037e0b5200df827b8037e0c4200df811c8037e11a200df84fa8037e156e0d4c806ec0dd401bb0d55006ec35fc01bb011703a04036e005e00db827e8036e13da0b6e806cc247401b3037b006cc367c01b30e73006cc0adc01b30de1035c4035e03e60ec08069c22b401a7064b0069c1c7c01a7090f0069c05e401a7066504dd4033e145200cf871f8033e066e0e148065c16b4019704ff0065c16a4019704f70065c18840197) (ReplayFast.packedGroup 0 0x107840a8041e0b22))))
def a15 : List (Nat × Nat) := [(5,0xaa81c408801c40c202000e804401c006), (9,0x61026810406002000e805002200e), (24,0x30812407003000c805002200e), (27,0xce057027812008f), (28,0x39f83e01980c806082f81740b8054827c13808e046018408203c01d80d806002f016806803200a), (43,0xd506082e815809f04d826008202f), (44,0x3541820bf05d029013e041), (48,0x1900a804c025c112084), (49,0x756381955025c0ae042019009e03e01d80c005e004), (62,0x2000fe07903a015c09e03e010007c03200e), (64,0x1f80f807203501980c806282f01700b2), (68,0xe283f81f80da06082ec16e09a), (79,0xc105d82dc160021), (86,0x2e803601820a004f025006e017), (89,0x174017409c04800f807603001780b404001a), (93,0x3601820a004c825011a08a), (95,0xe203741aa0c1050027413208a), (101,0x1c407f83041620a8050027413208c), (103,0x1c408003e418207d), (105,0x3589abc1fc08003f81c40dc05e028011407c03001780b405400e), (107,0xde06e83641a80cf05f028013e091), (108,0x8003fc1e20e106c834019c0cc06082c015c091), (109,0xff07c83c01820be0580280082030), (110,0x1dac38816007f83040e206102f0140040019), (111,0x1ac43880f00708304122040), (113,0x35887102f817803e81e40c2054), (114,0xe203c4182091), (120,0xd621c40be04782300e106001e408203e010007c032016), (121,0x5e010007903b01840aa038), (128,0xe203301500780380130050020), (129,0xd621c40be02000fa07003481980c2055), (131,0x38817906602a010007002c0130050020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111872b80446020e011182ca804460b32011182ce804460bfe011184328044601ca0111800a80446021a011181c6804461182011182cf804460b36011182cb804460b26011182e880446077a01118539804460b16011185a08044607f2011186f2804460b72011182d38044600aa0111858d80446068a011180ca8044606520111869c8044612a6011185e580446123a011181bb804461b1a0111823280446037a011180cd80446033201118310804461ac2011182d6804460b56011184b58044608a60111803480446119a011184a0804461252011181fd804461ad6011180d380446014e01118326804460ca2011183ee80446114e01118193804460ce2011181f980446065a011181da8044605e206b08034c066400d301950034c1d1400d307630034c1f0c0c750015858d80056068a0015848e8005606ee0015872b800561ca200158468800560b4e00158232800560332001580cb80056032a001580d080056002a0069802a801a617d2006983ec801a6020e006982ca801a60b32006982ce801a600d2011182d78044610b6011180af80446027606188034c16ac00d305ad0034c066400d300150034c065400d30b1b0034c0d1400d305a70034c119400d300550034c1f6400d300690088c065c02230e510088c395c022301070088c1654022305990088c1674022301110089c029c02270be90089c2474022703770089c06f4022701a10089c3584022701450089c35ac022706190089c057c022709a70089c216c0227092902d1404460bfe011185f48044617960111858d80446068a0111848e8044606ee011186b0804460b4e0111844a804461306011180b180446134e0111842d804461afe01118188804461252011182d180446028a011182e48044609660d068086c3584021b05ab0086c01940fdd010786b08041e0b56010782c88041e1116010783f78205a00d301950034c2c6c00d303450034c169c00d304650034c005400d300550034c1f6400d3091d0034c0ddc00d308d10034c06f400d301a10034c358400d305ad0034c16ac00d308490034c16bc00d3097f0034c051400d305a50034c186400d309290034c187400d305a30034c379400d301510436400561636001581a280056123a001581bb800561cae001587288005601ca00158468800560342001583f580056002a00698424801a60b5e006980a2801a60c32006980348041e0ba6010782cb8041e0b36010782cf8041e01be010784408041e021a010782af8041e029a010780a88041e1cba010784948168a00d301450034c245c00d305a70034c119400d301970034c065400d30d610034c16ac00d305a90034c163400d308170034c29cc00d304510034c23c400d301550034c162c00d3067b0034c1f9c00d3073b0034c1cd400d309c10034c01a4020f00930083c2234020f0b410083c388c020f044506d7400561016001582ca800560b32001582ce80056032e001580ca800561ac2001582d5800560b4e0015832580056109a001582cf800560b36001582cb800560ba6001582c680056102e001582288005602aa0015833d800560f66001584e080056186e001580348005614e60015800a8041e14ea010782c58041e1a96010785a08041e14f6010784bb818ea001b08190006c17fc001b08650006c0664001b01970006c0654001b0d610006c16ac001b05a70006c108c001b0bdd0006c0fbc001b040b0006c3794001b0ac90006c1144001b00650006c2f2c001b05b90006c30a4001b06470006c1ce4001b04a50326400060332000180cb80006032a00018460800060b76000182cc800060b2a00018211800061bca000182dc8000610320001867f800061ac2000182d5800060b4e000182ff80006001a0001819e800061b4a000180008041e11a2010787288041e1cae010782d78041e07de010784458041e0816010784488041e1592010782288041e1a860107839c8041e18520107825281932000308190000c003400030da50000c108c00030de50000c16e400030a870000c17fc00030a850000c0004020f0bcb002f400061cbe0001854280006103200018006800061b4a000180de80006032e00018460800060b76000182cc800060b2a000182c880006150e0001867f80006159a000182d68000609fe000182d48000609ee00018310800060fd6000186b0800060b56000184058000600020107808380446021e0111840b80446110e01118596804461b4e011186d4804461a9e011181b2804460b460111871c804460966011186d180446024606168087c114411e90107840c8041e1b4a010782d38041e08ca010780cb8041e032a010780c78041e0322010782118041e1bca010782dc8041e150e0107867f8041e0b520107827b8041e0c42010783f58041e1ac2010782d58041e0bfe0107843f8041e0c760107867b8041e08a60107847b8041e0e6a0107802e8041e0106010785968041e1452010781f78041e1c72010786e58041e0f9a010780a08041e094e064c8041c2d8401070cfd05b1400060b4e0001823280006032e000180ca800060326000180c7800060b520001827b800060c42000183f5800060b56000182158000600b6000180008020e177e008384c58020e102e008385968020e16c20083861582d8a00bf0199002fc065400bf05ab002fc169c00bf0c57002fc323c00bf0429002fc300400bf067d002fc006400bf0e91002fc128400bf006f0326400360332000d80cb800361182000d82dd800360b32000d82ca800360b22000d8211800361bca000d82dc80036150e000d86b0800360b56000d82d3800361032000d82ff80036020e000d8726800361abe000d8682800360682000d820580036150a000d8445800361796000d8041800360f9a000d833e800360c76000d842b800361206000d84e780036001a005f838f8017e00be010f822b8043e18aa010f825281932020f081b0083c166c020f05970083c164c020f08150083c0f3c020f05cf0083c1644020f01070087c0cdc021f0d490087c2b040b99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17833d8005e0b3a001780538005e0142001780528005e0bfe0017867f8005e1ad6001784328005e1256001784948005e062a001782d28005e0b92001785788005e1ab20017843c8005e1b3a0017808e8005e089a0017800b81d22022300150088c2c6c022303450088c2474022303770088c395c02230e510088c0394022303290088c06f4022301990088c065c022301950088c3584022305ab0088c169c02230bcb0088c0154022301070088c0434022305950088c34e4022303f90088c1664022309530088c37940223059d0088c16e4022305ff0088c2194022301110089c04f40227064d0089c292c0227006f0089c2504022706470089c24a4022704a90089c35ac07f5011180cb804461ca2) (ReplayFast.packedGroup 2 0x15858d80056068a0015848e8005606ee0015872b800561ca2001580728005611a2001580de80056032e001580e4800560322001586b0800560b5a001582d5800560b4e001581a680056002a001784608005e159a001782cf8005e0b36001782cb8005e0222001784058005e07be001782078005e0ba6001782ca8005e08a2001782c68005e0b32))))
def a16 : List (Nat × Nat) := [(0,0x1740388179078033018208003801840b004c), (6,0x7102f20f8078033015c0ac0380130060029), (10,0x388179060824409a029), (47,0xe806ed2aa07102f203e01800bc052011), (52,0xaa817903701a007c03001780a404c004), (65,0x5d008e030414203b0100060022005), (131,0x31a07102580ae056013405e029), (134,0x38812c02680bc05a029), (135,0x4b007603001680a402200b)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ae8089c16b4022705ab0089c02a40227019d0089c068402270dcd0089c12a40e49002d872b800b61ca2002d800b800b6102e002d82e9800b60b2e002d82cd800b60b3e002d8325800b61092002d81f0800b61bca002d8468800b607c6002d8007800b6123a002d81bb800b6037a002d80e4800b61ac2002d80168044e116e011380888044e0b4a011384948044e07ca0113825982a62022305ab0088c169c022301830681400b61cae002d8728800b6002e002d840b800b60ba6002d82cb800b60b36002d82cf800b60c96002d8424800b60fd6002d8072800b601be002d8440800b6001e002d8468800b607c6002d80a2800b6103a002d82e8800b61636002d81a2800b6123a002d81bb800b60652002d82d3800b608ca002d80de800b60336002d80ca800b60392002d86de800b61ac2002d82d5800b60fce002d802e800b6030a002d830a800b608c6002d804c800b60b4a002d8494800b607ca002d84b1800b61142002d863d800b6108e002d801683892012707eb0049c039401270e570049c3944012700170049c205c012705d30049c165c0127059b0049c167c012700df0049c22040127081d0049c1744012700150049c0f64012708d10049c0f8c0127000f0049c2c6c012703450049c2474012703770049c3634012705a70049c1194012701bd0049c0654012701c90049c36f401270d610049c16ac012705a90049c1f64012709d70049c1824012700930088c0cac022303e50088c290c022309290088c29d4022303e70088c1134022306830088c1a04108d005b82538016e09560724800bc003c002f0e57000bc202c002f0595000bc1664002f059d000bc2c6c002f0345000bc2344002f05a7000bc1194002f033d000bc065c002f0195000bc3584002f05ab000bc1144002f08f1000bc1f9c002f0017002dc16bc00b703c1002dc0e4400b70411002dc212400b70af3002dc216c00b7064b002dc270400b70739002dc1f6400b7082f002dc167c00b7043f002dc166c00b7088d002dc165c00b70b41002dc223c00b70a7302c54005e1636001781a28005e0b4e001780ca8005e001e001782288005e0fce001780cb8005e0b56001784788005e1cae001784058005e0b2a001782cc8005e0b3a0017848e8005e06ee001781948005e08ca0017819e8005e0326001786b08005e0b5a001782d48005e028a001786c08005e0e760017839a8005e00b6001780488005e01260017800b8044612520111818a804460222011382588044e0152011380538044e18fe0113839b8044e11760113845b8044e10b60113858b8044e1c12011382cf8044e0b4a011384628044e087a011382cd8044e0b2e011384478044e1c4a0113809581caa022305a90088c169c022304650088c2c6c022303450088c0654022304510088c003c022301450088c1cec022300930088c016c022307350088c3604022307e70088c065c022305ab0088c23c402230e570088c202c022305950088c16640223059d0088c00540223091d0088c0ddc022303290088c067402230dbd0088c35840223090d0088c044402270c7f0089c1cdc022705790089c22ec02270e090089c1124022705dd0089c12b4022707430089c30740bb1011180cb804460b5601118228804461636011181a280446033a0111848680446123a0111872b8044606ee01118007804460b4e011180ca804460fce0111823280446028a0111839d804460e6a0111800b80446062a01118494804460b52011180498044611e201118405804460b2a011182cc804460b3a011186c6804460652011180e4804461ac2011180888044e111a011384e08044e029e0113842d8044e162e0113872c8044e0ac605a48088c065c022305ab0088c114402230b1b0088c0d140223019d0088c24340223091d0088c395c022303770088c003c022305a70088c0654022307e70088c1194022301450088c1cec022307350088c005c022303150088c24a4022305a90088c024c0223005b0088c3604022300150088c3634022303290088c072402230d610088c2d640223092d0088c1a04022305630088c1a0c02230e590088c122c02230daf0088c053c0223076d0088c1114022304310088c2704022305dd03a14005e0b52001782d38005e0126001780a28005e08a2001784058005e0b2a001782cc8005e0b3a001782328005e1ac2001782d68005e0b56001785fa8005e13820017839c8005e087e001780538005e111a00178518824ba001f0e570007c202c001f05950007c1664001f059d0007c17fc001f08650007c2c6c001f03450007c2474001f03770007c3944001f00e50007c2344001f01bd0007c065c001f05ad0007c16ac001f05a70007c248c001f03df0007c103c001f04510007c003c002f0941000bc24a4002f092b000bc12cc002f08ef000bc2414002f064d000bc2534002f00a704aa4003e1cae000f80728003e1182000f82cf8003e0b36000f82cb8003e0ba6000f82c68003e16b6000f87288003e07be000f82288003e11a2000f82078003e1246000f85668003e1016000f82ca8003e0b32000f82ce8003e0bfe000f84328003e1636000f81a28003e123a000f81bb8003e1b1a000f80de8003e0b5a000f827f8003e0b52000f827b8003e0c42000f83f58003e0b56000f82d38003e001e001782068005e156e001784958005e0966001784828005e10e609648007c1144001f05ff0007c0ca4001f05a70007c1194001f01970007c0654001f01c90007c064c001f0d610007c16b4001f05ab0007c16a4001f00170007c0dc4001f00a90007c06b4001f00a70007c1ce4001f07370007c003c02230c5f0088c04ac022309c30088c1934022304970088c254c022307350088c02440223088d0088c10f40e55000f82288003e032e000f86b08003e0e6e000f81948003e14ee000f87128003e001e011186d580446128e0111853d804460c760111818f830fa002f01c9000bc36f4002f0d61000bc169c002f0af1000bc3564002f0879000bc3894002f04b5000bc11340bb1) (ReplayFast.packedGroup 3 0xe5b008cc232c02330ceb008cc1f1c0233012903724045e0666011782308045e0b5a011782d58045e01520117840e8045e0ba2011780de8045e0322011786b08045e0b52011780d98045e0e92011784cd8045e064a011785b38045e008a011785c28045e13a603b28012c2074004b05d10012c0ca4004b05a70012c0ebc004b0e250012c352c004b0025053d404560fd601158072804561cae0115872880456102e011582e9804560b2e011582cd804560b3e0115806f8045611020115858d80456068a0115848e8045606ee011586c680456037a011580d0804561ac2011582d6804560b5601158392804561cba011584948045607ca011584b1804560fc60115830b80456105601158091804561c3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3450012c2474004b03770012c3634004b05a70012c1194004b019b0012c0654004b01a10012c0724004b0dbd0012c00b4004b01130012c184c004b07e70012c0174004b01850012c22cc004b04630012c1b5c004b00990012c0f6c004b03210012c10e4004b01150012c0094022f0117008cc0f9402330755008cc24a402330157008cc0f9c0233) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5d30012c165c004b059b0012c167c004b00df0012c2204004b064b0012c0f84004b0de50012c003c004b08d10012c0f8c004b01450012c0054004b03d90012c2c6c004b) (ReplayFast.packedGroup 0 0x4b07eb0012c0394004b0e570012c3944004b00170012c205c004b))))))
def a17 : List (Nat × Nat) := [(7,0xe205e418209103800f805c029), (11,0xe205e418209101f00b805a029), (18,0xe205e418209103200f805c029), (45,0x5c010007103581a006002b), (73,0x1c40bc830412207a03280f805c029), (136,0xe205f810007f03c81c40d603e), (137,0x1c40bc82000f607103581a007c030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9000bc177c0ea500158542800560b1a001582c8800560b2a001582cc800560b3a001586e4800561afe001582cf800561092001582cd80056109a001582cb80056193a001582c9800560b1e0a708007c0654001f00870007c169c001f00550007c04ec001f06d70007c2f2c001f07e70007c114c001f015f0007c01a4001f01990007c1d14001f04910007c0034001f01a10007c0724001f09790007c311c001f00230007c35fc001f0a850007c2124001f058d0007c192c001f05910007c167c001f05950007c166c001f05990007c165c001f059d0007c164c001f084d0007c163c001f0a71064e40036037a000d80cc80036032a000d80d0800360392000d86b0800360b5a000d82d5800360b4e000d8468800361ca2000d848e800361636000d81bb80036068a000d800a80036001e000d85e58003600aa000d80068005e002e00258012800b6014e002d8016801760fce005d80af801760276005d84bc80176188e005d82318017608a6005d83a28017600d2005d836b80176069e005d8193801760f86005d85b4801760642005d851e801760622005d84948017616ae005d8540801760ad2005d845e8017612c6005d8450801760e96005d8091801760266005d809880176008a005d81f88017603da03b08022c123c008b05a70022c1194008b01850022c2624008b07c70022c35bc008b04470022c17940dc9002d82d5800b60b5a002d8012800b6014e002d80cc800b6001e002d800b800b617d2002d80ca800b61636002d81a2800b60b4e002d802a800b608ca002d83ec800b61ca2002d8006800b6102e002d82c8800b60b2a002d82cc800b60b3a002d800a800b6123a002d81bb800b61b1a002d8468800b6037a002d80d0800b609fe002d86b0800b6116e002d842d800b60b76002d82d7800b612fe002d80a2800b60b4a002d84b5800b60dae002d8188800b61252002d8231800b60642002d858b800b60b46002d82b4800b60e96002d82e3800b606ae002d8091800b616ca002d80f6800b60dfa002d827082e12004b01990012c003c004b00170012c2fa4004b01950012c2c6c004b03450012c169c004b00550012c1194004b07d90012c3944004b000d0012c205c004b05910012c1654004b05990012c1674004b0bcb0012c0054004b091d0012c0ddc004b0e570012c3634004b08d10012c0cf4004b01bd0012c0644004b08950012c1944004b07dd0012c260c004b0e5d0012c0c9c004b08b70012c216c004b03110012c24a4004b059f0012c16ec004b05c70012c16bc004b0b170012c168c004b059b0012c0b2c004b01450012c165c004b096b0012c1b5c004b05930012c2c64004b03210012c28f4004b01e90012c07b4004b0d930012c29d4004b0a770012c01141335001787288005e001a0017840b8005e0b22001782ca8005e0b32001782ce8005e0bfe001784328005e0b4e001780078005e00aa001785e58005e1636001781a28005e123a001781bb8005e1b1a001780728005e0652001782328005e0336001780cc8005e032a001780e48005e0c42001786de8005e0b56001784608005e1a72001781fc8005e077a001781c68005e0b3e001784a98005e1bca001782cd8005e0b72001782cb8005e0b26001782e88005e14e6001782c58005e16820017800b800960c9a0025861480096027a0025862380096030a00258229800960dae002584a08009601320025803480096065a0025821c8009602d20025831d8009607e600258036800960ca200258193800960ce2002581da8009605e206b0800bc0394002f000d000bc3944002f0329000bc34e4002f0817000bc1644002f0595000bc1664002f059d000bc17fc002f0865000bc003c002f0bcb000bc2c6c002f0345000bc2474002f0377000bc06f4002f0199000bc16ac002f05a7000bc292c002f006f000bc2504002f0647000bc24a4002f04a5000bc1f5407f5000d82d380036001e000d802a800361796000d800a800361636000d81a2800361cae000d87288003601ca000d84688003608ca000d80cc80036032e000d80ca800361ac2000d82d58003608a2000d84a88003600ca000d84a4800360f42000d86a18003610a2000d84ea800360e72000d824b800360642000d81928003602de000d84e180036094a000d84b780036064e000d80068005e05960a3c8007c2c6c001f03450007c395c001f00e50007c2344001f05a70007c1194001f01970007c0654001f0d610007c16b4001f05ab0007c16a4001f080b0007c1654001f05990007c1674001f05ff0007c003c002f0ab5000bc0304002f008d000bc023c002f00a3000bc0284002f00170012c1144004b073b0012c1ce4004b00250016c16bc005b040f0016c32dc005b08f10590400961cae00258405800960b2a002582cc800960b3a002582ff8009610ca0025807280096028a0025809e800961246002584a08009610e600258494824aa002f0e57000bc2074002f091d000bc0ddc002f0e51000bc0394002f08d1000bc0ca4002f05a7000bc1194002f03e3000bc0f7c002f05d1000bc0f9c002f0145000bc3894002f0311000bc24a4002f03dd000bc31ec07c9000f872b8003e103a000f800a8003e1636000f81a28003e123a000f81bb8003e1ca2000f86c68003e01ca000f84688003e0652000f82d38003e08ca000f80ca8003e0326000f80c78003e0fd6000f86de8003e1ac2000f82d68003e0b56000f82d48003e001e0017800b80096102e002581f18009607b2002582e8800960ba6002582cb800960b36002582cf8009601be0025844080096004a002d83ec800b613ae002d8417800b60126002d8048800b60642002d8054800b6005a005d81d7801761c4a005d86a5801761c3a005d853d8017606a6005d84ad80176163e08468016c0cac005b07eb0016c0394005b0e570016c3944005b08170016c174c005b05970016c166c005b059f0016c037c005b08810016c2074005b05d10016c16a4005b044d0016c112c005b039b0016c2f0c005b0a770016c01141149) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15f0003c1d14000f07c30003c16ac000f05ad0003c260c000f00a50003c029c000f033f0003c1b5c000f07e70003c114c000f00690003c1d8c000f04610003c0ce4000f04910003c0da4000f03430003c0034000f033d0003c0684000f01910003c13fc000f05a90003c13dc000f06210003c3584000f000f0003c0ddc000f0a290003c353c000f03370003c1bbc000f00170003c1c9c000f03650003c1a6c000f03250003c1c4c000f0007000ac3724002b00150011c167c0047001b0011c00140047059b0011c2a0c004705970011c164c0b1d000786b08001e010e000782d38001e032a000783f38001e08c2000782d58001e0b5a000780cc8001e1796000784c18001e014a000780c88001e001e000781bb8001e14520007819b8001e067a000781a18001e06d2000780068001e0c420007827f8001e0b520007827b8001e1a9e000783778001e06720007819f8001e0276000780af8001e0342000782298001e00aa000783a28001e0ec6000780348001e0dae000780538001e0f860007800b8001e0e4e000781b28001e0d36000781928001e0e26000782488001e08ca000780cd8001e0392000780e78001e0312000784648001e0ac2000783e38001e088e0007801f8001e09060007807d8001e0bc2000782ef8001e0f46000783a98001e000e06e4800bc1244002f000d000bc169c002f0465000bc066c002f01c9000bc008c002f0015000bc0624002f08c9000bc1584002f0447000bc00fc002f) (ReplayFast.packedGroup 0 0x3c0654000f013b0003c021c000f01990003c2f2c000f05a70003c0154000f))))
def a18 : List (Nat × Nat) := [(3,0xe205e4182078038819c05e029), (6,0x1c40bc8304122029), (34,0x38817904001e40e806e034019c0bc05a02c015009c04801f00a404c006)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a90001c13dc000706210001c1fac000705ab0001c25fc000701450001c3604000706d70001c000c001f03770007c0764001f01d30007c28a4001f0d4f0007c0cdc001f06ef0007c003c00470c1b0011c008c005b05990016c1654005b05910016c363c005b058d0016c1e54005b0a730016c240c005b087f0016c006c005b058b0016c28bc16810023845b8008e0b5a002382d48008e0b3a002382e38008e10b60023858b8008e0b4a002382d18008e05de002385a48008e1596002386ed829aa001f00030007c0ddc001f0a290007c0764001f01990007c2fa4001f01950007c021c001f05a70007c0154001f04650007c1f64001f00070007c22dc001f059f0007c166c001f05970007c164c001f058f0007c3604001f0a710007c0514001f06d70007c0034001f05ad0007c13fc001f05a90007c13dc001f06210007c1fac001f000f0011c162c00470a6f0011c08bc004705670011c170c00470005030d4003e0006000f81bb8003e1452000f819b8003e03a6000f80ec8003e032a000f82d38003e010e000f80a28003e12d6000f82308003e00aa000f836b8003e08ca000f86c08003e000e000f80cc8003e17d2000f83ec8003e1796000f80068003e0322000f86b08003e0b56000f84448003e1206000f843f8003e000a000f85a08003e0f46000f823b8003e0892000f823d8003e08fa000f83e88003e0e22000f82f381832000701950001c021c000705a70001c0154000701450001c1b5c000703210001c25ac000704530001c119400070d810001c16b4000705ab0001c25fc000700070001c066400070be90001c1f6400070bcb0001c00340007033d0001c0684000705a90001c000c001f09710007c240c001f0c010007c21fc001f00050007c003c004700230016c2d04005b047d0016c24cc005b0e090016c1694005b059d0016c1664005b08090016c1654005b05910016c1634005b0a690016c2d84005b0a770016c0824005b07070016c30241a8d0023845b8008e0b3e002382cd8008e0b2e002382c98008e0b1e002385388008e0c42002382d68008e0b52002382c58008e0b86002385398008e14de002382c68008e1c6a002381178008e1786002384e98008e0b220023826f8008e0b2a002387218008e0b32002382ce8008e0b8e002382b482c5a001f01950007c021c001f05a70007c0154001f01450007c1b5c001f00030007c0014001f0bcb0007c0664001f05ab0007c240c001f087f0007c3004001f03210007c25ac001f04530007c1184001f04650007c3604001f05ad0007c25fc001f0be90007c1f64001f00070007c22dc001f019b0007c064c001f001b0007c306c001f0c410007c1944001f00a70007c0294001f00230007c23ec001f0b410007c11d4001f04790007c162c001f0a790007c29cc001f058d0007c1644001f05950007c1694001f05990007c003c0b8d002382238008e08f60023823e8008e145e002383958008e0bd20023802081d42001f019b0007c3104001f08b70007c167c001f059b0007c165c001f05930007c163c001f0a710007c064c001f01910007c36f4001f0d610007c16ac001f05a70007c162c001f05c30007c29cc001f058d0007c1644001f05950007c1664001f059d0007c216c001f0e090007c11f4001f04af0007c178c001f00990007c0cb4001f07930007c1714001f00430007c1f44001f07110007c23fc001f05bb0007c181c001f0e530007c31ec0b45000380ca8000e010e000382d38000e00aa000380a28000e0dae000381908000e12d6000382298000e0332000385f48000e08ca000383ec8000e000e0003845b8000e0b3e000382cd8000e0b2e000382c98000e0b1e000386c08000e14e2000382d68000e0b56000384bf8000e1796000380068000e0326000385428000e1112000382c68000e0b22000382ca8000e0b32000382ce8000e10b6000382d28000e001e000380b28000e0b8e000380118000e002e000382168000e0006002d821b800b60872002d864e800b60b86002d8328800b6014a002d8012800b6127a002d84f9800b60e56002d819b800b60082002d84fa823f2004b06210012c16b4004b05a90012c0bc4004b022f0012c274c16e9002380068008e150a002382c68008e0b22002382ca8008e0b32002380cc8008e17d2002380ca8008e010e002382d38008e00aa002382328008e0fb2002380038008e116e002385e58008e028a002386c08008e12d6002382298008e001e002380b28008e0b8e002382d68008e0b56002384bf8008e0b3a0023842d8008e0b4a002384448008e0b16002382cf8008e0b36002382cb8008e0b26002384a88008e0ba2002382c78008e14e2002380ce8008e031e002380c88008e1ac2002382d48008e085e002380368008e193a002383288008e064e002383388008e0882002385378008e0af2002386c48008e1782002387068008e0962002382e18008e162e002382e28008e157e0c90800bc2a14002f058d000bc1644002f0595000bc1664002f059d000bc22dc002f059f000bc166c002f0597000bc164c002f058f000bc29c4002f063b000bc3824002f047d064e4003e150a000f82c68003e0b22000f82ca8003e0b32000f82ce8003e116e000f82cf8003e0b36000f82cb8003e0b26000f82c78003e14e2000f80cc8003e032a000f83a28003e0ec6000f80348003e0f86000f864e8003e08fa0e088003c021c000f05a70003c0154000f0bcb0003c0034000f04650003c066c000f01990003c0654000f01a10003c36f4000f04910003c1f9c000f015f0003c04ec000f04530003c1d14000f07630003c01a4000f06d70003c1f0c000f00070007c0614001f00990007c1f1c001f04470007c1214001f05e10007c003c002f0c9d000bc29c4002f058f000bc164c002f0597000bc166c002f059f000bc0054002f0979000bc03dc002f00e903724005603b2001586db82202001f01950007c04ec001f00870007c0664001f00550007c057c001f07450007c1f0c001f09710007c2e8c0dc9) (ReplayFast.packedGroup 4 0xf80018003e000e000f80cc8003e17d2000f80ca8003e010e000f82d38003e00aa000f82328003e0fb2000f85e58003e0686000f80068003e067a000f80c98003e031e000f82d68003e0b56000f80168003e001e003d801e800fe1afe003f842d800fe0b3a003f82cc800fe0b2a003f82c8800fe0b1a003f8542800fe1cbe003f8481800fe0036003f863a800fe1792003f8328800fe014a0e4e801ec021c007b0199001ec0724007b01cf001ec058c007b012b0640400b60006002d80ca800b6010e002d82d3800b600aa002d8232800b60fb2002d80cc800b617d2002d8003800b61456002d86dd800b606d2002d85e5800b60686002d8006800b6067a002d80e4800b60b52002d827b800b60c42002d83f5800b61236002d8377800b60046002d8514800b613ea002d855b800b606ee002d818c800b617c6002d82d8800b602c6002d8640800b6113a002d801e81d12004701950011c063c004706210011c1fac004703370011c363c004705950011c16640047059d0011c216c004705af0011c384c00470e2105e64003e0b4e000f860d8003e17d2000f80438003e1796000f847e8003e0c36000f83eb8003e0036000f858a8003e1162000f80b5825b2000700070001c066400070be90001c0654000700870001c169c000700550001c1194000707d90001c0da400070bcb0001c0d0c0007000d0001c0cf4000701930001c063c000705ad0001c13fc0007))
def a19 : List (Nat × Nat) := [(1,0x7102f20c103c81c405e029), (3,0x7102f20c1038819c05e029), (7,0x7102f20c103880bc05201f), (10,0x6b10e202040f2071), (11,0x9003501980c8022008002800c004), (17,0x7102f20e106082b414207803501980c8030), (18,0x7101fe0cf060827c132088)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1853b800061796000180cc800060b4e0001802a800060b560001848180006032a000186e3800060006000181a18000608ca0001819e80006037a000180cd80006031a000180c8800060fd6000186b0800060b5a000183288000615f2000183a280006067e000180528000600de00018539800060b16000180038000614f6000185b0800060f4a0001871b8000615820001856e8000606ee0001853a80006184a000180118000616820001831d8000610fe000186b28000613260001844f800061802000186b980006064a0001819c80006133600018250800060e22000185158000602660001849580006180600008011c36f4004705a70011c111c0047047d0011c3644004706110011c3794004705b9032640086032a002182d38008600aa002186e3800861796002180cc8008603260021800d800861b06002183288008614e6002182c580062003b0bcb000ec0664003b05a7000ec0154003b05ab000ec240c003b0195000ec371c003b0003000ec0d0c003b000d000ec0074004303370010c28a400430ac10010c0ddc004300210011c0cd400470c0f0011c2dc400470d710011c362c004707450011c2f940047063b0011c209c004704a1060040086001a0021819e8008606860021800e80086066e0021856e800861582002185e5800860332002182d38008600aa002182d5800861206002180ca800861b8e002180018008614ee002180118008614f600218010800b61c6a002d831d800b610ae002d84cb800b617ca002d8600800b60e8a002d8037800b6094208268011c29dc004703370011c2b04004705a70011c0cbc0047004d0011c293400470dc30011c383400470e0f0011c109c00470c110212400761796001d80cc800760b4e001d802a800760b56001d848180076032a001d86e3800760006001d823280076031e001d800e8008e00360023842b8008e0042002381978008e000a002386308008e10d60b768010c29dc00430a7b0010c2d8400430e350010c2b0417b1001d85e5800760332001d82d38007600aa001d82d5800761206001d80ca800761b8e001d8001800760326001d83288007615f2001d83a28007600de001d8539800760b16001d80038007614f6001d800c8007614ee001d85b080076001e001d871a800761582001d8250800760fd2001d85ec8315a00330bcb000cc28bc00330b4104f94003e14f6000f853b8003e16c2000f871a8003e1582000f85f28209a000f01950003c371c000f018f0003c2dac18c1000382d38000e00aa000385e58000e0686000382328000e0332000380ca8000e031a000382d58000e06d2000380438000e0fb2000385f48000e000e000380018003e001e00198016800660032001d801e80076003a002184588008613aa002180b280086004200238011800fe0dae003f80b881c72007b000d001ec0cf4007b0a85001ec186c007b0021001ec246c007b03410377400760032001d801680076001e001d800180076000e001d80cc8007617d2001d80ca80076010e001d82d38007600aa001d8232800760fb2001d80cb80076031e001d86e380076130a001d800e800f610ae003d8010800f614ee003d8711800f60046003d8435800f614e6003d82c5800f61682003d86c8800f610c6003d8426800f60b92003d853d800f617b608128011c29dc004706210011c16a4004703210011c001400470b610011c29ec00470e350011c2f0c004709d30011c187c004704df071640086116e002182cf800860b36002182cb800860b26002182c6800860ba2002182c8800860b2a002182cc800860b3a0021842d80086162e0021871c8008600460a28800cc001c00330199000cc2fa400330195000cc021c003305a7000cc015400330465000cc1f6400330bcb000cc0034003300190010c24cc0043085b0010c1674004305990010c1654004305910010c163400430a850010c00f400430b410010c162c00430a730010c2be4004300210435400f61796003d80cc800f60b4e003d802a800f6010e003d82d5800f6001a003d80ca800f608ca003d83ec800f6000e003d85f4800f60032003d842d800f60b3a003d82cc800f60b2a003d82c8800f60b1a003d8542800f61206003d86e3800f6001e003d853b800f6067a003d81a1800f6066e003d856e800f6031a003d831d800f610fe003d842b800f61802003d8458800f602e2003d80b2800f61432003d8409800f61c1a0a74800cc0cdc00330a29000cc0ddc0033002d000cc000c00330007000cc066400330be9000cc065400330087000cc169c00330055000cc1194003307d9000cc2f2c0033000d000cc0724003305af000cc35fc00330319000cc058c0033061b000cc1d1400330763000cc182c00330605000cc371c00330021000cc0064007b0abf001ec1b5c007b05fd001ec17241b21002d8001800b6000e002d80cc800b617d2002d80ca800b6010e002d82d3800b600aa002d8232800b60fb2002d85e5800b6001a002d80de800b60342002d80e4800b60b5a002d82d5800b6005a003d82d7800f61afe003d80e7800f602c6003d8640800f60aca003d86a1800f60c16003d8302800f6014e003d855f800f60bd6003d83a6800f606da003d801e800fe066e003f872f800fe1452003f82c6800fe0c4a003f82c8800fe17d6003f82ca800fe10f2003f82ce81662007b0e3f001ec2f34007b089d001ec2b54007b0361001ec1c94007b061903aa400b6001e002d8003800b60332002d85f4800b6032a002d8043800b60b4e002d802a800b608ca002d83ec800b61796002d8006800b60c42002d82d5800b60b52002d8499800b610b6002d82ce800b60b32002d82ca800b60b22002d82c6800b6150a002d853b800b61cbe002d86e3800b61206002d8016800f610ae003d800e800f61682003d8409800f60b16003d8539800f610d6003d8190800f6000a003d85b0800f614f6003d85e1800f613a6003d826f838b2005b00870016c0664005b018d0016c2be4005b05830016c29cc005b087f0016c162c1681) (ReplayFast.packedGroup 3 0x780008001e10ae000780068001e003a0007872f8001e0042000782d58001e1206000780018001e08ca000780ce8001e0336000786b08001e000e003d85a0800f616c2003d8224800f61582003d82bc800f6095200228016c0654005b05a70016c0154005b0dc70016c0004005b08570016c0034005b001d0016c397c005b00210016c29dc005b0bcb0016c0664005b05ab0016c240c005b00030016c1194005b019b0016c1fac005b0dbd0016c16b4005b044f0016c01e4005b0a730016c162c005b00070016c2d04005b0a7b0016c2d84005b04470016c11f4005b0d910016c1e94005b0ac10016c0264005b0de50016c3404005b05b90016c35141c710001800680006003a0001872f800060042))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0000c169c000304650000c0654000305a90000c007400030e5f0000c008400030a770000c0004000f03270003c001c005b058b0016c29cc005b086b0016c35e4005b03210016c0014005b0a7b0016c2d84005b0bef0016c1c1c005b0ac10016c351c0785000780cc8001e1796000782d38001e005a000783238001e032a0007802a8001e1b8e) (ReplayFast.packedGroup 0 0xc000c0003))))
def a20 : List (Nat × Nat) := [(0,0x5d00e205e418206401800bc052011), (1,0x38817906081c405e029), (7,0xba01c406081c00d4066032018003c018), (12,0x57e0e2047805e02b010007c01c004), (17,0x38813607801c00de06a03200f8070013)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182d580106132a004186308010618ea0041804a801060d020b1c8002c0004000b058d0002c1644000b05950002c1664000b059d0002c17fc000b00030002c0074000b003d0002c21a4000b067f0002c192c000b059f0002c166c000b05970002c164c000b058f0002c29c4000b084b0002c001c000b058b0002c2194000b05a70002c0154000b0bcb0002c0664000b018f0002c0644000b05ab0002c16a4000b0de30002c010c000b05a50002c0014008306510020c1f74008303270020c006c008305c70020c29bc00830bc10020c383400830d890020c1724008305c50020c170c00830bed04ca400160002000582c6800160b22000582ca800160b32000582ce8001600060005800e80016007a0005833f800161096000582ff8001610ca000586f1800160086000586bf800160b4a000580208001610d200058325800160b3e000582cd800160b2e000582c9800160b1e000585388001617960005802f80016000e000582d38001600aa00058232800160336000580ca800160322000582d68001609fe000586de800161ac2000582d580016067e000580528001600de000583268001606be000580c28001618520005809e8001601320005819c8001608c20005836b80016065a0005819080016000a004d82e1801360f26004d82e2801360092004d82e4801360eca004d802780136150e004d8389801361bd2004d819281a6a0093023704fa4010e0082004380018010e0002004382c68010e0b22004382ca8010e0b32004382ce8010e003a0043801e8010e0cfe004383258010e0b3e004382cd8010e0b2e004382c98010e0b1e004382ff8010e17960043802f8010e10d2004380038010e0b16004382d38010e00aa004380cc8010e0392004382d58010e1496004384668010e0c9a004382b28010e0e8a004386238010e18d20043800d8010e06ee004380978010e14de004385148010e04660bd88020c00040083058d0020c1644008305950020c16640083059d0020c17fc008300030020c00740083003d0020c21a40083067f0020c192c0083059f0020c166c008305970020c164c0083058f0020c29c40083084b0020c001c0083058b0020c2194008305a70020c015400830bcb0020c1194008301bd0020c0664008301950020c064c00830dbd0020c3584008305ad0020c16ac008305a90020c1154008309530020c1f6c00830aef0020c125c008304990020c0c84008300050020c1764008305c30020c0cac00830bc30020c29bc0083001b0020c1944008300a50020c010400870de30021c2f7400870d7f0021c2494008705c90021c0124106d00418432801060b520041827b801060b56004184a7801060f820041844c80106005a004181bb801060626004185f18010612ca0da0800ec0074008300010020c000c008305a70020c0154008303430020c00340083033d0020c065400830add0020c1744008303370020c164c008305970020c166c0083059f0020c192c008308c10020c2124008300410021c254c00870cdf0021c22741afd0041800e80106103e00418000801060ba2004182c9801060b2e004182cd801060b3e004184558010614e200418325801061092004180018010611820041852480106001a0041819e8010606860041856e80106066e00418003801060b16004185e5801060332004182d38010600aa004182d5801061206004180ca801061b8e0041823280106037a004180c7801060082004383238010e0ca2004384ef8010e0036004386bf8010e19c2004385378010e0966004384938010e045e004384408010e0b86004380ea8010e12c6004380028010e18c200438469818f20083001d0020c207c008300010020c1744008305930020c165c0083059b0020c167c008308ab0020c29c4008300030020c230400830a490020c00340083033d0020c0d0c00830add0020c0cdc008300070020c162c00830bcb0020c0664008305a70020c0154008305ab0020c240c008301950020c371c0083018f0020c064400830d610020c16b4008300a50020c0104008707450021c006c00870a6f0021c249c0087022f0021c08b4008708810021c170c008705c50021c30c400870bed0021c18f418c10041800e801060002004182e8801060b26004182cb801060b36004182cf801060b560041803780106116e004182d680106014a0041840f80106115600418538801060c96004184248010600060041846080106001a0041819e8010606860041856e80106066e00418003801060b4e0041802a8010608ca004180ca801060322004184ef801060942004184e1801060b4a00418670801060dae0041823080106000a004182e18010610760041811b801060b8a0041861a82202007f0bcb001fc0664007f05a7001fc0154007f05ab001fc240c007f0195001fc371c007f063b001fc215c007f0997001fc323c007f0c01001fc1d14007f006f001fc1284116d0007800e8001e0002000782c68001e0b22000782ca8001e0b32000782ce8001e1796000780cc8001e0b4e0007802a8001e0b56000784818001e032a000786e38001e000600078003800fe007e0041801e801060ba2004182c9801060b2e004182cd801060b3e0041832580106115200418456801061682004185e880106132e0041825580082007f05ff001fc2f2c007f067f001fc017c007f084d05a0400f6196e003d8016800f6159a003d82dc800f610960de48016c2b04005b033706064008611520021845b80086168200218250800860fd2063a800ec169c003b0055000ec2f2c003b0199000ec065c003b0195000ec16ac003b098504ea4001e0b4e0007802a8001e1796000782328001e0332000780ca8001e1b7a000786b08001e0b560007822a8001e191e000783ed8001e16820007824c8001e088a05d88000c169c000300550000c2f2c000304650000c0664000301950000c36f400030d610000c16ac000300010003c1234000f04550003c323c000f07db0003c29cc000f04990003c162c000f05d90003c11141681) (ReplayFast.packedGroup 4 0x16066a00058325800160b3e000582cd800160b2e000582c9800160b1e0005800680016000200058542800160b1a000582c8800160b2a000582cc800160b3a00058426800160006000582d38001600aa000585e58001608ca000580cc80016032a000580c9800160322000586b0800160b560005854f80016127e000584ae8001600660005856b800160e52000586c380016117e0005821d80016003e000583388001610060005864e8001611f200058538800161ae6000582278001609220005824a800160c16000586bc800161afa000586bd800160e8e000580b6817ea000300030000c2f2c000301930000c0644000305a90000c13dc000307eb0000c16ac000300010002c1634000b05910002c1654000b05990002c1674000b05ff0002c001c000b058b0002c0074000b003d0002c19fc000b08690002c192c000b059f0002c166c000b05970002c164c000b058f0002c29c4000b0005000dc2b040037094f000dc0cdc0037023b000dc172400370041000dc170c00370cf9000dc08bc00370a6f000dc006c008708ff0021c18cc12b900418000801060b1a004182c8801060b2a004182cc801060b3a004182ff8010600060041800e80106007a0041833f80106000a00418560801060b520041827b80106129e0041811d801060b92004181bb80106066e0041812e801060f82004182d38010600aa004185e580106032a004180e480106031e))
def a21 : List (Nat × Nat) := [(0,0x7102f20c101800bc052011), (2,0x38107102f20c104e018406002f014808003e018), (16,0x1ac4afc12803781a80c80300148044014004), (22,0x76b0e203c41820ad), (30,0xe826af0e2030415a070), (31,0x358955038817901800bc052011), (36,0x1c407f8384182099)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1d82ce800760bfe001d8432800760006001d82d38007600aa001d80cc80076032a001d80e4800760b56001d84a980076003a00338495800ce061a003384a0800ce14960033862381932003f0003000fc0034003f0001000fc2a14003f058d000fc1644003f0595000fc1664003f059d000fc212c003f0de5000fc08bc003f0ac1000fc16e4003f05ff000fc2194003f0de3000fc16b4003f07eb000fc1e94003f0377000fc0d6c003f05a7000fc0154003f0199000fc0654003f01c9000fc001c003f0953000fc0074003f092b000fc0c34003f0941000fc21e4003f08cd06404007606de001d82d6800760fd6001d83d28007606ee001d8117800761582001d8000800760006001d82d38007600aa001d85e580076001a001d80de800760332001d86b0800760b56001d82d48007606e6001d83ff8007615c2001d8053800760ca2001d83ee80076064e001d86c480e22000f03770003c0034000f00010003c2a14000f058d0003c1644000f05950003c1664000f059d0003c169c000f00550003c2f2c000f04650003c06f4000f01950003c0724000f0d610003c16ac000f0d7f0003c1894000f0c830003c0694000f086103ed40016001a00058000800160c96000582cf800160b36000582cb800160b26000582c780016127600058542800160b1a000582c8800160b2a000582cc800160b3a00058425800161bca000582ff8001610ca00058001800160b4e0005802a800161796000581a18001608ca0005819e80016037a000580ca800160392000582d68001609fe000586b0800160b560005819a80016000a0007819b8001e1c96000785148001e15820007856e8001e06ee000786f18001e0b72000786ae8001e0b4600078003800760036001d86bf800761906001d80d28007610c207da800dc06f40037019b000dc16ac00370c41000dc12cc0037096304014001e066e000785148001e06ee000780068001e0002000785428001e0b1a000782c88001e0b2a000782cc8001e0b3a000782ff8001e0b4e0007802a8001e1796000782328001e037a000780cd8001e0332000780ca8001e1b7a000786b08001e0b5a000782d58001e1142000785f58001e014e000780d38001e1afe000783238001e0ca2000784a98001e00760007830881932000b000d0002c0004000b064b0002c167c000b059b0002c165c000b05930002c163c000b093b0002c2a14000b058d0002c1644000b05950002c1664000b059d0002c212c000b0de50002c17fc000b08650002c000c000b05a70002c0154000b03430002c1194000b033d0002c06f4000b019b0002c064c000b05ad0002c13fc000b05ab0002c0014000f02350003c20cc000f04dd0003c2b6c000f0ac10003c2b74000f03770003c378c000f05b90003c3574000f085f0003c38e4000f05a30003c2f34000f0c410003c12cc000f00cb0003c258c000f02510003c02ec000f01ef0003c200c000f08830003c351c000f05bb0003c0494000f03870003c042c1ca9) (ReplayFast.packedGroup 4 0x7e037a001f80cc8007e0b56001f82d38007e00de001f83ea8007e094a0646800ec169c003b0055000ec0654003b0953000ec000c003b0005000ec2b34003b0ac1000ec0004003b0bcb000ec0034003b0199000ec0724003b05ab000ec292c003b01cb000ec311c003b0abf000ec12c4003b037f000ec3564003b022f01c040016001a0005800080016150a000582c6800160b22000582ca800160b32000582ce800160bfe00058432800160006000582d38001600aa000585e58001608ca000580cd80016032a000580e4800160fd6000586de800160b5a00058325800161096000582cf800161bca000582cd800160b2e000582c9800160b1e0005849d80016000a001d849e800761c6e001d8117800760f4a001d849f800761582001d81bb800761bc6001d82dc80076003a001f808d8007e023e001f80918007e1006001f80038007e1256001f80c38007e12a6001f81868007e0132001f84a08007e0906001f84668233a003b0003000ec0034003b0001000ec2a14003b058d000ec1644003b0595000ec1664003b059d000ec212c003b0de5000ec08bc003b0ac1000ec16e4003b05ff000ec2194003b0de3000ec16b4003b07eb000ec1e94003b035b000ec06f4003b05ab000ec007c003b001d0019c35fc00670beb0312400760b5a001d83f5800760f4a001d81bb80076045e001d856080076001a001d800080076150a001d82c6800760b22001d82ca800760b32))
def a22 : List (Nat × Nat) := [(2,0x7020e205e418206101800bc052018), (3,0x3b59d0038817908083040f006102a00c005e029), (13,0x3811abc38817904001f40f206102a00e004c01f), (14,0x38817906081fc0f206101800bc052018), (15,0x38817904001f40f206b01f00c005e029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1910 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1910 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1910 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1910 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1910 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1910 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1910 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1910 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1910 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1910 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1910 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1910 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1910 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1910 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1910 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1910 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1910 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1910 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1910 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1910 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1910 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1910 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1910 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1910 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1910 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1910 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1910 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1910 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1910 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1910 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1910 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1910 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1910 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1910 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1910 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1910 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1910 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1910 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1910 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1910 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1910 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1910 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1910 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1910 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1910 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1910 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1910 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1910 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1910 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1910 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1910 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1910 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1910 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1910 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1910 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1910 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1910 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1910 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1910 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1910 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1910 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1910 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1910 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1910 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1910 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1910 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1910 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1910 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1910 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1910 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1910 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1910 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1910 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1910 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1910 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1910 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1910 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1910 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1910 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1910 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1910 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1910 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1910 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1910 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1910 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1910 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1910 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1910 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1910 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1910 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1910 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1910 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1910 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1910 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1910 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1910 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1910 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1910 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1910 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1910 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1910 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1910 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1910 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1910 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1910 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1910 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1910 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1910 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1910 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1910 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1910 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1910 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1910 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1910 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1910 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1910 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1910 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1910 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1910 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1910 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1910 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1910 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1910 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1910 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1910 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1910 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1910 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1910 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1910 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1910 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1910 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1910 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1910 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1910 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1910 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1910 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1910 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1910 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1910 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1910 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1910 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1910 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1910 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1910 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1910 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1910 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1910 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1910 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1910 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1910 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1910 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 9, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1910 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9673) : outRef i%2≠0 → outRef i/2<1910 ∧ newAt (outRef i/2)=i := by
  by_cases he0_76 : i<4864
  · by_cases he0_38 : i<2432
    · by_cases he0_19 : i<1216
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
        · by_cases he9_14 : i<896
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
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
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
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
          · by_cases he19_21 : i<1344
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
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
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
        · by_cases he28_33 : i<2112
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
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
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
              · by_cases he45_46 : i<2944
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
        · by_cases he47_52 : i<3328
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
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
      · by_cases he57_66 : i<4224
        · by_cases he57_61 : i<3904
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
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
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
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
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
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
  · by_cases he76_114 : i<7296
    · by_cases he76_95 : i<6080
      · by_cases he76_85 : i<5440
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
        · by_cases he85_90 : i<5760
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
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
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
      · by_cases he95_104 : i<6656
        · by_cases he95_99 : i<6336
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
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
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
        · by_cases he104_109 : i<6976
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
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
    · by_cases he114_133 : i<8512
      · by_cases he114_123 : i<7872
        · by_cases he114_118 : i<7552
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
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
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
        · by_cases he123_128 : i<8192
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
      · by_cases he133_142 : i<9088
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
        · by_cases he142_147 : i<9408
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9673 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9673 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9673 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9673 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9673 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9673 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9673 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9673 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9673 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9673 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9673 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9673 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9673 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9673 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9673 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9673 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9673 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9673 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9673 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9673 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9673 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9673 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9673 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9673 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9673 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9673 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9673 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9673 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9673 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 54, newAt (1856+i.val)<9673 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1910) : newAt i<9673 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
      · by_cases he18_20 : i<1280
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
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
