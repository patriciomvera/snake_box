import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1dcd1511d7a7f114e053714ea83ba06a7f010443580d5c35647683550d528059fbc2c80741070073d06e073906d1ae86f01a207101b7a7ee37789742ede8039fb44072ee43439fb096a25dc96c07042a5145c19e0c6431810283ff0fe43f80c4430b0c283090af42b60ac42b0063018b else (if page < 2 then 0x1f107c21ee87bd64ce7f7105d874105987161c186d0d8c35fa10186b0b41868619c1d86245890a04987304fd86c61aa86aa18e859a13a83fa0ae81ea02a7f438ed70450715aa5ac0dcb374951637213403700dca4d18dd14d355155908b852e54b872f1283d9fc954124d104f2615510 else 0xa2f28b3a1e686f597566a6ae966959b9b83a2ee878a19e7fa9fad551556da976daa8b1a23a877a19a853a10e822a03a7f94dfd3814e0da0b681529e4a752ad4aad2aa46751ab46711a66d8a876a14a80d9fe1a306a819f633ccce76504cf12d68b46638cb552d507bc1eed8dc1efc7be)) else (if page < 5 then (if page < 4 then 0x84524e98482433928603780edfa991fdf2591edf2391e1f2291ddea08f963e0889e0918b0a1f58c560ba88462a68c4e1bb80aa28286d202786ca2808a05f0f7c3a27989e1f0b85e61ba77d9df577ce1ad86b1df27a4e031808dee87b8ddca771ddc66c85b1c6f0db246f19bf1a2f687a else 0x9d92759897225a852214d9c2a015664599966599936895a136889a156891a239aaa6db9b6a6a77cbe6a17855e14621188b62298888d397935ea183a61198368e11848610e5398e058448e0984c60e5845611d8498cca3238caa32d93d160b8a2648253854f953ad4e484ca44683f24ad) else (if page < 6 then 0x6f7dbdb6f1dba06e35b846de5b6b6d41ae36b29abe6aada79690994c5ced6c656ed48451a138d4abd1ef46b508a40a8f46381ccf42f2cb5f26389081f4054e10703640b601dd052a66f99c267499d667799ca67699e267a987e7c097ca5fe961a72c941e506936245b918a3909d5e343 else 0x43990e143550c642f909f3ebcfa63e68f8f3da4d5e3198c4e3108c203068c0a3010a5a293ca4528d0a2e2898a1f2860a12282ca0427f09f421f486f21b886c21a485d2168859215884d20d081e18d4630188061f182860417dc5f117a45da175059916497b19a0185e7041c096fddbf3))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x65a9965656d95964898b962e18b762d58b462b98ac62ad8a862955e657755d257455d0573d5cb53394bd52f14bb52e14b352b14ab523d48b4c353014c012ff4bf52f94bd52f44bcd2ec4ba92e74b992bf492d24548d9225487521a48111fe47f111b443910c4429109442110043d90f4 else 0x47b10886d9d0866d91b61409187f61f987d6d95b456d04bc86ad9ab2263587a61dc0de338929533516b7338129458a128f589d1892c855b02ce91884605511241902923ed6c524055ba40895a823fd021520147d4054f8b3d8c11c23bc3470c8030806981a0062810503ea8fea3ee8f7) else (if page < 10 then 0x9e3e28e9d961c987161c8871e1879a6e69a9a6674c9ce6735746661e8b8a4b5974e5bf890244f95ae16c8f126218f025c296ee556860a3be955254f8eddd7585e1f287c4df107be9ef77badee67b81e0f77e9df77781ddb7739dc97711d777561d3c74bddd274c1d226f5d1ee47b5b81 else 0x974162595a150b7035c04a3d68f4a3b28eba3aa8e8a39e8e6a3968e4a38e8e2a3868e000f61e10db472f76f2599166a0015e5d4609c267039b426c085b4d263b490443b30ece5bb21955e9d8d89efe48592266e392226e29eb24879b867a99ace3f49ac679b8f0669f9a7a69d9e7a793)) else (if page < 13 then (if page < 12 then 0x432251e6519b2ea3c656d8619d2144c0c8329dca728f5def066ce00b70fc03733846638f381623aa9be765553754fa9b2f3e2a8ee5e6a5327b5a7471f940113d54f54005c8d7540d31f49891265889b16693d9d33208a766d81b3f6cf992f6f05b7c6dec05b6345bea6fc17af5d4d9be else 0x94b83df78a5f35785e37a94ce531704de4198ea63c98f9fd87f35fe970dde548e5e6b890164029ad205a817205b9b9e4917dc9f6e7105c549241ed099ba76b7639ada8ce82678685a4117e008301047cb302c25d4aa68f85564fed55bd37417f8e2f59f15a44a61174579ca352f989b4) else (if page < 14 then 0x76b1cc39ccce3a2c08cd71e586f2564c6660d483365e8978505402996b404d13b3da273b68ecd3f44fef0f2827809d1597568c1ef5b9c4764ff540050044c9138c21207ac37008e82330e3839607e5d81857c2407d3a77f79863da7b625b86afe639986e6198761a9c8a5dfd07865ffb else 0x64c526444a19d500015054c858d369410ad644a2dc691d6a30e8130296f9796764512c61441b73f8c34b093cab7599c8ab09ecfcd0bf41822e9e51a94d41a75205e08436e26079820040939fe4800de3a0bb54c00bc15b730da28a99a9e46959656476cddb476d647373d9ec3972e5ca)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x6ef60636cb42a0a3c8fc72205b8707fc22923f108147a435a4835b140a746ec1c1e3a01e89b351bad8b247e02730598fc8a3d823207b55221c900850e503930e2402a6cb00a620bccc20210fc62201bd0a3e47551cdc7366921a570dbd9e800bda9f07956eb7869d9569512c86751930 else (if page < 17 then 0x7a41e30f1c7061e181600e147220ec87491bd96a859286684ffd7a308347571f314f70689d325f3490e6a4c2825dddc016ee05b516109d926dd31e6ed5125531d4c83fb822d0d983d70e10fe40cc8369115919319a4d9c5e2178d3fd955c1839c8e58759987d6e2d46835c901ce410b else 0x6d4679a4fa0208198014c765279953cd7185c65d935c717165a356415660690453842910c03b569f1d1633595062d653784de4e586d3674132d59c551b4fe70f70eb109ad8272c2571d45e9b3340c108b04d639956d137380419fe1a9e3fe73f1b322c184626a6c3d10da966602a02e4)) else (if page < 20 then (if page < 19 then 0xc49a523930c273b603de8140e4f8559bb65c4970f320064f2654a78540192e364cc8471c8f613d88cf670916c041363398d41e5f2a1a15277b20618c4196e9721d441d11c8f6f483ce140c44a3c051781174662786cde81d8c4441eade50859568f9d0dbe59ad503994712c924e0216 else 0x5e41db60802214082ccea468255c67611a840ed02b1d6194d5afa2697dc5c366718a5d659924c130196d11601464d692a385acce47f9c762466646788083bb0f3c04599ccfcf9825bbf94c01456ca445c89d979c0c1cde047c8165985444b2df639a1be660c94014e59e6043c0e5d368) else (if page < 21 then 0x6bf87d73a9c4955370748056146173e5e2278fd16f7dc1fdc3cf4f4425524fc5e49c037f5e08570c8cc096c63d4711024d73e27402fba73072c5c3c0165e7f65d8e6271312607f149b82fb49db293996f8c79c8881b5fd670e5da17211c892005c8b705d53161496e45b85a595b7d3e5 else 0x38a8e1a19fce2c0b94e6a1be0aec10991703add5f8029437b1d7c42b19b1521737e57a2bc54d72c7e5744d6620e08acae20ebc1a5465a5c792bdd0506c0a99456044c1d45c70738d37b321937c0e018402c7a198577929a8a86064585caab610537780183296fba66c57a1bb036318d0))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x4f6ddf87119dd408a183d398dfea781583e60059e51f0594f884c92d6a0dcf5297961b2fb14ea7df874c6ef26e808c660b85c8e606749a7a7431886432e1aa674414842e000969993d2799df78091a0a25b0da09a3bdff37bb1a38014c4bf109c4612bc8e8d0818098118ce1739a4ebb else 0x71f1a11887a21871f9c7a71e1cff73f9ce47429cf78c5df66896c03271e654e942a50971de3d97fa2163736a1c68f91ba49c65bc99e323459c69db89d165038cfe72e9e2c114a3f0bef1a2dc1c19e06f15e30f6f53e148806cc4355b2058790f04798f364151cce2512c6c1bd4fc9706) else (if page < 25 then 0x1079c3a60c1365015824b4d903a12a15de95f4e65792f93c84f246f43cb424880315f460bdebb71b5c5e4e2d95f739560871719c786d581045565607301c438aedb4c6c4233b952e659660c3687fe008d1931c7d7f686841d3c68164b42273cf1cea6201501741e59371c5ce7734d9ae else 0x79018ba1cece37351844f051df4f606d97e66219a37ffd713604572554c8ffb72a57087201cbe8f79ce038603a639a15b87899da72ba22965142294736542d3af9e365872096748200550f9e599781c920cb68df4248ab2a3783874830cdf4a9d01d27581b600d0333261cf479530420)) else (if page < 28 then (if page < 27 then 0x42050f5cd0b935450a9f1b306bd26f07b415c0fc570008f61dd0eb33934cbf8350a9e5ec826d7279c5d4f199cf052d67d9238e5a6d3d9ee73b93d34eec139819a3fa388243b0e2c71e6eddaf8613de7076582ea3ac8b7967399d7780d3ba02043c80e499704f2e658601ded36011c34 else 0x27114867f8581a60801f45885cfa6051c6319e8b299c1d5f57b1a325662e3214ad85eb2240be32f3e1962f9445389b942c71bdfee5b1dcd06ffd620320555f2fa55f226be2958b7a2a053e909b1f1549553991f52bd49434df509c946201770f5c180a7ccde0d9c70353d183c025d35b) else (if page < 29 then 0x4b164fb4f0dbd1115515b1c147504e84fe519502835c88b41392170571a86e75ef9eca00ec0a111200a0024c67d5c9068a5c8d35830a56b401209d54ef1b0708564fa2c1149c57dd49a69ee1d6715dae1667dade6e616805af5173721d90d64393535f199ab2cb66371ed819c0b80a2b else 0xa3fd18b46457295cbdd41110572a3c080d443a17315ea57333ce973557f973048ad7375cd9d92461c90b3ce587b5ce570995dde1d796c67e97594d6607dd734985702275cc8760857017cdc22493ad49857e94d34ae520b1b98bd41bb86c64ae06c52d6ca1c5b246b23a8e60a524987c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x11b846d09c0450467c6d072706032abd362709160853bd8386f2d99146b80a31a546bf373471d400651a45a936167e49e549bc7d56634da01f0561372a8c0065b46d172b4b1a2cc47621dfc3a807242a81e45963446973145a0799000117e5d0c20308753da6630a6a5cd196a1f699c3 else (if page < 2 then 0x607865a72ac8cd92b5bcc66d1cc3a47291ca47291c72f55c6564e91ca47291ca4711b38acd8226600697a47291c4f2e91ca47291ca47291c50f691ca47291ca471c83118d37519f92c492a822d10b896410b63e51b34ded033870d0da87d0541d801113cac509bc9b42cd475d35226d5 else 0xa47291ca470221a47291ca47183fa47291c020e91ca47291ca47291ca47291ca471c3e5a5e91ca471992a4709526651feda47291ca4718347b843162e8691c1da173ca47291c72a5ce772fa91ca47291ca47291ca471a26a47291c767e91ca47291ca47291ca47207ba47291ca47291c)) else (if page < 5 then (if page < 4 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291c7bb9190a47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c) else (if page < 6 then 0xa47291ca47291ca47291c6fea91ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca471792a47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c) else (if page < 10 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c)) else (if page < 13 then (if page < 12 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c19ee91ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c) else (if page < 14 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else (if page < 17 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c)) else (if page < 20 then (if page < 19 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c) else (if page < 21 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c))) else (if page < 26 then (if page < 24 then (if page < 23 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c) else (if page < 25 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c)) else (if page < 28 then (if page < 27 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c) else (if page < 29 then 0xa47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c else 0x1f4a91ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3880c4052011e203101680a7101680a40232f088ef017809c01ff80bc04e00ffc05e02b007cb42532d08ecb4223b405a02b006eb01780ac017d80bc05600bd602d015802f580ec05a02bec05a02b005de02d015802e52119948446901380940139c052027003e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027c202100c80470808403a0118403a019008e1010807c0230807c03a0118f8447f817c07e01ffc04201f00bfe02100f806e3a1198e8446e807403600dfc07601f00df601d00d802e32111b202100c805ff01b807c02f5c06e01900bee01900b801e8804401a0099e01f008803ef008803c00f7804401e00bf804401e00b9a02d00e8036680b402200d9a01d0088036d00e804401b3405a00d005cd00880340176804401a00be804401a00ba20490088026480a4022009920190088026900c804401348044012007c8044012007,0xa720a440a1609e909d309a50978094b0935091f090908db08ad08800852082407f707ca07b4079e07710743071506e806ba068d06600632060405d705a9057c05660538050b04de04c804b204840457042a041403e603b9038b035e0330030202d502a8027c024e022001f201c501970169013c011000e200b400860059002c0000) else (if page < 2 then (0x1c40a204f008e1028813c0234409e049008d10278134023c40a204f026d3c2237409a045006ed02e813408b4409a045006ed028813408b740a204d022d1026812c08bac09e04b005cf026812c01749094e902c812408b44092045004e9028812408b640a2049022cf024811c00f9c09e049023d7027812408f4508de2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418208102080ff0408203f018e0810407e039c102080fc07bfc07e03700fff01f80ec03ffc07e03b01bfe03b01b807ff01d80dc05f0407e02f00fc101f80dc03f0407e037017c101f80ec03f0407e03b017c101f80ec06ffc0f603f01dce817403e01e00ec06402a00d4e817407a01f00f007603200d4e817407a01e00ec06402a00d5d80fc07601b9b84a66e111fe07701f80de6c0b601f00e006e032013005a6c0b603b00f8070037019009adc07e03700bdb80fc072037,0xb7d0b4f0b210af30ac50a970a810a530a2509f709c9099b096d093f091108fb08cd089f08710843081507e707b907a307740745071606e706d106bb06a5068f06790663064d0637062105bd058e055f0530050104d304a50477044a041d03ef03c1039303650337030902db0277021301af0180016a0154012600c2005e002f0000) else (0xbe85c6fa161be8506fa13bfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eff81f40f606bbc85c6f2141bc84def2111bb843ff81dc0ae037fe07703380dff81e40ee057fe07903b819ee2161b88526e2141b884dee212db884a6e211db88466e2111fe06f03380bff81bc0d602ffe07103780bff81c40de04fe206f033813fe81b409a02de206d02680b7e81c40da02dfa06d03580b7881b40d602de206902480a7c81c40d2029d206702480a7881a40ce029f2071034819ec2141b084b6c2119b08447081740b2051c205f02e8167f81840be04ffa06102e80770817409a01dfa06102e8137081740b601df206102c806708164092019f206102c8127c81640ae019c205902b806788144092011c20510248047881840a2049e205102680470814409a011,0x970095a0944092e091808ea08bc088e08600832080407ee07d807c207ac07960768073a070c06de06c806b2069c06860670065a0644062e061805ea05bc058e05600532050404d604a8047a044c041e03f003c2039403660350033a0324030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x3041620ad048f883041620afc105882bc123820b105782a7041620af056f782bc14e08fef05782ac11fda0ad0528237ac1760af055dd82bc15608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157520a705282279c16e0a9053db82bc1520a7e10608284133820a104c8247841820a104ee0828413a099e1060828413f820a104f82470414209f04ce0828413e09dc105f828413fbe0bf04f825f7c13e097047ef82fc13e09bdf04f826c12f3e09b04b823e8413e09b04bdf82ec13e09bdb05d827c137b609f04d822eec13e09b045ed827c13a09bbb04f82741373e09d04d822f6414209904aeb82dc13e097d704f825c10f6e09f04b821edc132097043eb827c132097b704f826412f3e09904b821f44162091044e782bc13e08fcf057824411f9a09d046822eb412208d045d48264112087a9048822410f32091044821e040fa079030c081fc0e20618103f81e40e30207f03e8186040fe07d038c081fc0fa079bf85c6fe141,0xb8e0b5f0b300b010ad20aa30a740a450a1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000) else (0xfd07083741b70107c83841b3f20e106c8267e41b20d704cf88344192091f1068833c123e20e1068833fb81bc0d0067832818c08ede068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef06f833c09f9e0c7047813fbc19e0cb027e8833c11e04fef068833c09fbe0d1067813f7c1a20cf063f7834419e0cbdf068833c197a20cf065831fac19e0cb045e8833c1920c7e7067831c10fae0cf063821f9418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00506082f81780b805802800810006082f81780b80580102020c10508106020c10588107041620a1020c041820b1050c041820b9020e082e41620418083041720b1c105c82c4143820bd05881070417a0b1050c041820bf020e082fc142041c105f82c4083820bf05c81070417e0bd020ff830417e09fc105f82bc13f820bf05b827f0417e0bb04fe082fc1760afbe05e02ec1640aa04d00ebec1760b304dfd82ec1660abbe05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c036f106082c4123e20c105882a7041620a9048f883041620ad,0xdc40d950d650d360d070cd80ca90c7a0c240bce0b780b220acc0a9d0a6e0a3f0a1009e109b209830954092508f608c708980869083a080b07dc07ad077e072706d1067a064a061a05eb05bb058b055c052c04fd04ce049f046f0440041103e203b303840355032602f702c802720243021401be0168011200bc008d005e002f0000)) else (if page < 6 then (0x3dc0efea075f1038f781bfb40dbd606be9034f3819f940cbbe05fdd02eed816f640b3aa055d1028e68136fc07f7a03db901cd980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107883841830107c83841830107c83c41830107e83c41830107e83e41830107f83841830107f83c41830107f83e41830107f83f4183fa0fb06e82f6020fd07d83d7f41f60db05dfe83ec1d60bbff07b835c16f0107883b41a3fe0ef06782bfc41de0cf057fe83c41da0adf90748324153e20e907382a7841ba0d9050c041c20dd06cff837c19e09f,0x7a2078d07780763074e07390724070f06fa06e506d006bb06a60691067c06670652063d0628061305fe05e905d405bf05aa05950580056b05560541052c0517050204ed04d804c304ae04990484046f045a0445041503e503b503850355032502f502c5029502660236020701d801a90179014a011b00ec00bd008e005f002f0000) else (0x3f81740a803f00e80519c0ba0540138074028ce05b02a009c0360147f02b815007e01700a33815c0a802700b80519c0ac0540138058028e0067018009c023cc0640130090023fe05d01f8074023ce05b013806c023ce0540138050023cc064027809804800f7f033813807e02700733019009c0260120039fc0ba04e01f807401cce057027009c02e00e7f02b013807e0160073f815009c03f00a00399c0a804e013805001cfe06702600fc04e00c7003301300600260063301900980260120031fc0ba04c01f8074018ce05d026009c03a00c7f02d813007e01b00632016c09802400d8031fc0ae04c01f805c018ce057026009c02e00c7f02b013007e01600633815809802700b0031fc0a804c01f8050018ce054026009c02800c7f03e00fc078009ff03380fc04e009fc03380f004e009f003380c004e009fc03200f0048009ff02e80fc03a009e702e809c03a009ff02d80fc036009e702d809c036009e702b809c02e009e702a009c028009d7027805c01e009ff033812007e02700438019c09003001380219c0c80480138090010cc06402400980480087f02e812007e01d00433817409002700e8021fc0ae04801f805c010ce057024009c02e0087f02b012007e0160043f815009003f00a00219c0a80480138050010fe04e02400fc01c00866027012004c00e00433c18a0c10278114083c506271408901040fe81f7ec0f7f2079,0x102e0fe50f9c0f530f0a0ec10e780e3c0e000dc40d880d4c0d030cba0c710c280bdf0b960b4d0b040abb0a720a2909e00997094e090508bc0873082a07e10798074f071306d7069b065f062305e705ab056f053304f704bb047f043603ed03a4035b031202c90280023701ee01a5015c011300ca0081006b0055003f002a00150000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xfe07c03380fc0780277f03c019c07e038013bf81c00ce03f018009df00e006701e00c004ef807803300f00700267f033819007e0270123f019c0c803e0138091f00ce06401e009c048f006703200e004e0247003381900600270123f81980c803f0130091f80cc06401f0098048f806603200f004c0247803301900700260123801980c80300130091fc0e005d01f80c003afe06702e80fc04e01d7f032017407e02400ebf01900ba03e0120075f00c805d01e009003af006402e80e004801d66032017404c02400ebf01f00b603e01e006dfc0ce05b01f809c036fc06702d80f804e01b7c033816c07802700db8019c0b6030013806df00cc05b01e0098036ce06402d809c04801b66032016c04c02400dbf01740b603e00e806d9c0ba05b0138074036fe07002b80fc0600177f033815c07e02700bbf019c0ae03e013805df00ce05701e009c02ef006702b80e004e01770033815c06002700bbf81980ae03f013005df80cc05701f009802ef806602b80f004c0177c032015c07802400bbc01900ae038012005d9c0c8057013809002ecc06402b80980480176702d815c04e01b00bbf819c0ac03f0138059fc0cc05601f809802ccc06402b00980480166702e815804e01d00b3e016c0ac03c00d80599c0b6056013806c02cfe05702b00fc02e0166702b815804e01700b32015c0ac02400b8059fc0f005401f80e0028fe06702a00fc04e0147c033815007802700a3c019c0a80380138051c00ce054018009c028fe06602a00fc04c0147f032015007e02400a3381900a80270120051980c80540130090028,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1b40d602bee067013f7037819f4819c04fdc0d2067de069033e50228097a819408bb40ca045d2065022eb033eb032e7032df02d806fd81740b77c0ba05bee05700bf502a8116c815408b4403201500980480228013e80f403bf407a02df405a01dfa04101ec101e8076080f405bf407a03bf407602d8203d01df901c80a790148067c81040730407201982039014f2037014c101c80dfa8057a8096500af501efa015ea039e404be80e7300ae6025f4067d80dc067680a404b9808e5011e402a005e806402b5806c0175803c017e00d005ce00f003dc01e007f004801e2803400b14012005ed4757e8072de2c703,0x76d074c072b070a06e906c806a70686066506440623060f05fb05e705c605a5058405630542052104ca04a90488046804470426040503e403c403a3038203620341032002ff02df02be02aa02960283026f025c024802350222020f01fc01e901c901a901960183016401450125010500e700c700a8008a00690048003000180000)) else (if page < 10 then (0x39c1cbba0db04dfd83741b7ee0d704beb831c12fbe0d704bec835c12faa0c504afa835418bba0d5062ec835418bb60d7db06aeb8357901a80cc0640314109fa0c105ee082f413b820bd056e082f4177f20c105ce082e4133820b9054e082e416fe80bc05c02c8148094f5052fa82f6f414bea0b9bd05cfa82cecc12b660a5bd059dd82dc167ca0a9052d4829410b3a09904ae582ac1179609b045d5826c1175608f045cd823c1179608d045cd82341171e08d045e3829c10f8e097043d3825c10f4e08f043cb823c10f8e089043cb822410f1e089043e2829410b8a095042e2823410b8a089042c5821e2c10b0e085fa07903afb03580af781ac057ec0de06b,0x7fa07e507c307a1077f075d073b071906f706d506b30691067c06670652060905e705c505a30581055f053d051b04f904b0049b04860471045c04470432041d040803f303d103af038d036b03490327030502e302c1029f027d025b0239021701f501d301b1018f016d014b0129010700e500c300ae009900840063004200210000) else (0x1c405d710075c405b71006ddac1fc07eed60fc03e714376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da62bfd54043021000c004dc06082741340998801c409a02f010004401c00ca002000e204101f00f0070020008f303581900c70434001f20e506c0314171c5066032013809000e0043b817c0b0057829811d0006082f81780b705001030417c0bc05c0204063fc0f007783a81cc0cee2839419bc507283278a0cd064fa03041760b705202538a0ac04f021405801eb002000c205e02e01400412e03700f806002f015009ac006102f01700b00500105800f207103081780b00500105f810007f03d01d80bc03ede05f028013e09a04b70830417c0bc05c02c0081c50268127f41f20f5eb06582afec1d60abfb075832fbc1d60abef075832fec1de0ebed07582afb41d60cbef07683afdc1ce0c7e9073829fa41ce0c7ef074839f9418a0a5f50728317b41ca0c5e90728317ac1cfd60e5,0xb5d0b470b310b1b0b050ae00abb0aa30a8b0a730a5b0a430a2b0a1309fb09e309cb09b3099b0983096b092c08f0088c081b07df0795073e06f5069e0655060c05e905c605a3055a051004b90462040b03a70350030702b1028e026c024a0228020601e401c201a0017e015c013a011800f600d400b20090006e004c002a00150000))) else (if page < 13 then (if page < 12 then (0xe283301900ae05400b80510007883b81ca0c50587140ca04de806ed03501980c9c08d63fe0ee07383781b40be05d02df901980c80628257c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e5a604c00638a0f8066032013007800c7703a01ce0d706782dc14d760b705802bc14c08e045e082f414204eee05f02c015e0aa04766027012008d0450212aa002800c0049c03d00ec600c204901c0064028011cf05f02c015e0aa053554042802800d6004001840bc05c0248114041dac2020c103e01e38019c06a03301900c004eeac70303881bc0c802fb802000e206e0340134061d58e0606a03301925c06e01f00c005e023dd86aff106082f81780b80500103e41e20ee0760340161d40da066032c115fc0f807b83981adc80d406603201680ac054011004b901a80cc06401100480140060025140e406a03301900452b03901a80cc06401146c04401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e58717073019b961c0c1c8064e2c6ed0720193581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1c506701038a04e02071418004e,0xfb80f610f170ef40eb50e9d0e3a0dfe0da80d440d1f0cfa0ca30c4d0bf70bc80b7f0b360b040ae30a8c0a430a1109ad096e091808cc0875083607ec07d4077e073506f906bd064e05df0595054b050104aa04780446041403e203b0037e0332030002ce029c026a0238020601d401a20170013e00ff00cd008e0069004600230000) else (0xf107703b01d00d00584b00d803001680a8019a00b0050024411c088d0058028012208e04658028012208e0460222000e106f03601a00a08003c41dc0ec06802c2000f107703a01a00b0c804c02401120860426c02e014009904a0222000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bede05f028013e0960476f028013e09a04b023b7817c0a004f826811d900a804c0240112084b805802a414c0a40447402e01600a90530293e01e00e90730390191f00f007483901900a8f007483981c80c80547803801a20ce0660323801a20ce0660320121e00e00688330190090f006883381980c80487e03c01da0ea0720333f01da0ea0720330159d80bc05802b414808cec05e02b41540a40466602b013808d04502133015809c0480234109e00ed07503901980acea05d02b015608afd07d03e41b80c18003f41f40ec06e714192085d620d503f81840bffe0e106e036018209f8c01d40b002000c80238a0ff07382f81700b7059025b8a0f00700354120051e2835415c0900170042aa007c02200f0025540e28440108050016808002200c0040013c01980c80308144023c506a82a013802800e4600c205701b8080032008eac70303e81b40cc02de80703bc02000f2074038819c06f2c02680f006002d01500938a0b701bf4037681c40de064017db024006c010a001fc0c204101e00e006002f01071417603bbc02000fa07903b01a0071d58e06071036819808a02deac7030b802000e20640278134060029e0066032017406001d66032017409801d00638a0cc064027813801e00e7141980c804e0260038018,0x127c123311e911a01157110e10c4107a10300fe70f9e0f540f0a0ec00e770e2e0de50d9c0d530d0a0cc10c780c2f0be60b9d0b540b0b0ac20a790a3009e7099e0955090c08d008940857083407f507ac076206fe06b4066a062b059e0555050b04b40468045003f903a2037f0333030402930270021901c0014000f700ae00570000)) else (if page < 14 then (0x1ac0b604c025c10da809c04c0254109f80f807a83901a90007f03d01b80bc04101f00f007003001058010006102f013c09202000cce817407f02d80f807603200ed000fe06102080f006e030008cb008202d015009003a011bc02000f207402f815c0711c030813403a01a00a00465c06e01f00c005e026005c700b803c010007402800be106082f81700af0568102000e106082f817609902043809c01e008003c014006a401a00b005002481180117e04001fc0f4076037017a5c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bc02000f207403401600717804001e40ec07403400e220050018004401c00c0045f810007f03b01b80bc03e8f017804001f00d005801d7003881b80d806802800c2e008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a002230038010006402c01400447007802000e806802800c8e017007802000e80500191002800c00400110060023141780b005682a810bb80bc05002741340948c016004001900b0023701780a004e82501190107f03f01f00f00707402e01600a90520223d81dc0e8073831814d940aa04d023811808b8003e41ec0f407402e2f808003e81e80d805cff07d03d81dc0de05f4001fa0fa07a03b01790007e83e81e80dc05e7003641ac0d40640262f008003c81d80d0058e006e83681a80cc04e6f02f813e09a04b023b4016009104702301117c0b005782a814c08e,0x14c51489144d14111387132312bf125b120411ad115610ff10a810520ffb0fa40f4d0ef60e9f0e480df10d9a0d430cec0c950c3e0be70b900b390ae20a8b0a3409dd0986092f08d80881082a07d3077c072506ce0677062005c90572052904e00496044d040303ba0371032802de0294024b020101b7016e012400db009200490000) else (0xd5c0cc0265f805600b2fc02a0051ab819c04ecb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a358033819804e0264001fa0f406d82ec13bc08d5e05a02b0152f808003e81e80f205c01e47007802000e806803200cd600ce057013805de00e907203201820b980030417c0b005001038a0cd042cb009a03c01780b4054029e2030408328034019c060029008801e5007103380dc060029012504076030016808003a00b8c01e40c204100e8064011f40f2061024811403a019be02000fa07903601ac0771c02680f004001d00d00525003701800b40520260044a009203801800a404c02496812805401a007003001729023009802c00e004001e8207a02f01700b604a00d4001e20e50678314161e20ee07603a01c20b09401a0060029007801ef808003e81e80b8033e805c02c01520a4043e6032016c0a801b00a35418a0bc0500274135ce0b805802a4148088ee05f02bc1540a90474600b004100e8064011bc0c105b827c13208ec105b82bc1540a904760827c13209604a02223405a01d007803600abb01e00ee06602b00da5406a01d00b005600ad505b02a0082039d505b027006c01cfc07d83a817409bfd07c83a01b00c1c104e826412c088fe07c03dc1ac0b6fe07b83981ac0b6b605702a014e086e605702a014e086e605b02a014e086ea05d02b81580abe405602a014a084da05d027013608afe07d83a81b40bafc07d83a81b40ba,0x10b81093106e104910240fff0fda0fb50f900f510f120ed30e890e4a0df30d9c0d5d0d140cca0ca70c500c2d0bd60b7f0b280ad10a7c0a2509ce0977092008c90872081b07d10788073e06f406ab0662061905d00587053d04f404ab0462041803ce03840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0xd620f00386e02f013a09a04a02475881a80cc064aa802900c8028013d5cd63ac4047ac4027fc0cc05601f80fa071036d001c00c004001900b005002200e004554088014006002f0100074022008fe056027013007e01600571b174415c0a801b809f1a02b815803b015e3406082c407602b005e3406082c405c02cd620e003055401480440140098003e81c40dc04d018008003a011aa8110028012406002d010007c0239a0bc05802b41540a4b802000fe071036013c060011eac70303f81c40de064aa8110027812406002000e804758197438a04c02465c07602a407402e0164a0070030014808c01155009a011006801ba01bb4047cf8ddb1801c00800320130046c02800f005a0290088038018008bf02000fe06e0358178076037aa8110028013405e0290100046aa013c02200f0024700c204d01e008003a0140064001840bc05002680f004001d00a0032aa04400a004f02280c00400110066a01d00b80560120050018009da8d5e06a0330192aa044009e04d02280c005202000880126c0b601f00e006e026009d8010007f030816c0b002000ed54017804401e004ed46af011f02357804f811abc0e7da8e072803401240600290130046c008003f81840ae0490100046c008003081780ae04901000475881680ac054d6207f030817c0a90006102f01700a0030010004401c00ce046af030817c0a804fac036011007802e00a0030013811abc0f206102d0167c018008003a01a00a004401c00c0045f810007f039817807dc20b00488238118088d5c1c5042eb106b81680a98d816c0ae01b00bb44833809da2419804c,0x127c1257120e11dc119d1185116d115510ff108310100fba0f6e0f2f0ee30ea40e7f0e400dd00d5d0d140cb00c640bfe0bbf0b730b290aea0ac50aad0a6309f40990092a08eb0887080a0797073506f60676061f05bb057c05570532050d04f5049e043a03d603a4036502e8029c023a01ee0173012900e000bb0089004a00250000) else (if page < 17 then (0x6801800a404c0200088038018008a003b01800b4048011007002c0110004101d80e005e02d0120080019100278124060029010007c0231104001f40c204d01800b4023550250030014809803200a0037102480dc05a029010004401955022005002780b4052020008de406002d015008003a01a0064a00e204901c00a40480119601b006002d01200740237c03f81f40e807103580f2fc07f03e81b80bc04101dc700fa04d0100074028011b801f40e206e0340140061f20f106082f81780af0204400a002d010004401c0088003881b80920290130047c019c0c80308144023f20d705d82dc13e0368c0094040019007801eec14009f04e823010b7803e81e40ec058020c600b004100e806402d7803f81e40d006102bca006e02f01680a4011820be0568264122040e7e0fe07e01f80f9cfc1fc0f003f01c2e9027812001e0085d204c0240030010ba409e04c007803174813809800e0062aa83f815c07e01773f07e03c00f8070aaa0fe05401f8051c00b6042818006dc00d505b018006dc40dc06c034014007803001680a8049550220084028013c08a03001000440114007803001000740340140088038019a007803801800b4054029013003388124070029012008002200c8003e81e40ce03701800a40492e01f00ec06002f013004401710038818406001f0088038019100278124060029010004401d7004001c40dc05002481040530006102c013407801d00a004680080038810406e02d010007fe41c20c105f02ec13a040f9070830417c0bc04f81025807103580ec06002d0125e010007f03c81d00d0037fc05d024008203d0086c03201700a805002641280900426d82f81780bb05902a8075ce0de068033c19408e0276e030413a0990464001c20c105f02e016009deac71707503980e206f027ee03301780ac050027412809004258010006102f0160092020008c6007002000c8058022005,0x15d3156414f51485142113bd135712f5128f122b11d4117d112610cf107810210fcb0f740f1e0ed50e8c0e420df90daf0d650d1b0cd10c880c490c0a0bcb0b8c0b4d0b0e0acf0a900a510a1509d9095d08dd086107f20790072d06c906650601059d053a04d60480042a03d3037c033302c3026d021701db0184012b00bb00570000) else (0xd6065d0e281975707141cbd58e0617007202000f2071037013c09a03088014006001d0088038011fc0f207102480dc04001900a004758197438a005cbe1c5042e5f0e28397fc1ae0be05c02dc16409901b6a82d815c04101fef82d815c04101feb032e871410b8d8bf20b6057010407f740b6057010407f7c04001f40f407902681140798d816c0ae02080fc0777804001f40f206802c00e2000c205e02680f003a019008cb00a204d02280f006002d014c400e2050014807c0320110074400e205001480800320110074700b802000e8068019ac0cba1c502ac001fa0ec07203301900c505e021280080030810407c0380180076000f9074035c17c0b805b80db5881e40b405900ce8706701fc0de064017eb103f81bc0c802fb882000f206802c010407c0300106b00e282140cbac0cba1c506aeb10b002000c2054027812408a02000ef703981bc0d6068033c1940c80274d816c06f03380f80700370194a00de06701c00c00520249601b007803001680a40196004001840bc0550228082000d004101f00f00600290130080011dc0d0067832818c0c10470107811abc2c008003e81840a004f01000671a02d815c04101ff5638185c010007d03881b80a0030014e8706701fc0e206f0324a00ca04501c00c0052026c680b605702a004f2802280e00600290130017a01cc0b805b02c015c0a90526a82d813004101ceaf07f01c40de064017f703ac1820be05782b411dabc1fc071037819009fc409a03c01680a4040019008c001f20f407803601900c505c02a2000f907803901980c806282e0150084eac70307303900cc064e046af0b002000c205e0280134040019a082000e206e0248114060020008803bab1c0c2f00e403f81e40e206a0320162000e206e036014007803001680900192407803001680a80480200088038019d58e0617c03f81f40e807103300eeaa04b807c03701780a805201100255409400e0060029013009002200a,0x1650161e15f9156c151514a61474144f142a13c7138b134f131d12d11295123111e5118e112b10c710630fff0fb50f830f120eae0e4a0e0b0dbf0d800d0f0cdd0cab0c2b0bbb0b570b000aa90a5209d5097208f208b3083307e70790075106fa0697065b060f05b9056d050b049a041c03d0035002d2025201d5015900e600730000))) else (if page < 20 then (if page < 19 then (0x9d02e807c03c01d80c801a00bd620f803081680b2054f206102f01600a004101f00f0060020c680de06782f813e09601700732e87142c00e004001780aa0208003881b80d805001e00b405200ce283541820ac05002741214003c818408203e01e00c0041b00c105b827c132094d6210106081f80e18d016c09e02080ff1a02b813c04101fd5507f02700fc01cba00900085d2060828403c01c00c5d004c0062000f907503a01c80be05b82bc06d5541fc0cc03f0132e8027803d74013801cde06b82f81760a004f8238109740b4e022ba45a90115d22d3827804401ebb04f826c10c084e283f01980c804e010407b7e02500a804c02400f2071018009b841aa0c104ffc83841820be05e02c0141f00f007203201700b00548290111740138090040010407c02d00d0067601820a004c8258129b00b8050027c132094043ec02e01520a004c82501230006082ec1700b0050027f8a0fe067033019007e0274001fc0fd07a037c1b80c105d7802c415c0a50480216e80270130021008ec03201820a805002641280900426b1039c001c40dc05002680f006002d01200332e04b81740ae05601b807c03000744009e04d018008003a0110074001820bc05c00fc0437004001e40e206e02800c005310030813406002d010004401d0006102f012407001900a0047401820910470230111c08d5e05f02a013c03ff40f206102480b4052011fa04f02680c005a02000e804401d7e81580a803880c4023ae0c905c028013e0990447e03ec1d40bc05d028013a094be02000fa06502e0114079ab838a0d5ed60ec06e03040f8078d6065d0e283301917809402000f207603380c00520268003c41ca0d006282c31a030417e0360174d816c07601f00dc04c01688013c09a030016804401c008,0x144c13e8139c132012ba125411e4118d112910e010a1106210230fe40fbf0f730f4e0edd0e9e0e790e540df10dcc0da70d680d2c0cd50c620c330bdd0b6d0afa0ab10a5b0a0509ae095708f308aa086b07fb07e3076606f3068f064505e1057d051a04d10485043003c10375031f02bc0265024001f401b5014400fa00bb00640000) else (0x1820be05c02bc15a0a00207b82d81500a70435802800e006002000c805002200e0047f83f41820b004f82662005001780a40400110070022c008003081780b005000edc010007103701b00a00298003fc1f40f806f035817c0b6e283fc1f204ee806ed03881a80d2029b882000f207603400c0052026bf45d105602a004b2e03700f805e02a0130047c01c00ce06402400a204efc05d027008203de283e817c0bc05d82a8135e20eb05e02c015a0a40467403201700b0052026012008904265d0e283381980c802771419c0cc064026009c018e283c019c0cc06401c009dc506703301900ac02700b25c03e01800bc04600ee283f819c0a103f013a200500248104052020008803b8a0fe06701f809c005cb80b302080fc05fda8d5e07203881b40cc02dfd07c82ec1700b20520252c007d03081780b004100eef02dc14009f04d023a5807102680f005a029008eb103881a80d2045014f283141780b005682abf41b60c105d82741331c030816c07602000e8032000e206803081340780300168090019550220050018008002e0110040013f41f20f60740306000e206e034014007003001480980490007e83941b80c505e70307801c3f41e20ee0740340161c502680178181c80d40660324400a004d01800b40400110076582e813809bfd070830417c0b805001025a04a01d80a803a00e006002f8803f00fe34070830417c04001b00b805955008a01d008803400d0007e83d01d60dc05e440092041016807402200e9d02e807c03c01d808c035d00c105b82bc1520a496010405a02a01480740230007e83d01d60cb05e7c83c41dc0ec074030415fec0be05b829812c036d6065d0e283962006102480c00320110074700b8041010007402800ced46af037819009e02f,0x143113db139f132312da1276121f11c81164113410e8108410450fee0f980f5c0f050eaf0e3f0df30d9c0d450cee0ca40c5a0bf60bac0b6d0b140abe0a670a1e09c7097b093208e90892081507a2076606e9069f067a0631060e05cf056b053c04e60482045f03f903ad0363030c02b5026c021501cb0175012c00fa00a3004c0000)) else (if page < 21 then (0x1abc1c00730304041f20f1008f0235785801a808003e81840bc05002481140411e02f00dc04001f00d003bd817c0b7053027c10e0369401e4092030014809002374005a025009002800d7e01580a804800c7c419e0be05802bc14c084f106782bc12208c0446082dc13e09904a0222f012804001e40ce03701800a6ec1600af0568290119c20cf06082f813e0960475d004f02400c2021ba009e04c024004397026c0ba05b02b815003e01c005a000f1076034019e0c1057c001820bc05c02bc140040ed60f906082f81600a003e6d82f814009f04b023b5418a0b80548280132091e4066032018a0b80500264110084d6216007c02000c205e028008003bf20f607a03c41b00b8e283e41ce0be05c02dc1640a6de06b828013e09c047022810918030812408201d00c8023b819e0be05802bc14c084ed45550e28356e804001820be05c02c003c01cfb06f83581a9dc0d005f02c015e0a00488213141600a9050027c12208c0450212e8026006e02200b8028009920910450227b81bc0cf06503181220840277e03e41e00c102080c0041a00cf058028012208c04255507f02b00fc02cd006482c015a0a0048823ae8030414201c00c5d0060828403c01cba00c1050807803155419009802400635815541fc0ce03f013b8a0f907583501760b7056827ebc13e08f0426a033c1820be04f8258123ee0e006a02f814009f04b023b7817c0a004f8258112084ad048823410d3e09104782133c13e08f04257e2aa804b3c15e08f042450218109ac42fc08003f81b80c805e02a00f806f97c182041d621c50bf040418207803201840a803ed6217e04001fc0fa06e03201780a803ed621c507c81840be054d6217e06a02000fe07903701900bc05401f5c0100071035813c09a030,0x1435140313d3133912e2128c123511e911aa1154110b10c2105e10150fbf0f800f410ece0e770e200dc70d7e0d280cb80c450bfc0b980b350ade0a880a5609f009c1095e08ee08950866080307ad0757071806c206830644060505c6057a051604e70491042e03d803a9037a034b032602f702d50255023001b0013000e400570000) else (0x4001c40dc050026810407c0380168082000e206e030812408203e01e00a40413c09204501800b405202000e8064023ac41a807d03c81840a804f02680b404155025008501b80c0052024008802bc81c40dc06102f01400920300106801c00c005a02a014809803a0119404600a204902280c005202000ce802800c005202400f806402200efa07a03c81c40dc06c01e00c0053ac42c008003e81840bc0500248083b817c0bb05802bc15a08f04200eaaa04400a004901780a4040011002554088014008a02f010004401e00caa814103400ec07003701680a4023a00a00300148090040019008803a5011801800a404c02000c80580237e04001fc0f205e02d80ec06fdc0de05f02c015e0a004f8212000ff07e83b81c80de05f02dea010007902480c005202000cea02dc15e0a004f823810e0368003e81c40dc04901680a4033ac42000ff07703901bc0bb05bdf907a030414809402080fc05ffc0f9070833c18a0c104f02678813407802d01480800220088003c812406002901200800331f01800b405402000e80680192801b80c0052024007801ee007903881b80a0041014ff03f41f20dc06d0304175c507f83ac17c0bb05902b7c419e0c105f02bc15408488018409a03000e804400f1c030813405a02000e8066e007d03c81c409e02d014c400a0041016807402200e9601f409a0300168090023bc0bb05b828013e08e0426f033c1760b7050027c109c541fc0f006701bc0c802fba00d5062830417609f00e73f07f03c019c06f03200be2005002080a40320110066d830417c0bb05902a808328038812406002d0148067fc1b60bb050027c12d9c0cc06402e809c03abe01f40f206102680b75418a0bb050027c13bb80ad0500274128091ff06d82ec15409f01d4600c20490148074033f40c105d82dc154041f006701fc0de064017f7030416e0af054823a3803b00e806402200be7e0fe07c01f80f1fa0f90758370183980c805d0194075cfc1f00f003c01c3a083e013c07800f55507f03200fc048,0x1717169a161d15a1152114ae143f13d0135f12f01281120e119e112b10b810450fd60f650f010e9e0e3a0dd70d740d110cab0c450be20b800b1d0ab90a620a0b09b5095e090808b1085a080307ac075506ff06a9065005f7059e054704f1049a0451040803be0375032c02e302990250020701be0174013500f900bd007e003f0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x17004001e40e206e0278124061d00b0054825c10fbc0cf05f02dc13e09a04502134418a0ac04e023410f1002800c005a02000e8044011820ad0548106020f907803040820300107f83501820a004f826811dc507b02f816e0a604f821f301820ad0548107b51bb41e00e004081078a0f00700330120051027f8038019c0cc0288138023a1c1e00e006703300a204e8003041760b8058027c133978bf20ba05b020008203e01c00c004c02000b70232e87140b4056e4066032018a0bc05c02c8148084e046af2e805801820a104001840bc0560280063e81820bb05902bc15403aba4100070830417c0b8058028403c01ce705f02e016e0b204b00db9418a0bc05802b411900071037014009a03c01800b4048011ed46af07801c3f01e00ef0768390199740aa811006082840a003001680440110007e83e81ca0c505e7283141780b80590253b583e41e80f007603801a80cc06082700820300106b00e2839419c04ecba1c507281579019e0be05b82c015e0848003fc1fa0f0072033c18a0be05e02b008b8d81e20c105880b8051ac0b6053826012f97438a0e5067013b2e871419c04e002e3406082c812c03601700a2740ba02d01580a803e01e00ec0340120050018009ac42f00e106c835013208003f81a00a97004001c40ca04f02280c3a01600a90530223b01600ad0550232e8046013809801c008002c008cd04f82741239781740ac02080f79f83f81e006f035813fb51d04d5f820b005782a814c09f0476f035814009f04e826011c08bd601c504801c40c2051aa814803401600a004f0248044014004e046af08882000dc06102a013c09a045010003b881a00a004f01c00dc05201f00c804401d9c06e034817809e04902280c00400110077903881b00c205e02800c005202000cfd03d01e40c205e028013408a03c01040014008203e01c00c003a0110070022aa0140078038018007c03a0190088012000e206e02e813408a030010004401d0006102f013408a04101f00b4052020d6207903881900c20540278124060020d6216004001e40e206102f014009a020,0x17dd1779173d16da1691162d15fe15a7155114fa14be1472141b13c5136c1315127b123c11cc113210dc105c10060fbd0f400f0e0ec50e450dfb0db20d0b0ccc0c9a0c440bb90b6d0b310af20ab30a5a09b5093508de08a20866080007d107920746072106cb0668061c059c0502047903ef037302f7027a01fa017d010000800000) else (0x77039017c0b705802bc11c084cf05f02c015e0aa054026012208c043013f880e104f8267e41c20be05b827c133dc0e405f02ec1600af0470213b81c80c105f02bc15a08e0427703901820be05782a411c084e4067830417c0af05482139019e0c105f02bc152084d406782f816e0a004f82139019e0c105f02bc15a084e406782f815e0aa05302139019e0be05782a814c09fdf06e03581780a004e8233e41b40d904ceaf03901a80cc064011002800c004f107202f815e0a90470212e816c0b3ff077839015fe20ef07202bfb81c80be05802bc15208e04275639683d81dc0ea074039018c0a6d406782f814009f04d023b901ac0d406403141780a004f8274129a80cf06082f813e09d0426f83741a8097ea07202dc1520a7e8210106081f80e4070f1077839019fd5c0e5fe0f10778393fc1be0d404fff83bc1c80cfe2839819a0af055821bf41c20dd06b77839019e0afdf06a033c13fb40d606a7503981c92801b80c00520260088017b41cfee807101980c100f0073b583b018206102480c005a01d00c80474019e0c806283041600a8048823010c0848e00f005a02000e80680320119600f006002d0118074023fa0e106082f817009f0204a009203801800a4047c506b82f81700b7059029806d978bf20c505782ac14e04501d00da2005002680c005a020008801eaa04400e204d018008003201100771007b7481820a10480078038010e2030415e0a98f00f807602000f807402c00ef907503a41600a905371419e0c105d82bc15a0a9fc07c83040e20410100047681b20c904ceb10bc04a01f00e003880e00600290130066aa04a023003701800a404001900b001f5899742e00cc06402000f2071037019009e030c6c0de06a02d815c0a0047021008203f,0x142313c01336130612bd125a11f71194113e10e81092103c0fe60f900f3a0f0b0e980e420e200df10dc20d5f0cec0c960c190bc30b940b580b0c0add0ac50a960a670a3809ee09bf09900961093f091d08c608ae086207e2075806f4069d064705fd0599052604c2044f043903e003b0034c030302ac02560227019a011a00800000)) else (if page < 25 then (0xc204901c00c0032014008803b2015009804b8224109aa0c105f82e814809f020ea83041740ac04f826c130041017eb12e803e00c204101f00f0070030010006402800a00279030810407c03c018008003a0190046a83041740ac04f827413609802080bf8a0f806a82e816c0ae05601840a004101e00ec06e03001200800340190066b10e283e016c06102a014008203e01e00ec06e0300100068033c506082dc15209f048821f5418209f04c0180083f20f1073835418a0c1fd07a03c41b80c1056fc83c01aa0c10540104061f20d506082a40820309601ac082030016809003a011c102080878a0d506082e816c0ae054027c0c003e01c00c00480160047141c80c105d82c015e0ad0476082f01760b2055027c10c08401d6a83201820bf05e02e814809f020e803141820a9050027c12208ade06a02f814009f04e8238109e20e406a03141820a004e824411c084cba1c507f03380de02fd0e1c506703300d40660276a033c1820b7050027c109be0d405f02f01760b704f825c075e20e406a03141820a004c824411c084d601c5067033019004e8003fc1dc0de06a02f8136097e506f035019e0c1058828013e09404702100830007d03c81c40b004f01c00b4053fc0f907a03a01cc0e106082dbc41c80d40688314122084ff07c03841bc0c105f02e814009f04e0238114084f107083781a80c9060828013b97438a085032e5d0e2835418209f03070837c18209ff407203501980c806282f01700b2fd07d03d01e20e60628307e01dc0e907203681a00cf066032015008e046813a2002f01480800320110070032000f107203401820b0057827c11d55009e01f0078013589748aaa09000878839017c0b705802bc11c084e106082dc13e0960475540bc81700b004501e00e004001d00c80465807102680f006002d01200478818409a03b01800a404001d00c8046e815541f80cc03e01334014007003001680a404001d0088022e902781380900308087b81a80d006782f814009f0426783141760b0057828013e0990420116000f907883a81c80be05b82bc06dc80cf05f02c015e0ad0424001fa0f906f83501780b8de06a02f81760a004f8238109a80cf05f02ec14009f0426a033c17c0a004f8264109ac0cba1c5078833c13e04e,0x19d81976192d18d7186717b3173716ba15c714f914a21459141013c71371132812c412a211e3117f110f109f103c0fd90f5c0f100eb70e610df10d740d280cc40c2d0bbd0b5a0b040a6009fd09cb097f095008e0088a07e60782071106d20693063005e7055a04f6047a042e03b2036603030286021501bf0168010500af00590000) else (0x3e01c00d406402e014009904a02238a0ce066032013207f02701235885801f0080030817809a020008eb105b01fc0f206402f015008203c01b80c00417401fc0f807083301900c506082dc14009901b007a000c205e02680c003a01100771419c0cc064013800bb60c1050027412808c8003f41f20f007203601900c5060826410a041e283bc1920b005782a011c08602777035019e0ca063027c11c04ee282bc12204ee283f81f00be05c02dc1640b0057829811d97017409e02080ffd01dc0e406283041600af050825011c084020f1416c0af048813807fac4cba1c50bf03f81980c804202000e2064030815007c0379601bc0d603c01800b4049a80cf06082dc13e09104265c06a033c1820b6050021008203fe4067832c1820be05802bc11c084e406a034419e0c504882131c16c0a8053f703781820b0057828013e084d620fe04001e40e206403081500a004d01800a404100079030814009a03c010007403200ca083f81e00e0067033010007e037017809c04501800831a07141c80b0057823810804e01ce683141600a004f824411c088be05b02c015e0aa054023810d9c0cc06402000fa079030813808a03c01800b405202000cfe83c41ca0e006a033018a0c104e71409c0318003f41ca0e006a033018a0bc04e6a033c1820af04f82741097e018207102080c6c008003e81c40c205e02680834018a0c1058027c122088f807583901a80cc064031417c0bc05d82e01640aa01d4001820be0568264123c80e106a034419e0c50427141de0e406082dc1600af054823afc0304120041018f383041600af0548290111c507f83f41bc0c105df101c00c105782a014009f04c825812008488014006002f016808002200bd625d02aae360e2030416202e01600a35884700c205901d8074033da8d5e5d02aac400c204901800a40400110066362e8830416202e0165f00fa07a03c818407801de046af08083040fc07d036819805b8d8ba20c105882a005c025ba00c105b825011001e00c4a00d003701800a4022007ed455503501980c802200500180092c01d80c005a029008802ee803601820a004f025006e017c105d82dc160021fc07c03901a80cc06403141780b805961026810406002000e805002200e,0x1992192218be184b17b1170a16a7165d1614157c150b14a8147813ed13ae131712cd120c11b5115f10ec107c10260ff70f940eed0e700dbe0d4b0ce80c850bc70b570b340ac30a6d0a2e09ca097408c30879082307b20773071d06d3064805e405bf0566050d04db0477042b03d40361030802af025801e5018e012800ec006f0000))) else (if page < 28 then (if page < 27 then (0x44008a030010004401c005ed46af0a703380dc06402f01500a004f024803b041780b8048820407f3a05d01fc0d603e01d80bc035c0c2fc08003f81c80dc06402f00f8076037e046af0b002000fe06102f014008a02000e8066000c205e028013404001d00d00465003701780a4048019008f022aa830414202200f0063b51bb42020c105e02dc16007e03c01c0080011ba40c1050824003c018008554011f6b08083040fc07cba00c906082dc03c01d00af101820310148046c00fc07c033019008003081780a00480105801f80f8066032013808003c81840bc05002080f80780300106870b003e019808003081780a002000efc83c41820be05e02801239741980c804001f40f2061027811404001d00cea83381980c506082ec15809f04c024408a041c6c12807c03801aa0cc06402d81580a8040017808a04101f00d80600200046f033017c0bb05802b014009f04e0244109a00cc06403041720b005602801380910470213f01f20c105f02f014009102080c2aa87141aa0ce0276b00e28330190005d620fc07c03c01c80c105702000a004502080f80790007e83d01e00e406e03301780ac8003e81e40d805c02080f8060020cba1c506603200cbac40fe05f02a013fb81c80be05d82c015e09f0426b132e85c01980c804001e40e206e0278114061dac1c80d5066032018a0c105d82100f807802080c38a0cc06402b0058005dc06082b413a094048c001f00f107703ac1c80c805802b4151ac410007d03c81840a804f02480a4041ab838a0cf06082f815e0a98e00f004001d00980332e03c01c20cc06082f817008103f814009e045020007c023c507f03c01980c803f01c38a0f007003301900700307141f80f9078033c182041e506282e01600a90446783141820b004e8244110086aa812808c00dc060029013008003200acba160066032010007103081780b804501065c05d02a010007a02080f80780320180080035c507f83f41e20cf066013b8a0ff07e838409dc20de06082f813e09a043eb10b803301900c105702b011808003c81c40dc06402801040616a038a0cc064027813801c009004401e004ba009c04c02000b804101f00c004000c8002e010407c038018008003a01400671410204e8003e41ce0d506403141820410184001f20e506b8314183bb41fc0fc07002040830007e83d01b40cc06582f0115bb41fc0f80700204083900a8048023c112084,0x1b831b2c1a921a4919e5195818be184e17f7179e170416ab1693165415fb15be1533146713e7139112f71260116b10e1104a0fda0f9b0f5c0eb50e440dd40d950d560cf30c590bb20b680b1f0aa10a2109c8097e08bd0866080f07b8076f070c068c05ff0565050e04d1047b03ad032002a002230200018f014500f9009500490000) else (0x1920c105f02ec15e09f027010407803a01b0078031fc0d406082f816c0af050027c132084027012408203a01c00db8a0c105b828013e0990476783341820be05b82bc13e084020ed830417c0bb05b82b815809f0450107b817c0b005782a807003001480900400110060023e01d60e406a03301900c506082f81760b805902bc075e20cf06082f815e0a60426f036c1820be05d82c814009f0478210083e80e406783141820be05e02e01600af04a02381098409a0410148074034019008f003381980ae04e024010005e02700f005c019fe070037c1aa0cec105d82c815a09f0430210075d40cc065826c115e20e4070833c1820af04ff2037819e0cd06282f01760b0056829011c04ef107083041760b8057827efc83c419e0c105f027c08203a01b00bb1a071419004e01f80b8021ac0cba1c508003f41f20de06783040c204e02480e005c01e00c8052e8035019e0c105f021003c01ccb80cf062830407402e00f0073fc1a80c1050027c134096ba00c506082bc13409600f00731a17401820b604c013808203e01e009803e0110077141f40c105d82dc1357e8ba20c10388104063fe0d4060828013e09d0470212e807141a80c105d827c13a08ece01ef2037c1a80c5060828013a09904273f08083c418207e03e7703141820bb05782b407574018a0c105c02d813c0990428073b583f41e00ef06283041700a803f81dc06f74038a0de06082f017609d00f0073b587141a80c105f02ec13807e03e00eae8035c18a0c105c0214038018e284001fa0e5070035017809c8003f41c20de06a033018a0c105e02778a0de06082f01760a004f82771b17e438a0d706082f81760a601b5fa2e8830408202c01465d0e283800a204f008e5c07b030412c03a01b6362fc83041760a604b00db1b17441c80c105d82b411c03a01700b28008002080f807803001000672e04d81820ba05c02d815c0a604400f807002c00b6b10e283e40de064017df80608104058028e203041619c0ae050826c12008fcc050826c12008d04502138a0c105d82c015a09f046022c10c084aa804500b80280131908003fc1bc0be03e81e40c205802080f003bf80f007003001780b405202000c804401c00cd6065d2e9155038a0c1050818407803801800bc05a0290100078023ae0d405f02ec1700b705702a014e0a004f80db8a0d506082c81620ac0540106aa03301900ba02780f0074038018007c03a0190088013f81980c805d010407e02f,0x1bfd1b591a8e1a3719c7194a18a617f5179f17151671160f1578153c14d9149d144713b0135a12da128111a6114010da1084101e0f770f2d0ee10e7e0e180e030d930d470cf10c7e0bf10b7e0afe0a980a3409b6095208df0893084707fb07a2072206be061705cb058c0569052004ca044c040d037502e00205016e010a00560000)) else (if page < 29 then (0xc680f1072033c18208401b00ba000f907883901a00cd06082bfe41c80e106f035019a0c5060828010804101875635781cf6014009a03c01800b4052020008803bab1c0c1c807103681a405a029d004f02480c0052026010007c0237402580bb04f82640d803c01800b40480118003c81d80e807103701a00a00380184a00f206701b80c00520248e00f005a02000e804c023f40f207102780e006002d0148023fc1a80c104f823810804e01fff835019c0c906082dc14209f027013408203f00cfc03301900ba054026010004c01d00c0041bc0d406782b814009f047021008203fde06a030417c09f04c82381090007d03c8134082030016808003a011e283fc1a80cf06082f815e09f0420138083c507502dc15e0a70455d006c03141820880110078030012003001304100064030815009c04d024010407c03000e804400900061026810407c030010007402200ec104001840a804e026812008203001580740220048003f018409c04d01f80c005602000e80480220049a04502080c005a0290100074032011c681c506a833c1820a0042013807f8409204101800b403a019008e340e2833c182091042013807faa0cf06603201820ba056028013e098047010407e02fba00d5062830413e098048810405e01cbf00c5060824410804e02080f6aa00e006002f014809004001100600280097401a80cf06082f810801e00c76b07803b01b80c103c0104061c507f03801980c803f018381955038a11103901b80bc04f02680e006002d014804401c0088003f41f20f106803141820afd6216004001fc0c20540280134040019c681c5080839418209e02080fc06ddc0be05e02ec1640b005782a811e08401d6b00e284041e20e5060827c0c204101f80db5807141ca0558003e41ca0e006a032018a0c104c6c034018a0c1058028013609704a024411c084d5e1c507f03801980c804f017fb81bc0d006783141820b004f824409dc507f03c01c00d5066032015c06f02feaf0e283f81980c805701c40df97438a0fe07e03e01c00d506603200bc04e01f00f2fd02b013804101ed04100079028812408a030014e082f013a0990478213fc19c0c104c01380999c0cc0608138099ac42fc0d404001fc0f206402f015007c02fd6214104001f40f205f02c015008374038a0ff07e838019c0cc064030417c0af04f813bab1ac42f010007f83f01e00e406f035017c08003e81e40e2050022810407803000cc001fe0fa07c039c1bc0d605f7003241820ba05b827c0fe04e0208046fc05041820500268104060019008803c00fac4ba011c08c018408203b00e806402200ac906082e816e09f0270104074018,0x1e381dd21d6e1cd71cb21c361bd01b611ad41a571a0019a9193a18d7183317a9172c16c9164c15c1157714ea143913bc1318127411f81185112310bd100c0f8c0f260e990e330dcd0d760ca80c440bc40b510ac70a3a0a0809970900089a081d079f07390692065305ef05a6055d052104940421037a026b0207018a00fd00700000) else (0x6ed3579970c681c507703901bc0cc064030417c0ba05c02dc15e09f04c024011c08a04281fc0e004f02000fc05c0290025f80e283b81bc0c105f02e016e0b0057827c1300900450100076029cba1c506082f81700b7057827c10a07f0380100053820b605782140fe07001fe5c06082e016c0af04f824010a07f01fea033c18a0c105f02ec17009f04c823810b74013809802780fc06e03001680a404001d008803b041720af04281fc0e003fba41c507883801a80cc064030417c0b9058025012008c0308100043ac4cba5d00e2838013009004001e40bc04f01680a4009820af04280fc0518d016c09e03f80fff41e20c105f02e0160040cb80ba05b01fc07f74838a0cc064027013009003080878a0fe05d02d813c08501fff03ac1c80d406783301900c506082f81760b2057829013c09904a023011403acbc1c506603201740b604f01fc07fc505b02b013c08503f80fc059c406082bc10a03fff06082bc10a03fe2835410b7804001f40f207603880e0053f00cc06402000c205e02800e005a02000e806402d74019e0c1057827811808803080872e83301900c502a81172e02e816c09e01fe082bc10a04101fc001fe0ee07203781a80be05be082bc13e09104602230416e0af0548290111fc0cc06401f80c204502080c005a02901000740320118003fc1dc0e406f035017c0bbe2830417c0b805b82c815e0a604f026010c036c105f02ec1640aa04f0270114041e2830417c0bb05b82bc13e085c680c105d82bc14808c0166081fc08203fba01c506082dc11c01e00c5d006f030417c09604700f007003001680a404c02000f0077f81c00ce06082f81760b605802bc13e096047022c083820ae03f810407fa80c105f028013e09d04d023811974013809802800e006002d0100058022008e283ec1de0e405f02e016e0b2057e5e2fc87141820be057827c074036c506082ec15e0ad04f8210075ce0c105f02dc1600af056827c108036c681c5072030417c0bb056827c0740360176b00e283941820bb05680b80597402c20500278114078030016808003a011ba01c506082ec11c03a00f007358858018a0c105c02000fe061027808003a011bf01c50b083040fe061028013408203000c80472e174038a0d406082f813e09d01d00d805dc50b0032018209003f81f00c204d02080f8060019008f6b07383040f806102c80678a0c8060826012008003e01840bc04d02080f8060018e2832018209804801fc0fa061026810407dc50be0580258110064030413e07f03e81e00c204d02080f806002000c80478a0fe07e03801980c806082f016c09d04c82440820208003f41e80e606e03141799701f40f60608210074036d6207d03081740ac045,0x1ed71d531c781bd11b7b1afb1a7119ca1974189917e517a9176a171416d51662160b150c1499143513f813bc139913351291121e11d21193115710f310aa10610fb00f4c0eb40e440de00d870d580cff0c3e0b8d0b510ae10a5409e30970090d08900803079d071006aa0610057604e9043703de032c02a101ae00fc00a5004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1920 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10495 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000080000000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000401040001102458080008101442080010000000080018000420000000010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10496 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10496 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10496 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10496 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10496 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10496 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10496 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10496 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10496 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10496 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10496 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10496 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10496 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10496 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10496 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10496 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10496 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10496 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10496 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10496 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10496 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10496 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10496 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10496 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10496 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10496 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10496 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10496 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10496 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10496 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1920) : refAt i<10496 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10496, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1920) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10496, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1920
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e3014cc157405330965014cc256c05330023014cc00fc053300ab014cc1ddc053304bd014cc271c05330657014cc37cc05330bb3014cc396405330b55014cc179c05330ebd014cc0afc05330bb5014cc26ec0533080f014cc0a5c05330959014cc0b4405330dcb014cc010c05330015014cc0b0c05330ac70360409ce0312027380c2809ce1df60273877c809ce1de202738775809ce059e0273876c809ce061202738185809ce049602738248809ce092a02738249809ce1daa0273831b809ce0f12027383ad809ce1d9202738245809ce09120273816f809ce053202738474809ce0aca027382b0809ce0aba027384ad809ce007e02738055809ca053305f7014cc1ffc053307a3014cc3b9c0ae9027384b2809ce0b06027384ad809ce0046027382c2809ce177202738185809ce0aca027383bb809ce0ac20273826d809ce1b7a0273875b809ce190a02738538809ce04820273811f809ce04e60299877382c2204e7053b0139c12f404e7095b0139c185c04e705c50139c1f1c04e7030b0139c26b404e7083b0139c1e9404e709c70139c0a6404e70bc50139c37cc04e70dcb0139c2d6404e705930139c2ecc04e70e590139c0b0c04e702d10139c1f2404e70b550139c3af404e709550139c0afc04e701d50139c17b404e706c10139c0054158d0189877d806261df201898764806261db2018982c280626061201898185806260496018985dc806260922018982478062609160189816f806260336018980fd8062614da018982a4806260bc2018983ff806261cb2018984748062603de018982b2806260eee018982b0806260156018982ae8256a030b030500c2c3bec030b0ed900c2c3be4030b061700c2c3bc4030b0eeb00c2c23cc030b056700c2c158c030b055f00c2c0c24030b030b00c2c092c030b0ed500c2c3b24030b058500c2c160c030b063700c2c1d6c030b02af00c2c0b7c030b081b00c2c1b9c030b055d00c2c1584030b056500c2c23a4030b0ecd00c2c17dc030b07f300c2c1fd4030b07ff00c2c3504030b07a300c2c2c24030b05a700c2c02ac030b009700c2c112c030b084500c2c2544030b055900c2c284c030b07bd00c2c0614031301890139c218404e705c30139c14ac04e705870139c0b2404e707e10139c369c04e70d330139c2c3406d1018982af806260fea018984a880626108a018982ae806260ac2018982b2806260b06018981848062609be0189826e806260c06018982d58062600f60189800a806260312027383f0809ce1b4e02738609809ce0236079680c4c01ec031302ad00c4c1d74031302c900c4c076c0313091900c4c17ac03130afb01b4406160abe018583fa8061612a2018582fb806160c3a0185816780616177201858183806160312018580c2809ce0eba0273811f809ce0fc202738541809ce0592027385ab809ce09ba027380ed809ce04e605198606814660b82051982d58146613d2051982f5814660a3209df803d8277e002a09df82218277e000a0df48373c206c0dcf0efb0373c3be40dcf0ef10373c3bac0dcf02cf0373c3b240dcf0ed90373c160c0dcf06370373c23cc0dcf075b0373c0abc0dcf02df0373c25940dcf095b0373c00fc0dcf00ab0373c1b9c13bf030704efc062413bf075d04efc08fc13bf02dd04efc137c13bf04db04efc137413bf095904efc1ddc13bf05a704efc181c13bf08e904efc158413bf01db04efc328413bf0a7104efc258413bf044306c141b9e12b606e784b281b9e060a06e7816781b9e061206e7818581b9e049606e7824881b9e092a06e7824781b9e1daa06e782c181b9e0c6e06e7847981b9e0eb606e7815781b9e14f606e7858481b9e0eee06e782d381b9e150e06e7847481b9e0ac206e782fb81b9e194206e782cc81b9e13be06e7815681b9e101206e7837382be60a560af983ae82be612b20af9853882be605ba0af980ed82be612c20af982218360a13bf030904efc0c2c13bf077704efc3b3413bf096504efc0b3c13bf058504efc160c13bf060704efc369c13bf0ecf04efc277c15f302dd057cc137c15f304dd057cc256415f30a71057cc1df415f30e9b074b4277e0bee09df83d18277e0fee09df81828277e10c209df82c38277e1a6609df86b08277e07aa09df80be8277e022e09df857c8277e0efa09df83238277e13be0d29817b834a60b220d2980b681a4a161304db0584c12f4161308610641429ee12ca0a7b8167829ee0b0a0a7b8184829ee06160a7b8125829ee17720a7b8248829ee092a0a7b8247829ee1daa0a7b82c1829ee0c6e0a7b83c4829ee0eb60a7b83ff829ee11d20a7b82b2829ee0eee0a7b82b0829ee09b60a7b86de829ee1d6e0a7b8295829ee14e20a7b853d834a210370305040dc3bec10370ef9040dc3bc410370eeb040dc3b6410370789040dc171410370309040dc0c2c1037024b040dc12441037048f040dc3b5410370ec9040dc161410370583040dc18dc1037075b040dc3b5c103702af040dc0b7c103702d5040dc0b5c103701fd040dc1ffc103709ad040dc23a4103707a5040dc1e9c10370565040dc2f1410370561040dc1f8c10370593040dc157410370455040dc1f2410370965040dc256c10370955040dc00fc103700ab040dc156410370777040dc284c103704db040dc12f410370c83040dc3bfc10370d2d040dc29ec103705a5040dc206c16130acd0584c2564161309610584c110c16110a7b877f829ee135a0a7b83d3829ee0b8a0a7b83d2829ee178a0a7b82c9829ee0f920a7b84aa829ee0ab20a7b8509829ee1d9e0a7b8438829ee02460a7b843b829ee14f603e48696c06241a5b0d2d02d243bfe01f20eff807d80f921df70ef9077dc3bc41df70eeb077dc3b241df70ed9077dc16141df70309077dc0c2c1df7024b077dc2ee41df70789077dc17141df70491077dc124c1df7048f077dc3b541df70583077dc18dc1df7075b077dc0abc1df7048b077dc0b7c1df702d5077dc3b141df7019d077dc2edc1df70eb9077dc29ac1df70efb077fc15941dfd) (ReplayFast.packedGroup 3 0x189825e8062609b60189830b8062612b6018985dc806260616018984e3806260cae018986f98062617660189872c8062616aa018982f3806261d7a0189815f80626176a018984dd80626101e0189814b8062612b201898168806261b960189802180626002a0189816180626158e06c080c2c3bac030b02cf00c2c3b64030b078900c2c1714030b07c700c2c3b24030b058500c2c0c24030b030b00c2c092c030b0bb900c2c1254030b049300c2c3b54030b058300c2c18dc030b075b00c2c122c030b048900c2c0b7c030b02d500c2c3bc4030b0ef900c2c185c030b0efb00c2c0624030b01850139c09cc053302d7014cc07f4053307ff014cc20ec053308e9014cc138405330565014cc15840533))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8125800fe0922003f824a800fe0926003f876a800fe0b0a003f831b800fe0eb6003f876b800fe0916003f8244800fe05be003f8774800fe12b6003f8011800fe007e0297805580a5e0eee0297826d80a5e097a029780c480a5e0aea0297864180a5e163e0297813980a5e05ea0297876f80a5e13da029785778258204e70bb30139c39641499) (ReplayFast.packedGroup 1 0x3f80c2800fe1d92003f876c800fe0b06003f807f800fe1dd6003f820f800fe0aca003f82b0800fe0aba003f817d800fe059e003f83c4800fe0b8a003f8184800fe0616))))
def a0 : List (Nat × Nat) := [(31,0x32e03041700af04f02140fe07c01f80c005a011), (194,0x1820af04281fc0e003f), (196,0x174038a0fd07803901a80cf06603201820be05d82e016e0af054029013c09404502180bc03a01800b402200e), (313,0x38a0f9075039017c0b805b82c815e08a), (1412,0x1f80f107203501980c8062830417c0bb05c02dc15e040), (1919,0x3c01980c8038014409e011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43182c3810c6124e04318372810c60a4e04318438810c60fc2043186a3810c60246043180c6810c605d6053681b4c107c06d300ff01b4c050406d3013101b4c062c06d30d3d01b4c39bc06d3014f01b4c10c406d30a7501b4c2d4406d104c980ce83bd20463014b0118c08ac046302d70118c3b64046308f30118c159c046305630118c157c04630ed50118c3b24046305850118c0c2c046302df0118c25940463055d0118c1584046302310264c132409ef0613027bc02b409ef00a9027bc211409ef05a7027bc06741de904c984b2813260aba04c982b0813261db204c98474813260bee04c983d1813260aea04c98764813260b0604c980c281326028204c987758132611e604c982b3813260ac604c982af81326061204c9818581326049604c9824a81326092604c98247813261daa04c9831b813260eb604c982458132605be04c9830b8132604e204c9853581326108a04c98055813260b4e04c9825e813260a7604c984e3813261be604c9817e813260b0e04c9872c81326031604c98222813261a7a04c981068132602d604c9817f81b1a046309650118c1574046305610118c3bac046302cf0118c3b64046308f30118c159c046302d50118c324404630c970118c052c0463022b0118c23a4046305f70118c1e8c046305750118c0c240463030b0118c092c04630c350118c166404630ec90118c160c046306370118c1d6c04630ecd0118c3504046307f70118c0b5c046301850118c0bec046305630118c157c046304950118c124c04630ed50118c3b5c046302af0118c122c046304890118c0b7c046308430118c110c046302310264c16bc099302710264c0d34099305910264c1fec099305030264c1954099300970264c1744099305870264c2a24099307170264c233409930bbb03454025e0282009780c58025e1a7a009780ad8025e0306009780b58025e0dbe009783638025e012e04c9817e813260a7605a681a6c159c069b05af01a6c1584069b05f701a6c1e8c069b01f701a6c0b5c069b014101a6c0bec069b030901a6c0bd4069b0e5901a6c18fc069b02f301a6c062c069b0d3d01a6c0544069b081701a6c3a94069b05a701a6c12f41d7902f382ba80bce09c202f382e880bce0b0e02f3848680bce0a4e02f3829d80bce0d1e02f3827d81c0a04e305f70138c1e8c04e302f30138c04c404e309bf0138c174404e305870138c0bd412bd02318611808c60bee023183d1808c60aea02318270808c60b06023186a0808c602820231817d808c606120231816f808c6015a02318044808c6108a023185d1808c60fc2023185b4808c6031a02318118809c6026202718099809c6137e027182e8809c6064202718500809c6124e027180ac838ca046304430118c1fdc046305f70118c1af4046309b10118c060c0463014f0118c0544046300530118c0154046306df0118c2a8c046305dd0118c1fec0463060b0118c1214046303210118c004c0cf9014b876c8052e0456014b84748052e0bee014b83d18052e1d92014b82c18052e0612014b81858052e0c6e014b83ad8052e1d9a014b86a08052e186a014b816b8052e030a014b80a08052e1dd6014b81678052e11e6014b82b38052e0ac6014b82af8052e05aa014b826c8052e09a6014b826b8052e0b0e014b80988052e0316014b869e8052e0306014b80a78052e02d6014b80a5808c612ca02318309808c6108602318648808c6011202318736808c60dbe02318344808c60ff6023180b98232a02970ec900a5c3b640297058300a5c0c240297075b00a5c18dc0297022b00a5c23a4029702d700a5c0614029705f700a5c1e8c029704d900a5c161c0297018b00a5c050402970d3d00a5c053c0297014b0118c3bac046301310118c08bc046302310138c0c2c04e3024b0138c0bec04e3075f0138c135c04e304d30138c0b6c04e304c90138c15d404e307f70138c30d404e301f70138c23cc04e305670138c158c04e3055f0138c3b5404e305850138c122c04e304890138c0b7c04e300ff0138c09c4069b0edb01a6c107c069b0a7501a6c1b34069b000501a6c2104069b00ad01a6409c60262027180fb809c609c20271817d809c61a8e0271816b809c6059e027185dc809c605aa027180ce809c6176e027185e9809c60cca0271827e809c6057e0271837f809c609f20271827b809c61a0a02718138817060c9e05c186d7817060b2605c182ae81706192205c182d781706136205c1873681706059a05c1834c822420b27096102c9c24cc0b2700050593408ae05ae022b80c2808ae1dd6022b876c808ae0616022b8248808ae1daa022b8764808ae0b0a022b82c1808ae05be022b816a808ae0aca022b82b0808ae0fc6022b82ae808ae12ca022b807f808ae04560593816d8164e09a60593826b8164e045e059387728164e1dd2059384b08164e10aa059380ce8164e176e059380028164e1266059387548164e057e06648115c061404570ec90115c3b64045705830115c1594045705610115c1574045709650115c03fc04570eeb0115c0b54045707e30115c107c045701f70115c0b5c045703090115c0c2c0457024b0115c124c0457048f0115c3b54045705850115c18dc0457075b0115c0abc0457048b0115c0b7c0457003f0115c0b1c0457019d0115c2edc04570ef70115c29ac04570eb30115c3ae4045704430115c0014045707770115c1124045702990115c0bd40457022b02c9c14640b27059302e0c32840b8309bf02e0c1ef415c1022b816b808ae09be022b811581706126605c1833281706057e0ea882c9c2edc0b2702c702c9c15840b27055d02c9c14640b27089702c9c16540b27077102c9c2bec0b27097902c9c28ac0b27095902c9c06b417a1051981648146612660519833281466035a0bd0814bc1714052f061d014bc1f24052f0297028cc1e9c0a330955028cc17740a330559050940a661cb20299831e82f9a052f0403014bc110c052f0503014bc0bd4052f059b014bc27b4052f0057014bc2b84052f09b1014bc0c1c124d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5630142c157c050b024b0142c0abc050b0edb0142c2544050b08410142c0da4050b05590142c1744050b05870142c284c050b09270142c296c050b05270142c2254050b07bd0142c235c050b0d470142c0b9c050b0285027bc048c09ef02eb027bc14cc0fc104318775810c6087604318044810c6015a043180c2810c61d920431876c810c60b060431807f810c611d2043182fb810c60f46043182ba810c609c204318184810c606160431831b810c60eb604318766810c61a82043183fa810c60fe6043180fb810c605ae0431817d810c611e6043182b3810c60ac6043182af810c604960431876a810c60b0a0431816f810c609920431876d810c612a2043182ac810c61426043181b4810c60ba2) (ReplayFast.packedGroup 2 0x15b0eeb0056c10ec015b00890056c02b4050b01850142c3b24050b0ed90142c160c050b00ff0142c23a4050b05f70142c1e8c050b05750142c1384050b03090142c0c2c050b06370142c1d6c050b0ecd0142c3504050b07f50142c1fcc050b01f70142c0b5c050b02fb0142c0b3c050b08f30142c159c050b))))
def a1 : List (Nat × Nat) := [(75,0x6b132f1974c6a0cc064030416e0a404a01fc0f2071034019c0bc04f02280fc070030), (86,0xcba0c105c02d81620af04f026010a07f03e00fc06e011), (165,0xc105c82c415e09004281fc0f803f), (277,0x65c06082c415e09004281fc0f803f), (280,0xc105882bc12008503f81f007e010), (312,0x35883901820be05b82bc0f8071034811406c029), (331,0x3a01c5cd5e5d007583041780b803881b80a003f01800a40480190088038014004), (332,0x7141d40e406782f81740b705782b013e08a), (377,0xed60fe07603a81820b705202500f8078), (422,0x1ac4cbc65d2fc87141fc0e406603201820be05c02c415e0a404c025011408603f81f00e206b02780d805a024), (536,0xcba0c105d82e016c0b1057826410a07f03e00fc06e011), (612,0x35019e0c506082f81760b8057827c132085), (652,0x17401c80de06a032018a0be05e02dc13e09804a0238042011), (713,0x2e8046013809801c00a402c011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d008bc107c022f0455008bc2594022f0961008bc03fc022f0ad3008bc2d44022f059503b840356030e00d5816b8035611e600d582b3803560ac600d582af80356061600d5824880356092600d58247803561daa00d5831b803560eb600d5815780356058200d5806a8045e11d2011782b28045e0ac2011783f18045e0aba0117820f8045e0272011784b28045e0fae011780a88045e10d6011784ac8045e145a011786d98045e19e20bb4806ac061c01ab02d7006ac050401ab0309006ac17dc01ab07f5006ac1e8c01ab0953006ac02b401ab01db006ac19b401ab02e7006ac09ec01ab0587006ac04c401ab0445006ac237c01ab0c3f006ac05ac01ab07e3006ac2cb401ab0b8302b2402b60fee00ad82fb802b6030e00ad80a0802b605f600ad83f0802b616d200ad808e802b6115600ad80a4802b602ae00ad80ac802b6015a00d5816480356039e00d5857580356196e00d5814a80c82015b02fb0056c2da4015b07e10056c0c24015b066d0056c33fc015b02e70056c2f8c015b09f50056c1b64015b0cf10056c3a04015b01170056c152c015b03650056c0024015b01330056c03540dc10097816b8025e1d920097876c8025e0b06009780c28025e0282009787758025e11e6009782b38025e0ac6009782af8025e0612009781858025e0496009782498025e091e0097876a8025e0c6e009783ad8025e055e0097816f8025e0456009784748025e1d9a009782fb8025e0fea009786a08025e0f46009784a98025e0aea009782708025e0296009781188025e01fe009780568025e0c2e009781388025e012e0301853580c06050a030183f080c06031a0301835e80c060292030180ac80c06052a0301867f80c06054a0546814ac0634052b00ff014ac1fcc052b0141014ac0c2c052b0309014ac0b24052b01d5014ac3a5c052b0537014ac180c052b0d13014ac2c1c052b087901b240a1603b609a0804bc3b64012f00ad004bc185c012f014b004bc08ac012f08e9004bc17dc012f07a3004bc15d4012f01f7004bc0c24012f030b004bc092c012f0495004bc124c012f0ed5004bc18dc012f08f3004bc1d6c012f048b004bc1224012f02df004bc0b54012f0285004bc025c052b0539014ac1f8c052b00ab014ac169c052b0301014ac12f4052b0e59075e4025e050a0097816f8025e1db2009781848025e0616009781258025e1dd6009780c28025e0456009784748025e015a0097830b8025e04e2009787648025e0b06009781188025e01fe009780a58025e0bee009783d18025e0aea0097861a8025e0b320097831b8025e0eb6009787668025e1a82009783fb8025e0fea009783f98025e05ae009784798025e0ace009782b18025e0abe0097824a8025e09260097876a8025e1dae009781578025e0916009782448025e083e0097814a8025e0aba009782b08025e069a009782c88025e0ff6009781808025e0156009784a88025e1082009782ac8025e012e0369850981ef2060305a70180c12f4060309c706f94025e01fe009782fb8025e0f46009782ba8025e09c2009782218025e15c20097804b80c060ba20926814ac3284052b0961014ac2984052b07bd057040a1605be0285876c80a1606120285818580a1604960285877580a16030a0285811580a1611d20285805680a160c2e0285813880a160296028582fb80a160f46028582ba80a161d92028582c180a160c6e028583ad80a161d9a028586a080a160fee0285861a80a1603ee0285816b80a1605f60285816780a16092a0285824980a161daa028582c280a1611e60285815780a1609160285816a80a1617460285875c80a160532028583f080a16050a0295828180a56031a0295822280a5611220295804b80a560ac2029583f180a560aba0eec8056c08c4015b014b0056c3b64015b022b0056c23a4015b05f70056c1e8c015b05750056c0c24015b030b0056c092c015b0c350056c1664015b0ec90056c160c015b06370056c1d6c015b0ecd0056c3504015b092f0056c1fdc015b01f70056c0b5c015b01850056c0504015b02fb0056c3bac015b02cf0056c23cc015b05670056c3b54015b02af0056c0b7c015b00ad014ac16bc052b055d014ac1df4052b0ca1014ac1ef4052b02950180c25840603030101b4c256c06d30ba301b4c20dc06d3028501b4c06341dd90301800280c0608860301820f80c0601fe0301857780c0611b20301809980c061c6e03c4814ac3bac052b041f014ac0614052b0ec9014ac3b64052b0583014ac03fc052b04e1014ac0504052b0309014ac0c2c052b024b014ac1244052b0495014ac124c052b048f014ac3b54052b0585014ac18dc052b08f3014ac1d6c052b0ed7014ac122c052b02df014ac0c04052b060f014ac1324052b095b014ac36ec052b0043014ac21c4052b006d014ac0524052b086b014ac0bdc052b0135014ac39d4052b0591014ac1af4052b0edf014ac0a5406d3030701b4c13140d1d0301827080c0606160301816f80c061dba030185ee80c061746030180e780c06185e03018293833fa015b0ed90056c23a4015b05f70056c1e8c015b05750056c1384015b03090056c0c2c015b024b0056c124c015b048f0056c3b54015b06370056c23cc015b075b0056c3b24015b02df0056c02b4060304310180c3b7406030bdd0180c2e8c060301cf0180c30bc06030527067f402b61dd600ad821d802b6011200ad80c2802b61d9200ad876c802b60b0600ad807f802b611d200ad82fb802b60f4600ad82ba802b6061200ad8185802b60c6e00ad83ad802b61d9a00ad86a0802b6186a00ad80fb802b605ae00ad80a0802b605f600ad8167802b6049600ad876a802b605be00ad805680c061746030183f080c06031a0301814280c0606020369809880da61a7a0369873780da60306036980a780da602d60369821a80da60dbe0369873680da60d12036983fd80da602e6097c8142c15d4050b04e10142c1744050b05870142c296c050b05270142c2254050b01cd0142c351c050b068b0142c13a40d0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5670025c158c0097055f0025c0c240097030b0025c092c009704910025c124c00970ed50025c1614009706370025c1d6c009702af0025c0b54009700d50025c045c009705f70025c1fdc0097014b0025c159400970c350025c004c009705ab0025c259400970ca10025c2584009700ff0025c1ef4009700050025c22ac009701490025c1ad4009702c90025c012c01ef0933007bc298401ef07e1007bc137c01ef019d007bc2edc01ef0819007bc215401ef0519007bc2f741905001383fa8004e12a6001383fb8004e0bee001380c38004e02820013820f8004e08aa0013809c8004e02ae001386118004e1086001382218004e15a6001381908004e01ee001383048004e125a001380a78004e02fe00138009805b601e6016d83fc805b60d26016d8366805b602da09be80abc04e402af045500abc107c02af07f300abc061c02af014100abc03fc02af07d700abc2d4402af088900abc053c02af017f00abc1e0402af000f00abc162c02af0aa300abc04cc02af086d00abc167402af042d00abc284c02af086900abc175402af075503fd4052e0bee014b83d18052e030e014b816b8052e0ac2014b83f18052e0aba014b809c8052e12ca014b86508052e12c2014b83eb8052e01fe014b83de8052e0886014b80028052e0292014b835a8052e1cd2014b80258052e1266014b85308052e0b0e014b83f08052e09be0818808bc0b5c022f0637008bc1d6c022f08e9008bc1594022f0561008bc1f8c022f) (ReplayFast.packedGroup 0 0x25c061c009703050025c07dc009702d70025c160c009701410025c23cc0097))))
def a2 : List (Nat × Nat) := [(9,0x6b132e97481980c804c024010a07f03e81c40c804f02280c005a029), (37,0x1c506082f81700b1057824010a07f03e81c4080029), (75,0x6082c415e09004281fc0f803f), (86,0x6b12d407141c00d406603201820b804c825012008c04401fc0fa07102780c0052004), (139,0xd601c506082c413009004282000fa071037013c05c029), (165,0x1ac4c680c105f02c413009003f81f40e204f02000b8052004), (322,0x3f41c20c105f02e0132040)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f820f800fe00fa003f801f802b6186a00ad8474802b61d9a00ad82fb802b60f4600ad82ba802b609c200ad804b802b6048200ad811f802b60a5600ad8164802b6060e00ad82e8802b60fc200ad85b4802b6160600ad8667802b60f02058a804bc3b64012f0309004bc0c2c012f024b004bc30d4012f08e9004bc17dc012f0599004bc1e8c012f0ec9004bc160c012f0637004bc1d6c012f0ecd004bc3504012f07f7004bc0614012f0141004bc0bec012f0eeb004bc1614012f0bb9004bc3b5c012f02df004bc0b6c012f04d9004bc134c012f075f004bc161c012f0131004bc062c012f0d3d004bc060c012f014f004bc1b4c012f02cd004bc1524012f05d7004bc0674012f0265004bc3b84012f01ef004bc2f54012f0591004bc0bfc012f0713004bc1b7c012f017303c3400fe030a003f8775800fe00fa003f8025800fe1d92003f876c800fe0b0a003f8184800fe0616003f8125800fe1772003f876a800fe0b06003f816f800fe05aa003f82b2800fe0ac2003f82ae800fe12ca003f807f800fe012e003f84b0800fe0886003f8002800fe007e00ad8269802b61dca00ad8774802b60c1e00ad8163802b6033a00ad85db802b61ba600ad82a4802b61b8a00ad8229802b6008e00ad8166802b61d5200ad815f83ac2007f0097001fc1594007f0561001fc1574007f0965001fc0614007f0eeb001fc01f4007f0013001fc012c007f0ec9001fc3b64007f0585001fc0c24007f030b001fc092c007f0bb9001fc3b54007f048b001fc0b7c007f003f0056c0354015b0bb70056c3bf4015b0eb903bb4025e0aca009782b08025e0aba009784b28025e030a009787758025e00fa009780098025e1db2009781858025e0926009782478025e09ae0097801f8025e14d600d48009c012c00270ec90009c3b64002705830009c0614002701410009c0bec00270eeb0009c23cc002705670009c158c0027055f0009c0c240027030b0009c092c002704910009c124c0027048f0009c3b54002706370009c1d6c002702af0009c0b7c002703050009c061c002700970009c045c002700130056c03dc015b041f0056c1154015b007d0056c04e4015b00ad00a5c23a40297056500a5c03540297056100a5c29ac0297055d00a5c256c0297096500a5c02ac029700ff00a5c1f5c0297077700a5c2d440297014900a5c32140297059500a5c21e40ee100ad803e802b6030e00ad82c1802b60bee00ad83fa802b60f4600ad84a9802b6015a014b80ed8052e0eba014b83368052e04fa014b81738052e0b0e014b8222830fa01ef0187007bc160c01ef0141007bc23cc01ef0567007bc158c01ef030b007bc124401ef0493007bc123c01ef0ed5007bc18dc01ef075b007bc0c2401ef02af007bc1df401ef05ab007bc158401ef055b007bc259401ef0565007bc01fc01ef00ff007bc23a401ef0ecd007bc02b401ef05f7007bc1fdc01ef01db007bc1e8c01ef08ab007bc1d7401ef066d007bc05ac01ef027d007bc2cbc01ef013102c34004e1db2001381858004e0eb6001381848004e0496001380c28004e05f6001380258004e060a0013808b8004e012e001380c38004e1d92001382c18004e0282001387758004e11e6001382b38004e0ac6001382af8004e0c6e001381578004e05be0013807b8004e186a001384748004e0bee001383fb8004e0026014b82d58052e12ca014b86508052e12c2014b803f8052e01fe014b83de8052e1156014b80a48052e11ae014b81648052e1266014b826f809020027007d00094045e09220117824a8045e09ba011783528045e0c8e011780f38192a01ef0097007bc012c01ef0eeb007bc3b2401ef0ed9007bc161401ef0309007bc0c2c01ef024b007bc2ee401ef0ed5007bc122c01ef02df007bc159401ef0561007bc035401ef00f7008bc2edc022f0efd008bc3ae40eed00f782b2803de0ac200f782ae803de12c200f78775803de12ca00f78002803de030a00f78764803de1db200f782c1803de01fe00f7803f803de030e00f780a0803de061600f78248803de092a00f78530803de12b600f78011803de015600f7835a803de0eee00f780a4803de1d6e00f7809c81aea01ab0565006ac3bdc1dd1009780c28025e030e009780258025e1d920097876c8025e0b06009780a08025e1dd6009781858025e09220097824a8025e0b0a0097831b8025e11e6009783ad8025e05aa0097826c8025e09a60097826b8025e01520097804b8035611d200d582b2803561dca00d5806a803de0ac200f78774803de0c1e00f7875b803de0bd200f782ae803de058e00f78569803de12ca00f786e9803de07ce00f7802381f72012f0ed9004bc23cc012f030b004bc1254012f0491004bc3bac012f0185004bc012c012f04d3004bc02a4012f04d7004bc1364012f02db004bc3b24012f0583004bc17dc012f07a3004bc161c012f0097006a402a60ace00a982b1802a600fa00a9803f802a612ca00a98309802a60aba00a982d5802a6015200f782b0803de14ce05a6806ac121c01ab0185006ac3bac01ab0131006ac061c01ab0ed9006ac0c2c01ab0491006ac125401ab0ec9006ac160c01ab0565006ac3b9401ab0775006ac3adc01ab0815006ac05ac156d009782438025e0262009783fb8025e0bee009780c38025e0282009784798025e0ace009782b18025e0abe009781858025e09220097824a8025e0c6e009783ad8025e06120097861a8025e1a7a009780098025e02d6009780bf8025e0c1a0097840a8025e02b6009783ba8025e0b5e009784428025e0efa009785338169a00970ec90025c3b64009705830025c0614009701410025c3bac009708f30025c159c009705630025c157c009706370025c1d6c009703090025c0abc009702df0025c0b54009702d70025c07dc009700970025c061c0097004b006ac136401ab04d3006ac135c01ab0117006ac17dc01ab014b006ac1e8c01ab0565006ac161c01ab0c35006ac04c401ab0487006ac34f401ab0013006ac05ac01ab077d006ac20540b5d) (ReplayFast.packedGroup 3 0x89816780226029e008984f580226129600898044816ba01ef0ec9007bc3b6401ef0585007bc0c2401ef030b007bc092c01ef0bb9007bc3b5c01ef0ee1007bc3b6c01ef060f06de403560f0200d581cf803560b1600d5853383b92015b05f70056c1e8c015b05750056c1384015b05830056c0504015b02fb0056c0904015b023f0056c14ac015b02c90056c0c1c015b05d10056c0a94015b07e10056c2da4015b09250056c0474015b01590056c2bd4015b0b010056c14c4015b05370056c2944015b01130056c0bac015b03650056c202c06a9003f8009800fe0096003f80c2800fe05f6003f8775800fe1d92003f876c800fe0b06003f831b800fe0eb6003f8185800fe0612003f876b800fe05be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed90044c160c011301850044c050401130eeb0044c1614011303090044c0c2c0113024b0044c2ee4011308f30044c159c011304910044c1254011306370044c1d6c011302df0044c02b4011304d90044c134c011304d70044c161c0113018b0044c03dc0113019d0044c1524011302cd0044c022401ab0b7f006ac23ec01a9008980c5802260262) (ReplayFast.packedGroup 0 0x44c17dc011307a30044c1fdc0113003f0044c004c0113004b0044c3b240113))))
def a3 : List (Nat × Nat) := [(9,0x30415e09004281fc0fa03f), (31,0x30415e09004281fc07e02d), (37,0x3041620af04802140fe03f), (68,0x358830415e09004281fc07e030), (75,0xcba0c105c82c015e08503f80fc060024), (84,0x32f02d81600af052024011807f03880fc062029), (123,0x6082d815e09e04281fc07e02c), (139,0x1f80f0072033018a0c105802bc15a085)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8244800fe0e16003f8281800fe0b1e003f8288800fe05e2003f84fe800fe059a003f8474800fe0aca003f83ba800fe0ac2003f82ae800fe1936003f83e3800fe1d92003f82c2800fe1772003f8248800fe091e003f82c1800fe0c6e003f83ad800fe0916003f816f800fe05aa003f8169800fe083e003f803e800fe008a003f8163800fe1d8a003f80ce800fe12ca003f806c800fe007e00ad80fe802b61bc200ad8055802b60bc200ad871c802b605c600ad8168802b60c7a00ad8307802b61d3200ad800a802b6009200ad8367802b600da0870801fc0c2c007f0577001fc1e8c007f05f7001fc23a4007f00d9001fc1e24007f0565001fc1584007f055d001fc326c007f02af001fc1ef4007f041f001fc10ec007f0405001fc39e4007f05c5001fc1f1c007f0637001fc1d6c007f0d2b001fc2c84007f09c9001fc03fc007f003f0056c0194015b00630056c2bdc015b07df0056c374c015b005b047c400fe01fe003f801f802b6060e00ad80568035201b30453006cc11241ba500d5807f80356083e00d5836880356106600d5803680356026200d5843880356151600d5826c8249a015b041f0056c131c015b04cd0056c0b74015b06950056c20cc015b01310545401161dae00458764801161db2004582c280116061600458247801160922004583c4801160b8a004583e3801161dd600458009801160aee004583d1801160bee00458474801160aca004582b08011600fa0045816980116061200458125801161186004582cb80116163e0045816780116091200458385801160a06004582c7801160a22004581788011613fa00458166801160eea0045821d801160aba0045864d80116080a0045873c801161772004582c1801160c6e004583ad80116055e0045816f8011612b600458770801160056004586128011609b60045804b80116008a00ad80cd802b604c200ad84b2802b6011200ad8007802b600ca00ad8073802b6015600ad8695802b6139200ad8054802b600da067c8055c19fc015709ab0324402a6001e00a98202802a61cf200a984e4802a601fe00a9833e802a610e200a9801d81d0a012f02af004bc3b24012f0ed9004bc160c012f0ed7004bc004c012f0577004bc1e24012f07a3004bc17dc012f08e9004bc1594012f0561004bc1574012f0c9b004bc3094012f002b004bc1614012f030b004bc123c012f0491004bc1714012f07c7004bc3bac012f007d004bc1014012f0e79004bc18dc012f075b004bc07ec012f01fd004bc2594012f0d2b004bc03fc012f09c9004bc0224012f000f004bc0194012f00e7004bc19f4012f006d004bc1d0c012f003b043840226083e0089857b802260fbe008982ea8022600b600898480802260e820089806c80faa008b05e10022c0b440089007d8169801f6059e007d803e8022614e2008985368211a008b041f0022c15dc008b0c9b0022c1e8c008b05c50022c1f1c008b05850022c160c008b00890022c211c008b0a6d0022c2594008b00970022c36fc008b02ad0022c324c008b04550022c38e4008b06d10022c03f4008b00450054c01b410e1009783ae8025e047e009783388025e05920097826b8025e05c6009784388025e12c2009780178025e00b60ade8044c107c011305770044c101401130e790044c1714011307c70044c2264011309c90044c012c0113003f0044c0c1c0113023f0044c136401130a8b0044c04c4011306bf0044c053c0da5004b81718012e01fe004b834182592007f041f001fc26c4007f09f3001fc04c4007f0151001fc2a2c007f06d1001fc26cc007f045504244004e1dd6001381678004e1d920013876c8004e0b0a001381848004e0616001381258004e1772001382488004e091e001382c18004e0c6e001383c48004e0eb60013876b8004e09120013816f8004e030a001380a08004e0026003f80cd800fe03f6003f848f800fe0f16003f8762800fe1a46003f833b800fe0a92003f82f0800fe05c6003f8712800fe0592003f8166800fe05a2003f801f8012e01ee004b87748012e1dc2004b83858012e083e004b803e8012e0aca004b826d8012e05e2004b861a8012e11d2004b804b8012e1af6004b83fd8012e0fc2004b809a8012e13e6004b80a78012e02a2004b80ac8012e0da2004b833e8012e0a6e004b82148012e08a6004b80798012e0e8a0364801fc0b7c007f0013001fc07ec007f0ec9001fc3b64007f0585001fc0c24007f030b001fc092c007f0bb9001fc066c007f0549001fc0b34007f048f001fc1244007f0677001fc0764007f091f001fc0b8c007f05e1001fc3b14007f078b001fc160c007f0185001fc0504007f0eeb001fc18dc007f075b001fc122c007f0617001fc3964007f02f5001fc226c007f01ef001fc00fc0097041f0025c01f40097004b0044c15740113095b0044c2584011300ab0044c110c011307770044c181c011308e90044c0634011309bf04d84012e059a004b84798012e0ace004b82b18012e0abe004b81858012e0612004b82b08012e173a004b82b28012e0156004b84748012e1082004b83f08012e137e004b82218012e031a09b0801fc23cc007f030b001fc0c24007f077d001fc14e4007f00ab05ce4004e1d920013876c8004e0b0a001381848004e0616001381258004e1772001382488004e092a001382458004e05be001380258004e007e001380098022611d2008982b2802260ac20089875b802260aba008983be802260eee008987728022609ba008983528022603ce00898055802261cb2008984ad80226033a05488009c00fc002700130044c012c011301850044c3bac01130ed90044c23cc011305670044c158c0113055f0044c3b24011305850044c0c240113030b0044c092c01130bb90044c1244011304950044c122c011302df0044c17dc011307a30044c15d4011304e10044c02240153007f0054c02a4015b09650056c1574015b05ab0056c1584015b06a50056c299c015b01e70056c169c015b0e590056c02ac015b05490056c06741089) (ReplayFast.packedGroup 3 0x4dd0022c191c008b0ecb0022c2f74008b07770022c0bdc008b0ec50022c2594008b00450056c34ac015b0b210056c045c015b00ff0056c26cc015b0a8b0056c04c4015b00ad0079c01fc01e706bf0079c053c129500ad826b802b6050a00ad80e7833fa008b09650022c0bdc008b04dd0022c15dc008b07a30022c1714008b07c70022c1614008b05830022c0c2c008b0de10022c0a2c008b08610022c38e4008b08490022c320c008b0a8b0022c03f4008b018f0022c135c008b0eef0022c1d2c008b09610022c05f4115d003f876c800fe0f12003f82e2800fe0612003f8185800fe0496003f876b800fe0026003f82bb800fe0f46003f82fb800fe1186003f82cb800fe163e003f8775800fe059e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c3001fc165c007f0b1f001fc3bac007f02cf001fc23cc007f0567001fc158c007f055f001fc1f1c007f0491001fc1254007f0493001fc123c007f0ed5001fc3b24007f0583001fc18dc007f075b001fc1224007f02df001fc0b54007f02cd001fc27f4007f070b001fc140c007f0511001fc163c007f003f0022c1f8c008b077d0022c3adc008b) (ReplayFast.packedGroup 1 0x1fc3b64007f0ed7001fc004c007f0577001fc1e8c007f05f7001fc23a4007f0565001fc1584007f055d001fc1e24007f05c5001fc0c24007f030b001fc092c007f))))
def a4 : List (Nat × Nat) := [(9,0xc105782140fe03f), (31,0x1820b6057829c10a03f), (37,0x2e802c011c08c04401c40a204f), (62,0x1cfcbf00fe06782bc11808803f00c405a029), (68,0x2aa03f81980c804281f809e03701800b405202600b004401c00a), (75,0x3041620af04281ac0cc03f01b80b404c01f), (84,0x76a3579550220071033013c09403f01800b405402900f804401c00b), (85,0xf107703a81d00e406803301600ac), (106,0xe7e55408003f81820bc03f01c40dc06c02780fc07803001680a8052011), (108,0x32e033c18a0c101e80b805a01e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45807d80faa007f0ed9001fc1e24007f05c5001fc0c24007f030b001fc092c007f0ed7001fc004c007f0577001fc1e8c007f05f7001fc230c007f0597001fc2c7c007f003b001fc163c007f0eeb001fc107c007f002b001fc23a4007f0565001fc1584007f055d001fc326c007f02cf001fc1244007f0495001fc124c007f048f001fc3b54007f0ec9001fc1614007f0583001fc18dc007f075b001fc0abc007f048b001fc1224007f02df001fc27b4007f003f0022c1ddc008b0eb90022c12f4008b01ef0022c256c008b0edf0022c011400d70c250035c258400d70a610035c259400d700ff0570400fe1db2003f83c4800fe0b8a003f876b800fe0026003f82bb800fe163e003f8775800fe0076003f84f6800fe1d92003f82c1800fe0f46003f82fb800fe1186003f844c800fe0f66003f8184800fe0616003f8125800fe0b2e003f82c7800fe083e003f8015800fe09a6003f8474800fe0aca003f82b0800fe0aba003f864d800fe0f8e003f82c2800fe1772003f8248800fe0926003f8247800fe0c6e003f83ad800fe05be003f8224800fe007e006b80358022612ca008980cd8022603f60089833b8022603b200898032802260096008984b080226059a008984198022608860089809c802261362008984248022609c20d7a8035c112400d7041f0035c134c00d705770035c326c00d70b1f0035c171400d707c70035c0abc00d707bd0035c03fc00d708330035c04e400d7013b0035c212400d703eb0035c138400d700090035c035c00d7087d0035c175400d702970035c015c00d707550035c323c00d70e730035c00f40e81003f8167800fe055e003f8244800fe05a2003f8030800fe0baa003f8022800fe12ca003f83de800fe01fe003f83ef800fe0eaa003f801f801ae00b6006b803581b12008b019b0022c07ec008b06770022c076417f9003f807f800fe0eaa003f80a781afa007702d3001dc00ac00770ed7001dc004c00770577001dc3b6400770789001dc1e8c007705f7001dc23a400770565001dc15840077055d001dc326c00770eeb001dc0b3c007705c5001dc1f1c00770ec9001dc161400770309001dc0c2c0077024b001dc2ee400770ed5001dc160c00770637001dc1d6c007702af001dc122c007702df001dc0bd400770e59001dc019400770965001dc1ef40077003b001fc34ac007f0b21001fc0114007f0135001fc1ddc007f0063001f40116091600458185801160eb60045831b801160b0a0045876a801160612004581258011605a60045872c801160076004585dc8011600ca004584b28011609a60045830b80116092a00458249801160f12004582448011609b600458307801161d720045825e801161d7a0045813980116190600458142801161c4a0188801fc03fc007f02f5001fc107c007f02d3001fc15dc007f0565001fc1584007f055d001fc326c007f02df001fc1ddc007f0299001fc1124007f0817001fc256c007f0833001fc01b4007f0097001fc04cc007f07df001fc240407d5003b8269800ee03fa003b8773800ee0bae003b8584818f200570ed70015c004c005705770015c3b64005707890015c1e8c005705f70015c23a4005705650015c15840057055d0015c326c005705c50015c0c240057030b0015c092c005708c30015c165c00570b1f0015c3bac005702cf0015c1f1c00570ec90015c161400570bb90015c1244005704950015c160c005706370015c1d6c005702af0015c0b7c005707750015c00fc005700650015c2594005707bd0015c0114005708470015c07f4005705490015c175c0057019d0015c0984005702d10015c256c00570ee10015c00ac007700a7001dc136c00770dbd001dc3adc007701ef001dc218400770a71001dc163c00770a8b001dc02a40077003b0044c1754011300530044400ee083e003b8007800ee01ce003b833e800ee00da003a8054c0bdc015301370054c36fc14b9003b83de800ee00e2003b83a1800ee14ea003b801d802a60f6203ea8032c066c00cb01fb02a4401161d920045876c801160b06004583c4801161dae00458009801160aee004583d1801160bee004584618011611320045801f8011611d2004582b2801160eea004582b0801160aba0045864d801161dd6004581858011609220045824a801160b0a0045831b801160eb6004581578011605be004583de8011600fe004580228019612b6006587708019600560065826d801961d6e0065802a8019600ca00a982eb802a605a200a9804b802a60baa00a9802980222012f0135004bc11ac012f007f004bc003c012f00e7004bc19f4012f006d005440156083e0055803f8015601fe0055821d8015619360055858f801560b8a005583d98015613da0055802a8025e0ea6009785898025e13620097802d8025e12c2009781838025e10e20097826b8249a00cb0eeb0032c01fc00cb0ec90032c3b6400cb05830032c3b5c00cb00130032c15dc00cb07890032c1e8c00cb05f70032c23a400cb05650032c158400cb055d0032c326c00cb02af0032c1ef400cb046b0032c04d400cb00970032c014c00cb05dd0032c003c00cb00650056c039c015b067d0056c01b40151004587758011600fe00458764801161db2004582c18011601fe004583c4801161dae00458009801160aee004583d1801160bee004584618011611320045801f8011611d2004582b2801160eea004582b0801160aba0045864d801160b8a0045818480116061600458125801160b2e0045858f801160f8e004582c28011617720045876a801160c6e004583ad8011609160045816f8011605aa0045816380116033a004585db8011617ce004582a48011605a2004580fb801160fc60045820f8011601b200458022802b60b1e00ad831e802b6026a00ad826d802b60c1e00ad874c802b601aa00ad800a802b6060e08888022c01fc008b02af0022c1ef4008b043b0022c100c008b05030022c0bd4008b059b0022c27b4008b00550022c20b4008b0af30022c003c008b09790022c0afc0111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d864d800b61dd6002d8764800b60b0a002d8184800b60616002d8125800b61772002d8248800b6092a002d82c1800b60c6e002d83ad800b6055e002d8245800b605be002d816a800b6005a003d83f1800f60efa003d875b800f61336003d826e800f60d4a003d80f3800f613fe003d83bb800f61c72003d811f800f61cb2003d8164800f6060e003d8032800f60a92003d84b2800f60572003d80ce800f6008a003d84ad800f61c4a003d8019800f60076003d81f5800f60f62003d86b9800f60246003d8447828b2007702c9001dc208c00770123001dc1e74007706f705ad400b60056002d8269800b61dae002d8009800b60aee002d876c800b60f12002d83d1800b60bee002d8474800b60aca002d82b0800b60aba002d864d800b61186002d8775800b60b8a002d83e3800b60612002d8185800b60496002d8248800b60926002d8247800b61daa002d8764800b60b0a002d82c1800b60c6e002d83ad800b6055e002d816f800b6083e002d801d800b60f66002d801f800b6108e002d80fe800b614da002d8773800b612ca002d8424800b61612002d83de800b60eee002d8022800b600d6002d81f5800b60012002d8097800b601ae002d843e800b60baa002d802b800b60eaa002d802d800b601c6002d83a0800b610e2002d858b800b6007a002d80168323a00d704550035c04f400d70e770035c006400d702c90035c1f0c00d7075d0035c001400d702ad0035c29f400d70cff04b04011601f2) (ReplayFast.packedGroup 1 0x2d8015800b609a6002d876c800b60c2e002d876b800b60026002d82bb800b60f12002d83d1800b60bee002d8474800b60aca002d82b0800b60aba))))
def a5 : List (Nat × Nat) := [(21,0xc105b02bc10a03f), (22,0xc1057821407e030), (29,0x1c08d5e5d0060828410006102f014009e04901800a402200e), (34,0x3f81980c803f014409e011), (42,0x76a35797401820bc03881b80d406402780fc06e02d014807c02200e), (50,0x3b819e0c105f02bc14c091)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8710024c016c0093006d0024c05240093086b0024c1b3c009302d10024c11fc00930abd0024c1ecc00930d2b0024c1d4c0093012d0024c04fc009301390024c1dd400930ae10024c1af4009308490024c134c009309610024c0c1c009304e10024c0a141979004782b08011e05aa004783f18011e0efa0047826e8011e16a6004784de8011e03ca05de801dc00ac00770583001dc16140077003d001dc256c00770577001dc1e8c0077030b001dc004c0077003f001dc138c007708fd001dc17dc00770e2b001dc247400770501001dc008c0077090b001dc159400770561001dc011400770309001dc0b7c007702d5001dc137c00770047001dc1f8c0077077d001dc2d4c007709bd001dc078c007701e5001dc0adc00770ecb001dc396400770617001dc134c00770df1001dc291c0077099b001dc27fc0077023f001dc34ac007702f9001dc38e4007702c9001dc0c1c00770825001dc2c540077003b01f54011e09be004780158011e0b06004782c28011e007a004781678011e0576004780098011e05a600478023801260592004985308012614c60049826b80126096e00498408801261c720049852d80126050608048023c107c008f04df0023c0b14008f05770023c0c2c008f00130023c00ac008f05830023c1614008f003f0023c138c008f08fd0023c326c008f0b1f0023c1714008f003d0023c256c008f07a30023c17dc008f0e2b0023c2474008f02ef0023c008c008f090b0023c1594008f00450023c0b7c008f08710023c048c008f01490023c011c00930049002ac34ac00ab0135002ac226400ab09ed002ac015400af0ae1002bc1af400af0775002bc28b400af030702a34012611fa004982e2801260f8e00498185801260a0a00498283801260b0600498022801260b0a004980fe80126051a00498430801260bfa0049839d80126151600498183801261b7e00498153801261c720049848d83582008f006d0023c107c008f030b0023c004c008f04e30023c23f4008f05c50023c1f1c008f05770023c1e8c008f05f70023c242c008f02df0023c011c00930d2b0024c07f40093028d0024c2af4009305fd0024c0b4400930dbf0024c11540da1004780a48011e00da0047820f8011e0b8a004783e38011e0aee0047858f8011e0a12004781778011e008a0047844c8011e0d7e0047835d8011e13da004780998011e0262004781838011e102e004781f58011e1516004786848011e0eee004785598011e176a004783b482122007f003d001fc256c007f0023001fc15dc007f07a3001fc17dc007f090b001fc1594007f0561001fc0114007f030b001fc0c24007f02cf001fc0aec007f0013001fc0b7c007f02e5001fc0924007f0a45001fc243c007f091d001fc2ee4007f0beb001fc1714007f077d001fc1f1c007f041f001fc00fc008f09590023c25cc008f01d70023c0b24008f0a2d0023c38e4008f08710023c110c008f00050023c2bbc008f005b0023c1b2c008f046d0023c0b34008f04790023c37c4008f0a470023c1ecc008f0d2b0023c08dc008f022f0023c04d4008f0b0f0023c224c1515003f82bb800fe0f46003f82fb800fe1216003f82b2800fe0ac2003f816f800fe0026003f8185800fe0612003f8124800fe17d6003f83be800fe083e003f8487800fe148a003f8022800fe08a6003f800a800fe0086003f83db800fe00da003f8367800fe10d6003f8168800fe08de003f823f800fe157a003f85f4800fe0f66003f8695800fe059a003f8096800fe1836003f873980faa007b0577001ec1e8c007b05f7001ec242c007b0565001ec1584007b0045001ec352c007b030b001ec0c24007b02bb001ec004c007b02df001ec0b54007b02c7001ec00b4007b077d001ec107c007b00d9001ec00cc007b0959001ec0054007b003f001ec2524007b0249001ec2914007b090f001ec00f4008f0e390023c1ef4008f05c50023c2c7c008f01fd0023c0124008f0d2b0023c1edc008f006d0023c1b3c008f086b0023c306c008f02d10023c04d4008f03eb0023c2fa4008f09ed0023c0024008f02cd043f400fe002a003f8022800fe0aee003f83d1800fe0bee003f86a5800fe0616003f8184800fe09c6003f871e800fe11fa003f8002800fe008e003f857d800fe082e003f864d800fe1062003f81f5800fe0f7a003f801b800fe1cee003f807881aa2007b02df001ec004c007b02bb001ec0c24007b030b001ec00b4007b0033001ec2564007b0577001ec1e8c007b05f7001ec242c007b0565001ec1584007b077d001ec352c007b02cf001ec2524007b0249001ec2914007b04eb001ec13c4007b0e39001ec2cfc007b07bd001ec0124007b0775001ec3bcc007b01cf0498400ce179e003380e6825ca005b00130016c0b7c005b04dd0016c2fac005b01f70016c2d4c005b09bd0016c0794005b02490016c32ec0bbd002b8167800ae0aee002b83d1800ae0bee002b815d800ae0026002b816f800ae05ae002b86b1800ae00fe002b8184800ae0616002b82c2800ae1216002b8695800ae14de002b855e800ae0aca002b82b0800ae14e2002b826e800ae17d6002b80f3800ae16a6002b80f1800ae03ca002b8124800ae1cb2002b82ef800ae19760eca8009c0b7c0027048b0009c3b2400270ed70009c3b64002703090009c0c2c0027075b0009c1e24002706370009c161400270ed50009c123c002704950009c12440027024b0009c171400270bb90009c1f1c00270eeb0009c004c005705770015c1e8c00570b1f0015c17dc005708e90015c230c005705650015c165c005705610015c15740057002b0016c134c005b002d0019c0b5c0067007d0019c1df400670eb70019c1374006706a50019c191c006701e70019c1ddc0067023f0019c1514006702d10019c0bdc00670e590019c163c006700650019c1524006709650019c06740067007f0019c256c006708470019c35b400670033001ec3b9c007b0861001ec36fc007b074b001ec320c007b044b001ec05c4007b0179001ec0b640121) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d8499800f6000e0ea88015c0aec005700130015c0b3c0057002b001ec15e4007b057b001ec15f4007b057f001ec2e5c007b099d001ec365c007b0bad001ec10ec007b0083001ec023c007b095b001ec07dc007b02c5001ec00ec007b0961001ec24cc007b0593001ec105c007b0039001ec1d24007b0ba701d0400ee0af6003b85fd800ee039e003b80d1832920057002b001dc15dc007707a3001dc17dc007702bb001dc004c007702df001dc0c2c00770583001dc16140077090b001dc011400770565001dc00f40077095b001dc008c0077003f001dc138c007702ef001dc23f4007705c5001dc326c007707c7001dc00ec008709590021c010c009300470024c107c009304530024c00540093) (ReplayFast.packedGroup 2 0x3d82bb800f60f46003d82fb800f60ade003d82b5800f60ace003d815d800f60026003d816a800f60af2003d82bd800f6133a003d86cb800f61726003d85d6800f60102003d8041800f612b6003d816b800f603fa003d864f800f6070e003d81c2800f6058a003d801d800f60722003d8081800f60686))))
def a6 : List (Nat × Nat) := [(9,0x6082bc10a03f), (21,0x17401fc0cc064030415e07e02000fc052011), (22,0x19e0cc062830415e0ad04f824008a03f), (25,0x1c5067830417c0ac04f8274120084), (29,0xe2030415e0a804f8264120084), (30,0x17403880fe06603201820af03f00fc050011), (35,0xc680e506603141820af04e024010802c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55801f8015612b2005582bb801560f46005582fb801560056005583ab801561216005582b2801561a96005581858015606120055805980156016a0055862f801560576005580098015605be0055802a8015e09fe005782808015e11fa005781248015e008e005782e28015e1936005783e38015e00ae00658032801ae00d6007d84b5801f60eea007d8163801f60132007d83bb801f600fa007f81f5801fe1c9a007f84b0801fe1c7a007f826b801fe16c6007f849c801fe0a86007f86ee801fe1b7e007f83d8801fe10ee0e38803ec15dc00fb07a3003ec17dc00fb002b003ec1d5c00fb090b003ec159400fb0013003ec00fc00fb0055003ec0aec00fb030b003ec011c00fb0057003ec019400fb006b003ec1dd400fb096b003ec0be400fb0959003ec005400fb08fd003ec326c00fb0309003ec092400fb0d4b003ec02c400fb00b3003ec317c00fb02df003ec002400fb0873003ec34ac00fb028d003ec24e400fb0045003ec1ef400fb0ef3003ec305400fb0e5f003ec0bb41621006b82bb801ae0eae006b847e801ae1936006b8185801ae0612006b8124801ae12b2006b8059801ae18be006b816f801ae00d6007d84ad801f61d66007d8760801f61c9a007d871c801f607d6007d80e9801f615f6007d85f6824e200d704d30035c1d5c00d706170035c23f400d705c50035c1f1c00d7030b0035c142c00d703090035c092400d705090035c15dc00d707a30035c17dc00d7090b0035c159400d70d4b0035c02cc00d700b50035c0b7c00d702c70035c18a400d70ce50035c38c400d704db0035c14ec00d702430035c1bf400d701db0035c06bc00d70e390035c389400d70db10035c153400d70cf50035c212400d70a8b0035c246c07d5006582b28019600260065816f801961442006580f98019603ea006584ad8019619ca006584b580196013a0065826d80196097a0065801e83aea00af0577002bc00ac00af0757002bc015400af08fd002bc326c00af0013002bc0aec00af030b002bc1e8c00af05f7002bc242c00af0565002bc011c00af003f002bc256400af0c5f002bc0b7c00af00570032c284400cb0a210032c24e400cb095b0032c339400cb096b0032c011400cb009d0032c136c00cb04bd0032c21c400cb0e2f0032c01b400cb02d104c74015e007e005780098015e0576005780158015e0eae005781858015e0aee005783d18015e0bee005784858015e0aca0057802a8015e008e0057820f8015e11fa0057864d8015e0612005781248015e0a02005784ac8015e1a96005780588015e01660057862f8015e05be005782a48015e0bc2005781668015e05a2005784c78015e00da005780388015e0d96005783a28015e1102005780028015e07d60057815a8015e0f620057872c8015e1272005784b58015e058e0e3c802ac00fc00ab02cf002ac256400ab0577002ac1e8c00ab05f7002ac00ac00ab0757002ac242c00ab0565002ac0c2c00ab00b3002ac02d400ab0013002ac0b7c00ab04e3002ac17cc00ab04ef002ac015400af00570032c2ffc00cb0bf70032c1dd400cb009903bb4015e0eae005784878015e0b8a005783e38015e0aee005785228015e059e005783d18015e0bee005786a58015e18be0057817c8015e17b2005785dc8015e1a56005786328015e12720057807f8015e1516005783de8015e124a005780a48015e1252005783e980faa00ab0565002ac1d5c00ab0013002ac0b7c00ab0a21002ac256c00ab0ce5002ac25ac00ab009d002ac12f400ab04d3002ac14ec00ab0707002ac078c00ab0ae9002ac3a9c1525004984b08012614520930801fc2564007f0577001fc1e8c007f05f7001fc00ac007f0757001fc242c007f0565001fc1584007f030b001fc02cc007f02bb001fc004c007f02df001fc1dec007f0d99001fc07e4007f003f0024c256c00930a210024c010400930049002ac141400ab04e3002ac2f5c00ab0bdf002ac318c00ab050d032c401260aee004983d1801260bee00498015801260eae00498485801260aca004983ba801260132004983bb8012609b600498009801261442004980fc8012609aa004981858012606120049816f801260092005580e780156181e0055802a8015e0492005782858015e1cbe0057839a8015e1862005785078015e129e005780f68015e1d5e005784f08015e034a0a40802ac073c00ab04d5002ac138c00ab0a53002ac252400ab0de7002ac065400ab094f03304012600260049851080126002a004980fc8012609aa00498015801260eae004981858012601660049805a80126015e0049862f801260aee004983d18012605760049816f8012612c20049820b801260086004982718012617e2004985ef8012605ca004984878012618d60049849c8012610b600498724801260f2a004983dc80faa0087050b0021c27741a49004184ad801061442004180fc8010609aa0041818580106151e0041875980106195a00418160801060a16004182828010613ba0d24801fc1594007f0561001fc1dec007f01f9001fc1354007f0757001fc004c007f02df001fc0b54007f02c7001fc0284007f009d001fc3394007f096b001fc136c007f04bd001fc0774007f0b33001fc00f4007f0a0f001fc3aec007f049d001fc2df4007f01ef001fc2e3c19cd003d825e800f60bca003d80f6800f6095a02148015c15dc005707a30015c17dc005702bb0015c004c005702df0015c0b540057002b001ec00f4007f0309001fc0c2c007f0583001fc1614007f0d4b001fc242c007f0045001fc2844007f0565001fc1584007f077b001fc1354007f0d31001fc2fbc007f01f9001fc3494007f04bb001fc326c007f0e2b001fc0924007f0507001fc1414007f02b3001fc2774007f0735001fc1ef4007f0991001fc0b04007f0a0f001fc1dd4007f0e3d001fc029c007f091d001fc1ddc007f07cf001fc136c007f0b8d001fc07b4007f0241001fc1cb4007f02c9001fc0754007f0263001fc217c007f0641001fc1a5c007f0041001fc0b0c14f1) (ReplayFast.packedGroup 3 0x109002ac016c00ab0871002ac1f6c00ab0dd5049c400761382001d844b800761596001d80818007600da001d84b0800760566001d8001800760fbe001d84d2800760e2a001d82ab80076003a005580d08256a007f0577001fc1e8c007f05f7001fc00ac007f0757001fc242c007f0565001fc352c007f030b001fc0c24007f00b1001fc02cc007f00af001fc317c007f0013001fc0b7c007f02d5001fc2564007f003f002ac015400af0239002bc08cc00af01fd002bc1f8c00af0d2b002bc107c00af0015002bc20ac00af03eb002bc2a0400af0e4d002bc270400af0acb002bc040c00af0961002bc01b400af02b3002bc1f7c00af09a5002bc294c00af07b1002bc007400af0249002bc38f41271))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a3002ac17dc00ab002b002ac1d5c00ab090b002ac159400ab0561002ac352c00ab030b002ac02c400ab00b3002ac02bc00ab0c5f002ac0aec00ab0013002ac0b7c00ab02d5002ac08e400ab01f7002ac07e400ab01fd002ac1f8c00ab0973002ac1dec00ab0d2b002ac107c00ab04e3002ac23f400ab0c9b002ac007400ab03eb002ac21b400ab) (ReplayFast.packedGroup 0 0x2ac00fc00ab02c5002ac15dc00ab))))
def a7 : List (Nat × Nat) := [(14,0xba0554060827410807102680f006002d0148080022004), (21,0xba00fe06603201820af03f010007e011), (30,0xbe05e02ec16e0b0057829811603a), (31,0xba00fe06603201820af04e01f807e011), (32,0xba01c5064030416e0af054824010801e), (33,0x1d00e506403141700b00548260120084), (36,0xba00d80640304150094048021003c018), (42,0xba00fe06603201820b105781f807e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97801f8025e01220097805b8025e1ca60097805c8025e07d6009780838273a012307570048c0204012305c50048c0c2c012303090048c0c1c01230d0d0048c340c01230b6b0048c341c0123030d0048c19441c69008f820b8023e1902008f863f80faa011309590044c1d5c0113030b0044c13c4011304eb0044c3b54011309610044c28b4011304d70044c204401130b6d04b94020606160081847e80206121e008183c48138a00ff0757003fc0c2c00ff02bb003fc15dc00ff07a3003fc17dc00ff090b003fc159400ff0561003fc1dec00ff0939003fc019400ff05f3003fc0b1c00ff0773003fc343400ff02fb003fc366400ff044d003fc2db400ff0cab003fc157400ff022d003fc08e400ff0225003fc01fc0103048b0040c24d4010307890040c3b54010308c30040c123c010305c50040c2c7c01030e1f0040c2edc010305970040c1f1c010304030040c0204011309590044c36dc01130d810044c24ac011300c50041402060eae00818185802060be600818163802060aee008183d1802060bee00818485802060aca008183b9802060ac2008186cc80206089a008183bd8020609aa008185b6802060576008186558020606120081862f80206002a00818040802260106008986c0802260162008984568022601360089804f8022613960089829d802261bee0089817e80226176a008985cf80226035a0089842c8022603be008985e5802261b4a00898296802261516008982cd8022619660089817f802260586008980958022605a20089843781b1a010705610041c157401070c5f0041c02dc01070d9f0041c10e401070c8f03ba40206017200818446802060aa603ea803fc089400ff023b003fc08e400ff022d003fc1d5c00ff0939003fc343400ff02fb003fc2db400ff0577003fc1e8c00ff05f7003fc242c00ff0565003fc158400ff0cab003fc157400ff030b003fc317c00ff04e3003fc00cc00ff090f003fc13b400ff04ef003fc318c00ff0e4b003fc252400ff0959003fc171400ff0d47003fc38e400ff07c7003fc212400ff0a8b003fc046c00ff07f106a2401960eae00658185801960612006581258019604920065850a80196176e00658032801fe0472007f8112801fe1882007f8601801fe18a606fc8032c141400cb050b0032c13fc00cb04d50032c228400cb07290021400b60aee002d83d1800b60bee002d8485800b60aca002d82b0800b60ef6002d849c800b6005a006580fc8019605aa00658686801961b32006582268019609aa006585b6801960576006586558019618be006582ae8019600d6006586a5801960616006584ad801960c520065802a801960be6006585dc8019600ca007f803e801fe0996007f8260801fe099e007f825c801fe185e007f8508801fe17e2007f8664801fe09d6007f8671801fe042e007f8482801fe0aa2007f84b9801fe190e007f83bb801fe017e007f85c88256200cb09390032c343400cb044d0032c15dc00cb07a30032c17dc00cb090b0032c159400cb030b0032c0acc00cb048f0032c019400ff0a11003fc332400ff00b902a8401f61772007d82b0801f60aba007d84ad801f60ef6007d80fc801f61b32007d8226801f609aa007d817d801f60576007d8655801f618be007d832e801f61952007d84a2801f61d86007d8166801f61766007d8631801f616e6007d85c5801f61b9a007d8271801f609c2007d8293801f61812007d8677801f6159a007d84c6801f604f2007d8327822f200cb06b30032c1ad400cb00190032c042407d5005582bb801560f46005582fb801561a9600558035801560c5200558485801560aca005582b0801560ef6005580fc8015609aa005586cc801560576005586558015618be00558185801560a1600558282801561a4a005584c8801560566005583ba80156103a0055805c801560d660055835a8015600320055808480faa005b0b6d0016c15dc005b07a30016c17dc005b090b0016c1594005b05610016c1574005b030b0016c0aec005b02df0016c004c005b003f0016c2fbc005b00330016c142c005b05050016c264412d5002b8015800b60eae002d8035800b60aee002d83d1800b60bee002d8485800b60aca002d82b0800b60616002d8184800b60166002d805a800b618be002d815d800b600aa002d8032800b60efa002d802b800b61272002d80168256a00d70a810035c14a412b900658022801960aee006583d1801960bee006586a580196061600658184801960f7a00658032801ae0f62006b8294801ae0bf6006b80a4801ae0ee2006b8500801ae0ada006b83d9801ae1132006b809681af200cb077f0032c0fac00cb00cd0032c042400cb08230032c226400cb014904104015e0aca005782b08015e0efa005783ab8015e06160057816f8015e05aa005781638015e013a005786728015e12d60057825e8015e1d3a005786de8015e03c6005782698015e1d4e0a92802ac0b3c00ab0055002bc00fc00af0577002bc1e8c00af05f7002bc00ac00af0757002bc352c00af00b3002bc02bc00af0c5f002bc0aec00af0013002bc0b4c00af0065002bc34ac00af001d002bc015c07d50065826f801960aee006583d1801960bee006583ab801961216006582b2801960616006580098019600ca006b8163801ae0142006b8672801ae12d6006b825e801ae09a6006b8035801f60e0e0b5c8035c25ac00d704d30035c1d5c00d7030b0035c0b7c00d70e310035c202400d709070035c1cf40ca100658162801960aee006583d1801960bee006583ab801961216006581858019600260065816f8019612b600658515801961442006580198019612e600658271801961b8a00658629801960eee006586188019601320065871c801960ca2006587168241a00af0009002bc107c00af02d3002bc15dc00af07a3002bc17dc00af0757002bc242c00af00b1002bc02cc00af0c5f002bc0aec00af086d002bc042400af005b002bc21c400af07db002bc2d2c00af0939002bc256c00af0973002bc312c19b1) (ReplayFast.packedGroup 3 0xa784b48029e013e00a784e58029e034600a780e78029e1bf600a785aa8029e041e00a7824f81c3200f3043d003cc1d5c00f30577003cc1e8c00f305f7003cc352c00f3006b003cc020400f3030b003cc0c2400f30c5f003cc029c00f30d0d003cc0c3400f30045003cc02a400f303eb003cc17ec00f307b1003cc005c00f30c81003cc046400f30981003cc00dc00f300790056c10cc015b08d50056c1adc015b0415071f402a60f4600a98573802a6019a00a98065802a601ea00a984c0802a60f2a0d7c8053c10f4014f044f0053c02dc014f0e530053c02e4014f03eb0053c041c139d009783ab8025e1c720097821e8025e0aee009782278025e058a0097815d8025e1956009782ae8025e18be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x97820b8025e058a009783598025e0f1e009780178025e0586009782c98025e057e052c8047c074c011f0bf9067b401e6087a00798167801e60eae007982bb801e60f46007982fb801e61216007982b2801e6057600798655801e60aba0079862f801e61c7200798047801e612c20079826b801e6012e007983b9801e600f200a7816f8029e115a) (ReplayFast.packedGroup 0 0x9784b08025e000a))))
def a8 : List (Nat × Nat) := [(21,0x17401fc0cc064030415e07e03880fc052011), (22,0x1c507f03301900c105782780fc0710270104050011), (42,0x38a0fe07283301900c105782000fc07102080a003e011), (43,0x35819701820af02080fc05801f), (50,0xe506783201820ae054827c120041), (53,0xaaa1c507f033019007e), (60,0x2fc03f81c00cc06403040fc041014807402200e), (62,0x18d01fc0e406783301900c506082bc14809e04401c409c04101f00a002200e), (63,0x1fc0cc06403041620ae04f81f80e204e02080a002200e), (64,0x35707141980c8), (65,0x18d02800c104a022010004101f00f006001e), (68,0x5d006a83301900c10480104038018), (71,0x5d007f03841980c8062830417c0b704f826406c01e), (72,0xed40fe07003301900c10578240102041), (75,0x17401bc0be050027c13003c01c00c005202000e804401c00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13d83b8804f60b2a013d81f1804f60ffe013d8156804f603fa013d8146817f20273021d009cc00cc02730959009cc28840273030b009cc0c2402730249009cc2edc02730e5f009cc258402730417009cc24cc0273053f009cc010c027308f1009cc159c02730563009cc150402730139009ec1db4027b0d39009ec011c027b0443009ec0014027b0565009ec261c027b0ca1009ec1ef4027b0831009ec1fbc027b0037009ec0afc027b0a65009ec1a14027b07e1009ec0b0c027b0c7f009ec1bb4073d01398499804e612b2013984b0804e6061601398283804e60a7e013982a0804e6061201398229804e6002a0139809b804e60ef6013982b0804e60aca013984c3804e60bee01398650804e60f46013983db804e6006e013983b1804e6058601398330804e603a6013983f0804e617560139855c80e02008705050021c1354008701f90021404de12b20137800a804de08a601378499804de12c201378221804de000a013785bb804de1d520137801b804de057e013783b1804de05860684809ac14fc026b0541009ac15dc026b07a3009ac17dc026b0987009ac1594026b0561009ac1574026b003f04b2404be0a0a012f826a8010a025b0bb70096c2884025b0c050096c2fb4025b0bd30096c1994025b012d0097c292c025f01ab0097c12c41989012d85da804b61672012d80dc804b60c7a06808095c28840257030b0095c0c240257021d0095c0744025701fb0095c33a40257011d0095c097c025702670095c2ee402570cb50095c19940257053f0095c092402570e5f063e40476043a011d80e88047601e2011d812e828fa0213030b0084c0c24021302470084c09140c9d00f78185803de061200f78270803de053a0b3c807ac0a3c01eb028d04234018e0a92006385378018e051e006385dc8018e0aee006385a7823f200a704490029c17ec00a706190029c018c0ff5002780298009e004e00868052c1594014b07770052c297c014b07750052c02940ee500f382bf803ce061200f38122803ce048e00f380a9803ce029e00f38222803ce059e00f38278803ce09da00f38275803ce09ce00f38272803ce057e00f3854c803ce03fe00f38382803ce1c4e00f38246803ce096200f38254803ce0dfe00f3833b803ce165200f38658803ce109600f38159803ce052200f38472803ce0ca600f3852f803ce061a00f38460803ce197e00f383ff803ce026206cc8078c074401e301fb056d4039e177e00e7866a8304201c7045b0071c11740d9100d980bf8036602d600d9809880366088a00d987698036611be00d9817f80366022600d9834880366107e00d981818036608ae0c94806bc138401af029d06d8403560eae00d5829f803560a8200d5818480356043e00d585e0803561cbe00d5805a803560dfa00d582808035603a600d581518035616e200d58603803560cca00d5861c8035618fa00d580dc80356095200d585da80356035a00d5827c8035609e600d585ee803560cce00d58319803560cea00d5838c80356053600d5868c80356168e00d5818680356046600d5833b81932019707570065c150401970c5f0065c141c019705090065c161c01970e3b0065c0a7c01970a350065c342401970bbb05a2402fe141600bf82b3802fe0ac600bf83ab802fe197200bf86e4802fe0ac200bf8650802fe130e0564805ac07341b8d002385058008e0ace002382b18008e089a002383ab8008e18be0023817c8008e0a52002384d48008e0bf60023800c8008e01660023809d8008e0206002385a88008e0572002384ba8008e0d76002382158008e029a002380a48008e02a2002380b58008e15fe002383538008e17360023833e8008e1d6a002381598008e00e6002382098008e0bba00238011802d6016a00bf83bd802fe0b5200bf841c802fe0ac200bf8650802fe17b600bf84c381592004702b90011c282c004705670011c1134004707570011c317c004705ad0011c1dcc0047083d0011c1574004705650011c29cc00470ca10011c23a4004708c10011c39ac004709870011c256400470bbf0011c0cb400470023005fc0ca4017f0a2b06e3402d609aa00b582ee802d605a200b5875a802d6086a00b5820d802d6059600b58505802d60ace00b583ab802d6061600b580fc802d60e4e00b58692802d60e5e00b5834d802d617b600b585d9802d60aee00b58540802d605ea00b58144802d6191600b5805a802fe14e600bf83da802fe0aba00bf804c816ba016b0331005ac186c067d00b3800c802ce027600b38081802ce0d6200b380a481aea0143050b0050c14140cb5009d82b0802761416009d82b38027605aa009d816f802760142009d804e802ce0b5e00b38056802ce0b4e00b3825e83af2015b0a0b0056c159c015b05610056c16b4015b05af0056c169c015b04bd0056c368c015b0dab0056c069c015b0bb50056c283c015b01ed0552402a60b0e00a98184802a6061600a98067802a6019a00a98294802a6010200a981fb802a6075e00a982e2802a6163e00a9864d802a6021200a98099802a60c2a00a983d5802a613ee00a980a481af2014f02cf0053c029c015300a90056c026c015b03d70056c0f64015b01030056c04c415c100a981d5802a6075a00a98081802a602620ae08053c398c014f009b01d34028e000a00a3805c8028e017600a380608028e0d6a00a383598028e0d9a00a385788028e01de00a381f28028e026203e68047c113c011f07570047c15dc011f07a30047c17dc011f090b0047c1594011f07730047c10f4011f02cf0047c0aec011f05610047c32ac011f055d0047c01ac011f00810047c1714011f07c70047c0c2c011f03090047c317c011f02df0047c02d4011f08ad0047c25a4011f0d810047c026c011f009f0047c272c011f00a30047c134c011f01d30047c30c4011f04db0047c023c014f09610053c025c014f00150053c005c014f09990053c1df4014f03eb0053c0ac4014f0ad70053c3794014f0a8b0053c124c014f04950053c251c014f09c70053c08041469) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xff8185803fe061200ff862f803fe061a00ff821e803fe1c3600ff8686803fe016e00ff8060803fe018600ff807e803fe11b600ff83c0803fe0b1600ff8004803fe01ba06cc807ec16a401fb05ab007ec01ec01fb043d007ec386c01fb00b7007ec030c01fb00b9007ec27a401fb055f007ec003c01fb0407007ec002401fb0003007ec001401fb083f007ec289c01fb06f1007ec2ad401fb041302ee403ee09ba00fb80fb803ee16a600fb84de803ee03ca05de8007c16a4001f043d0007c16ac001f09e90007c386c001f00b70007c02e4001f00c10007c1a9c001f0b770007c217c001f06cb0007c1024001f000f007dc167c01f7040f007dc284c0bb900f9807e803e601f600f9807c803fe01fe) (ReplayFast.packedGroup 2 0x4fe1062013f85bb804fe0b3e0a12809ec1b2c027b086d009ec0b34027b0df103ff403fe11e200ff82b3803fe0ac600ff82af803fe0aba00ff82b0803fe0aca00ff84c3803fe0fea00ff84a9803fe0fe600ff82d4803fe0b5600ff803d803fe13d200ff829f803fe0a82))))
def a9 : List (Nat × Nat) := [(7,0x2fd1744b500ac0540270100050022810407c0300100048022008), (17,0xef06082000e204d02080c005a011), (19,0x13605b00f807003701900a4032007), (33,0xe506403141820af0548260120084), (41,0x6b10e284b00cc04d01d80c005a024), (49,0x38a0cf05f02c015e0a604702100fc070), (71,0xfe07083301900c105701f808203f014807402200e), (78,0x5f90e283501820b8057829813c086042010407e01f), (80,0x1ca0c505c02c01520a6), (81,0x2820f8078033019004501c00c0052024010006402200e), (82,0x32e04d81740b605702a0070016), (83,0x1f00f006603201740ae04c020009004101f80c0052024010006402200e), (84,0x174038a0f807803301900ae04001e00920300148080022008), (86,0x2fc87141a80c105f029813208402080e806c02e), (89,0x8003881b809a030016808002200e), (90,0x3fc1a80c104f827411c084), (95,0xaaa0e506081c4082031), (101,0x1dac1fe0f0072835018a0c104e01e0082030), (106,0xff07c03c01ca0e106a03141820a804f8238108041), (107,0xe283fc1fa0e5070035018209c), (108,0xba417107f83b81bc0be04e026010007d03c81c40c2029), (113,0x5e0100079034015408a038), (115,0x1fe0e406a033c18a0be050027c122084), (120,0x7703781820be057827c122084), (121,0x5c41c00d5062830417c0ba05b02b815a0a004d825c12208e04201e4052024), (122,0xe7e0ef06782bc0fc070), (123,0x1c507f83f41e00e4067830417c0ac), (124,0x1ca0cf066032018a0c1057814409e011), (125,0xe506603141820af0568270120084), (126,0x2fd1744b500c805602a0138098040014008a04101f0080024011), (127,0x2e887141ca0cf06082b015009c04c010407c011), (132,0x38a0f007003541a2090), (142,0xee06783041600af04f824410804f), (149,0xe2833c1820af054027c122084), (150,0xea06a033c17c0b005782b01500a004f8270130084), (151,0xe506403141820b00548260120084), (154,0x1c507f03941820af04e02400fc03f), (155,0x2e8037817c09f04e026011c05001800b4052011), (156,0xba01c5072833c1820af056027c120084028013c060011), (158,0xd62128067830417c0af04201240700300148090022008), (159,0x5a80880270108050027811406002d0100048022008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ed0072c1e6401cb05770072c087c01cb0bbf0072c039401f3023d007cc0a8401f3029d007cc01ec01f30625007cc159401f30e4b007cc08ec01f30adb06a440396061200e5818580396048e00e582c0803960bb600e5820b803961a1a00e5808980396103e00e5870980396049200e585df803960b0600e5821f80396057600e583358039605fe00e58072803e60aea00f9808d803e6183a08528072c0c2c01cb03090072c092401cb0bbf0072c13bc01cb04ed0072c091c01cb05810072c138401cb0e850072c346c01cb05130072c042404d5007b876a801ee142a007b8635801ee0616007b8184801ee048a007b8123801ee05ca007b8272801ee12c2007b821f801ee082e007b8460801ee0bee007b8650801ee0f46007b802d801ee05da007b83cc801ee140a007b82bb801ee0b0e007b85df801ee0226007b840f801ee0f02007b82c5801ee00f600e5810f80396000e00e583a68039615b600e5863a803960aea00e586b38039615b208ec803dc044c00f70417003dc08ec00f70225003dc198400f70665003dc0b0c00f702bf003dc214400f70039003dc363400f706ab003dc15d400f70999003dc2b6400f702b1037f4016e082e005b84908016e11ba005b83c08162a00870bb90021c2884008705810021c0874008705830021c0c2c00870bb70021c010c00b70ceb002dc09b400b705f1002dc32bc00b70251002dc193c00b70df9002dc334c00b70be9002dc152400b70239002dc2f4c00b70665002dc12c400b704a305074010e14420043810e8010e19ae0043811c8010e180a004384d182f4a0007030b0001c0c24000702490001c32ec00070a210001c087400070bb70001c397c000700030021c24cc008709590021c25840087053f0021c0aec00870043002dc150400b700fb002dc23c400b70567002dc158c00b70505002dc141c00b70501002dc03e400b70139002dc0b5c00b70a71002dc245c00b7012d002dc158400b701d3002dc159400b70987002dc17dc00b707ff002dc1f8400b707a3002dc0a3400b705fd002dc330400b7098b002dc0c1c00b70575002dc35640b0d000381858000e14420003810e8000e0612000381248000e176e0003872f8000e0a7e0003815d8000e00860003865d8000e0a820003807d8000e11e2000382b38000e0ac6000382af8000e0aba000382d48000e0b56000382b08000e00f6000382b28000e130e000382fb8000e0f460003807f8000e01f20003802d8000e080e000380048000e000600e5800280396107e00e585138039606aa00e58229803960f7a00e582ee8039601ca013b809e804ee0b4e013b826d804ee180a013b8164804ee03a6013b873b804ee1232013b809d804fe0aea013f83ff804fe054e0cbc809ec0054027b007b009ec3224027b006104cf4016e0616005b82a08016e0a7e005b807f8016e01f2005b84788016e0ace005b82b18016e0abe005b82ae8016e0ac2005b82b28016e130e005b83fa8016e12a6005b82fb8016e0f46005b82008016e0fee005b83f98016e1442005b810e8016e0612005b81248016e176e005b872f8016e0576005b80218016e0b52005b865d8016e01f6005b82d58016e00f6005b84f48016e0a02005b827f8016e027a005b802d804fe029e013f8038804fe027e0141816480506180a01418096805060b4e014180fe805060ffe0141840380506102e014184df805060d7a0141843180506060e014180a4815d2027b00ff009ec0c2c027b0a21009ec0874027b0309009ec0924027b0bb7009ec397c027b053f009ec0aec027b0043009ec23c4027b0567009ec158c027b05a9009ec32ec027b0541009ec03ec027b05ab009ec01ec027b09e9009ec1574027b0141009e403fe0aba00ff82b0803fe0aca00ff84c3803fe0bee00ff83d1803fe061600ff8510803fe043a00ff8184803fe049200ff85db803fe1cbe00ff829f803fe057600ff8021803fe197600ff82a0803fe01f600ff82c1803fe1cb600ff807f8052e1d6a057680a0c15840283056500a0c261c028305f700a0c1e8c0283030b00a0c28840283021d00a0c0c240283024900a0c2edc02830e5f00a0c14fc0283004300a0c32ec0283054100a0c03ec028308f100a0c159c0283056300a0c157c0283050500a0c14240283050100a0c13fc028302c900a0c3b8c02830bed00a0c2f4c0283066500a0c04b4028307e100a0c16bc028301fd00a0c10ec028307ff00a0c1b340283013100a0c161c02830c3d00a0c0aac0283028f0621404f60616013d82a0804f60a7e013d807c804f611e2013d82b3804f60ac6013d82af804f60aba013d82b0804f60aca013d84c3804f60fea013d84a9804f60bee013d83d1804f60fe6013d8510804f6043a013d8184804f60492013d85db804f61cbe013d815d804f60086013d82d4804f61976013d807d804f60b56013d803d804f613d2013d809f804f60282013d8036804f6060e013d80a4804f60aea013d8559804f60f02013d82c5804f614ea013d809e8052e0b0e014b821d8052e1c52014b82d78052e03a60c4a80a4c32ec02930bb700a4c140402930a2100a4c0874029304e100a4c26bc02930cbd00a4c2d2402930bbb00a4c09fc029301d300a4c2994029304f900a4c255c0293070300a4c0a3c0cd501418184805060616014181248050619760141803d805060ac2014182b280506130e014183f98050611e2014182b3805060ac6014182af805060fea014184a9805060a820141829f8050601f20141809f8050600da014180a48050602460141802d805060bee014183d1805060fee01418177805060282014b82c58052e0f02014b85598052e0c12014b82ba8052e0ffe014b81538052e03fa014b8146817f20283056100a0c159402830b4100a0c261c02830a2100a0c08740283030b00a0c0c240283024900a0c2edc02830e5f00a0c32ec028308f100a0c159c0283056300a0c157c0283054100a0c14a40283013d00a0c10ec0283044300a0c16bc0283083f00a0c312c028308bf00a0c074c06ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd4900a4c183c029300c100a4c242c02930e8300a4c15940293056100a4c1dcc0293055d00a4c1dec0293077d00a4c21340293096500a4c001412c10141811480506047a0664809fc14741bc50139809c803e202770a0f009dc12cc0277026f009dc20340a9d01398246804e6094601398137804e60a3a0de2807fc317c01ff0bc7007fc2efc01ff0b73034e403e604da00f98135803e6096600f982518283a01cb0ed50072c0c2401cb030b0072c091c01cb05810072c256401cb05db0072c258401cb04170072c160c01cb0c6b0072c343401cb05f70072c1e8c01cb05870072c044c01cb081f0072c384c01cb0a150072c328401cb02450072c092401cb09490072c0b9401cb0cbf0072c24cc01cb) (ReplayFast.packedGroup 2 0xa4c0c2c029304ed00a4c05040293063900a4c13c40293072500a4c12340293030900a4c09140293024700a4c092402930ed500a4c2524029304e700a4c317c0293066500a4c2dbc0293023900a4c0734029301d100a4c364c0293089f00a4c23b402930b2b00a4c25340293070500a4c18b402930b2900a4c02dc0293))))
def a10 : List (Nat × Nat) := [(1,0x1c5072833c1820af04f821009e011), (33,0x7141c80d406782bc15009f04e024010804e), (45,0x19741980c804001840bc03c01c0074032011), (61,0x65d2e807141c80d5067830414009f04c020008203c018008003a011), (114,0x1ac4ba01c507c035413e09c04c017c09c011), (124,0xee06f034019e09b04b823810804e), (127,0x10107e03bc1c80e00678304082030), (156,0x1bc0d00678330136097047021c10804e), (157,0x1bc0d6068033c19009b047021810804e), (158,0x2500ec05a02900e804401c00b), (159,0xef066032c13608a), (160,0x4041bc0c104f825811c041), (164,0x7141f40f807b03c01d80e806f03541820be05702a814c09f04d825811c0880438200082030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71d0079c056401e70b5d0079c090c01e702cb0079c1c1c01e70c5d0079c0b4c01e70b290079c0bdc01e700ff0079c27e401e7016b0079c230401e705f70079c1ffc01e707a30079c387c01e706bb0079c161c01e701550079c03cc02db08cf0311405ae0aca016b8052805ae0ac2016b8452805ae011a016b83658366201ff0cbf007fc160c01ff0581007fc03fc02d7064b00b5c09a402d7050302a7405660e3a015986328056611da015981858056606120159812280566048e015981248056618be0159816e8056609c2015986a480566016e0159848580566018e00a480a9c160402a7094900a9c04e402a7010900a9c33a402a7058300a9c23b402a7030b00a9c32fc02a7030900a9c092402a7024500a9c3b5402a70a1500a9c283c02a7014d00a9c074402a702e300a9c13bc02a704ed00a9c091c02a704e500a9c343402a7021f00a9c086402a7022100a9c088c02a7022900a9c089402a7015900a9c140c02a7099700a9c153c02a70d2700a9c054c02d70a3700b5c1bfc02d70b1b00b5c2d3402d7051f00b5c198c02d7094d00b5c12a402d70d4900b5c2ca402d7090b00b5c31e402d7056503b940566044a01598114805660446015981108056604320159810f8056611da0159876a80566141e015980e8805660616015982778056609da0159818480566048a01598123805660492015984a48056609ce0159827280566176601598381805661a1601598346805660c96015980a9805660dfe0159858d805660cc6015984a680566096201598254805661a92015985948056612160159863c805660aca077280a9c23b402a7030b00a9c13c402a704eb00a9c0c2402a7024500a9c091c02a7024900a9c317c02a70e8700a9c250402a7093d00a9c253402a702bf00a9c1c7402a70d4900a9c02dc02a7090b00a9c031c0149014d80e88053609ca014d812a8053604b2014d82598053604a6014d80a4805360cc2014d84e1805361766014d810f805360446014d8114805360dfe014d852a805361a16014d832b805360e1e014d838981a6202730ed5009cc28540273030b009cc0c2402730245009cc091c02730249009cc160402730949009cc139c027304e5009cc0b1c02730d0d009cc32fc02730583009cc04e4029b014900a6c052c029b0a0f00a6c0544029b04b500a6c094c029b04ab00a6c053402a7066100a9c08e402a701cf00a9c073402a701d100a9c178c02a7023d00a9c335c02a70c6b00a9c1bfc02a7066f00a9c18b402a7015300acc192c02b30b2900acc056402d7060f00b5c12f418b1015981858056606120159812280566048e015984a6805660492015985d9805661a16015982788056609ce015982728056618be01598380805661c12015980ab805661216015982b2805660ac2015983b9805660aba015983be805661b02015984b28056612c2015984ac80566002a015987248056601060159820b805660ee20159805e805660f76059480abc17dc02af0d4900abc1e8c02af0eb502bb4054e0616015381848054e0492015385d98054e1daa015385078054e09de015382768054e048e015382738054e0d1a015386a38054e1b22015383818054e177e05f480a6c094c029b030b00a6c13bc029b04ed00a6c2524029b04e700a6c0b7c029b01cb00a6c087c029b021d00a6c0864029b021b00a6c0884029b022900a6c0894029b0c7b00a6c1cc4029b02cb00a6c053402a7070303464053604a6014d8184805360616014d8123805360492014d83258053202a3026f00a8c20340a9d014d84f1805361a4e014d8185805360612014d812280536048e014d8124805361daa014d862f80536096a014d8255805361652014d8519805360c5a014d86a4805361216014d82b2805360eee014d82b0805360ee6014d83ba805360aba014d83be805360872014d84b28053612b2014d800a821ea0297048d00a5c128c0297026b00a5c09bc0297051d02df405260d0a014980e58198a02730ed5009cc28540273030b009cc13c4027304ed009cc0c2402730245009cc091c02730249009cc139402730d0d009cc32fc02730583009cc1604027302c3009cc04ec0273048d009cc04e40293014100a4c05340293026d00a4c09ac02930de300a4c12940293049b00a4c093c0293051700a4c14840293052500a4c1c940293063900a4c349c0293065900a4c052c0293066900a4c2f9c029305bd00a44052e18d6014b84878052e0b8a014b83e38052e0616014b81848052e048a014b81238052e0492014b84a48052e18be014b816f8052e0396014b810f8052e043a014b810c8052e0436014b81128052e0cf6014b844f8052e1656014b83168052e02a2014b805b8052e1a92014b80a58054e0302015384858054e1c3e015387108054e0aca015383bb8054e135a015385428054e108e015384bd8054e0eea0153856e81e4202a30baf00a8c10bc02a3045100a8c111c02a3081300a8c212402a3083b00a8c162402a3060500a8c0f0c02a308f701ed405360b02014d82c1805361daa014d850a805360612014d818580536048e014d827280536048a014d809d805360272014d80a080536091a014d816180536121e014d82e2805360f8e014d85d78053609e2014d8276805360492014d84a48053618be014d868680536197e014d817c805361772014d85df80536027e014d813780536101a014d8252805360936014d85d9805360e4a014d828d805360a2a014d828f805360c72014d8693805360cb2014d82de805360292014d816f805360396014d810c805360436014d8112805360cf6014d8595805360c5a014d80a580536085e014d822880536088e014d8409805361092014d841d805360b12014d8302805360786014d847b80f6a0297089f00a5c0c2c0297030900a5c09140297024700a5c092402970c5f00a5c02dc02970d4900a5c0314029700c700a5c03240297090b00a5c352c029700a500a5c15940297077700a5c15840297077300a5c1dd4029708a500a5c264c0297055d00a5c1bac1475) (ReplayFast.packedGroup 4 0xf382c0803ce129200f3809c803ce021200f38674803ce03a200f38171803ce1daa00f3850a803ce061600f38184803ce048a00f38123803ce049200f38172803ce09ce00f38272803ce0b0600f38505803ce0ace00f382b1803ce18be00f38686803ce197e00f38507803ce029a00f380798054e0436015383948054e155e015384e18054e0cca015386358054e1636015382548054e057e0153807f8054e1c360153863c8054e0ee6015382d68054e0aca015382ae8054e0efa015384608054e12c2015384ac8054e0bee0153821f8054e0f46015380a98056618c601598768805660f32015982bb80566177e015982fa805660a9e026880a9c1dcc02a7056500a9c230402a705f700a9c1e8c02a707ff00a9c0c2c02a7030900a9c091402a7024700a9c317c02a70c6500a9c17fc02a7058700a9c04c402a70ad700a9c107c02a703a700a9c006c136d00ff85ba803fe03fe00ff863e819da01e7030b0079c160401e705830079c32fc01e703090079c092401e702450079c3b5401e70a150079c04e401e709490079c042401e70ce90079c283c01e7014d0079c074401e702e30079c13c401e704eb0079c091c01e7090f0079c139401e70d0d0079c23b401e701530079c199401e706610079c0afc01e706ff0079c253c01e704b10079c12a401e701b10079c135c01e70a530079c24f401e70bdd0079c0acc01e7019f0079c319401e7))
def a11 : List (Nat × Nat) := [(121,0xe283c01bc0d5067827c10c04e), (127,0x3201820ad050026012e0910470230108041), (156,0xe283c01bc0d5068033c13e04e), (164,0x1bc0c104f826812c08e), (165,0xde06d034019e0cc04b823810e04e), (168,0xde06b034019e0ca064023810c04e), (171,0x6b107f03f01f00f0072030415c080028011408203c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaaf00b5c31e402d705ad00b5c18ac02d705ff00b5c1574026d000d8046800360616000d8184800360492000d85e38003601e6000d8122800361daa000d832f800360b02000d82c18003618d6000d865f800361a1a000d850a8003601f2000d8171800360272000d86688003605f6000d82778003609da000d8123800361416000d82b3800360ac6000d8006805ae0aba016b82d4805ae0b56016b82b0805ae0b5a016b821e805ae18ce016b82b2805ae1182016b86a1805ae023e016b8476805ae0136016b85578169a023f05f7008fc1e8c023f0575008fc1874023f092f008fc0c2c023f0309008fc0914023f0247008fc160c023f094d008fc0b94023f0581008fc317c023f0d0d008fc32fc023f00b7008fc04a4023f017b008fc0604023f0167008fc15dc023f0bc9008fc087c023f09ef008fc19a4023f0587008fc0c0c023f0d5f008fc383c023f011f03b24059e05ca0167831a8059e118e0a068006c1604001b05830006c31ac001b0ed50006c32fc001b0d0d0006c2854001b008d0006c0c2c001b03090006c0924001b0bc70006c03cc001b00f90006c0b8c001b01390006c3344001b04f10006c0b1c001b0c5f0006c2594001b09610006c2564001b043f0006c176c001b007b0006c1594001b05610006c392c001b07730006c020c001b0d990006c02e4001b00bb0006c0304001b05930006c2a9c001b00050006c1024001b000d00b3c2c2c02cf072b00b3c1f3402cf0a3b00b3c008402cf010b03c9404e6061601398278804e609da01398275804e6061201398122804e6048e0139876a804e61416013982b3804e60ac60139862f804e6045a0139811c804e6044a01398102804e603fa01398100804e6100a01398332804e60cc201398498804e61b0a0139870d804e6057e01398161804e618d60139816c804e602720167863c8059e1562016784768059e113e0167805b8059e017a0167805d8059e018e016780a68059e12ca016784b08059e12b2016785938059e02760167820b8059e0dda0167800380e7a029b056300a6c1574029b05af00a6c021c029b004d02d4404ee12860960809cc0804027301fd009cc16b402730b3b009cc18ac0273055d009cc04dc0ef900f98185803e6061200f98124803e6011a00f985e3803e61daa00f9850a803e60b0600f982c0803e6027200f9811c803e6044a00f98332803e601f20660809cc0c2c02730309009cc09240273008d009cc2f1c02730ed5009cc28540273026b009cc0914027304e5009cc160c02730581009cc04e40277013b00a6c153c029b050f00a6c19c4029b023d00a6c08a40cc10139876a804e6142a01398185804e6061201398124804e6011a013985e3804e604da01398123804e609ce013982c1804e60b0201398246804e60296013982df804e602820139828b819ca01e705810079c0c2c01e702070079c09d41c45008d876a80236142a008d81858023609e2008d8276802360612008d812280236048e008d8124802360b02008d84a4802360b06008d862f802361a1a008d865f802360272008d8171802360212008d80e88023619d2008d807980236091a008d80ac80236029a008d81698023616ea008d826e802361a6e008d86328023602ce008d80a4802360cc2008d84e180236057e008d824c802360942008d807f8023605be008d810c802360446008d81148023618ae008d844f80236011a016b80f8805ae016e016b8468805ae018e016b86a4805ae12160d9c80b3c32fc02cf058300b3c160402cf0b7500b3c319402cf030b00b3c13c402cf04ed00b3c34dc02cf0c6b00b3c33a402cf01d100b3c0c2402cf024500b3c091c02cf024900b3c3b5402cf090f00b3c252402cf02e500b3c139c02cf0c5f00b3c343402cf02c300b3c1c1402cf01bd00b3c2ac402cf066500b3c23b402cf089f00b3c0afc02cf00ff00b3c0adc02cf008d00b3c02dc02cf00bd00b3c055402cf018100b3c054c02cf056500b3c230402cf0d4300b3c17dc02cf07ff00b3c352402cf07a300b3c329c02cf058700b3c337c02cf0e1f00b3c2b0c0e65008d82c180236113e008d86748023611da008d865f802360b02008d8632802360616008d818480236048a008d8123802361daa008d8505802360ace008d821180236089e008d87208023612b2008d8300802360c46008d838d802360ac2008d83f4802360aca008d8043802361182008d80468059e02ce016b85c381ffa02a70c5f00a9c158402a7077300a9c157402a70e4300a9c1d8c12c1014d8185805361daa014d8184805360492014d812380536048a014d84a4805360212014d80e88053602b2014d82788053609da014d80a68054a02b304d700acc064414a5015382468054e03a2015380a48054e0cc20153824c8054e0442015381128054e0ffa01538321819da029b094900a6c0424029b01d100a6c0b8c029b030b00a6c13bc029b04f100a6c13b4029b030900a6c0914029b024700a6c0924029b0ed500a6c1394029b0a0b00a6c159c029b056300a6c317c029b014d00a9c319402a7070700a9c054c02b304db00acc183c02b301bd00acc14ec02b301b300acc199402b30d5300acc23b402b3089f00acc386c02b302bf00acc08ec02b30d8500acc02dc02b30d4700acc0b6402b3021300acc031c02b30d4900acc27c402b3090b00acc1c4c02b3056500acc3a0c02b308a500434054e0586015386358054e05ca015385058054e0ace0153862f8054e16460153863c8054e18f6015383b98054e0b5a015383328054e0aca015382d38054e0aba015380d48054e1182015384b08054e11da0153863781e12029b02c300a6c31ac029b048d00a6c2524029b010900a6c0744029b02e300a6c0c2c029b030900a6c0914029b024900a6c3b54029b0a0b00a6c159c029b0c5f00a6c1354029b0c6300a6c080c029b019300a6c31b4029b0a3d00a6c2514029b02b700a6c2de4029b02cb00a6c2a6c029b0c7300a6c2c8c029b077300a6c16b4029b078500a6c169c029b055d00a6c31c412c1) (ReplayFast.packedGroup 3 0x16b8226805ae0e0e016b80b5805ce02da017380b8805ce0cca01738330805ce057e01738161805ce18f20173809d805ce036e01738558805ce129e017382ae805ce0b52017384f4805ce113e017382d7805ce0946017382b0805ce016e01738026805ce04d2017382b2805ce018201738063805ce120601738453805ce0da6017386f1805ce11820173823b805ce0a06017382fb805ce0fee089080b8c086402e30221062b405b60616016d8184805b60492016d8505805b60ace016d862f805b60ee6016d82d6805b60c56016d82b2805b60aba016d803d8256202d702d300b5c3b5402d70a1500b5c0c2c02d7030900b5c091402d7024700b5c282c02d7056700b5c0b7c02d708ed00b5c198402d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd8184800360492000d85e38003601e6000d807c8003605c6000d809c8003619a2000d812280036048e000d8505800360ace000d82b18003618be000d8006805ae05a6) (ReplayFast.packedGroup 0 0xd82c0800361daa000d82c180036197e000d868680036142a000d8046800360616))))
def a12 : List (Nat × Nat) := [(6,0x38a0de06a833c1500a004f827013004e), (70,0x7141e00de06a833c13e04e), (121,0xe283c41dc0de067827c12204e), (124,0x7141bc0d5068033c13e04e), (143,0x35887141f80ee06f035413e09c03801900c205002700f807002f), (156,0x1c507883781aa0c1058827c12008e0400140082030), (157,0x5d004e026012008002080f805a01a), (166,0xc6c5d109b02d815003e01c00c805e016), (169,0x63408e035418a0c1057027c13009102080f003400c), (172,0x1c80cc06403141820a004c824410e084), (179,0xd6217e06a82000fe07d032018407c02f), (182,0x7141aa0cf06082b814009f04e026012008002080f006002e), (184,0x3541900c105f829013e041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17383b8805ce152a0173863f805ce022201738092805ce0f560173836a805ce02360c1680b6c105c02db08dd00b6c248402db059503b84047e0bee011f86508047e0f46011f83f68047e0aea011f82c38047e0246011f808d8047e140a05368072c10f401cb043f0072c16a412c1006f82b0801be0aca006f8460801be0bee006f83d1801be0b02006f82c1801be0616006f8184801be0492006f8046801be178e006f8006801be047a006f8277801be1daa006f850a801be197e006f8686801be01e6006f807c801be05c6006f809c801be09e2006f8671801be1416006f82b3801be0b5a006f803780396048a00e58123803961a8600e580e78039618d600e582f180396039a00e5817d8039609da00e582b18039618be00e5808f803961a3600e583468039618ce00e582bb80396060600e5870d803960c6a00e5846381be2000305810000c160c0003000d0000c073c00030c6b0000c0c2c000304ef0000c3b5400030a150000c0c24000302490000c023400030bc70000c32fc00030d0d0000c03cc000300f90000c0b8c000301390000c13c400030ce30000c08f4000305e30000c0734000302fb0000c13b4000302450000c091c00030a0b0000c159c000305630000c317c00030b750000c318c00030e1b0000c000401cb05610072c16b401cb05650072c230401cb0d430072c17dc01cb07a30072c161c01cb04410072c01bc01cb011f0072c346c01cb068d0072c15dc01cb03030072c18d401cb08c7037c401be0bee006f83d1801be1416006f875a801be11da006f804d801be0aee006f85688169a000305810000c160c00030a0b0000c159c000305630000c2dd400030e1b0000c32fc00030c630000c31ac0003030b0000c0c24000302450000c091c000302e50000c317c00030d0d0000c15740003077d0000c2594000309610000c2564000304170000c005400030e490000c03940003007b0000c1ac4000304070000c000400df016b0037c1eec00df0e510037c333400df006f00b6c1bc402db033700b6c0eb402db0ca30539405ae0ee2016b81d3805ae0b2a016b865081eaa01cb030b0072c0c2401cb02450072c160c01cb09610072c32fc01cb05810072c31ac01cb09590072c392401cb07710072c091c01cb0c5f0072c343401cb00370072c048c01cb0ab90072c357401cb00e502ca400360b02000d82c180036197e000d8686800361daa000d850a80036011a000d8185800360612000d812480036178e000d80798003601f2000d8171800360272000d817d8003609e2000d827580036048a000d8123800361292000d8505800360ace000d862f8003619a2000d8006805ae09ae016b8529805ae1bf6016b8408805ae02d6016d8159805b611da016d85ba805b618c6016d84b9805b602da0173821c805ce0882017382d7805ce106a01738309805ce0792017381e9805ce07360173843b801ea02db058100b6c160c02db0a0b00b6c159c02db056300b6c386c02db030b00b6c0c2402db024500b6c091c02db0c5f00b6c343402db0cbf00b6c02dc02db00b900b6c01ec02db056100b6c16b402db056500b6c230402db0c3300b6c350c023d007b82ae801ee0efa007b84b2801ee16ee09588006c1604001b0ed50006c160c001b0cbf0006c3434001b0a150006c0234001b030b0006c0c24001b02490006c2f1c001b00f30006c03e4001b02e30006c04e4001b0cd10006c0bec001b02450006c091c001b0a0b0006c159c001b05630006c31ac001b000d003dc135400f70b75003dc318c00f70973003dc386c00f7016d003dc01ec02e7055d00b9c158402e7056500b9c230402e70d4300b9c17dc02e707a300b9c161c02e7044100b9c05ac02e7011f00b9c23b402e70aaf0722405ae0b02016b82c1805ae197e016b8686805ae1daa016b850a805ae011a016b8185805ae0612016b8124805ae178e016b8079805ae01f2016b8171805ae0272016b8277805ae09da016b8123805ae09ce016b8270805ae054e016b868d805ae0d1a016b849d805ae132e0702803dc160400f70583003dc32fc00f70d0d003dc023400f7030b003dc0c2400f70249003dc2f1c00f700f3003dc3b5400f70a15003dc03e400f702e3003dc04e400f70cd1003dc003400f70b75003dc25cc00f70a0b003dc159c00f70563003dc386c00f7016d003dc318c00f70c6b003dc091400f70247003dc317c00f70965003dc258400f70959003dc10fc00f70417003dc01ec02d7056500b5c158402d70e4b00b5c1df402d700b700b5c005402d70e4900b5c02f402d700b900b5c1eec02d7077100b5c2ddc02d70ca300b5c165402d70407063b400360b02000d82c18003618d6000d876a80036197e000d868680036142a000d8046800360616000d8184800360492000d85e38003601e6000d807c8003605c6000d809c8003619a2000d82778003609e2000d827680036048a000d81238003609ca000d85058003618be000d8006805ae09be016b84b9805ae1536016b858d805ae0d3e016b8633805ae141e016b815b805ae02d6017384b2805ce12c20173821f805ce02e6017982ff805e60ef6017982b0805e60aca017982d3805e6118201798223805e6013601798650805e6016e0179805c805e615ca06b080b9c10fc02e7000500b9c2a9c02e700b900b9c00bc02e7017300bcc199402f302df00bcc02dc02f3042f00bcc114402f3044700bcc176407b50173821f805ce057e017380d4805ce0d5a01738476805ce085e00b680b5c160402d7030b00b5c13b402d704ef00b5c319c02d70a9b00b5c137c02d70ed500b5c334402d702fb00b5c13c402d7030900b5c091402d7024700b5c092402d7058300b5c282c02d7056700b5c158c02d70c5f00b5c343402d70cbf00b5c157402d705a900b5c158402d705ad00b5c10f402d7056500b5c169c02d708c100b5c350c02d7044700b5c026c02d705f700b5c02dc02d707a300b5c060402d7057500b5c059c02d7096d00b5c15dc02d7021f00b5c27bc02d7066900b5c34d41225) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1812280006048e00018124800060b02000182c1800061416000182b3800060ac60001862f800061a1a0001865f80006011a000185e38000601e60001807c8000605c60001809c80006001a0001811380006039e000180e68000619c600018635800060002006f8072801be00de011b82ae8046e0ef6011b84b28046e12c2011b84ac8046e000a011b809b8046e082e011b82ed8046e0efa011b86338046e02f2011b808f8046e0762011b81d38046e02360173854a805ce02220173809281b52023f0005008fc0b94023f0173008fc3284023f011f00bec1fb402fb002f03a7405ce061601738184805ce048a01738123805ce1a96017280bcc005c02f307bb00bcc00dc0d4d0173820b805ce0b2a) (ReplayFast.packedGroup 2 0x6c0c2c001b03090006c0914001b02470006c0b94001b0c5f0006c1dcc001b05650006c2304001b05f70006c1e8c001b05770006c3ab4001b0d9f0006c04a4001b0e330006c1b6c001b011101d3400061daa0001850a800060616000182778000609e200018276800060612))))
def a13 : List (Nat × Nat) := [(0,0x38a0de06a833c13e04e), (6,0x38a0fe06a830415c08003081780a004101e00c005c019), (61,0x5f808802b013809002800c0040008), (114,0x5fa0540260082039), (181,0x5d0066032015c04c024004401e004), (182,0x1ac01980c804001840bc03c01c0074032011), (188,0xc205002680f006002000e8050022008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3090003c0914000f02470003c2524000f04e50003c0b1c000f0c5f0003c3434000f0cbf0003c001c001b000d0018c256400630aab0018c28ac006304df0018c2f94006307310018c0adc006302c30018c024c006300310030c15dc00c307a30030c17dc00c3090b0030c159400c30e4b0030c367c00c300bd0030c018400cf0067004ac1dc4012b010704b24024e087e009381858024e09de009382788024e09da009381848024e048a009381238024e1416009382178024e08a2009385918024e1a6e009383168024e12ca009386338024e12420093808080fa2006305830018c160400630eb50018c3b5400630a150018c0004006302ed0018c0a0400630c6b0018c001c0063000d0018c25640063030b0018c0b1c00630a2b0018c137c006307310018c06c4006304e50018c13b400630be50018c0adc006302e30018c13c4006303090018c0914006302470018c317c00630d0d0018c32fc00630d9f0018c030c006300310049c037c01270093004ac33a4012b0e43004ac34dc012b0c55004ac0e9c012b0393004ac17fc012b00ed045b4024e06120093806f8024e0616009381228024e048e009384b28024e12e6009380808024e000a009385ba80e0200cf05830033c160400cf030b0033c33a402a5006182c0801860b06006186358018606160061818480186048a00618123801861216006182ca801860aca006180808018612ca006186748054a00630cbf0018c160c00630d0d0018c160400630eb50018c317c00630d9f0018c0324006300bb0018c02f4006300010018c0c2c00630ed50018c2854006302ed0018c0a0400630c6b0018c001c0063000d0018c2564006302c70018c28ac006304df0018c1cc4006301c50018c06c4006302c30018c1394006304ed0018c2f94006302b70018c2aac0063043f0018c0c24006302450018c091c006302490018c0b94006304e70018c1f14006300310030c242c00c305650030c1ddc00c309930030c255400c305590030c284c00c300610033c1abc00cf00db0033c1dc400cf05950033c040400cf09650033c33a402a5003180b4800c602520031805d800c60bee00318650800c60f46003180188019e00ce009383188024e0dae009380758024e0f02009382c58024e020e009380828024e01ba009384b28024e0ffe009383648024e1ab605868033c17dc00cf07a30033c036c00cf01210033c044c00cf058b0033c347c00cf05870033c1e0400cf07ff0033c040400cf0d5b04b2400c602f600318064800c60176003183bb800c600c200318357800c601b600318090800c60216003180188019e0f36006780748019e02ee073e8030c159400c305610030c1ddc00c304270030c106400c300950030c163400c300670030c0184012707e50049c1dcc01270c0b03be400c6024200318085800c60226003183cd800c607ce003180bb800c6158200318049800c60e6e03e88006c160c001b043f0006c0c2c001b03090006c0914001b02470006c0924001b0ed50006c0b94001b05810006c317c001b0d0d0006c32fc001b02c50006c105c001b05db0006c0034006308cf0018c02f4006300bb0018c05ec006301810018c0234006307710018c03e4006303710018c1654006307810018c0fac006305f70018c32840063058b0018c1e8c006305650018c00a4006304090018c009400630c750018c2c9c006306af0018c0f9c006301210018c327400630c630018c1ba4006307770018c319400630a3b0018c34ec00630e7f0018c244402cd0025815b8009605c60025815980096004a0031848f82592005305650014c10fc005308cf0014c0604005300bb0014c02f4005304170014c317c005303090014c343c005307630014c0454005301210014c0b0c0053079b0014c1cac005308510014c00a40063045f0018c363c006307750018c14bc00630031008dc0c0c02370dcb03bb403e601de07ba8046c037c1491000d82ed800360b06000d821f800360616000d818480036048a000d8123800361daa000d8686800360b02000d875a800360aee000d83d1800360bee000d84858003602da000d82b2800361c8e09648003c160c000f043f0003c1604000f0c6b0003c0004000f02810003c0bb4000f030b0003c0c24000f02450003c091c000f0ed50003c0b94000f0c5f0003c3434000f0cbf0003c0034000f00070046c176c011b006f0046c04a4011b08cf0046c1844011b05770046c1e8c011b05f70046c242c011b016d0046c1594011b0e4704b2401be0db6006f829b801be0216006f8088801be022a006f808c801be0ee2006f83cd81652000f02d50003c31ac000f02ed0003c0c2c000f04ed0003c0c24000f02450003c091c000f04e50003c0b1c000f0c5f0003c2564000f0aab0003c28ac000f0e430003c137c000f0be50003c3604000f09650003c25cc000f02b70003c2dd4000f006f0003c367c000f00b90003c030c000f01290003c05ec000f0aa70003c1a9c000f06b10003c1b6c000f04070003c001c011b01130046c05ac011b03850046c3a241d21006f821f801be0616006f8276801be0612006f8122801be048e006f8273801be1416006f862f801be085e006f8228801be088e006f8490801be0b4e006f83bb801be07ba006f81ed801be07aa006f82b0801be1182006f8560801be1d2a0cfa8006c0004001b02810006c0bb4001b030b0006c0c24001b02490006c3b54001b02c70006c3434001b0cbf0006c160c001b05810006c01bc001b09590006c2aac001b0a2b0006c137c001b07310006c0714001b000d0046c2fac011b0ce904b9400361416000d83b980036001a008d82238169a00df05830037c10fc00df00010037c0a0400df02ed0037c0c2c00df03090037c091400df02470037c092400df0ed50037c160400df0c5f0037c343400df0cbf0037c105c00df05db0037c003400df021d0037c2fac00df0bef0037c33a400df09650037c248400df08dd0037c0fac00df03810037c0e7c00df0eb50037c001400df0d9f0037c02e416ed) (ReplayFast.packedGroup 3 0x1130030c057400c306d70030c118c0f350031836d800c61c6600318088800c60f02058a8006c04a4001b0eb50006c1574001b05610006c1594001b08c10006c17dc001b07a30006c0c2c001b04ef0006c13b4001b03090006c0914001b02470006c317c001b062d0006c00340063058b0018c1e04006300eb0018c3a2c006306d70018c15d400630e8f0018c1384006302a70742400360182000d805d800360612000d818580036048e000d8505800360ace000d82b1800360abe000d862f800360a52000d80838003615e2000d804680036061e000d82d480036172a000d85ba825ca000f05810003c160c000f0c6b0003c0004000f02810003c0bb4000f0ed50003c2854000f030b0003c13b4000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5650006c2304001b05f70006c1e8c001b030b0006c0c24001b02450006c091c001b0d430006c10fc001b04ed0006c0b94001b0a0b0006c159c001b0c5f0006c3434001b0cbf0006c367c001b01290006c0604001b00310006c003400c30ce90030c16b400c301670030c231c00c305750030c1be400c306c30030c0c0c00c3063b0030c161c00c3) (ReplayFast.packedGroup 0 0x6c160c001b05810006c3ad4001b055d0006c1584001b))))
def a14 : List (Nat × Nat) := [(3,0x2e807141aa0cf04f826009c019), (6,0x2e887141c00d504c01fc0c205e02700f003c019), (18,0xba00c1047014401a009), (20,0xd6265c2aa071418208003f81840bc054028810407c03c018007403200c), (24,0x6b132e85801980c804001fc0c205e02a0140040019), (55,0x5801980c804001840bc054028008003a019), (70,0x8c01840a2049022810403a019), (124,0x11c030814409a04501e008003a014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa530033c0acc00cf01c90033c0afc00cf093f0033c283c00cf02ed0033c285400cf09490033c317c00cf0bc70033c018400cf0b750033c2f7c00cf0a550033c081400cf06410033c019c011705030045c0a1c011700ab0045c0b8c0117025b0045c095c011706990045c1a5c011702cd0045c0784011707090045c136c0117060f0045c2d8c01170b5d0045c0a9c011702d90045c084401170e1d0045c159401170e830045c1584011704390045c01ec0117008b00434019e1daa006781848019e0616006781238019e0c82006781248019e178e006785078019e09de006781228019e09ca006782c08019e0b060067862f8019e1a1a0067865f8019e1766006782a78019e04a60067834b8019e1162006782918019e05c6006786168019e1c3a006782b28019e0ac2006783ba8019e00f60067821c8019e017200b68030c0c2c00c303090030c092400c30bc70030c3b5400c30a0f0030c13c400c304eb0030c091400c302470030c139c00c304e50030c160c00c305810030c24c400c302750030c081c00c30ba90030c286400c30c2b0030c12ac00c300ab0030c22c400c3050302a74003609de000d82758003609ca000d86318003618ca000d8634800360e220a4e8003c0004000f02810003c0bb4000f030b0003c13bc000f04ed0003c13ac000f03090003c0914000f02470003c0924000f04e50003c1604000f05830003c282c000f05670003c158c000f0c5f0003c3434000f0cbf0003c001c001b09610006c1574001b05610006c1594001b08c10006c350c001b05f70006c1e8c001b05770006c3ad4001b000d0030c018400cf04d90033c318c00cf0c650033c039400cf0c690033c293c00cf00b70033c2ecc00cf02ff0033c1c4400cf01810033c2a2400cf06c30033c14bc00cf06170033c086c00cf05750033c366c00cf016f06ed4018600c2006781628019e00ce009382c08024e0b06009380038024e001a009380008024e0502009384b08024e0aba009382b08024e0aca009384608024e0bee009383d18024e0aee0093875a8024e18d6009381768024e1daa0093850a8024e0616009382778024e09da009381848024e048a009381238024e1292009381728024e14160093862f8024e1a1a0093865f8024e0b0e0093870e8024e12fa009384b88024e021e009381828024e022a0093805e8024e0252009381aa8024e0a6e0093868f8024e01de009387468024e05c6009383ff8024e1372009380e88024e040e009381538024e18ce009382d38024e1aa2093a8030c019c00c305810030c160c00c300070030c003400c300010030c0a0400c309610030c157400c305610030c159400c308c10030c17dc00c307a30030c15dc00c30eb50030c31ac00c302ed0030c3b5400c30a150030c0c2c00c304ef0030c13c400c304ed0030c0c2400c302450030c091c00c302490030c243c00c309490030c0b9400c304e70030c0b1c00c30a0b0030c159c00c305630030c157c00c30c5f0030c343400c30cbf0030c180400c309630030c0184012704df0049c1cc4012705a70049c0714012700950049c2b04012709370049c161c0127097d0049c08d40127023b0049c0a9c012704410049c05dc01270ded0049c1ffc01270e1f037c4019e0b02006782c18019e000e006780068019e0002006781408019e12c2006782ae8019e0ac2006782b28019e1182006782fb8019e0f46006782bb8019e1d6a006783fb8019e0616006781848019e048a006781238019e1a86006786358019e05da0067876a8019e142a006782778019e09e2006782768019e0492006784a48019e09ce006781638019e1416006782b38019e0ac6006782af8019e18be006786868019e197e006780498019e0b4e006780338036e0c0200db84b18036e09be00db83988036e058600db80e28036e012a00db85608036e126e00db82c38036e046a00db811d8036e054e00db84b88036e1bda00db83ff8036e019200db80b48036e0b5a00db86bc8222a012b0581004ac137c012b0583004ac2304012b05f7004ac1e8c012b0577004ac3ad4012b030b004ac13c4012b04ed004ac0c24012b0245004ac091c012b0ed5004ac317c012b0cbf004ac3874012b0a35004ac353c012b04d9004ac0aa4012b0805004ac08040485006784b08019e0aba006782b08019e0aca006784608019e0bee006783d18019e0aee0067875a8019e0616006782768019e0612006781228019e048e006781728019e09ce006785058019e0ace006782b18019e18be00678033802560bd20095863180256158200958072802560aea0095805b80256025209c48049c003401270eb50049c25840127055d0049c1584012705650049c2304012705f70049c1e8c01270c6b0049c0c2c012703090049c0914012702470049c092401270ed50049c0b9401270a0b0049c159c012705630049c157c01270c5f0049c0184012700670049c17a401270d3b0049c318c012709c50049c039401270129005b4019e12e2006784bd8019e0252006780b48019e0dae006783d68019e0232006783cd8019e06aa0067806e8213a00c3030b0030c0c2400c302450030c091c00c302c70030c180400c30963054d4003612c2000d82ae800360ac2000d8185800360612000d812280036048e000d8163800361416000d82b3800360ac6000d82af80036089e000d8223800360c02000d84b180036153605a68003c1604000f05830003c31ac000f00010003c0a04000f02ed0003c3b54000f0a150003c0c2c000f04ef0003c13b4000f03090003c0914000f02470003c0924000f09490003c0b1c000f0a0b0003c159c000f05630003c317c000f0d0d0003c32fc000f00070006c1574001b05610006c1594001b08c10006c350c001b05f70006c1e8c001b05770006c3ad4001b000d0030c113400c304510030c111c00c30da90030c16ac00c305750030c169c00c302cf0030c319c00c30da10030c34ec00c30ad70030c1ffc00c308c70030c044c00c3058b0030c04c400c307810030c23140b95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30b0049c135c012704f10049c13ac0127096f0049c0034012703090049c0924012702470049c091401270ed50049c073c01270a530049c0acc0127090f0049c252401270c5f0049c2dd401270a550049c2fc4012706410049c18b40127008b0049c1594012708c10049c30cc01270d430049c17dc012707ff0049c1e8c01270e1f0049c161c01270d150049c055412e1008b82b08022e0eea008b803d8022e0872008b805c802da00cf05810033c0c2c00cf04f10033c13ac00cf00070033c25bc00cf00010033c0a0400cf04e50033c160c00cf0cbf0033c135c00cf000d0033c1c4c00cf04ed0033c073c00cf09410033c070c00cf05550033c0c2400cf02490033c091c00cf02450033c3b5400cf) (ReplayFast.packedGroup 2 0x1b7030b006dc0c2401b70245006dc091c01b70949006dc282c01b70567006dc317c01b70d55006dc025401b70565006dc158401b708a5006dc1dec01b7074703be4025606160095818480256048a00958123802561daa0095817280256118200958619802561a860095866f81ffa0127))))
def a15 : List (Nat × Nat) := [(3,0x38a0d5067827c13004e), (6,0xfe07c835418a0c105c02d8082030), (48,0x7141f00f106a833c1500a004c823810c04e), (51,0xe283c41aa0cf04f813807c03c), (69,0x63405b02b0138090040014008203e01e00c0040008), (73,0xe283f81e00d5067830417c0a904f827013208002080f8078030), (74,0x197438a17e07f03c01aa0c104f820007c037), (109,0x7142fc12807f03e01e00d506082d815c0ac054027c10005e02080f8060008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1070003c3924000f01110003c2564000f0c530003c0bb4000f06db0003c0494000f01230003c26d40d41000182c0800060b060001862f800061a1a0001865f800060616000181848000612920001876a8000604920001812380006048a000180008001e1b86000786228001e1c26000784ed8001e0fc2000782948001e0aca000782b08001e0aba000780038019e05be0067875a8019e07ea006784f78019e07e200678033801a60706006980348024e0126009585108025617b6009587068025617ea009581f980256198609d48049c019c012700010049c0c240127030b0049c091c012705810049c384c012705290049c0914012705830049c001c01270eb50049c0fd4012702df0049c276c012704ef0049c13c4012702490049c3b54012703a90049c23b40127009b0049c272c012704d30049c2a7c0127053b0049c1c1c01270de50049c2afc012701a90049c18bc176500698033801a6000e00698185801a6061200698122801a6048e00698000801a613b6006982b2801a60ac2006982ae801a609e200698275801a61daa00698163801a60b06006982c0801a612c200698024801a612de00698674822b200cf00010033c0c2400cf030b0033c091c00cf05810033c384c00cf05290033c091400cf05830033c001c00cf0eb50033c0fd400cf02df0033c276c00cf05650033c158400cf055d0033c13c400cf04eb0033c092400cf0ed50033c019c00d309610034c25bc00d308ad0034c288400d30bdb05f94019e0616006781848019e048a006781238019e0002006784ed8019e0aca006782b08019e0b06006782c08019e059e006786cc8019e16ea006787098019e0a52006780038019e1d6a006781fa8019e13de006781f88019e0aba006784a48019e188a006783f08019e1b86006782788019e09da0067876a8019e058e0067862f8019e1a1a006781608019e00ce00698191801a602020069800c801a6199a006984ac801a614560069826f8201200cf00070033c0c2c00cf03090033c091400cf02470033c000400cf09db0033c159400cf05830033c160400cf02bb0033c355c00cf0dd90033c026c153d000781858001e0612000781228001e048e000780008001e13b6000782b28001e0ac2000782ae8001e0b02000787098001e0a52000784a48001e188a000783f08001e1b86000782788001e09da0007876a8001e058e000782c18001e18be0007865f8001e000e006781678019e16ea006786318019e1b32006781f88019e12e20067805e8019e02f60067854e8019e07e6006782708019e00d20067855c8019e00ce009384ac8024e1456009383b98024e19d208048034c160c00d30cbf0034c160400d30c5f0034c252400d303090034c0c2c00d302470034c091400d300010034c311400d307e10034c370c00d30e130034c14a400d300070034c318c00d303f10034c25c400d300b90034c135400d309db0034c159400d305610034c157400d30cf30034c353400d304f10034c13ac00d30ed50034c0b1c00d309610034c28a400d3093f0034c295400d305570034c0c8c00d30abb00444019e09e2006782768019e058e0067862f8019e05820067855c8019e12b2006785158019e1c8608048003c0c2c000f03090003c0914000f02470003c0004000f09db0003c1594000f05610003c1574000f05810003c384c000f05290003c2524000f0c450003c1f84000f0d4d0003c370c000f04f10003c13ac000f0ed50003c0b94000f02c70003c160c000f0c5f0003c3434000f0cbf0003c0e0c000f043d0003c02dc000f00bd0003c04a4000f00670003c285c000f01d10003c33a4000f03a90003c001c00d30dfb0034c3acc00d30e430034c105c00d301190034c03e400d307490034c14dc00d306d50034c119400d30a0504be4019e0172006782948019e0706006782ae8019e0b02006782c18019e18be0067865f8019e0646006780248019e0202006780028019e0d6a006783538019e1c0a07ca8003c0c24000f030b0003c091c000f05810003c0004000f0e130003c14a4000f02450003c0f1c000f0dc30003c160c000f0c5f0003c32fc000f0d0d0003c0e0c000f043d0003c02dc000f017b0003c05a4000f00c70003c0314000f00c30003c0304000f00bb0003c276c000f05650003c17ec000f0c450003c1fdc000f05f70003c3534000f04ef0003c13c4000f04ed0003c13ac000f02490003c3b54000f03a90003c2294000f00070033c276400cf0d210033c1bac00cf0d9b0033c173400cf03f10033c275c00cf0a690033c1fec00cf04810033c01a400cf08e30033c1d6400cf03f30033c319c13a90007826b8001e039e000784a08001e14a60007815f8001e0566000780438001e084a06ca8000c0c2c000304f10000c13b4000304eb0000c0c24000302450000c092400030ed50000c1604000305830000c282c000305670000c158c00030c5f0000c343400030cbf0000c0004000f00070033c135c00cf01cf0033c25bc00cf093f0033c250400cf0a0f0033c0afc00cf01c30033c072400cf05550033c024c00cf0067004ac10a4012b044f004ac386c012b0959004ac1c6c012b0b75004ac2fac012b055d004ac1fa4012b0931004ac2d84012b0197004ac07fc1b21009382c08024e09ae009381858024e09e2009382758024e0612009381228024e04920093876a8024e0b06009384768024e19c2009385f78204200cf030b0033c160400cf05830033c32fc00cf00010033c0a0400cf00070033c135c00cf04f10033c13ac00cf096f0033c003400cf04ed0033c073c00cf09410033c070c00cf05550033c0c2400cf02490033c091c00cf02450033c3b5400cf0a530033c0acc00cf01c90033c0afc00cf093f0033c283c00cf02ed0033c317c00cf0d0d0033c019c01270093004ac24c4012b071d004ac33a4012b00b7004ac0304012b00c7004ac04a4012b0181004ac036c012b0197004ac07fc012b0d91004ac2ea4012b00a5004ac0b8c012b08c1004ac30cc012b0095006ec29440e35) (ReplayFast.packedGroup 3 0x10003c399c000f05770003c1e8c000f05f70003c1684000f05690003c1594000f05610003c1574000f00090003c1de4000f05c50003c2744000f00b10003c0b7c000f0c5f0003c3434000f0cbf0003c0c2c000f03090003c001c00cf09610033c397c00cf0dc10033c0bb400cf0c310033c256400cf05a50033c005400cf01070033c1a9c00cf0c150033c048c00cf00e1036d4001e083e000782c18001e0b020007875a8001e0002000787338001e0aee000783d18001e0bee000782d08001e0ad2000782b28001e0ac2000782ae8001e0012000784e88001e139a000785128001e05be0007862f8001e1a1a0007865f8001e0616000785648001e07fe000780038019e07f600678618839ea000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7816f8001e1a1a000782d08001e0ef2000781fa8001e064e000781c78001e13a2000782b48001e0b8a000782b28001e0f8e000780038019e0746006783f18019e17ea0067862d8019e05f2006785ec8019e0eee006784238019e01320067842e8019e0eea006787508019e059a0067856a8019e177a0b1c8003c160c000f05810003c3ad4000f) (ReplayFast.packedGroup 1 0x1e0616000780008001e09c6000782c18001e0b020007875a8001e1442000787338001e0aee000783d18001e0bee000786748001e05aa))))
def a16 : List (Nat × Nat) := [(0,0xe2835413e04e), (3,0x38a0e4067032015e0a804f821009c03f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e50034c136c00d30ca70034c36b400d303bb0034c256400d308290034c005400d30e5d0034c187c00d300970034c384c00d30e710034c14f400d3006d0034c26540b15005f80338017e0036005f850a8017e0ad2005f82d08017e0bee005f83d18017e0b06005f82c08017e1d6a005f82bb8017e13de005f82c38017e0002005f85e08017e166e005f83838017e166a005f83c18017e142e005f815c8017e000e005f80588017e015e005f85058017e0ace005f862f8017e1a1a005f865f8017e013e005f80348017e00e6005f84728017e11ce005f81bd8017e0c26005f826d8017e194e005f86d68017e0aba005f820f8017e079e005f84ac8017e1942005f800a8017e1cba005f871f8017e1c26005f802f802660a7a009984438162a00e705830039c027c00e7009b0039c27bc00e700010039c2f0400e70a150039c285c00e702b90039c001c00e702df0039c160400e70a0b0039c134c00e70073004cc0c74013305a7004cc0df401330561004cc157401330019004cc068c01330a1b004cc0254013304c30535400660b06001982c0800660162001980578006618be0019865f800661c2a001984b08006600320d8a804ac18bc012b020f004ac127c0e19009381498024e035a020a8039c134c00e70bc10039c136c00e70ca70039c36b400e704bd0039c1bec00e70def0039c134400e70bb50039c23bc0df9006982c1801a6013e0069804d801a600ce00698000801a60b020069875a801a600360069850a801a60ad2006982d0801a60bee006983d1801a60aee006985e0801a6000e0069816f801a61416006982b3801a60732006983be801a6073a00698269801a6097a006986f7801a6176a006986c3836aa00cf05830033c160400cf0eb50033c006c00cf0a150033c15a400cf05a10033c17dc00cf07a30033c15dc00cf0b370033c285c00cf02b90033c001c00cf00010033c0c2c00cf01cf0033c073400cf01d30033c385400cf07e10033c0b8400cf04e30033c019c00d3009f0034c01c400d300690039c0e6400e70e6501a2401a60b02006982c1801a61d6a006982bb801a61c2a0069862f801a6197e00698491801a600d20073801b801ce06820073855c80d6a00e305810038c073c00e30e150038c000400e302c70038c160c00e30a0b0038c159c00e305630038c157c00e30d6b0038c39940c25006982c1801a60136006982c0801a61d6a006982bb801a61c2a00698058801a6015e0069816f801a618be00698686801a6197e00698491801a600320069843b801a61b16006986da80d4200cf05810033c160c00cf0c5f0033c32fc00cf03090033c0e5400cf03610033c0d2400cf03190033c393406ed001b80038006e0b06001b82c08006e1d6a001b816f8006e0002001b81638006e1416001b82b38006e1a1a001b865f8006e1cce001b82bb8006e0f46001b82fb8006e003a001b85e78006e176e001b872f8006e1cc2001b80e98006e03a2001b80338006e0aca001b82b48006e1802001b82b68006e169e001b82e28006e0b4a001b858c8006e0036006982d6801a6072e0069818d801a606f2006982ae804da00370eb5000dc15dc003707a3000dc17dc00370b19000dc23d4003700b1000dc02bc00370a0b000dc159c00370563000dc317c0037001b0034c1db400d303170034c1fac00d303470034c0d7c00d30a310034c001400d307ab0034c05e400d30c7f03e84006e1d6a001b82bb8006e0f46001b82fb8006e11ea001b862f8006e0036006981ae801a610720069818a801a60686006983d5801a6082e00698724801a6190207d0800dc15a40037056d000dc3ad400370577000dc1e8c003705f7000dc23fc0037089d000dc2c64003700af000dc282c00370567000dc158c0037055f000dc107c00370069000dc35ac00370311000dc01c4003707d1000dc006c125900718410801c6029e0aa28034c107c00d305690034c15b400d30eb50034c15dc00d307a30034c17dc00d308ff0034c227400d307a90034c02c400d300af0034c282c00d305670034c158c00d3055f0034c317c00d30d890034c2d4400d30d6f0034c259c00d30e4903e84019e0162006780578019e05be0067862f8019e0ac2006783b98019e0aba006783bd8019e0efa0067871e8019e1baa006784b28019e083e006780028019e002a006786c58019e00e60067803a8019e0de20067803881b2a003b0583000ec1604003b0eb5000ec0004003b0e67000ec15dc003b07a3000ec17dc003b02df000ec1d84003b05a1000ec2744003b009b000ec027c003b0569000ec0f7c003b03d1000ec136c003b0c07000ec3124003b0c31000ec28741b49000782c18001e0b02000780578001e1d6a0007816f8001e00020007862f8001e197e000785108001e19d2000787338001e0aee000783d18001e0bee000780338001e000e001d829e800760086001d8512800760ed6001d82d0800760ef2001d84e680076067a001d819380076071e001d82b4800760b8a001d82b2800760ac2001d82ae8007600d2001d81d1800760126001d84ac800761b8a001d800e802560eee009581fe802560132009580fe80256184207748049c107c012705830049c160401270eb50049c000401270e670049c15dc012707a30049c02bc012702df0049c317c01270d0d0049c32fc012703090049c3934012709610049c397c012702ed0049c30c4012705a50049c0404012701190049c393c012705370049c049c0c31006982c1801a60b020069875a801a6000200698510801a61cce006982bb801a60f46006982fb801a600ce00698021801a60b42006982b4801a60aca006984e8801a6000e0069816f801a617ea006980fb801a618b600698676801a60eee0069804c801a615aa07748021c33a4008700010021c160400870cbb00214019e0b06006782c08019e1d6a006780008019e1442006787338019e0aee006783d18019e0bee006786748019e05be0067809a8019e179e0b428003c33a4000f00010003c1604000f00070033c32ec0085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f85e08017e00ce005f802f801a6072a006982d6801a60632006981bb801a60aba006980348026600da009980398026612c20099844b80266076e009984b68026617860ec68039c134c00e706170039c068c00e70a1b0039c025400e704c30535401b60b02006d8269801b60c2e006d850a801b6142e006d8003801b605be006d8709801b61c2a006d829e801b60346006d8680801b6012a006d8261829aa00d3041f0034c160400d305830034c282c00d305670034c16b400d3055d0034c15a400d305a10034c17dc00d307a30034c3ad400d305770034c27bc00d305870034c000400d30bc10034c1fdc00d307830034c02c400d300af0034c0b7c00d30c5f0034c343400d30cbf0034c0e9400d3) (ReplayFast.packedGroup 2 0x330581000cc134c00330583000cc027c003302b9000cc0b7c003300190033c068c0129005f800d8017e142a005f850b8017e0572005f80038017e0b06005f82c08017e015e005f875a8017e05be005f80008017e1416005f82b38017e18be005f82b48017e166e005f82d08017e0bee005f83d18017e0aee))))
def a17 : List (Nat × Nat) := [(3,0x71415e0a804f821009c03f), (12,0x2e807141fe0ce05b82c815c0a804f823c09c03f01780b4052011), (13,0xe282b015009f047021009c03f), (14,0xe2833815c09f047021009c03f), (33,0xe2839019e0af054027c10804e), (47,0x32e87141580a804f821009c03f), (54,0x38a0ff05b82a013e08f042013809803f), (56,0x7141fe0ce064828413e09002700fc06c010), (57,0x1c507f83781820be05b82b81500a004f826411e084), (73,0x7f835c17c0b805b82c813e036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e50005c239c0017055d0005c1dec0017001b0005c00e40017000b0017c283c005f094f0017c0524005f052d0017c129c005f023906c84002e0b06000b84568002e0aca000b82b48002e0b02000b85058002e0ace000b84738002e0aba000b84728002e11d6000b804f8002e015e000b875a8002e0002000b81638002e18be000b865f8002e0616000b81848002e0562000b80178002e0572000b850b8002e142a000b824b8002e0c26000b83c18002e07a2000b81978002e06da000b859a8002e0b42000b86538002e1942000b81e78002e1332000b802f8002e12c2000b85148002e1cae000b83928002e1ba2000b85508002e057a000b81618002e1712000b84178002e0f1e000b80058162a00bf0581002fc160c00bf0c5f002fc0b0400bf0417002fc30a400bf0e15002fc00dc10c9003986db82562005f05830017c22b4005f05650017c15a4005f056d0017c1604005f0a0b0017c159c005f08e70017c1574005f08e50017c23ac005f009f0017c026c005f00af0017c3ad4005f02df0017c0004005f02c70017c317c005f0cbf0017c0c24005f0e670017c0074005f0e5f0017c3a64005f06850017c15dc005f034f0017c287c005f02c30017c1e8c005f0c9b0017c105c005f06130017c17dc005f09990017c0014005f08f50017c1eac0f1d001b82c18006e115a001b82b28006e0ad2001b82b68006e0b02001b85058006e0ace001b84738006e0aba001b84728006e11d6001b804f8006e0136001b80588006e1d6a001b80008006e058e001b862f8006e197e001b81848006e057e001b800d800be0562002f824e800be0342002f8733800be1702002f86e2800be1d32002f84b0800be0aee002f80e8800be0f46002f864d800be0c26002f82fb800be1332002f82c9800be000a002f847a800be005e003983d581aca00370583000dc22b400370565000dc15a4003708e5000dc23ac00370581000dc1374003700af000dc3ad4003702df000dc000400370cbf000dc283c0037094f000dc3794003701e9000dc1304003709e1000dc0c0c0037001b001cc2854007304a7001cc0f4400730b37001cc168400730d91001cc1914007309ef001cc329c0073023b001cc0804007302f7001cc0f34007303cf001cc3afc007307ff001cc0be415d9001b82c18006e11ca001b82c08006e1bca001b82608006e141e001b80f48006e056a001b84568006e0aca001b82b48006e0ada001b82e28006e1416001b82b38006e11ce001b82ae8006e11d6001b826e8006e0162001b80578006e1d6a001b816f8006e0002001b81638006e18be001b87338006e1702001b872f8006e1d32001b82bb8006e069e001b811c8006e03a6001b820b8006e0f46001b864d8006e0ff2001b86c88006e0fb2001b82d28006e0d5a001b82fb8006e056e001b82ca8006e007207ba8008c160c0023009b0008c0064002300070008c1604002300b10008c02bc00230eb50008c0b7c002300010008c0b1c00230a0b0008c317c00230d0d0008c0c2400230011000dc399c0037001d000dc15dc00370bcf000dc2edc00370cdb000dc312c003707a3000dc397c003701d3000dc17dc0037005f000dc0afc003701bf000dc06b4003701a9000dc2dec00370bb5000dc0ad4003702e9000dc01a400370777000dc0c7c003705a7000dc0d4c003703e1000dc0dfc00370335000dc0dbc00370363000dc006c00eb0569003ac23d400eb0c01003ac23fc00eb08d3003ac2d7c00eb0561003ac001400eb0417003ac1c8c00eb056d003ac2d3c00eb010b003ac157400eb0b27003ac034c00eb05b3003ac2c6400eb081f003ac00bc00eb0459003ac0084139d0069825e8379200bf0001002fc160400bf02df002fc001c00bf0011002fc007400bf0bcf002fc2edc00bf0e5f002fc1bf400bf0c4b002fc074c00bf0cdb002fc399c00bf04d3002fc160c00bf009f002fc006400bf04dd002fc0c2c00bf0685002fc0b0c00bf001b002fc12f400bf01bb002fc253c00bf0b55002fc2d1c00bf0bb5002fc093400bf0bb3002fc07ac00bf0a93002fc146c00bf052106754006e0b06001b82c08006e1d6a001b82bb8006e0f46001b82fb8006e0136001b80588006e1a1a001b865f8006e0eee001b818f8006e06a6001b81f08006e06fe001b81b18006e0ad2001b86008006e11fe001b820b8006e1bd6001b82b68006e169e001b83e88006e113a001b842e8006e00ea0c7e8008c1604002304d30008c160c0023009f0008c026c002300190008c001c002300b10008c02bc00230eb50008c0b7c002300010008c317c00230cbf0008c0c2c002302b90008c285c00230a150008c006c002305690008c2cd400230b370008c1684002305f70008c1e8c002305770008c2f040023006d0008c0b84002304e30008c017c002300670008c1304002304c30008c1314002304bd0008c2b3c0023031d0008c0df400230e010008c1574002302c10008c399400230ca10008c3744002304ad0008c283c0023058d0008c127c002300110034c29dc00d300970034c0a4c00d309590034c06d41769005f81848017e0616005f80688017e0bee005f83d18017e13de005f82c38017e142a005f850b8017e0572005f80008017e0b02005f82c18017e1416005f862f8017e197e005f815f8017e093a005f80d68017e141e005f85da8017e0ede005f82578017e152e005f818e8017e0b4e005f81be8017e1c02005f82b08017e000a005f80868017e0aba005f83508017e1942005f80178017e0f7e005f807781aca003704d3000dc027c0037009b000dc0b7c003709cb000dc1ddc00370de5000dc06a400cd00198003800660b06001982c0800661d6a0019816f8006600020019800d80066142e0019850a8006600be001982b2800660ac2001983b980066115a001982ae800660ef6001983be8006601360019804f800661396001982698006612ca001983bb8006609b60019800c801a613a200698033801a61892006980d6801a61bde0bb48033c083c00cf0b550033c127c0e19) (ReplayFast.packedGroup 3 0x1182d0800461942001183c180046142e001184b2800460572001181638004609ba0011801c8004600020011862f80046197e00118184800460022001b81588006e092e001b84cc8006e0036002f8161800be1b2a002f80dd800be012e002f85da800be09ae002f8392800be122a002f815e800be0b16002f800481e3a003709ef000dc0ee400370581000dc160c00370a0b000dc159c003705ad000dc1574003702c7000dc345c0037052d000dc0ed40037023d000dc28a400370113000dc363400370005039540046141e001184a780046094e001182968004604720d908005c1604001700190005c1374001700070005c0b7c001702c70005c160c00170a0b0005c159c001700110005c23ac0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b90008c0eec00230011000dc1274003701c1000dc283c00370de5000dc07a4003704a7000dc1304003709e1000dc364400370645000dc0c0c0037023b000dc0804003702f7000dc3afc003707ff000dc0be415d90011850a800460b0200118653800460776001182c1800461416001182b3800460b5a001182ae800460ee6001182b2800460ad2) (ReplayFast.packedGroup 1 0x2307730008c1594002305690008c1604002304dd0008c000400230cbf0008c160c00230a150008c2cdc002305a10008c0ef4002309ef0008c329c0023))))
def a18 : List (Nat × Nat) := [(5,0x71415009f042013807e02f), (8,0xe2837817c0bb05702b413e08f04201f809c03c01d00e005c029), (12,0x7141580a804f821009c03f), (28,0x2e807141bc0c105e02ec03c01c), (51,0xbe05c02dc1640ae054025811e036), (52,0x6082ec16e0ad04f821810803a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe33002fc256400bf0a2b002fc370412c1005d800480176020e005d8401801761932005d835a8017601c2005d820880176191a05dc801bc0bb4006f0581001bc160c006f0c5f001bc3434006f0c31001bc1dcc006f0565001bc0004006f0bb7001bc370c006f0cbf001bc10f4006f00b7001bc04a4006f0977001bc0604006f00bb001bc2cdc006f0761001bc1fdc006f05f7001bc282c006f0567001bc16b4006f055d001bc2f04006f03bd001bc0ed4006f0783001bc0c2c006f0309001bc0744006f001b001bc162c006f002f001bc0334006f0961001bc2834006f0c47001bc1f540ffd001b86e18006e0b02001b82c18006e18be001b865f8006e1a1a001b821e8006e016e001b80c08006e0ec2001b83fb8006e0bee001b85058006e0ace001b82d68006e0612001b829e8006e1c26001b82fd8006e160a001b85068006e0efa001b83ea8006e03fe001b81db8006e04ee0a2e8005c0bb4001705810005c160c00170c5f0005c343400170c310005c1dcc001705650005c000400170bb70005c370c00170cbf0005c001c001703770005c10f4001700b70005c04a4001709770005c02ec00170b370005c15a400170a0b0005c159c001705ad0005c1574001707610005c2f04001703bd0005c0ed4001702c70005c0c2c001703090005c002c00370eb3000dc006c006f0319001bc0744006f002f001bc14f4006f0e13001bc2c14006f0e33001bc1df4006f02e3001bc2d94006f02010517400be0ee6002f82b2800be0f06002f8271800be0b16002f8592800be152a0360800dc1604003702c7000dc160c00370a0b000dc159c003705ad000dc157400370eb3000dc1dcc00370565000dc30c400370001000dc2edc003703b5000dc1e0c003702ed000dc317c00370d0d000dc00640037058b000dc044410050019815d800660b0200198163800660b0600198505800660ace001982d6800660aba00198759800660002001985e080066176e001981de800661b86001986188006605da00198686800660a7a00198703800661b8a0de88008c1e0c002305810008c160c00230c5f0008c32fc002303090008c2614002306b30008c1ad40023058b0008c03bc0023053d07094002e0b02000b810d8002e09a6000b830b8002e0002000b85db8002e1b86000b82c18002e18be000b865f8002e1a1a000b80038002e06ee000b821e8002e016e000b805c8002e1416000b82b38002e0b5a000b82ae8002e0ee6000b82b28002e1782000b81de8002e1862000b81da8002e0f06000b815c8002e142e000b80e38002e12ca000b80338002e097a000b87038002e0b16000b80838273a000f00010003c160c000f05810003c3ad4000f00070005c002c00230011000cc2f0400330bb701de40046000e0011800c800460016001182c0800460b0600118505800460ace001182d6800460ef6001180088006e0ee6001b82b28006e0ad2001b82ae8006e09ba001b80588006e015e001b875a8006e05be001b80008006e058e001b862f8006e1a1a001b865f8006e0616001b81848006e0036002f815c800be142e002f850a800be12ca002f859b800be0b42002f81de800be13de002f8036800be0772002f8170800be01a2002f8271800be005e003784ac800de14560037870b800de069200378002800de006e005d81da801760202005d8089801760d6a005d84fd801760246005d80b280176086e005d867d801760daa005d83778017608c2079a801bc27bc006f03b9001bc1604006f0583001bc282c006f0567001bc16b4006f055d001bc1dcc006f0565001bc15a4006f05a1001bc3284006f07f7001bc2cdc006f0c5f001bc3434006f0cbf001bc0c24006f0c37001bc3464006f02a3001bc1ffc006f03bb001bc040c006f0b99001bc05941c15002f8185800be000e002f8005800be0ee6002f82b2800be0036002f850a800be166e002f8000800be0032002f82c0800be0b06002f8505800be0ace002f82d6800be0ef6002f8008800be1d6a002f81de800be00da002f8170800be09c6002f82ae800be142e002f84b2800be0572002f8058800be015e002f816f800be058e002f862f800be197e002f800b800be1aca002f8640800be076a002f80e9800be00e60096800dc160400370583000dc282c00370007000dc002c00370773000dc006c005f05a70017c0064005f05670017c16b4005f077b0017c0044005f05650017c15a4005f056d0017c1714005f07c70017c1574005f00b10017c3ad4005f02df0017c0004005f02c70017c317c005f0d0d0017c32fc005f0e670017c0074005f0eb30017c15dc005f0cdb0017c312c005f0dd50017c105c005f07a30017c2594005f01d30017c08f4005f05f70017c0efc005f0c010017c2d3c005f0c190017c1f44005f0ad70017c2a2c005f0dd706934006e0b02001b80038006e0032001b80058006e0b06001b85058006e0ace001b82d68006e0ef6001b80088006e09a6001b830b8006e0aba001b83b98006e0aca001b80578006e1d6a001b816f8006e0002001b81638006e18be001b865f8006e0612001b83078006e097a001b80348006e0562001b82468006e0352001b80338006e1cce001b800e8006e1d32001b87598006e183e001b82bb8006e107a001b85db8006e19b6001b85bd8006e077e001b83d18006e12ca001b81618006e0bee001b84cc8006e0ec6001b86f58006e006e001b864c81f42002307730008c1594002305690008c15b4002305810008c160c00230a0b0008c159c002305ad0008c1574002304dd0008c02c4002300af0008c3ad4002302df0008c0004002302c70008c317c00230cbf0008c0c2c002308eb0008c2394002308e10008c00e400230011000dc399c0037001d000dc2e0400370e5f000dc15dc0037034b000dc08e4003701d3000dc0744003707a3000dc105c003703bf000dc2594003705f7000dc001400370c01000dc261c00370b4f000dc2c6400370179000dc0ecc003707d1000dc377c00370a95000dc04cc003702cb000dc01740d99) (ReplayFast.packedGroup 3 0x6d827083022006f0569001bc1e0c006f030b001bc0c24006f0467001bc11a4006f00cd001bc3134006f053d02c54002e0002000b85db8002e1782000b82c08002e1862000b80038002e0b06000b85058002e0ace000b83b98002e0b5a000b81da8002e077a000b83b08002e06ee000b82b28002e0aba000b8005800de0f0a0037802f800de06320037850b800da00bf02ed002fc160400bf0583002fc317c00bf0d0d002fc30c400bf0001002fc2edc00bf0dc3002fc32fc00bf043d002fc02dc00bf0129002fc25dc00bf00c1002fc02e400bf0b37002fc2cd400bf0ca1002fc1e0c00bf02c7002fc0c2c00bf0309002fc017400bf058b002fc14f400bf0e13002fc17ec00bf0101002fc395400bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b5003ac060400eb00c1003ac17dc00eb07a3003ac15dc00eb006d003ac159400eb0775003ac229400eb08a7003ac231c1419006d82fb801b60f46006d82bb801b605da006d8184801b61a1a006d82c0801b60b06006d862f801b60252006d845a801b60302006d8627801b6006e006d8708801b6140e006d82c3801b61412006d82ba801b609b2) (ReplayFast.packedGroup 1 0x3ac0bb400eb0309003ac343400eb0581003ac160c00eb0c5f003ac370c00eb0cbf003ac10f400eb00b7003ac04a400eb))))
def a19 : List (Nat × Nat) := [(3,0x38a0a804f821009c03f), (5,0xe2837c15c0a804f821009c02e), (8,0xcba1c508803380c204e00c804401c008), (12,0x38a0df06482dc15c09f047013805c011), (13,0xe283381920ae050024411c07f03081780a804e01f00dc05c029), (23,0x4601c80d4067032018a0ae04f824410806102700b8052019), (27,0x65d0e283380ca04e), (46,0x15502c012808802000c205e024811406e0300148080022004), (47,0xd6265d2e807141be09f04201fc0c204e01f00dc052011), (54,0x358997438a14107f037c1a80ce030813807c02f), (58,0xd621c507f037c1a80ce05b02b815006102700f805e029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2180278008600a2002181068008614ee002184c480086097e0021826180086141e0021815f80086179a002180e180086056a00218351800860dc6002184ac8008602c6002184288008602160021808981c82003f055d000fc0004003f0bb7000fc370c003f0581000fc160c003f0c5f000fc32fc003f0d0d000fc001c003f043d000fc02dc003f0181000fc0314003f00c1000fc02ec003f0075000fc086c003f04d3000fc185c003f000b000fc30c4003f02ed000fc0b1c003f0087000fc0264003f0955000fc1564003f00af000fc0014003f07c5000fc284c003f009f000fc0084003f001f0058c1eac016308750058c2004016302cd0058c01dc016302bf0058c1b0c016302ff01044027e0002009f85db8027e1b86009f82c08027e0b06009f862f8027e197e009f86868027e087a009f805b8027e0302009f80628027e0182009f805c8027e0436009f830b8027e05da009f81848027e1afe009f804f802c60d8600b1836e802c605fe00b18166802c6009e00b1853b8155a015f02bb0057c1604015f021b0057c134c015f06170057c0b1c015f05830057c2584015f0eb30057c068c015f00670057c130c015f04bd0057c1c94015f0e0706804027e0b06009f821e8027e0b02009f862f8027e197e009f81848027e1852009f80028027e130a009f84fb8027e01de009f87098027e0a7a009f83b88027e1192009f82398027e08da06cc804cc274c013307cd004cc0ae40133000507594021e0aba008780008021e176e008786e18021e0b02008782c18021e18be0087865f8021e1a1a0087821e8021e016e008780648021e018a0087805c8021e0c2e008783bc8021e1782008782bb8021e139a008784e88021e0f460087864d8021e0bee008783d58021e0b42008782b48021e01320087804381b72013307ab004cc086c013304d3004cc2edc01330dc3004cc30c4013302c7004cc0b340133004f004cc155c013305dd004cc06a401330a77004cc083c01330a1d004cc130c013302d9004cc12f401330497004cc323c01330777004cc25fc1851008780008021e176e008785e08021e0aee008783d18021e0bee008782d08021e1686008784e68021e0aba008783bc8021e1936008783d58021e163e008786e18021e0b02008782c18021e18be0087865f8021e1a1a0087821e8021e016e008780b48021e018a008780608021e0b8a008781848021e114e0087835c8021e0b2e008782418021e0bf2008782c78021e08f60087845c8021e08ea008783aa8021e12120087820f8021e1166008783d08021e0bba008781ff8021e0efa008780028021e0ee2008784138021e14460e00803ac002c00eb0001003ac2edc00eb0779003ac171400eb0dc3003ac2f0400eb0581003ac30c400eb02ed003ac001c00eb0583003ac317c00eb0d0d003ac32fc00eb0309003ac013400eb009f003ac026400eb043d003ac01d4010f00b70043c1684010f00c10043c0314010f00c70043c15a4010f05650043c1dd4010f08a50043c2ec4010f08a70043c0214010f05770043c2894010f0b1f0043c026c010f08830043c120c010f05f90043c22e4010f0425045d40216087a0085862f80216016e0085806080216114e008582b4802160aca008583ba80216176200858063802160f5e008580c080216025200858062802160172008583c680216010a008783618021e0df2008784f38021e0b8e0087836e8021e0dd6008780af8021e090a00878010816e2010b0bc50042c229c010b05690042c1594010b07750042c2ec4010b07af0042c1584010b055d0042c22d4010b02c70042c051c010b01450042c1724010b05710042c02bc010b0a130042c1564010b09550042c106c010b041d0042c1f34010b0ba10042c35c4010b00870042c0214016302b30058c1dc4016309610058c28a40163045f0058c135c0163091502d1402be116a00af86b4802be00ba00af82db802be08b200af808081efa009b07790026c1714009b0dc30026c1604009b05830026c317c009b0d0d0026c32fc009b03090026c0e24009b03fb0026c1f84009b05a50026c29fc009b03390026c0dcc009b03cb0026c10f4009b05a10026c0134015f00b70057c15a4015f00c10057c0314015f00c70057c1594015f08a70057c228c015f05610057c1574015f09550057c1564015f0a130057c026c015f01470057c0514134d00998005802660002009985db8026617820099800380266013e0099803a80266013200af82d0802be12ca00af82b4802be0aba00af82b281582013f0dc3004fc1604013f0583004fc317c013f0cbf004fc1dec013f037b004fc0e3c013f0561004fc10e4013f0611004fc1594013f0569004fc01b40b41009982c08026603a20099850b8026600160099800080266176e009983bc802660b8a009982b9802661b86009985e08026605da00998003802660b060099862f802661a1a0099865f8026606160099818480266087a0099805b8026601760099806080266018a009980638026600ea009985a1802660b42009982b4802660aca009982b0802660eea00998452802660aba00998453802661146009983d7802660132009f85128027e0136009f85568027e188e009f86288027e040e009f861d8027e06b2009f81b38027e196a009f86908027e152a009f815a8027e14720770804dc1b74013706eb004dc17740137040d004dc2b1401370425004340266087a009986e18026618be0099805b8026601820099845180266114e0099809480266116a009980c080266018a0099805d80266017a009983c680266178a0099804a802660d860099837c802660b8e009982f7802660dba009983758026602c2009980af80266090a009985f0802660b76009982da802660816009980bb80266109a071e804ac0744012b0a17004ac317c012b0a91004ac051c012b0145004ac311c012b0c51004ac081c012b0c3b004ac1724012b0961004ac2564012b0679004ac32d4012b0417004ac35d4012b02b7004ac0acc012b06af004ac04841305) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x218176800860002002185db800861b86002182c0800860b060021862f80086197e0021821e80086016e002180c0800860f1a00218163800860ac2002182ae8008612ca0021850b800861d66002180e880086018a002180608008601760021810d8008609a60021830b800860d860021837c800860b8e002181818008600420087829a8021e0dd6008781688021e090a008785498021e010e009f82058027e10ae06ca8043c32fc010f03090043c160c010f043d0043c228c010f08a70043c1584010f055d0043c2554010f05590043c1de4010f05810043c21d4010f0be10043c326c010f0a130043c056c010f03330043c0cec010f07e70043c219c010f01ff052c4008605fe0021816380086059a) (ReplayFast.packedGroup 2 0x4305610010c1574004309650010c000400430bb70010c370c004305810010c160c00430c5f0010c32fc00430d0d0010c10f4004300b70010c0604004301290010c0304004300bb0010c02f4004307790010c0bb40043030b0010c0c240043078d0010c2f14004300210043c01dc010f08a70043c231c010f0b43004a400861a1a))))
def a20 : List (Nat × Nat) := [(15,0x17e038a0df05702a013e0840308138052011), (16,0x18d038a0df05b82b813e08403f818409c03e01780a402000f), (38,0x38a0fe070033816c0a8030013807c02f), (58,0xe2837c16c0ae054027c10804e), (66,0x1abcd0c0d406082d813e08003f81840bc04502080f807803001780a404c011), (74,0x3ab1abcba016008e04601c80d4067031418209f048821010007f03781900c205e022810407002f), (76,0xba01c509704a01820b701f00e006002f014808c03c011), (77,0xaa813609704a016c06e01f00e006e03001780a404c004), (87,0x2e807141c00b705702a013e08403f8138030011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5874c803160efa00c5803d80316002a0028804fc0b04013f0e8b0748402560b0200958163802561d66009586e1802561a1a009582c1802560a7a00958703802561c26009583078025611ba0e98803ac1e0c00eb0581003ac160c00eb0c5f003ac343400eb0569003ac168400eb058b003ac14f400eb0e13003ac04041c65005980888200a00a30ce90028c259400a300010028c2edc00a30dc30028c160400a305830028c317c00a30cbf0028c343400a3043d0028c02dc00a301290028c288400a3021d0028c1e0c00a30c310028c0bb400a302c70028c282c00a305670028c158400a305650028c15a400a305a10028c017c00a30ea50028c16bc00a3060f0028c3acc00a30e070028c162c00a3011104014007e0016001f86748007e1442001f82c08007e043a001f80008007e176e001f83c18007e1b86001f85e08007e1862001f81768007e000e001f81638007e0b06001f85058007e0ace001f82b18007e18be001f86868007e197e001f82d48007e0ef6001f81c48007e071e001f81898007e0ac2001f82b28007e003e005180948014600a20059830b801661d6600598752801660c1e00598703801660b16005980888200a00a302ed0028c0c2400a30d0d0028c160400a305830028c317c00a30c310028c000400a30bb70028c0e2400a30cbf0028c0b1c00a300070028c370c00a3000b0028c288400a30a0b0028c159c00a305630028c16a400a3077b0028c2f0400a3038f0028c33a400a303130028c007c00a301290028c22d400a301810028c02e400a305610028c159400a305690028c168400a300370028c2cdc00a30b350028c0cac00a3036b0028c255400a305590028c284c00a3021d0028c0dec00a304390028c283400a30cf90028c0be400a308a90028c0e3400a30a090028c2fd400a3038b0028c136400a303750028c07f400a305490028c34fc00a30c270028c290c00a302cd0028c169c00a30b610028c0b8c00a300150028c1d4400a30d8f03134007e1416001f82b38007e18be001f86cf8007e0de6001f8759816ba001700010005c2edc00170dc30005c2f04001705810005c30c4001700070005c0b1c001705830005c282c001705670005c158c00170c5f0005c343400170cbf0005c002c003f0075000fc007c00a305a90028c1dec00a303890028c0e3c00a305610028c159400a305690028c168400a3006d0028c367c00a30eb30028c02bc00a30a1704b24007e0016001f80008007e176e001f86e18007e1782001f82c08007e1862001f80038007e0b06001f862f8007e1a1a001f865f8007e087a001f805b8007e003e005182b2801460ad2005182d08014600da07e0800fc01d4003f0617000fc002c003f0001000fc2edc003f0779000fc1714003f0dc3000fc2f04003f0581000fc30c4003f02ed000fc001c003f0d0d000fc32fc003f0583000fc0c24003f0561000fc1574003f001f0028c0fec00a307e10028c169400a30a7f0028c0ce400a303730028c168400a30bc50028c255400a305690028c156400a30a130028c008400a3004f0028c051c00a3014502e74013e18be004f821e8013e016e004f80c08013e018a004f80608013e0d86004f837c8013e05fe004f81818013e1d06004f80ba8013e0b92004f823e8013e08ee004f84518013e0dba004f83758013e0e7205dc8010c16040043030b0010c0c24004305fb0010c033400430e130010c14f407d9001f82b08007e0aba001f80008007e176e001f86e18007e0b02001f82c18007e18be001f865f8007e1a1a001f80038007e087a001f805b8007e0302001f80948007e018a001f80608007e0176001f805e8007e00ea001f810d8007e09a6001f830b8007e0016001f83bc8007e1782001f86188007e05da001f81638007e0612001f800f8008612ca0021850b8008603a200218759800861bf6002180108013e13a6004f804f8013e0f1a004f85e28013e012a004f83618013e0df2004f836e8013e0d6e004f817f8013e090a004f81668013e009e0051802880166041a0059853b8016613120059825f8016609860059816c80166141e0059815f80166179a005980e180166056a005983518016612b20059859380166082e005982038016600b200d182d88034608e20be0804ac1604012b01d1004ac285c012b0583004ac10f4012b0001004ac2edc012b0779004ac0bb4012b0d0d004ac32fc012b030b004ac0c24012b00b1004ac081c012b00d1004ac034c012b0541004ac331c012b0095006dc0acc01b70473006dc11b40d9900d381858034e09c600d386228034e05de08c68068c000401a30bb70068c1de401a302ed0068c343401a305830068c160401a3030b0068c0c2401a3053d0068c14fc01a30e130068c17ec012900b180a1802c60b0200b18185802c6061200b18548802c60ffe00b182fd802c6019a00b182d0802c61c2600b1829e81dc2013f0dc3004fc1604013f0583004fc317c013f0cbf004fc3434013f043d004fc02dc013f00bb004fc02f4013f0779004fc1714013f07c7004fc0c2c013f0309004fc021c013f0077004fc2aa4013f05fb004fc0334013f0e13004fc14f407e9007782bb801de0ef2007785a7801de1b86007782c0801de0b060077862f801de197e00778686801de087a0077805b801de061200778665801de15fa0077829e80fd2004305810010c0b1c004305610010c1574004309650010c285c00430eb30010c0744004300010010c2edc00430dc30010c160c00430c5f0010c32fc00430d0d0010c10f4004300b70010c0304004300bb0010c02f4004307790010c1714004307c70010c2f0400430c310010c0bb4004303090010c008400ef0577003bc021c00ef0b4f003bc01dc013f0ccb004fc2bf4013f053d01fa401de00ee009f845382aa2010f05770043c1e8c010f05f70043c2d0c010f0dc30043c1604010f05830043c317c010f030b0043c3144010f02070043c30ec010f03670043c19e4010f0a950043c105c010f02b70043c0fd4010f07bb0043c14f41c25) (ReplayFast.packedGroup 3 0xdb83e582a9a01a70c5f0069c1dbc01a7079b0069c13d401a701770069c373c01a702c3068e4031619d200c584b280316061200c58686803160b0200c582c18031618be00c586e180316197e00c5821e80316016e00c5809480316116a00c5806080316017600c5805c80316017a00c5851080316043a00c5816a80316000200c58163803160c2e00c5875980316000a00c583e6803160f8a00c584aa803160ab200c585098031600b200c5803a80316012a00c583b8803160b4200c5804f803161c2600c582a080316018a00d380688034e12b200d385158034e15aa00d385078034e036200d380cc83aaa01a30a8d0701403160aca00c584b280316058e00c5862f803160eee00c58749803161d3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb70063c02ec018f01290063c0bb4018f03090063c22d4018f00590063c01d4018f05650063c1dd4018f06210063c1f14018f00c10063c1f34018f09550063c1564018f0a130063c031c01a700b90069c02f401a702c70069c0c2c01a7060f0069c108401a700270069c036c01a70e130069c14f401a707710069c168401a700d100694036e0202) (ReplayFast.packedGroup 1 0x18f0ce90063c2594018f00050063c1604018f05830063c317c018f00010063c2edc018f0dc30063c32fc018f0d0d0063c10f4018f))))
def a21 : List (Nat × Nat) := [(5,0x7141be0ae054027c10804e), (15,0x7141be0a804f821009c028), (16,0x38a0e006701940c004e), (39,0x1d58e0665c2aa030410808003f81b80c805e022810407c03c01b00c005e029), (40,0x2fc974038a0df057827c10807f030813807c029), (44,0xb002000c205e0248080032011), (58,0x197438a16006701fc0c20540270120032011), (59,0xe283f81e00e006701f80dc06102f013807c029), (67,0xe284702300fe078835019c0a0048823810807e0308138052019), (74,0x5d00e2838019c0c905b827c11c07f030817809c011), (79,0x1c50b0032018209003f818409a04101f00c0032011), (88,0x7141e00ce03f81bc09c02f), (98,0x17e0ba01c5070033816e0af04f82100fe06102f013807c029), (99,0xba01c506f82d815e0a804f81fc0c204e01f00ec052019), (104,0xd625d008e04600c204101d8074032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782088005e170a05dc8004c160400130c310004c000400130bb70004c0014001303390004c0dcc001307e10004c1684001305690004c1594001305610004c1574001309550004c156400130a130004c2d0c0013000b0004c33a4001303250004c370c001305830004c317c00130cbf0004c3434001300070004c007c0013043d0004c02dc001300c30004c02e400130a210004c0874001302d50004c0b1c0013030b0004c0c24001309610004c28a400130dc10004c2564001300170004c0fb4001300cf0004c0024017b005f005ec273c017b06a7005ec2ddc017b008b005ec1044017b0999005ec1f8c017b058d005ec0ac4017b01e506624017e0fc2005f86228017e07da005f85a18017e19d2005f86868017e197e005f82c08017e0612005f81718017e1c32005f84f28017e07f200518154839f2002f055d000bc2884002f0581000bc0874002f0dc3000bc160c002f0c5f000bc32fc002f030b000bc0c24002f053d000bc384c002f09a9000bc005c00a30051002fc236c00bf0b67002fc1df400bf0bd905fa40146058e005185148014612c2005184aa801460ab200518509801460d4e0051835880146056600518205801461cae005182ab801461712005180d08295a000b00010002c2edc000b0dc30002c1604000b05830002c317c000b0cbf0002c3434000b00070002c007c000b043d0002c02dc000b01290002c0304000b00b90002c002c000b0ce90002c2884000b0bc10002c0bb4000b02c70002c0c2c000b03090002c22d4000b00050028c15dc00a309cd0028c274400a303270028c1e8c00a305f70028c2d0c00a305a10028c289400a305690028c159400a305610028c157400a300350028c258400a30eb30028c370400a303d10028c0d9c00a3005d0028c0fd400a3053d0028c384c00a305fb072a400d60aee003583d1800d60ef2003582c0800d60b060035862f800d61a1a0035802c800d607ea0035829e800d61c26003580808223a000b02ed0002c0c24000b0d0d0002c1604000b05830002c317c000b00010002c2edc000b0dc30002c32fc000b00070002c007c000b043d0002c02dc000b01290002c22d4000b01810002c030c000b00c10002c002c000b0a210002c0874000b0a0b0002c159c000b05630002c1e34000b0005001ac1574006b0561001ac1594006b0569001ac2cdc006b0037001ac1684006b05f7001ac1e8c006b0015001ac2834006b0a03001ac281c006b05af001ac2824006b0587001ac15d4006b04d3001ac138418110015817c8005617ea001582d58005613d20015845c8005619ba09a68002c0bb4000b03090002c3434000b05810002c160c000b0c5f0002c0004000b0bb70002c370c000b0cbf0002c001c000b001f0002c10f4000b00b70002c04a4000b08b50002c002c000b0ce90002c2884000b021d0002c2f04000b0c310002c0b1c000b030b0002c2594000b00510002c0314000b0005000ac2584002b0a29000ac135c002b005f000ac183c002b0bdd000ac031c002b0959000ac034c002b0035000ac0054017b0775005ec0f1c017b0565005ec14f4017b0b35005ec00dc017b0e550709400560c1e001586748005612ca00158184800561a1a001582c0800560b060015862f800561b860015865f80056087a0015805b8005602520015845a800560302001580aa8005601920015806180056017a001583bc80056061600158210800560dea0015800a803361a5e00cd80668036e0efa00db85828036e083e00db85d28036e116e00db87098036e18c200db84aa8036e08de00db829e8036e0ab200db83b88036e142600db82d08036e15c600db85068036e08ea07fa8066c317c019b04dd0066c2fd4019b01f70066c0be4019b0bd90066c090c019b06c30066c2dcc019b069d0066c0584019b0db90066c1e8c0ecd00158674800561a1a0015865f800560b020015818480056002a00cd800b803360efa00cd87098033617ea00cd829e8033605f200cd85ec803360ee200cd83e08033607de00cd84f2803360b4200cd84df81af2006b060f001ac3434006b0dc3001ac1604006b0583001ac317c006b0cbf001ac10f4006b00b7001ac0604006b078d001ac0c24006b0129001ac22d4006b00c9001ac0304006b00b9001ac33a4006b0779001ac0c2c006b00cd001ac033c006b0009001ac041c006b0803001ac3264006b05d3001ac1e7c006b08f9001ac01ec006b00e1001ac1044006b0035006dc045401b70bf5006dc1ce401b70767006dc2cc401b702f9006dc35dc065d00d382c08034e0a8200d3829f8034e1c2600d38294833f2018f04d70063c137c018f0dc10063c12dc168d005f84b08017e05da005f82c08017e1862005f80008017e176e005f80288017e018a005f85108017e058e005f802f8031e0eee00c7806383a6200bf02c7002fc160400bf0a29002fc258400bf02ed002fc30c400bf0001002fc2edc00bf0051002fc031400bf0ce9002fc259400bf0583002fc10f400bf021d002fc1e0c00bf0dc3002fc2f0400bf0569002fc168400bf005f0069c0f0401a70dfd0069c37fc0b1500c786748031e12ca00c781848031e1a1a00c782c08031e0b0600c7862f8031e1b8600c7865f8031e087a00c7805b8031e025200c7845a8031e030200c780618031e018200c7805c8031e061600c782b28031e0eee00c783ba8031e1d4600c783be8031e160a00c7820f8031e002a00c787388031e1c2600c786308031e193200c782378031e0a7a00c783b88031e0b4200c783fd8031e11720a0c8002c001c000b02ed0002c1604000b0c310002c0004000b0bb70002c002c000b001f0002c0144000b00c50002c33a4000b09650002c0c24000b0d0d0002c160c000b0c5f0002c370c000b0cbf0002c10f4000b00b70002c04a4000b08b50002c02ec000b00b90002c2884000b02c70002c0c2c000b02c10002c0014018f00590063c01d4018f00c70069c1ddc01a70dc50069c3a6401a70ea30069c1cac01a7077d0069c01ec01a700150069c04841a21) (ReplayFast.packedGroup 2 0x5e06e6001783f08005e0b42001782b48005e0aca001782b08005e0aba001784aa8005e0ab2001785098005e01820017805d8005e0172001782c08005e0b060017862f8005e197e001781858005e0612001781f68005e00be001780678005e154e001784e78005e136a))
def a22 : List (Nat × Nat) := [(2,0x7141be0a804f82100c204e), (4,0xe2837c16c0a804f821009c018), (10,0x1c0cbf45d109604a01c80c105f02bc15008e04201c80de06401e00e0060029), (11,0x38a14107003381900af030013806e02900c8048022008), (26,0x38a16007f03380fc06102f0138032011), (40,0x3e41e20e406803341820af), (47,0x38a14107003381900af030014409c029), (105,0x38a0e506702640fe04e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1920 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1920 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1920 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1920 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1920 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1920 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1920 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1920 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1920 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1920 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1920 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1920 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1920 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1920 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1920 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1920 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1920 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1920 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1920 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1920 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1920 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1920 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1920 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1920 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1920 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1920 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1920 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1920 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1920 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1920 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1920 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1920 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1920 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1920 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1920 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1920 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1920 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1920 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1920 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1920 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1920 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1920 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1920 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1920 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1920 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1920 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1920 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1920 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1920 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1920 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1920 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1920 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1920 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1920 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1920 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1920 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1920 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1920 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1920 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1920 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1920 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1920 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1920 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1920 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1920 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1920 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1920 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1920 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1920 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1920 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1920 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1920 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1920 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1920 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1920 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1920 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1920 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1920 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1920 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1920 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1920 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1920 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1920 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1920 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1920 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1920 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1920 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1920 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1920 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1920 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1920 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1920 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1920 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1920 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1920 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1920 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1920 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1920 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1920 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1920 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1920 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1920 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1920 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1920 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1920 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1920 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1920 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1920 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1920 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1920 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1920 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1920 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1920 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1920 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1920 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1920 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1920 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1920 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1920 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1920 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1920 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1920 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1920 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1920 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1920 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1920 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1920 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1920 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1920 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1920 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1920 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1920 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1920 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1920 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1920 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1920 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1920 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1920 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1920 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1920 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1920 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1920 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1920 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1920 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1920 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1920 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1920 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1920 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1920 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1920 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1920 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1920 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1920 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1920 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1920 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1920 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1920 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1920 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1920 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1920 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1920 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1920 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1920 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1920 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 28, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1920 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10524) : outRef i%2≠0 → outRef i/2<1920 ∧ newAt (outRef i/2)=i := by
  by_cases he0_82 : i<5248
  · by_cases he0_41 : i<2624
    · by_cases he0_20 : i<1280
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
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
            · by_cases he17_18 : i<1152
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
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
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
              · by_cases he23_24 : i<1536
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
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
          · by_cases he35_38 : i<2432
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
    · by_cases he41_61 : i<3904
      · by_cases he41_51 : i<3264
        · by_cases he41_46 : i<2944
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
        · by_cases he51_56 : i<3584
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
      · by_cases he61_71 : i<4544
        · by_cases he61_66 : i<4224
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
        · by_cases he71_76 : i<4864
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
          · by_cases he76_79 : i<5056
            · by_cases he76_77 : i<4928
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
  · by_cases he82_123 : i<7872
    · by_cases he82_102 : i<6528
      · by_cases he82_92 : i<5888
        · by_cases he82_87 : i<5568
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
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
        · by_cases he92_97 : i<6208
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
      · by_cases he102_112 : i<7168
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
        · by_cases he112_117 : i<7488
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
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
          · by_cases he117_120 : i<7680
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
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
    · by_cases he123_144 : i<9216
      · by_cases he123_133 : i<8512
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
        · by_cases he133_138 : i<8832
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
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
          · by_cases he138_141 : i<9024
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
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
      · by_cases he144_154 : i<9856
        · by_cases he144_149 : i<9536
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
          · by_cases he149_151 : i<9664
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10524 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10524 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10524 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10524 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10524 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10524 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10524 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10524 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10524 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10524 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10524 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10524 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10524 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10524 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10524 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10524 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10524 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10524 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10524 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10524 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10524 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10524 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10524 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10524 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10524 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10524 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10524 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10524 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10524 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10524 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1920) : newAt i<10524 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
