import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x6e3ac08af1dada16c45ec713c4876af5ab96ae1ab76ad5aab065c1966b09abc0649ab66ad2bfdafdebedaf8ebd5af12bb7ae94fbc3ef4fbf5f059285eed8cb5418f3728d0a67af4abc117645db0f1d3740f1936e0f0d1e0aec6b9f17303b50ed0d0a0ec421717481f50e303890cac1e1 else (if page < 2 then 0x6212c46b02dd025d3d75d73cddccb0f6c2bb02abf1aeed51d546951b547153554c1c5b77215327175de150f944d6ea144a4d05b436d0533c7712c2ab026bf0af62ba873f0f683de5c483dedc4b3df0f677130f7873b5c473de9d137128e5e6e79b9a6e64c9832a4ca36e51c326cc1b8f else 0x841ea4e6b3dad86b5dad59b89a926a51a8f6a65a919af69109ae297d9af290f605582b606d81698116d15ba16db912a46490fa2399dde10097f65fe88925fa888a5f683ba5148ad218a8aa21878cea2b18ab61f787d2195865e0b66819a136852c4ab036bf4af72c47b0fec0c7459871)) else (if page < 5 then (if page < 4 then 0x3984d2629e48a117bc48c0cf02390672a19acb6a1aacbea22acc6b22ac66996a6629a4a65e9a3a69a928a4c6927a4d27f39fc6a7f9b5a6d5ab0267799daaa79a0ab0caa92b01a9eaa73abcaa729256498926a494925e3326fa5c7871edc758b262c88b1a244aa1e1af86baa38a8baa55 else 0x2d34b4a2d10b432d08b3f2cf4b3b2ce0b362cd4b342cc4b302c64b0d2c30b0b2c00afe2bf4afa2bd0af22bb4ae1251c94124f8939676ea296aa1e867a09e65791de4377fdded7795dd97735db3761dd3d7499d1a741dcf47355c9e6ea5b4565958e75f31685513d3844d0d1fe465cf84) else (if page < 6 then 0x5249490523948a522548751bd3e94f9d3e34f853df4f553d34f493ce4f213c74eb13ab4e4d2914a3528a49d126f494910e3bf0ef93bd0eee3bacee73b8cee03b6ceda3b64ed83b58ecf3b38ecd3b2ceba3a7ce9e3a40e8f3a34e8c39ece79374cdcc36d4dac3570d342d74b542d48b4f else 0x27348ed060c14a04fec86b1e1e137825d607561d527541bc66f0dbc26f05bc06eedbba6ee5bb86eddb846e0db816df5b766dcdb716c81b1c6c6db1a6c65b156c51b136c45b0a6c25b086c1db066c15afd6bedaf96bc56ba5ad56ad5ab16ab5aa16a752e94af52a94a7528d49b5251493))) else (if page < 10 then (if page < 8 then 0xa5867e4a4227dda41e4e0935a9c99d5a9639366755a57a8f49362754a3b623e88a621288321fd87ee1f887ca0ec834a0bc8172039805200882fe0097fe9e3f78d9e334e0d3816d69de047f11fa7719aea6b05ac073b18d3392543360dd7c0322570227658e6277d190277568159f9182 else (if page < 9 then 0xb202c7fb1dec76b1cec72b1c6c70b1bec6eb1b6c6b3e66a8faabea7d3f9c9fb536ea6b92fd4d7536906e41ad5e15709b2cad9ab54a07eb539d5ea49a922a47ad1eb3bacde60dac36a88948aa599486af79482af3a95eaf19376a45a912a43abd2ae1ab75ff0994e974997a84ba5ce7e5 else 0x81e24f9713ac835dd152502ed89989fde8a4919ba3763ac7c936cb5b94b209500e9e9f89cd00606d5ed97b3a02d50795f65721c5643dd917773ec793dacc9b83461e100449b65bcd4be4fd129c60b9d7872b1c292d8ddc27681d0b6e2de2877700736c99e58797a9f27045e8179dac85)) else (if page < 12 then (if page < 11 then 0x11017a2643590f13ec51e578d5e515d429425622e28146019a13694a9a3e68da1de7110a6a9f3897a9f5a7e287a9a42154859676f879a8089e322a2a54a5efa7829bea79a53294c66199a4e7159c36122892e1159c2e70fa7869e38bca2e78c060ac9caea629e52a5daa4a2847afa82f else 0x9cdd8be1036261809a07a4a8a0f0a030f9c0a9d1b2503498761f979563f671083f52579776987a646213a6429832c4e902827e771a402b09872e0967dfeadb946299d4048c28573895654398ab29d179d05ed5d43d7099f86062de82b591864558c5158506c41dd06a455c4360b602d3) else (if page < 13 then 0x3dd0305b1f512a25491f447cdd76710cf7372c9d959af9b036c118c471542d223ad12bb20428c7631bbd0275c9f2545e38b21190081a1d8872cdc4414ddc3f98f5cfb61d270c329e70e64464b881f9db672c0f6051a1da170a9b8c6e353f64a79c2b60c16f55301b2872b522a7511ca4 else 0x30b15e813dcff456d81b3303c8c455802979add2ec6da9b176ef18c3617d51125a04393314f725b98f6e802d9fc914e7e079cde1d2b14d402a8de175254f98152144e408501163f2706144859131e902013e66f3a00952356a5c46547c18c5efd4213f6a388710152c5cb9e247634570)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x241822571c8f6314704e7576137fabaea5e76d1c3bad0c19fa4f59416061942a60a07c65117a35e112c670d5cd89078e3c17b96f60a9253567826e384d4fe467c1daf0686ae93d9054e030a2e11120ff561215b14121045651519e4800f146412415562672d818552471501078265d92 else (if page < 16 then 0x70b5198275a5e77061bc44f725331540f7d92f4fe64cba73a9ffea1b93d640f789906d0661d899d2a0627188fc64f92b4167e04056bd1af73f59cae240c545716107690429213f4692a0e999366df8b6575a0f04376df0143510d56375d969b3215d77e5bca78e85a19afd30b8e19ce2 else 0x725a70394a227a79d5dfa6a5e3906a7cf275b7dec132adea97b1df5d7a822568611f635304ff07b41f628b7e2dc2ce4b5552c94ab822a1837c5a0887c608da8b75e8c5ca21ea847deaa64262c263d00c46415cb513f58eb63d590a640d5b25281826a78978e570456516b28fa15b6adc)) else (if page < 19 then (if page < 18 then 0x41bc50d3fd9056540cfa73ea18f64000ff78e6555030b442e3e68f4a9be239a0b1dc5232b684aa750b9a5d183ae4511eff7ea952d39351f53caa68b312967a8e3610c9220ca670f943b988da1667fd4479224e5b5d59d577971e103becef53735d566c95d5b4b498fa15cc1ab7249ec9 else 0xa57698668f532750696c86931a8b51542ca52057c66eb27af55726e129cdce08a5155faa45e25788ea93992a9b270a1cd6941104241915ab52c0faf70f503a25ca0bd46e9eeb85982a08f915af3195dbd7ae2c7a751db78acd9fa908c1db7871df6194a5ea77d7855516109813c88f92) else (if page < 20 then 0x7eba9b9a99e6f0a8369d38fea868a74a9d169656f76f526f99c05d439c023f889deaa389e6644ab6a7028c01f9d9b62ab99de29cb78c5e30aaea6d99fdc001abb66d2ab5ab33a4a67fcb21e3f2a704953a42d6e739558b1403cc2e5131a15311d3087ba95d2554d93556d541d41760ed else 0x3ee9be3709a9843dbd445b1aac6944b933b4de55a197ac11b7adda045689a3a5692089871233b92e633760714c7990c43f03056a44ad242c70640e6508811c9ba202a80a557f8b6e0167b79f7976b96d39b3a8e9605e6fb3e256c948061f681b00bda479f530385d977661fb1a4d9f00))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x16b9a4960792ea4bc1e3b5775e71738d4c975a690a8418f6c41c99dc70d19ea067955b904e48d152989a55599613f015d976c9c4556b15938e1cf6a786dd556a6c9f33c55f4f57c0d2510d1bcc9c49a176835a5c6939c12696019a3fa15a76465733824df786eb8ffb11515a83e3d6ff else 0x2f4c97e3e01bd9633c56e73369067599cd794bc29f8b39b1074eddf870044ff6365c036ed9b62a430c9d9840c1b94d18a86d8d588aacc64e06c65ec77fa3098b698e84e2575e1774d41a4dd7f998f23969970bf625fcf7f3e052141af16945a5982130612155e6cf773d896a36a2809e) else (if page < 24 then 0x701da6e37625050891f5c305c8bd3f3de5030e697580b24bc3fc623141015c62844f942db0ffd53ecc0a699c1134b80f956ebc2f15454d475ff4ba75f128287d5578b9d7aa603a9607b4c71ac579a68eba5e5e7d69bd92634b56c030956c4602de8e600d80f99a16bb5a45cdc51655f9 else 0x98466f5a0b9a4d76e57417889e1c6c75e1e8ff1a20142691216cd5a0567dd5447fc54403140b0030dac413a85064fbda038e45d74795d6fe493260a56393004bfcfc276a44380b95a05398d8ea6bd8fcb8fb1b2e047db2d3f35c247001d5ea7fcf3257adbad506593379b0fea3fbc089)) else (if page < 27 then (if page < 26 then 0x7b7dc7102b6249039df503692622575985b5cfe2480bea51e8e4a3935cdd5d04685ecc56c1c503f75a78824469a5ba5f028248274821c121574dec67b0a6654ba5ead7d25f4b7ae55798fa567705be3f775c9ee80675858a4518e16879d5f13f809b3f7cfde410ea79152e3038e5e2d9 else 0x22a448d160850ea43848f0d18bd22f38bcd3cf0f3b3cf4bec2f3c5023ca4f6968d08b62fbcbee4b5932c90fd3053eec95b2dc4cbe3468f3a191c62d547932d06a0a13687557403b8b7b05acbbe690407901b0bbd2e2691101848ab4265ecf4b25301185d5d74fe980e68a45687cce395) else (if page < 28 then 0x9aacc342f0206d69f126131d99232c813bc7d48c772f6daf363b0510318959b32c0c322fccc3363bcbf72f70c9451481192ee80f4545959a330899e3eb54ca53494515140e3b315c59668c151314b83a8533556529601c214580412e48beb150059514c4b06949809a140c513053c578 else 0xb22956c55d556e55b515d626d4cb4ffd5763ecd56a55bc2cb55c241f55cc08416814c2113d5693ff956b283da77306a9763180c79313cbf55c7d927560591f3ff0c7256095807da558c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x7950af240915155626c7a0419920564955654768f25535b976408107555cc598f9e01256455405712c7a2fe9f4db1e99d755ee407b1e8c422ff69c054719136450c580489f408ff23e8151d54e8ae00e30005f1b9b48114562155555f437f55e5a68554410855e957e4fc68f654cd584 else (if page < 2 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e8f1ab1e95294f514f0b1eac7ab1eac7a3e955c3b1e8eed74d156fb1e9558b1eac7ab1e98eab1eac7ab1e9527b1eac7a54aac7a6356c7a4019c3ab1eac7ab1e8eee7d2181a544d53db1e9843b1e8c40562d55d54fe400b1e95c555b4ff6 else 0x6292c7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a4a32c7a4fe2c7ab1eac7ab1eac7a7e5ac7ab1eac7ab1eac7ab1eac7ab1eac7a6862c7a3e82c7a4022c7a550ac7a8feec7a62e9550689ec7ab1eac7ab1ea3ff7129586b1ea518b1e810454aec7ab1e8f31b1eac7ab1eac7ab1eac7a)) else (if page < 5 then (if page < 4 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e9531b1eac7ab1e8ca1b1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a0be5709b1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e9708b1eac7ab1eac7ab1eac7ab1eac7ab1eac7a54eec7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a7d32c7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1ea9108316c7ab1eac7ab1eac7a) else (if page < 6 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e9f41805ac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e8bc3b1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a8e0ac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a))) else (if page < 10 then (if page < 8 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else (if page < 9 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e9a33b1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e9f1cb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a)) else (if page < 12 then (if page < 11 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a4b72c7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1e9a00b1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a) else (if page < 13 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else (if page < 16 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a54f2c7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a54eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a)) else (if page < 19 then (if page < 18 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a) else (if page < 20 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0x9b86c7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a) else (if page < 24 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a)) else (if page < 27 then (if page < 26 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0x956c7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a) else (if page < 28 then 0xb1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a else 0x2c7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7ab1eac7a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x61028813c09b4f0a0d3c23f4e06701b80bc050027812808d4e06701b80bc050027812801d9e06f027803f3c0de05f027dd026811401bb40ba04d022dd028813408bb409a04b022dd026812c08ba40b2049022e9024811c08b8a0650228017140aa045002e281940aa045c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101e00e0060020c104081040738208102080ff0408203f01ce0810407e03dfe04101f80be080fc05e01f9b02d80ec03e01c00dc064016ee037013805e5e12997847f780bc04e00fde02f015803f580bc05600bd603b01780afb01780ac017ac05e02d015de02d015802f380bc0520278f84763e119be01f00b803ed807c03600bec03e01b005db00f8074037f00e806c017f00c805c00f3c05e01f007de01f007801e780bc01e00bbc03e00f005c9014806401348064012007,0xb770b490b330b1d0ab90a550a2609f709c9099b096d093f091108e308b508860857082807f907ca079b076c07560740072a071406fe06e806d206bc065805f4059005610532050304d404a60478041403e603d003ba038c035e0330030202d502a7027a024c0236022001f201c401970169013d011100e300b60088005b002d0000) else (if page < 2 then (0xfe07d03d80eef2171bc8507c81dc0d2059fe07702b80dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88506e212fb88477f81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de02fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06be206d02680b7e81c40da02dfa0710368137881b40d602df207103480a7c81c40d2049f20690338127881a40ce029f2071034819ec214fb08506c212fb084a6c2119c205f02e8167f817c09e01ffe05f02b807ff817c0ae04ffe05f02d807ff817c0b604ffe06102f807f0817c09e01ffe06102f813f0817c0ae01ffe06102f815f0817c0ae04fc205f02d807ff81840be05bc205f02d813fe81840ba01dfa06102e8137e81740b604dc205d02d8137c8164092019f206102c8067081640ae019e20610288137881840a204fe205102781278814409e04d,0xa600a320a1c0a0609d809aa097c094e0920090a08f408de08c808b208840856082807fa07cc079e07700742071406e606b8068a065c062e060005d205a405760548051a050404ee04d804c204ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x67832418e087e7067832418fca0c50428117941aa0c5022ea833418a045d5064831408b0006082f81780b80580282020c10588106020c105c8107041720b1020c041820bf020e082fc162041ff05f82ec13ffe0bf05d82defc1760b704fff830417e0bbc105f82ec13f820bf05d82def81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebec1760ab04ddf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806d820b10548247041620ad048d882b4152091bb05682ac117d20b1054829edc1520a7043df82ec13e09bdb05d827c1377609f04d822f6c17609d04ddd827413608bbb04f8274137ae0b704b821f5c16e09f04be882c412208dd10488234113a209104782364411e08d044e7827c12208fb1056824411b9a09d04882373412208d045ce824411a08bb10548244113920a9048822724122089043c081c40c20418103c81c40830207d0388106fe179bf8506fe12fbf84a6fa171be8586fa141fe07b035816fe81ec0b603b,0xc4b0c1c0bed0bbe0b8f0b600b310ada0aaa0a7a0a4b0a1b09ec09bd098e095f0930090108d2087c082607d0077a074b06f5069f0649061a05eb05bc058d055e052f050004d104a204730444041503e603b703880359032a02fb02cc029d026e023f021001e101b201830154012500f600e000ca00b4009e00880072005c002e0000))) else (if page < 5 then (if page < 4 then (0x4e80766c0372e01791008c7803e3401b1200987003c28016020fd0708306020fd07c8386020ff0708306020ff07c8386020ff07e8306020ff07e8387fc1ee0ef06ffe83ec1ea0ddfb075836c177fe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1ee0d705bff83dc1ce0b7f907b835c16ffe0f907b82dfe41d20c9054f4839c1920a9f9074839c193fe0df067827f841be0cf04fff83841be0cffd06e833413bc20dd0668277f41c20dd066f083741b609dfd07083741b7c20dd06d8336020f90708367e41c20d9064fc83641ae0c9f907083641afc20d906b8327841a20c9048f0834419a091e1068833c123a20cf06482474419e0cd048f703781a00cf065031811dbc0d0067832818c08e02777833c18e04fef067832c09f9e0cb063813fb419a0c5046ee833418a08dcd065831411bd60cf065822fac1b60cf065f4832418a089d90648314113d20d90648317641920c7062f3835c19e0c7,0xb2b0b160b010aec0ad70ac20aad0a980a830a6e0a3e0a0e09de09ae097e094e091f08f008c1089208630834080507d607a707780749071a06eb06bc068d065e062f060005d105a205730544051504e604b604870458042903fa03cb039c036d033e030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7c03801300780300063c01c00980380180031f00ce04c01e009c018f006702600e004e00c7003381300600270063f819809803f0130031f00cc04c01e0098018f006602600e004c00c7f032013007e0240063e019009803c0120031e00c804c01c0090018e006402600c004800c67032013004e0240063301900980260120031e00ba04c01c0074018e005b02600c003600c6702d813004e01b00633016c09802600d8031f00ae04c01e005c018f005702600e002e00c7002b813006001700632015c09802400b8031f00ac04c01e0058018f005602600e002c00c6402b01300480160063c015009803800a0031f00e003c0180027f00ce03c0138027c00cc03001300279c0c802701200279e0c5060813c08a041e283138a044808207fc0fff607bf703bfa81d7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f7a03db901cd980ceb405b5602ba9014d3809e9404b3e01f,0xb5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103b50379033d030102b802a2028c02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 6 then (0x3e01980ae03c013005dc00cc057018009802efe06402b80fc04801778032015c07002400bb801900ae030012005d9c0c8057013809002ef005d02b80e003a0177f03c015807e03800b3e01e00ac03c01c0059fc0e005601f80c002cf807002b00f006001678038015807003000b3f81980ac03f0130059f00cc05601e009802cf006602b00e004c01670033015806002600b3801900ac03001200599c0c8056013809002ccc05b02b00980360166402d815804801b00b38015c0ac03000b8059fc0f005401f80e0028fe07002a00fc0600147c038015007803000a3c01900a803801200519c0c80540138090028e005b02a00c003601467032009c048011ff03f013c07e03e007bf81f009e03f01e003dfc0f004f01f80e001efe07002780fc06000f7c038013c078030007bc01c009e038018003dfc0ce04f01f809c01ef006702780e004e00f7f033013c07e026007bf019809e03e013003df00cc04f01e009801ecc04f01cc09801ee006602780c004c00f78032013c070024007b8019009e030012003d9c0c804f013809001ecc064027809804800f7802e813c07001d007bc015c09e03800b803dc00ae04f018005c01ef005602780e002c00f7002b013c060016007b3015809e02600b003d900ac04f012005801ece054027809c02800f6402a013c048014007bf81f809c03f01f0039fc0f004e01f80e001cfe06602700fc04c00e7f032013807e02400732015009c02400a0039e009e04e01c003c01cfe07e02600fc07c00c7f03c013007e0380063e01e009803c01c0031fc0e004c01f80c0018,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a3709ee09a5095c091308ca0881083807ef07a6075d071406d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3a01900aec0271404a0058a00d002c50048017a01cb7611abff81f80f003f01f00e1fc0f003f01cc0e1fc0fc07001f80f8060f807001e00e6060fe07803800fc0700307c03c01c00780380183f01f00ce03e01e009dfc0f006701f80e004efc07803380f80700277c03c019c078038013bc019c073038013bf81c00ce03f018009df80e006701f00c004ef807003380f00600277003380e606002778038019c070030013bf81f80cc03f01f0099fc0f806601f80f004cfe06601f80e604cfe07803300fc0700267f038019807e0300133e01c00cc03c0180099e00e006601c00c004cfc07c03200f80780247f03c019007e0380123f01e00c803e01c0091f00f006401e00e0048f006401cc0e0048fe07003200fc0600247e038019007c0300123e01c00c803c0180091e00e006401c00c0048fe06703200fc04e0247e033819007c0270123e019c0c803c01380919c0c80398138091e00ce06401c009c048e006703200c004e0247f033019007e0260123f01980c803e0130091f00cc06401e0098048e006603200c004c0247f03c016c07e03800dbf81c00b603f018006dfc0cc05b01f8098036fc06602d80f804c01b7c033016c07802600dbf81900b603f012006de00c805b01c0090036fe07e02b80fc07c0177f03c015c07e03800bbf81c00ae03f018005df00e005701e00c002ef007002b80e006001778033815c07002700bbf81980ae03f013005df80cc05701f009802e,0x10aa108b10791058103710160ffe0fe60f9d0f610f180edc0e930e4a0e010db80d6f0d260cea0ca10c580c0f0bd30b8a0b410af80abc0a730a2a09e10998094f090608bd0874083807ef07a6075d071406cb0682063905fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x1f20c105ce082e4153f20b905bdc82dc153820b905bfa82569412bea0bdbd052fa82e6e412b720a5bd05cfa82cecc12b660a5bb05b82cf2c15608bcb04d822f2c11e08b9b047822f2c11a08bab046822e6c11a08b8f046822e9c12e087a7047821f1c112087c505282171412a085c50468217141120858b043c582161c10bf40f2075f6073ee073f606b015ed03580af681ac097ec0da06bee067013e9033809fb81a40cfdc0ae047ba055022d902a8116d815fe810407b0407a01d8203d016c101e80efc8104073040720198203901bca015ea03df402be8097300afa033ec06e033b4052025,0x731070f06ed06cb06a906870672065d06480633061e060905f405df05ca05b505a0057e055c053a051804f604d404b20490046e044c042a040803e603c403a20380036b035603410320030c02f802d702b60295027402530232021101f001cf01ae019a017901580137011600f500d400b300a0008c007900660053004000200000) else (if page < 9 then (0x714376f0236deb0344eae343e8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd000e206102080f80780290104001f80e106f03681b00d406803338a0e5066f141ca0c9a0030010004101f00c00411e02780f804001f00d005ae008003881b00c204f01800bf8a0cd064fa03041760b70520252e008003881a009e04901800bee008003881a00c204f01800bec008003081780b80500105800f207103081780b00500105c010007103601a00a0030b802000e206e036013c09a030e28134093fa0f907afd83bc1d7da0eb055fd83b41d7ca0c5052fa839418bda0e5062f4839418bd60e7eb072f38397741b609bfb06e836f741b60cbf706b825fdc1ae0c7df06b825fdc1be0d7d906b825fdc1b20d7d906b831f7c1b20d7d50628257d41aa0c5dd06a8317641aa0c5db06bed83575c1abc80d4066032018a084bd0568277f417a0bbbd05d8276f41760adc105e82efe41720a9,0xabb0aa30a8b0a730a5b0a430a2b0a1309fb09e309cb09b3099b093708c608a30880082907d2076e074b0702069e063a05e3057f052804c404a1047f045d043b041903f703d503b30391037c036703520330030e02ec02ca02a8028602640242022001fe01dc01ba019801760154013f012a011500cc00aa00880066004400220000) else (0x38a0c9042f141fe0e705f02e016e0b204b6b106a81840be04fe80703e282dc06fd00dda071037819005f55005e01f00780138a0bb01dfa837014009d0466402a013008904302138a0cc06402b815002e0147140ca04de806ed03501980c9c08d63c80cc064031412bc507c033019009803c0062000f807083701a80d00640280131ac09e04c025c10d55001400600268033014009c04882381140880426e02f014009d04d0232800c0038810407c03c01c0082aa0214014006cc056027011e08d0426803201600a8050026012208c0426803141600a00488216e008003881b809e04d01800b7c01d00c005c02b81580a905302900617004001c40dc06802680c3ab1c0c0e206f032013e5c06e01f00c005e023bf02000fe07303700fbab1c0c1c807903881a80d3bb0d5fbb0d8605f027807ef007d03c81c4092019b805802a414808f043ed03381980cb0457202d01580a8022009002800c004a081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf8260031cb0e2e0e603372c38183900c9bb0d860da02d6b03438330099d58e820f003874038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013bb583f80fddac1f807ce7c717,0xfaa0f870f230ee40ecc0ea90e5d0e1e0dfb0dbf0d760d1f0cfc0cbd0ca50c690c120ba10b650b330ac30a7a0a1609e4099b092b08e2087e080107aa075e071406ca06710659061a05d00587054b04dc04850453042103ef03bd038b0359030d02db02a902770245021301e101af017d013e010c00cd00a800850062003d00180000))) else (if page < 12 then (if page < 11 then (0x9601b007803001680900197804001e40e806802c00e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1802c00e004001900a00223005801c008003201600a76833418a0b0050024411d8a0bc0500274134085d0062828012208e042c001fa0f407582ec15b0007c83d81e80c905c7f030017e0b6057027b0017e0ba05b02b813de00ef075039819c0ae8003841bc0dc068028230058010006402c0088083f01f00f00700302f014009d04d02501190107f03f01e00e00604041fc0fc07c03c0181fc0f007783a81cc0aefe06002fc1740ae04f7402e01520a60520223a01700b00548298111ec0ee074039c18c0a6ca055026811c08c045fd03b81d80eb06502abc01800b105702b0151d80dc068033419408cf907b03d01d00d805c7d03781b80db065026bfc1f40f6077037817dfa0fa07a03b01b80bc8003fc1f40f607702fbe01b20d606a0320131c00d906b0350190098fc06e83681a80cc04e7f037c1b40d6067027a000e106f03701b00a08003841b80d80680283401600a00488238111a00b0050024411c08cd0058028012208c0447083781b80d80680282000e106f03601a00a08003fc1ec0ee06f02fa000ff07d03b81bc0bede05f028013e0960476f028013e09a04b023b7817c0a004f826811d8c0a604b0238110087e805c02c01520a60527c03c01d20e60720323c01d20e60720320151e00e006883381980c8fc07803b41d40e40667602f015a0aa05202333015809c0468228109f80f007683a81c80ac,0x12f4129d124611ef1198114110ea1093103c0fe50f8e0f370ee10e980e4f0e050dbb0d720d290ce00c960c4c0c020bb90b6f0b250adc0a930a4a0a0109b8096f092608dd0894084b080207b90770072606dd0694064b060205b8056e052504dc0493044a040003b6036c032302da0291024801ff01b6016d012400db009200490000) else (0x3f01e00ea07202f01600ad0550292f808003e81e80f205c01e47007802000e806803200ce105e02741340940465d827c13a091042f1419a08596013407802f01680a8053dc0de068033c194097043e582b81580aba001f40e204101f00a40411803c818408201d00c80225c04f01f00c005e02a0135c0100071027813405e02d8e013407802000e80680297c04001f40e807103580eef008003c81d80e804901c5f80fe076038818409e03ef907083781b80d00507402e01600a9052021f301900b605400d8051aa0c505e028013a09a8003f41f40d506282ee000fd07d03e419a0bbbb0500274128091045c001fe0fd07a0334177fe0fd07703781820bbe505b026006c018fe07c03dc1ac0b6b605702a014e086e605b02b81500a7f807b83981ac0b6fe07e03ec1d40dada04f027013608ad605b026012e086d404e026012a084fc07c03d41c80d4c8063829c12f0007f83f41e80dc05dc001e40ec07403081780b005001c0082c0080030817809e0490100066e00cf04001c40d805f02780c23004901c008003201600a5c00e2068030813c08202fbe02000fa07a02a81140797804001e40e805701c005ef008003c81d00be05701c4700fa061022808003a005b802000e206c034013c0616003e818409e04d020807e3807b02d80f004001d00a7c839c1b00d00678324111a00c906082a414009104767832414c096047022010f7e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00d803c9701b807c030017809801d6004001840bc0580280082c008003081780b805801058010006102e01600a00209601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008,0x13d21362130b12b4126b122f120c11b5115f113010d91082102b0fd40f7d0f260ecf0e780e2f0de60d9d0d540d0a0cc00c770c2d0be40ba80b6c0b300af40ab80a7c0a400a0409c8098c095d09130896083207ce0777072006c90672061b05c4056d051604bf0469041303bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 13 then (0x1ac40fe05f02a007eaa00a403200a004f57358eb1011eb1009e3405702a006e027c6c5d105702a006e027d620e00306af07001fc0be054027f0235781fc0be05400ff0235781fc0c205f02a75638181fc0e206f0327d03781b80db06502ec13fac0cba1c50260123570714098048be02000fa07303600f3b51abc0e206f032013e5003801800a40460088c016007002000c804fa01bb4047cf8ddb1801c008003201300476a35781a80cc064fc06701f00d4066032013bab1c0caa812e037019007c03001780b401c004d5e0e003001680ac054e046af009f0235781cfb51c0efc08003f81cc09e03eec06282f015a0aa042f6a35781c80d40660326b103f81840be054e046af03f817c0a804f8f016c09e03e01d808003e00ee046af030817c0a804ffe07e03c01c20de06783341800a004ef0235781e40c205a02cdf010007d03881ac0b803bff07083701b00d005070235781e40b405900cfe83841bc0d80680282fc08003f81cc0bc03ee106d82ec14009d04a6ae0e282175707140cbac41ae05a02a6af07003500be054027807f1b02d815c036017714072019344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04ecb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a38b03901c006403070235781680ac054,0xf4d0f0e0ecf0eb70e9f0e870e480dfc0dd70d8b0d3f0cf30ca70c510c120be00b960b4a0b000ab60a910a790a2f09f0099a090008b4088f086a0852080807bf0773073406e80684063805bb056f051804cf0483043a03f003a70382035d032b02d20293026e0249022401ff01da01b50190016b0146012100fc00bd007e003f0000) else (0x702357858010006102f014009a02000cf5638185c01c807d03c81c40dc0500186e02f00f806002f013008003e01600750410007103701840bc04d02280c0041da8d5e17004001f40e204f02480c2aa04a006002901300640140068003c81c40920300148080033f00f007503201680ac0540097d03a01c40dc06102680f00618004101f00c003a01900b0023fc1c20c105e02e016009fb802000e206702800bc053e00cc03801680ac0540267803200e006a0330190091e00ce03801a80cc0640275f00fe07d03a01c40d603cbf01fc0fa06e02f01040777003f81c40d806802080be3005801b808003e01900a4b00d804101780b404800c8f01fc09e02f010007c035abc1c007f02f815003ff20d705d82dc13e036e046af030817c0a801fbb050027c13a08c042de00fa07903b0160083fa0cd06082b41540918003fc1f20e505b82a79f83f81f807e03e73f07f03c00fc070ba409e04c007803174813c09c00f0072e9027013001c00c73f07e03c00f8070aaa0cc057013005de40e206c030814008203e01e00a404180080037010407c030017809804000eeac72d0be03fc1f60bb04001f40e802d8003e81e80e806102e01600a003c0104001e40e806803081780b005001c0082fc08003f81f40d605e02780fb8a10107c83841bc0dc06682823c05702780f804001f00c803a5c07103580f8076030017803be81e40e206e0280124060019fa07403881840bc04d01e00823c05e01d808003e0160074001c20de06c033418a0a0fe07d03c01d80eb067032815c0aae800e003f81bc0c8060017dc010007103701b00920450186ec03f817c0a804fe7c715037813c05f2c03601140780300168017c016c09803801040737004001f40e206802780c005b8008003881b80d804f026810407c03001070833417809d04a02475881840be054027f4037681fc0de064017df810007f038819c0bc03e01beb107801c35881a80cc0649701c40dc03e01b80bc05200e,0x167715f7157714fb147d140a13a4134112df127d121a11c4116d111710c1106b10140fbd0f660f0f0eb80e610e150dcc0d800d370ced0ca40c5a0c1b0bdc0b9d0b5e0b1f0ae00aa10a2509a8092808ab082e07ca07660702069e063c05da0583052c04bc046303ff03c00381032a02e1027d01f301aa016b011f00bb009600640000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x23c05e01f008003e0139701b807c03001780a403e0078003841aa0cf062828009fc08d5e05f02a013c03f1e030813c07c02000f806801d1e01f008003e0130076ae0e285c015808003e81c40dc04f0185f010007d03a01c40d603c015eae0e2835758197438a0cc0646b032e87140cbac0cba1c5038814409fab838a0e5d6065d0e28017e41ec0e50708314171aa0b6057010407ff40be05d82a813403adf05b02b808203fff07e83d01b80c105deb032e871410b8d8bf20b6057010407f7804001f40f206802c00e2fc17804001fc0f2074033817807c03896014409a04501e00c005a029d6065d0e281840a204fd6065d0e28156000e106e03601920a0048d0010006102080f807003000ef14180051007c001f20e806b82f81700b701b60016008203e0180074032008f80700364190098c8060827c12208f0260107fc1fa0c105f02e01600a0e806082a41480910445c4100079034016008203e01800831b05c01820ae04602000e206e0340140083ac038a085032eae0e2801758197438a0d5d6205f02a013c03f600a7033810006e030817809e049022808001d55009e02f0078013641920c5058028012208e9601b007803001680a40197f04001c40dc06102f013408a0300107403811abc2fc08003f81b80c805e02a00f80777004001c40dc06502280c2c008003081780aa04501058010006102a814008a020c680b6057010407f280328114070030014809b1a02d815c0a8013f02357858010006102c014008a02000ff4035785f810007f03e81b80c805e02a00fa000c105f02e015a0a0048fd03a01c40dc05c0280134082030e807302e016c0b005702a41498a0b805b02c015c0a9042eaf07f01c40de064017eaf07f01c40de064027d5409701b807c02f01680a403e004de06d82f81760b6050027c130086eac70307303900cc064,0x151614cc1468141113c51361131712971233120e11cf119d1151112c10fa10b11075102c0ff00fa70f750f290ed20e540df00da40d720d1b0cb70c870c230bc00b840b2e0ad80a8f0a1e0991095f093a090808c9083107f2079c074506c7062d05d6057f052804e90492045303d3034602ef0280021d01c7017b012f00bc004c0000) else (if page < 16 then (0x38a0ff07c813afd17441580a8012dd204f027013001e00af141f40be05e02ec15409acba1c5067033019004ee283c019c0cc06401c009dc506703301900ac02700b3801be0d906a03201312e01f00c005e0230077020e2833819806102f807ff41f20bb05c02c8148094c004001fc0ec06e02f010407c0300106b103881a80d2045014f603041600ad05502939418a0bc05802b4155fa0f907b03a0183c507b02e016e0b2053025a000e106c033c13e091e060f00386b10b003e010006102f01680a0020e2813400bc0c0e406a03301939018a0ac05402970416c0b005702a410bd58e061c505702140e206f027d0018007d03881040700300107002fc1620ac03000b358197438a0e5c005f81840aa0418e017008202000e8050019a20cf04881c0098048e283c01ca07002601230010006102a814008a04101f00c0041ac41f006102d01640a98004f02080f8078038018008003e013c002080f807803801800bc04602000775635783c00fe06f032013f2e87142c00e004001780aa020e283841aa09f048ff83e41e80d806082de80079030810407c03c0180082000ff07c83d01b00b78f00ec05e02000f80580178d015c09e02080feaa83c01980700265d004c0062aa83f81c007e0305d004f007ae80270039bc0d705f02ec14009f0470212e8169c045748b52022e283f01980c804e010407bfc0ce05701c40de064e106a830413ff00f007203201700b00548290111c507f035415c071037f141fc0ce06603200fc04ed62073cb812e05d02b815806e01f00c001dfa0de06e036c1940bb04fdc010007903881b80a0030014fe833414009d04a02477607140b4056,0x12f612c61287123b11e41198114110ea10a110570ffe0fa80f2b0edf0e960e4d0e110dba0d700d4b0cd80cb50c760c3a0bf10b8b0b270ade0aac0a700a1909d00986090908bd084007c3076a070406c7067e061a05d00579053a04fb04d604970472044d03ea03c503a00349030002d10261021701c001a8013500df007b00320000) else (0x1ac0cba1c506001840a3fe0fd07083781a00cd0507142000f807083501a00cd0500274131aa0c505e028013a08ced60f906082f81600a003e6b032e87141fc0ce03881bffc1fa0f9066830417c041d606802c014009e04c025c12397c38a041d6212e037019009e03e01800bc05a02900ffc83a01b00d705f02dc12c036de06b828013e09c0470228109ac41fa0d4068033c14007902c80673c1920ad050027412208804274031416e0b00548244114084e406a033c18a0b00548280122084cf066828012208c04402134019e0c5058028012208cc904882281139e0cd05802b41400910426342bf04d825c12805b02b8150084037013c08a03e01c00dc06002ffc07c83c018204101800834019e0b00500244118084cf06482c015a0a00488213401920b0056828012208ed005682a41400910475550640260090018ba455507802600e0018c6c55507802b80e002eaaa0e0057018005d5a091046821b1415209104502267c12208f0427602ec1600ad046021b3c12208f04257e2aa804b4019a0b0054828012208e8a04302135885f810007f03701900bc05401f00df2817e0bb056827c11c08c045f803401800ae054028012208e0446783341600a00488220109ac438a17e08083040f0064030815007dde0ae05602ac11bac42fc0d404001fc0fa06e032015009e03ed625d004f021009e00f0026b10bf02000fe07d03701900bc05401f6b10e283e40c205f02a4780c205e02080f803e0160076b10bf03901a807f03c81900a804f02080fb5885f81c80d404001fc0f206402a013c07d7e04001fc0f406e02b80fb5885f81a808003f81e40dc06402f015007dd58e0617004001f40e20640278124061f00ae04e01e00c205d02b015005dfa0db05f02ec16409f01d7f83e81f20ee06f02faf008003c81940b004501c5c0100071035813c09a0309701b807c02f01500a401d4e06701b80bc04f026811801d0007f83e81f00de06b02f816d2e033813c07c03001780a401db0838a0d4,0x16c51679162315a5155c150314aa145413f113cc133f12dc1279120611a3114010d0107a10240ff50f9f0ec40e6e0e180dc20d6c0d230ce40c980c4c0c0d0bde0ba20b730b2a0afb0ad60a800a5e09de097b090b08b5083507f9076c07130693064705e3055604c9047203e5036502f5029f025601ff01a8015100ed008900250000))) else (if page < 19 then (if page < 18 then (0x1c08d5e16004001ec0ee06102f0140041b80bc03701800bc05202000f806401dac40f207103201840a804f02480c0041ac42c008003c81c40c205e0280134041d00d5e17e03f81f40c806102a00f805f00071037014009a04101f00e005a020c004001c40dc04f026810407002d0107030bf039010007f03e81900ae04f01f6001fc0f206e02f01040780370107903881b80c205e0280124060020e2838419a0b005682a0140098048e001f40f207602c010407c0380186ec0b002000c205e0280134040019be047010007d036013404001d0067d03c81c409a04502080f8052020bf02000fe079037018406e01ffd070835c1a80d00678324141c506e83341600a8050026012380080034010405a02901000238a0fe07803800de060027de010007903b01d00c2019e283fc1d60be05d82c815b0007f83f41c80d406782fa3806102680b404001d00cde010007f03c81600aa0378f017807602f00f80640172803c819c06002f0148093781760b7050027c11c084de06782ec16e0a004f82138a83f81e00ce037819005f7c03e81d00e204d0208076f007d03c81c40ce038013cb80e204f01b80bc05201f8003f81c20d5062828013d28038812406002d0148066c80b405602a00e806c033e106782ec13e096048e783341400910458223e41c20de0648304123abc1c007902d0164033abc1fc06102f815009f7c03e81e40c204d016ea83141760a004f8277f81f80f804081c40837c03e81e40d805b020eaf07e01c40da066016fe83841bc0c906082474383300fa05d02b0076f007f03e81e40b0037e820f007001c00c1cfc1fc0f803f01e39f83e01e007803874107c02780f001eaaa0f004f01c003d5541e009c0380072aa83c01c007003055507f03200fc048d5e0e00398183ab1c0caa812c09401c40d406601e00e005a029e0617e07202000fe07d03301900bc04f01f4b80fe04f01f00c005e02a0075d0016809402400a0036b032e87140e2061028f403601a00cf06482a4114084,0x16d1165115d5155514d5145513d8135b12db126b11fc118b111b10a810370fc80f640f010e9d0e3a0de30d8c0d350cde0c870c300bd90b820b2c0ad60a7d0a2609cf0978092108ca0874082b07e20799074d070106b7066e062505db058f054604fa04b00471043203f303b40375033602f702b8028601ec015f00fb00af00630000) else (0x10007f83f41d80bb05cff83f41e80ec06082ef9f83fc1f00f007303941760ad0408106e008003881b809e04902080a7ab1c0c2e00e404001c40dc04f02480c005ba00be05c02dc1640b0050024410e036dda0f80780380102041c105682a40837007e03e01e00c805702000f004f01800bae80278138098040010407c03801b80c0040008fe078038015c08103f010405df00b604c0104073a1c1e00e006703300a204ee283941780b805802b415374013c09c04c02000b804101f00f0076030ff07083041780bb05c02c014174013c09801b805f81197438a05a02b7283141780b00568232000fa07403881a00c204d01e00c2020fb07003741a80cced46ed07801c3b51abc1e0070fc07803bc1da0e40667e833415a0aa0520276000fd07d039418a0bcd601c5072833809d97438a0e502aeb02d814e09804beaf0b003f810006102c014009e0450105801f00f00640260100070030817009e020b802000e206502781140611807803801900ae05402701300700176001fc0ec061027810407c0300178083f81e0070030817c0a804fd5e16007e03c01a808003801840a804f02481140417008c02000e204f02481140700300178080032014e70630314152096048823811408797033c0a204f01f00c005e026ee07203781a80cf066832018a0b0050024411c084e805802a414c088ba011804e026007002000b00233413e09d048dc01fc0ce05702000e206f028011406140040018408203e01e00c0033cf838a06a0336402a014e0980448213b51d04d5f97438a0e003501980c197438a0f803881a80d2066026716358197438a0e4d406782ec16e0a004f82125c06e02780f806002f014801f2e87141e0070035019ba81c20de06a03401980cb064028013008ae406a034019e0c505802b41400910427142000f807083501a00cd0608274131bc0d6068033016c0a004f82701300910440213e41c80d806a033c1920c606282a41400910426ae0e282d815c06e02600f806002f014809001dd58e0612e038819007c03b01b80c005e00ebc046010007903a012408a02000c80530010006e030813c082030017809803f0006102f013408a04101f00b4052020,0x18e11897184e17ce176a16dd1660161415e5155a14c0145d142113c8137112e412811242120311ba114a110010ce109c1053100a0fc00f810f4f0f130e930e080db10d330cb60c600bb90b140aa40a40099c096008fa08cb084d07e907b7076e074906fd069706580602059e055204c8044b03cd0336029f0205017800fa007d0000)) else (if page < 20 then (0x1a80cf05f02ec14009f0424001fa0f707a037c1a80bc8003f01c20de06d03501a00cc064c001fa0e106a033c1920c50507e83e41c20df06a0307fc1fa0f9072035019e0bef907083581a80cf04e8247b584001fe0fd07d03e41dc0de056ff83e81ec0e406a033c17dfe0f907203841a80cf05f73f07f03f01e0081020ff83e41c80de06a030416e036ee07203781a80cf064824410804e8003841b00d40678324141fe0f907083501a00cd05070033815c07103781900c10007c838419e0cd0504001c20cd05d8274123ac0cd05d828013a08ce106e835819bc20d605d828013a08c8003841bc0d4068032414009dff070837c1a90007c83841bc0d006682835019e0be050027c13408ed406782f814009f04e8213841be0d404ff0837c1a80cfea07202dc1520a7ff07c83901a80cf06082fbab81cbb51d040e5fe0df06a033ffc1be0d404fc001f20f60750360153fe0ef072033ff41c20dd06b6f835019e09fda06b0353a81cc0e4ff07c83d01d00d805bfc83a81d20a9ed073fe106682f01600a904e8247f41f40f40760384179bb0027fe0eb072035c19e0be05d82df8a0d705f02e016e0b205300db5783800fa05d02b015003b7c04001f40f407902680f2000f207603a01840bc05802680e0041c08d5e16004001fc0c20500268080033a1c1f80f006601c00da02dfc07c0380102071020eb10bc04a01f00e003880e006002901300675785c01f008003881b809e04d01800a7fc1c20de06a02ec13e09104702135899742e00cc06402000f2071037019009e030c6814105b02b8150084037013c07c03801865e31b02e815c09e02080fee008003c81c40dc04f02480c2e007903881b809e04d01800b72e87142c00fc07c03941c0098040014009e020e805802a412e087,0x144113eb1394132312bf1276122011ca1157110110ab105f0ffc0f8c0f350edf0e890e3f0df50dac0d7d0d340cd00ca10c4a0bf40b9e0b6f0b400b040aae0a960a710a420a1309c9099a096b093c091a08f808af08800868081207c907b1074e06ea0691063a05bd053d04e4049b040e038e031e028401f7019e013a00d6003c0000) else (0x17402300dc05e02c014009e04c024411c08c040010407c0370180083b819e0c906282c0140091047013b2e87141aa0ce0277141fe0fd06f0304177ac40c205f02a007fb503300e206d03300b7589740aabda8d5e5d02aaf3e011eaf07c01c40d406903300a6e008003881ac0d0030015ff83e41e00c105f02c01400410187141fc0fc06d03041760b704d756381955025c0ae042019009e03e01d80c005e004c8054026012e0890426a830413e0980300107e41e00d506082a0082030f007003541820a80408107e41aa0c105481040618a09d048823410da00c506082a414009f048822b3c18a0b0050024411fbe0db05e028013a094d0064830415a0a004e824411f978c6a0fa05f02f016409a01d65d2fd174438a10007803841b00ce06482e01580a8050027412208e04000f807803801800be000e106a034019e0c90500276000e206e03601a00780300168090019c009e030013c05e00f0025f907003501820bb050027c11c08402080db881b80d603e01e00dc05e02d014f403981820b805b02b81520a4048eb00e283381980c80275d009701c80dc06402780f806e03001780b4024004d60170066032010007903881b809e030016eb131b155025c0b605601b80c804f01f00c005e004ff07083701a80d006082834019c0c5057028013c091042e703141600ae0500278122085cba1c507f03e01e00e506a033810003e0187203501a00c5058028013a0910476282c014009104702174018a0b0050026c1300970488238109c80e106a034418a09104265d0e282140cb8d8bf20be05c02c814c09601b70837c18209ff407203501980c806282f01700b2cbc63507d02f01640aa04d00ea000f9070835019e0c905050018004101f00c004a020d006082ec16e0b0050024410e036cbc0f605f02e01580a805300d805e02b0147e03741b40d4062824411a08be283f01f00d405e02e0164085aa804f00f803c0090007f83901a80cf06082df901a80cf062830415a09d0488212aa01c80dc06402f013c07c03701800bc05a02000f8064024004bf20fe05701c40de064d620fe03881bc0c9dc0d4068033c17c0a004f8212000fd07c837c1a80bc05c6f035017c0bb050027c11c084,0x192d185217e217a31759171a16ce16a91677165f160615af153f14db143413eb13a2134c12f612ad1271120e11c5117c111910b30f8a0f260ea90e530dc60d570ce70c9b0bf40b670ac00a6a0a0709a4091708a7085e07e1078b075906f306c4065405ee0597054004d0044303e0037c033d02e6027601a8015c011d00ba00630000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x1da8d5e14e06701b80c805e02a014009e04900773f07e03c0182081020fd037c17c0bc05d82c813c09c01d6af0b803e0100071037013c09a02f014eaf0bc04a01f80f804001f00d406401b80c0053bb00e7c0c2e008003f81e40e407103501900a0030ed610106081f80f9c08d5e07d03081740adac40fa079038818409a03c01800bfa083f81c007e0307f839c1c80db06a033c17c0bb05bf141ec0e705f02e016e0b2043d8010006102e01600a001fe285801f80f8066032018209104001840bc0500106a83381980c506082ec15809f04c024408a041f006603200c2051027f142f00fc07c03801aa09e02f813c083ac038a0cc06400175798d01f80f4072036018a0c105d82b81580a8050027812808002f011408203e01e00e80610006082f81780a905002478a0ff0708354182091c6814106c03041760a004f02500bc03e01d00c005e0200076b107e03e01e00e406082b8100050022810407c03cd621780b803f01f00f007202000d405002280e0061c507f83841aa0c104880ff58997438a0cc06402b813c07d03c81c40c205402800f00700300106b132e87141aa0ce04001fc0f204f01865d0e28330190065d6207f02f815009fac4cba170066032010007903881b809e04501876b07203541980c8062830417608403e01e0082030dc06082b413a094048f0236183800be04f00ff141fc0f006603200fc070e283c01c00cc06401c00c1c507e03e41e00cf06081063005502280e004001900b702357858010006102e014008a02000feb834019e0c8063830414009d04882131b17442500b605702b01500680185d004f02700b601bba009c04c02000b804101f00c004000ce2820409dfa0f907083781a00a0e2a0fe07e03e01e00810390107f01f00f00720380102064020f6b07e03e0102041dda0fe07803801020418003f81fa0f9072035019e0cc064831418204ee7e0fe07c03c0102041e283381980c802700175885f82e016007f03c01c00d404001e40dc05e028011407c0300107c83c01d80e80648304082030cba1c50bf03941c008003f81e40dc03ed6217e0bc03f81e00e004001e40c803e01bf283141780b0056824410dc80d4068833c18a09104271419c0cc064015409dac41fc08003c81c40c806102f01500a004d0180082fd17441580a804001e40e206102680f006000cf907803a01b00c102080c2000e206e026811408203e01e00e006002d01480838a0e0067033010007f03881b80bc04e01f00f0070037,0x1c451bab1b5f1aef1a6f19d519bd193018f118a5183217f31783171f16c81623158c154314c51486135d130612bc11fb115410ad10560f7b0efb0ebc0e7d0de30d3c0cf30ca70c500bf90ba20b4b0acb0a4e09db099c091c08f908b0084a07e707a8075c06c40678062e055304f0047003e3038d033702ed024601ac015600b20000) else (0x1c0838a14106081fc0f606e02f013c07c030017808003e0198c015c08e038010006402997438a0fe06703200be01fd601c5067021409d7e018a0c1048821009c04101eeaf09703800dc06d032018007c03001780a401dc5070033019006002ac001fe0f907283141700b7e283f81c00cc06401f80c1ac038a0e502ac001f20e507003501900c50608262fc034016009f04e026012208e040010407c03c018008002c008de06c034018a0c105f02c013e094048823b5787141fc0e0067033019005f02a01235787141fc0e0066032013c05fd5e1c507f03301900ae03881bf8a0e1067824409d8d825c0ae054027813006e01f00dc0600170075fa056027008203de283fc1fa0c105f02ec13c09c0274041fe0ce06081c00c004eff067030413004e0264001fe0ee06f035017c0bb05bff83381820980270130033c507f83f41c00c105f02ec13c09cbf00a804001e40920300100067e01ee0d906a03201317c04001f40f206b02e01040799c0cc0608138099d58d6214107e03c01c808003e81e40e20500228104061fc0e006f835419d8d838a09e02700b803c010ba00b6040011408203e01e00dc060026010007c03200a0037141f40c105d82dc135ac0cba1c507f03c019c06fba01c506a030417609f04e823b241820ad050027412208ece01ee362e883fc1c80c105d821007402e01676b064830417007f03e01dc06f7401a80c105f02f017609d042013c07402f007dd00e283781820bc05d827403c01cfd07c83a81b00c506082e3b587141a80c105f02ec13807e03e00ea000fd06d82f01760a004ee8032018a0c105682a013a098048f142000fd07d03dc1be0d405f02f017609dc6c5f905b01fc0f2071037017807c03200f80671b17e41820bb04001fc0f207403081780b8038010006402997438a0fe067030417609d04881f00be01fd6065d0e283f819c05f00fdfa2e8830408202c01475638183801a80d0067827813a07f03c81c40c004e02680f40219701ec0c104b00e806d9701be0d406082f013a03a01b6f83581a80c105e02ec16e09d01d50010004101f00f006002000cdf80608104058028bc02000f20680308154071c08d5e0e002f815003fabc1fc05f02a013c03f7e41a80c105d82dc14009f0470210082036e283541820b205882b0150041aa812e037019c07c03001780b401c004,0x1aa919e81991193818f9189317f917af1758170116cf165e159015061486142013ba137d12e312a4123311dc1193112f10d9106810020fb90f550f190e650e290dd00d0f0cc50c6c0c060bb00b9b0b1b0ab50a1b09a8095208d2087b080b078006e606250598053f04f3042503d903730303029f0260020901bd017100e400800000)) else (if page < 24 then (0x1c504f813b8a0e406a03301900c105f02ec16e0b005702a414809f0478228110041d625d22aa82700398e0b604c025f8a13602080ec06e02f00c801f781a80c105f02ec13e0910424001840bc050024810407c03c01800800339702fc0c104202000fe07d03701900bc0540208088025ac41a808003f81e40dc06403081780a804101f00f0060020ed60df06a030417007c03c6b10b002000fe07b03081780a002000cc001fe0e406f035019e0be05de783141600a004882178a0f807203501820be05d82e016e0ae054029014009f04a4041f20c102080c0041d80bc05d82c015a0a4045eaf0b003f81f00f004001c00c2054028013408a020d5e5fa0b803e01580a804001c40dc05002680c2300f00700320138098038018007002000b65d0e285041fc0f004001c40dc061028013008203e01800a40411c076034019a0ca02080f004001d00d0067e01e00e006402a01300800380180060020c681c505b02a0122084037013807c038017dc025011804001c40dc04902281040600290100067901c20de06a031418209f048821008355026c12e09402d80dc03e01c00dc06002f01480131a04d825c12805b02b815006e02280f807003001780a75885f82e016007f03c01c0080028011407c030014808343071419c0550274a00ca04501c00c0052008e283c019c07f037813805f74038a0de06082f017601e00e6082ec16e0ad04f821810803ab0033019008003081780a805001000740337e815009802080e78a0ff07e83c01c80cf06082f8159fe0e406a033c18a0be050027c122084bc02000f206802a8114071ca0c505c02c01520a6d5c1c506603231a0500182094044020008203e01e00c003dc506a8216f008003e81e40ec07101c00a72e83301900c502a8117b587141dc0d406082f817607e03e7141be0d606a02f81780bb0594001fe0ee07203781a80be05df6b0e283f41dc0e006a030417c0bb04f01fb0417c0bb05902a813c09c0450107040fe04101fdd00e2830417608e01d0078039fe0e406f03501a00cf06683181760b7047021006d7808c02000f20760248114040019e406a033c19a0cb05f02dc108036e283e817c0bc05d82c811603afd07083781a00cf0628280130091047023010c084e283e81ec0e706082f01760b704200ebe81c20de06e03581a80bc05d82dc1620a004e8244075fa0e106a03401820bc04ec201fc0fa07b03c81dc06d9701f40f60608210074036d6065d0e281c80d406602d015b2f03d01820ae05202500740360177141f20f0070833819a030,0x1ced1cca1be41ba51b761b121aaf1a25197118b0185717d71773172a166b162115cb1524148a13ff133112a6121c118f10ea106d0fc60f120e5e0e1f0dc80d710d0b0ca80c1d0bde0b6d0af00a990a500a1e0991096e090a08be084b07e7078306f60686065705f1054d04dc046c0408036402e6023501df0189013000ca00570000) else (0xe106e835c1a80d006783301920a004e4001fe0e106c034018a0a0fc07803b41980acdda0fc0780380102041cba1c506603200d4066e283fc1fa0f906002ec16c0ae0408184082037aaa1c507803540e155438a0fe07803900fc070ba055507803200e0048aaa1c507802140e1ab838a100070837813a0918103f810757174038a14e08e046013c09c03701780b604f020808003a0190077142000fd07c839c1ae0bb05bf40357155038a14e07003380dc06002f014009e00ee284001fc0f907803841a20c104881040610007c83c01c20d1062830415009102080c38a0f0068833c1220700306340e2835c17c0b805902b8150027ba011e04f02600ae04f01f008804000ec6c554057027809e00f0026342aa04b815c0ac05401fc09e03e0070012aa03e015c09e03c013c01e004fc066032018a07c02a8116c015c09e03e01c008003e01900a003b6d1abc1f20e106c83500a804f02080f803e01d00c803afd15541f00ac03c00b35819741c20c104f82440c0041df06802c014009e04c025c123abcba05550700182e815541f80f803e01e381997438a14107c02000fa07103200f007603801bf142e00f80660320150080038813c0820300146e835818a09be285c01f00cc06402a0100078038813c082030cba1c50b803e01e00e0038818009e04101800a75785c01f00cc06402000e206e028013c082030014d001f00e006002700e204101f00e0060020e283c01980c803801970010006c02080f807003001780b404800cbf45d109402b0150038018009801141066032018209c03f81c40c2041e285801980c804f0270100071030817804001ea083c01900c1050026012207903801840bc04f026012008203ee283c01aa0700260123c81840bc04f024810407c03c0180083901a80cf06282c014009d048f1409c049fe07203801a80c1057027810007e030017808203c01c00c0009c507281f809c049f206102f014009204101f00f0060020e283e41e00cf066813b8a0ff067833412204eba055507c03800f00608003f41f20e50708314183cfcd5e10107c038418208003c01c40dc06402a012408a03e01800b403fac438a0f006703340f006001870033813c07f02f815009dda8d5e17004001c40dc050024811406002dc6c0b6057027808203fed60f406e030417607e03e76a35783f81f00f0070030410006e032015009204502080c00410007c83c01be0d406082e0082030010702357955028205e02a012407c02000f806401c004,0x1c541bd71b801b441af81aac1a1419d5197c193018f118981876179b173716901605157a152314b0143013d7134a12e4128e1212115e111210ac1049100a0fbe0f170e7f0e500db80d1e0c770bec0ba20b180aa50a34099c08d00886080a07a7078406b9067c060005b6056c052004c903e1037b03250298024c01f3012500a70000))) else (if page < 27 then (if page < 26 then (0xd6065d0e283e01e00ee070833c1900a805002741300910470213f41f20e106c033c14009d027f5638197e8aa812e05602a00c804f01f00c005e00e0027803401800ae056028012208e0467173581a1c2e012e07803401800b105702b014009e04e824411c080039019009e03e01b80c005e02d0090012000e4070835019e0c50500274122084d5e5d00e285f01c008003e81e40d4066030015808201cff06783141780bb050027c13bac0cba1c50b802000fa07903881b809e030bf02000fe07102d813c08203bbf01fc0f20710370178082037d0054828012208e0466362e884a015c0ac05400dc060008e2839418e097e106a034019e0cc06282d81520a004f8270130091d4068033c1980c9063831414009f04e026012397438a17e07f03c01ca0e0066021010003e01be5d0e285c01e00e006402000d406002780c35784a01e00e003501980c003801800a404de00e807303781a20c806002e015c0ac052028013e09a04c024411c08c0426af0b803c01c008003701a80cc06002280c38a0f006603200fe07002f813f5783c01c00c003f81c80e206d03201500a004f02080f8060020e283f81f80f007083701a80d00678280122041e106b031417609d048821b8a17e07f03e01a80ce05701b80c805402700f805c010f606082ec16e0a601b6f03501820bb050027c11c084ec05d82c015a0910436e03400f806002f014809801c008e106c035019e0cc064828013e09c04c024411c08b0436af31a15501c00b605702000fe064030015009e0300026b132e85c01fe0e106c03401980c806282800e206e032013c061fc0e1068033c1900c606282ec15a0a004e8244114084fe07803781b40d4068033c1980c8063031415c08e0450213fc1fa0f407082ec13b8d438a0e1068033c1920ad050027813a098048821008202f014f1419e0bb056828013a0910458224109c5068033c1900ba05b82b414009e04e8244109c506783241760ad050027c13a09104272035019e0cc062828012208e046022810997438a0fe07e03c01c006002780f80619e0c505802b414009d048ce817406d03580f807803b01946008a037010007c032005db06582e413a091d5e5550e283801980c803068033c1600a9050027412208e04265d0e28330190005d5e17e07f03f01e0070032015009e04101dff83f01f40f007703801bc0c005f02df8a0fc066032015804101eff03e01e00e004081f8083d041f00e003c0183811974aa81c50a701b80a004f00f806c02e00ee8055409703800dc06403000f806002f0168038009c08d5e0f006002000fe064030814009e04101f00c0041abc1e00c004001fc0da06403081780a004f02080f8060020d5e16007f02000c205c028013c08a020e106d0364193ac4cba1c5060021410007f027810407c030017808001dfc0f706f03581a00cf065028013e09a0477141f20e1067830017e0ae050027c130091ff07203781b20d4068033c1980c5050027012208e,0x21a020d2206f1fbb1f4b1dee1d701cbc1c591bcc1b681b041abb1a481a18197418dd184317b61729163715aa1546147813e0138a12d8128f122c11e3117410c3100f0f410e900dd20d890cbb0c3d0ba50b270a9d0a1d09c70963090c08d00877080707c8073b06be0667061105d20538049103dd031c029c026d01b9012f00a40000) else (0x1974ba01c504e007c03601900b804b2e98d8bf21c509704601a80c105f02ec13806e01f00e006002f01680a004001f00c804802000ec6c5f909703501820be05d81b807c03601800bc01d8d02820c105d817807c03a01800bc04001f00c803b8a10007f83b81bc0be05d82df1a07142820c105f02ec17009e04e02600dc04101f00c005e02800f804001d74023009e04c011407003701780a004e022010007c03a012008002b1a07142820f0070030417c0bb04f027010004f01f00e006002f016808003e019e285041e00e006002ec15c0a804f027408203e01c00c003c019e285041e00e006002ec15c0a804f020008203e01c00c003c019e283c01c00c005d82b815009e04e826012208c02080f806001fc6a5f90e285041e00e005e02ec15c0a804f026009e04101f00c003f8d038a0f007003001760ae054027413009102080f806001fd5c5540e285c02c012e08f03c01c00c005d82dc12208002080f806c03001780a403e019d5e5540e285041e00e006782f01760b7040013c07c03801b00c005e029010007c033abcaa817e0b804b82500f007002f01760b704001c40bc04f01f00e807003001780a40360190076af0a083c01c00cf040017c09e04501f00c005e02900fe5d0e283800be04f00feed078038019e0c505d82a413a081020eaf2e8071426c11e08c038016c0ae04f026009e04101f00b803e012aa81c507803801800bb05b82b015209d04401c40ac04101f00c005e02d00f806757955038a0f007203801800bc05d82e016e0ac038815808203e01b00c005e02d00f80675885c01e00ee072038419e0be05d82dc0fc04f01680a72e87141e00e1068030017c0bb05b8204082029c505d82dc15a0a9048e5d0e285c01e00e50600104060029fe07a037017808203e01e00e0060020bf21c509703c01800bc04e01f008203e01d00e006002f014807c03801a00c8052fc87141e00e106002a008203e01e00e006002f014807c034019bf21c507803841800a804f026008203e01800bc05201d00d5d10e283c01c20c005702a013c09c04c010407c03000dff03d01b809e04101f00f007003000fdf90e283c01c20d006002a413c09c04c010407c03c01800bc05a01d0085f90e283c01c20d006002a413c09c04c010407c03c01800bc05a01b00865d0e283c00de04f017eb10e283c018008102080a72e174038a14107802b015005a02b00f007403801b00c003a014009002800d3605b00f8070037011805b2e87141e00e1068033c17c0bb05b82a410207e020dd00e283c01c20d006002b815a0a804f027013009102080f806174038a0c005702a008203e018007c03a01b00c805c00974038a0f007083401800ae05602a413c09c048810407c03000d80675807141e00c005702b013c09c030010407c03000f8074036019002eb12e807141800ae04f010407c03000e80679f83c01c80e106a034019e0be05d82dc102041c685d0067830015c0ac027810407c03000f807403200d0025d0067830009e04101f00c005e01f00e8064014004d625d00e2830015c0a804f010407c03000e80675818d0ba01c5078030016e0ae054018008203e018007c03a0198003fc1c80d406782ec16f974ba01c502d007c0320170090028009ac0c6c5d00e284b823c11c08c033016c0ae054013c07c03c01c00d806002000f807403201282021f0070833c1800ae056028012208c0426b10b802000e206e028011406002d014f5638199742e00cc06402000e206e032013c082030014de025008003c81c40c804c02401140700300148090030010d6265d0e285c010a08003c81c40dc04f0186b10e285041c20de068030014008003c81c407c03001780b7841bc0d606a02f81760b705882b81580a004e8244075dac1c20d4067828013a091040810758830010006e032010407c03801800bc05a0290077141e00e106a03341900c0056028013a098048821358197438a0f007083201800ac0500274130091,0x2cc12c4e2b182a7129ca296628712796269425c824fc243023552294217820691f331e7f1e331db31cd81bd61aba1a06196c192318b018341732166415a314ef1473138b12a3125711fe110910b2100b0f3d0e890dae0cd30c460bac0aeb0a4409aa08dc0885080506dc06c8064b05cb0517045803cb030a025901e6013f009a0000)) else (if page < 28 then (0x1c507f83c01c80e006002f81760b7057027f2e87142c00f007002000e004f01000672e97e038a0e4070030017609104001c409e0410180074033c507e03e01780b805902178a10007f83901820be05d82e016e0ae0568278130041e283301900ae054027808203f0147141fc0f006002f015c09e048823010006102080fc060019c6c0ae04f01fc08203fc6c0ae04f026008203f00c63605702b013c04101f80b38a0ff078039019e0be05d82dc15a09d04882138a0ff07803901c00c0057027813a08c04282000e204101f80c0033c508f03c01c0070030013c07c02000f80678a0f004281c0098048d5e65d2e807141e009e04c02000e0061027810407dabc2820e004001fc0dc06002a013c07c02000f806401dabc1fc0f006082000e2061027811408203e01e00c0033f20f0070035418208102080c2aa05040bc04f02280f807802000f8074035c08cba1c50b002000c2050027808003397438a0f00700300176080030813c08203e018007c03397438a16007802000e00610278080033ac42fc0bb04001e00e206403081780ba05602a013c08a03eaa8141042017809e04502080dc03e019dd85540e2847809e03e010007c033c08d5e06102d016408a019e285801e00c00570270130080030813c08203e01800bba01bb4aa812e037019009e03e01d80c005e004e045d00e2830010006e030816809e04101f00f006002f00e8066aa030010006e027810407c0300178074032004e283c01c006f030013c05fac0cba1c508003c01c00c105f02f017008102080c23c06102780f805e02000f806a3806d030813408a03c01000740299702820ba04f02700dc04f02280f80780300178083ab1c0cd6065d0e2850418209c04c02000f2071037013408203e01800bf2e87142e012e0700278100071030013c07c030017f141800ae04e0260100071030813c08203e01800bb8a0f0070030015c09c04c02000c004f02080f806002ecba1c5078030017608003881840bc050027810407c03001780772e87141e00c005d82000c205e028013c08203e01800bc03397438a0f0070030017609f04e026012204101f00c005e00edda0f0070033c18a0bb04f8270102041e283c01c00cf05d827c10206f02080bf81174038a0c004e0260100061027810407c03a01800bc03c00e8e00f005602000e80640178d0bf01c507803001760ae04f827013009104001c40c204101f00c005fab8ba01c50b8027013008003881b809e04802080f8061c08d6065d0e2858010006102f013c04001f00d805eaa071423806102680f004001d00a001b8a14007803801820be05d82b815009e04e026009e04101f00c005e01f00c803b8a11c07002b80c004801e00b804001f00e805000c0048e01840b604100f8074033c5040010407c03c01b80c806002600f80671b17e425c0d406082f817606e01f00c005e02900f803b1a071425c0d406082f81760b805902b815006e02080f806002f00765d31b17e438a0f007203801a80c105f02f01760a902780f806c030017808003e00ee283541820a904c01e008203000c7141ca0bc05c02c8138098e8055409703901c0064030013c07c03001780b401c004dd81c508f013c07c02000f807403200ecba5d00e2847813805e01f008003e0190075d00a0827013004501e00e004001f00780172e98d8bf25540e284b81a80c105f02ec0dc03e01800bc05a00e,0x266925de255e249d2446239423232264221821bf216620ce1ff51f6a1f201e791dc51d111cae1c211ba11aed1a6d19ac192c18b9186017ae1714164615ac155514ae144a13d91332124a11a310fe104c0f7e0ebd0dfc0d7c0cfe0c300bd90af10a3d0996091608160764070d068205ce04f303e40373031c026801e8015b00ce0000) else (0x38a0ff07803901c20cf06002f81760b10570278130091038810407c030bf01c507f83c01c80cf06002ec15c09e04c02440e204101f00c2e807141e00e106783001600ae05682a013c098048810407c030e283fc1e00e406783001760b6057026012207102080f8061c507f83c01c80cf05d82b815209804881c408203e0185d0096039019e0c505e02c0140091038813408202f01680932e87141f80f807803901c00d506603201820ae04001c409004101f00f32e974038a1410700278130080038815009e04101f00c005fac0cba1c50b803f01f00f004001c409e03001780b72e97e038a0f007003001760ae05602a413c09802080f8061abcba011e070035013c09802a013c07c03701780835807141e00e4070833c1800bb05b02c415c0a904f026012207102080f8061c507f83c01c80cf05f82ec15c09804881c408203e01865d2fc07142820f005602a013c09c04c00f007003001000232e87141fe0d50678300140091038810407c030ff07083701b00cf0500247581974ba01c507f83c01c80e106783001760ae05682a013c098048822408203e01875638198d8ba20c005702b00e4071032013c08203e01b80c002400e00265d2fc07141e00e406783001760ae05602a413c09804882140e204101f00c001dac4c6a1c507f838419e0c005702b01520a004f026012208e038810407c03a01b80c005fdac2f812c07c83841bc0d005001c408202f0168032fc07141e00e406783001760b605702b015209e04c024411c088038810407c030d625d008f046013c098042013c08a03e01c00dc0418d038a0f006783001760b60570278130091038810407c030c68141067830016c0ae04c013c08a04101f00e806001f00b7141e00a104c0244083974bf01c50b8058025812807203801580a804f02000e206102780f006002000cc001fe0e406a033c17c0bbcba1c507f83c01c00c005f02f01760ac04001c009e04101c00c003397438a0fe070030015809c04c02000e20610278104060019f207403881840bc05002080a403397438a14107f83c01c00bb04e82000c2050027810406001f00ceb12e805041c009c04c02000e204f0228104078037e283c01c00cf057027c13808102080ff1a07141fc0f006002b813809804001c00c204f02080fc061fc0f007002b80e006002080ff58197438a14107f02000e206e030813c060020cba1c507f03901c00c005d82dc15c09f04e0244100071030810407e03000ce340e283f81800ae04e0260100071030813c08203f0186340e283f81c00c0057027013008003881b80c004f02080fc061d00e406a031416e0ad0548244109abcc681c507003301900c005d82dc15c09c04c0244100071032013c082030,0x1ee61e001d321c641ba51af31a32194a188917e21721167a158514d31412137813221213112b10290f0d0e660d640cbd0bfc0b3b0af109ef099808bd07fc078d06bf0618059a04d9047603dc02e70233016500f50000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1834 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11402 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000008001001200008001480240004102000000020000000000024001000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11403 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11403 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11403 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11403 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11403 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11403 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11403 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11403 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11403 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11403 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11403 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11403 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11403 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11403 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11403 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11403 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11403 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11403 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11403 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11403 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11403 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11403 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11403 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11403 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11403 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11403 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11403 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11403 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 42, refAt (1792+i.val)<11403 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1834) : refAt i<11403 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_25 : i<1600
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
      · by_cases he25_27 : i<1728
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
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11403, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1834) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11403, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1834
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97300abc31e402af01d304f84054e0f42015382028054e0f4a015381c98054e090e0153838c8054e09e20153811f8054e1a2e015383058054e0016015380a98055e1ad6015783cf8055e0736015780218055e0092015780258055e0fce015784298055e1bce015786c38055e07be015786df8055e0cae015780fe8055e001e015780ab8141e1a46050780e98141e0b4606bc80a9c101402a7048700a9c1c6402a709b900a9c13c402a70e2100a9c090402a7023f00a9c345c02a701bf00a9c068c02a70d3100a9c29fc02a709d700a9c17a402a7045f00a9c1f9c02a7085300a9c387402a709a300a9c37ac02a701d100a9c078c02a705f500a9c0f1c02a7056700a9c14dc02a7050700a9c054c0a0905e9811e817a61a0e05e984a9831aa0b5b046b02d6c1e940b5b071902d6c1a140b5b0e2102d6c051c0b5b061502d6c0e640b5b05ad02f4c11cc0bd3075902f4c1cc40bd305e90472c390411cb016704ff417a60fb605e9823b817a608f205e98325817a6097a05e98324817a6138605e9824a817a60cb205e983cd817a608d205e9841c817a60d0a05e9848d817a6090205e983ac817a6107605e98398817a60eca05e981c9817a61a2e05e981cc817a6008605e98082817a6009e05e98243817a6048205e980df817a6034605e984c7817a61a2a05e983d0817a603ea05e984c9817a619ea05e98091817a603ce05e980f1817a6113205e9835e817a6132e05e982bf817a6114e05e981c7817a612ba05e98317817a614220c4e82d6c1e940b5b039302d6c345c0b5b004302d6c011c0b5b004902d6c051c0b5b048702d6c1c640b5b04f102d6c38840b5b023f02d6c1f9c0b5b08e502d6c13f40b5b012702d6c070c0b5b051702d6c144c0b5b01fb02d6c07f40b5b013502d6c1e7c0b5b037f02d6c17ec0b5b05e502d6c16b40bd301f502f4c1f0c19f104fd811f813f609e204fd8243813f60fce04fd8305813f600a204fd8025813f60f4a04fd868b813f60f4204fd8429813f6001604fd86f3813f609ee04fd81ef813f607f204fd83bb813f6014a04fd80fe813f6103e04fd80fd813f609fa05e980a8817a6136205e98102817a603b205e982f482afe0412075e8472c08fc11cb04f10472c121c11cb07a50472c0e4c11cb0d170472c010c11cb07e70472c388411cb02410472c06fc11cb01a30472c29fc11cb0e1d0472c27b411cb01e30472c2394157f0127055fc1594131d08e583d282396072608e5868b82396008608e582438239609e208e5871082396047e08e584728214a14ff0415053fc105c0c6108e581fc8239607be08e5827b82396034608e580a38239609e208e581208239611ca0a7f868a829fe03ea0a7f84c9829fe1a120a7f852c829fe028209a084c9c0e4c13270d1704c9c010c1327004904c9c1e7c13270d2d02fd423960f4208e580d182396072608e5868b82396008608e5802482396090e08e580f782396142608e58203823960f3e08e58696823961a4a05fa8429c1e8410a7060d0429c257c1c4507e780b281f9e02ce07e7830681f9e0f4207e784af8388a0e3309b9038cc38840e330241038cc08fc0e330e3b038cc1f9c0e330243038cc2d7c0e330aa9038cc30840e3307ff038cc305c0e3307190429c11bc10a704730429c214c11cb0be70472c295411cb0a7d0472c103411cb076d0472c106411cb04170472c139411cb075b0472c191c11cb0e470472c0e7409050853811f8214e0482085381218214e182e085383ff8214e1842085385548214e16be085380a48214e02e2085385dc8214e1c3a085380ba8214e19320e46838cc08fc0e330241038cc1f9c0e330243038cc305c0e3307ff038cc30840e330aa9038cc2d7c0e330403038cc21bc0e330475038cc11c40e330e4b038cc2eec0e330e3b038cc26e40e330e21038cc345c0e33046b038cc184c0e3307a5038cc214c0e330be7038cc29540e330b77038cc29f40e330b0f038cc2ec40e3304e3038cc18240e33040d038cc01340e33004f038cc03ec0e330419038cc105c0e33075b038cc391c0e330473038cc182c0e3307190472c1f4c11cb06150472c115c11cb03810472c392411cb07170472c264c092d071983ff81c6608060719855f81c660f3e0719838c8239607be08e581fb8239611aa08e584d8823960a0e08e580e78239615ce0cc6838cc1e940e33037f038cc182c0e330d17038cc2aa40e330b0f038cc04140e3300fb038cc01340e330047038cc01240e330bff038cc21bc0e330475038cc11c40e330bbb038cc38840e33023f038cc1c5c0e33060d038cc2f4c0e330993038cc1c6411cb0a7f0472c036c11cb00d50472c125c11cb01f50472c336c11cb0af70472c36f411c90853811f8214e0482085381218214e17fe085382358214e0f420853860b8214e0ffe085386108214e1552085385af8214e0292085380b88214e17720853830a8214e1c3a085381cc8214e1606085380ba8214e041a085381ef8214e1c8e085382398214e0e2e085386ca818320fcf0e3b03f3c38840fcf024103f3c39340fcf07e70429c049c10a701c30429c231c10a70dff0429c068c0ac907e7824381f9e10de07e7823a81f9e08e207e7872581f9e177607e7871d81f9e1c4207e7812081f9e047e07e7868b81f9e1ca207e7823781f9e095a07e7823981f9e01be07e7871b81f9e1c3a07e7811e81f9e08be07e7802481f9e008e07e7802681f9e01d607e7872981f9e17ce07e7852a81f9e184607e7854681f9e10a607e7841781f9e122207e780fa81f9e03e607e785ad81f9e1afe07e7825481f9e0ffa07e7825581f9e12f207e7861881f9e0b0607e782f381f9e019207e783f3819921aff07a506bfc1e841aff079f06bfc24b41aff065506bfc35fc0bf50e53868b8394e1c760e5387108394e1ca20e5382378394e08e60e53871b8394e1c3a0e53811e8394e08be0e5382438394e10de0e53823a8394e08e20e5387258394e17760e5382368394e0a7e0e5382028394e1ca60e5586b4839561ada06c28729c38ec1ca5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x417027ec1cc409fb04bd027ec38d409fb0473027ec13f40a0f045f0283c08f40a0f05b5063c4055e08d6015783d28055e07260157838c8055e1c42015781208055e1a2e015782d68055e0c260157829f8055e080a015780928055e02a6015780938055e0386015780b38055e0a2e015782898055e19e2015780fd8055e03fa015783cf8055e0736015781bf8055e0dda015780218055e03e6015780018055e0092015784178055e0bca07c280a9c121c02a7071900a9c1a1402a707db00a9c26e402a70e2100a9c090402a7015300abc11cc02af047700abc1d6402af073100abc11e402af083b00abc26fc02af0a8d00abc12f402af095300abc20bc02af0e3300abc129402af0de300abc08f402af) (ReplayFast.packedGroup 2 0x50782358141e0f42050783d28141e0726050782438141e1c42050781208141e047e0507868b8141e044e050780d18141e1c9e0507853f8141e0c2a050786118141e0732050783cf8141e00860507868f8214a09fb0e21027ec090409fb0157027ec2f9c09fb046b027ec1c6409fb0685027ec345c09fb0861027ec1dbc09fb0415027ec106409fb))))
def a0 : List (Nat × Nat) := [(169,0xba01c507f83c01c80cf06002ec15c0ad0540278130091046010407c030), (171,0x17e038a0ff078039019e0c005d82c415c098048810407c030), (638,0x2fc07141fe0f0072033c1800bb05702a413c098048810407c030), (643,0x35818d0bf01c507f83c01c80e106783001600ae054027813009102080f8074030), (756,0xe283c01c20de06a033c14009d04882040e0041), (908,0x1c507f83c01c80cf05d82b8130091038810407c030), (1011,0x31a17402820ff067830017e0bb057026009e04502080f8074030), (1065,0x18d0ba0141067830016c0ae04f026009e04502080f8074030), (1225,0xba01c507803841a00c005702b015209e04e024408203e01e00c003200c), (1343,0x1fe0e106a834018a0a0), (1727,0x65d2e8071423811804f027013003c01c0080018008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe210003c0904000f023f0003c345c000f09b90003c1c64000f07db0003c1a14000f0007009ac090c026b0bff009ac2d7c026b0aa9009ac3084026b07ff009ac305c026b013500b3c2f9c02cf0a5500b3c29f402cf0bb100b3c09ac02cf074100b3c103402cf076d00b3c0ccc02cf02ad00b3c0be402cf0adb00b3c138c02cf095300b3c0e4c02cf021b00b3c106402cf041700b3c31cc02cf047300b3c1b4402cf0c0700b3c13cc02cf039d00b3c2b4c00890135811f804d6048201358003804d604860135860b804d6184201358554804d617fe013580b0804d60e3201358342804d60296013580a4804d602e2013585dc804d61c3a01358581804d602ea01358398804d6041a013581ef804d604d601358188804d6055a0135864c804d608e60135838b83652000f07190003c1a14000f0e210003c21bc000f04750003c11c4000f02410003c345c000f0007009ac11bc026b04ad009ac11cc026b0759009ac1cc4026b083b009ac2a34026b0157009ac04d402cf086100b3c308c02cf085d00b3c149402cf091100b3c2eec02cf0b5b00b3c07d402cf01f300b3c05fc02cf004900b3c011c02cf004d00b3c013c02cf0d7f00b3c30bc02cf04a900b3c1ff402cf04ab00b3c007402cf058500b3c00841229015780b3827fa026b0007009ac11bc026b0473009ac11dc026b0479009ac12f4026b0719009ac1a14026b0731009ac1d34026b086f009ac11d4026b04ad009ac121c026b07db009ac13c4026b0471009ac11b4026b0d17009ac04d402af015700e1c14fc0387040500e1c141c038704a500e1c18e40387087f00e1c070c0a27045f0289c36bc0a270d6903614141e10de0507823a8141e08e2050782548141e1776050782378141e08e60507823b8141e08f2050783428141e0e9a050783b28141e095a050782438141e0fb6050782368141e1a2e050782838144e1a86051386a28144e0d7e051384498144e0d820513827e8144e18ae051383bc8144e0716051381ce8144e0aea05138016835220a0f02410283c11cc0a0f07590283c1cc40a0f0a8d0283c20ec0a0f09b90283c38840a0f0cf50283c32dc0a0f01e7067f413f610de04fd823a813f608e204fd8254813f6177604fd8256813f61a8604fd86a3813f61a8a028880abc04d402af000700abc11bc02af047300abc11dc02af047900abc12f402af071900abc1a1402af073100abc1d3402af048700abc21bc02af047500abc12b402af0d3b00abc1f6c02af047100abc11b402af0d1700abc051c02af04ab00abc0e6402af017f00abc012c02af007d00abc02ec02af0157027ec129409fb0639027ec21fc09fb01c3027ec37f409fb06c3027ec212409fb000b027ec36fc09fb0c9302bb4070e08de01c382398070e08ee01c3823c8070e097a01c384378070e08ea01c3811e8070e12e601c3863c8070e1a3a01c3863a812ba02ff0d1700bfc117c02ff004300bfc08f402ff0d1d03494055e10de0157823a8055e08e20157809a8055e028e015782558055e0732015787108055e04820157838c8055e0d0a015780038055e08de015782398055e0eb2015783988055e151a0157841d8055e19d2015783ed8055e08ee0157823c8055e0c96015783248055e137e0157848d8055e0902015783b58055e0eca015782568055e090e015784dc8055e09e2015780fc8055e0096015780288055e01d6015780828055e02a6015782038055e02460157852c8055e1a020157867a8055e0bd20157824b8055e02fe015780f38055e03c60157867b8055e033a0157844c8055e0d7a015782578055e0bde015784ce8055e02ca015781ef8055e0472015880a9c0e6402a7046f00a9c11cc02a7047700a9c11e402a7068500a9c1d3402a7076500a9c21bc02a7047500a9c12b402a7048700a9c1f6c02a7047100a9c11b402a70d1700a9c34fc02a70d3d00a9c224c02a706c100a9c315c02a7077902ba404d6000e01358237804d608e60135823b804d608f20135825e804d60e32013583ed804d60c92013584e1804d6092a0135832c804d60c9601358342804d60e62013583a6804d60eca013583ac804d610de0135823a804d6095a0135823d804d61c42013583d2804d60f36013583d0804d608d20135841c804d6026a0153829f8054e024a0152809ac11dc026b0479009ac121c026b0779009ac002c026b0393009ac12f4026b0241009ac2a34026b083b009ac34ec026b086f009ac11d4026b0471009ac345c026b0147009ac0474026b0ce9009ac04d402af045f00abc010c02af023d00abc2d6c02af0cf506ad404d608ee0135823c804d6048201358025804d600a201358600804d61b0a013582bb804d60b1e01358247804d614b2013580fd804d6040a05968003c121c000f07190003c1a14000f07db0003c13c4000f0e210003c0904000f023f0003c11ac000f01570003c2f9c000f0a550003c13f4000f02010003c070c000f01670003c145c000f05130003c231c000f0bb70003c1e74000f05bd0003c04d4000f0a2b0003c1dbc000f01750003c05dc000f0c730003c1ecc000f07310003c07c4000f0c5d0003c12f4000f0adb0003c11cc000f04db0003c36ac000f060b0003c001c1b4d04fd8710813f6048204fd80ab813f614aa04fd85f3813f608d604fd83d2813f6072604fd838c813f60d0a04fd868b813f609fa05078283814de08e605378398814de184605378546814de0f3e05378292814de1222053781cd814de03e60537871c8010a0a0f04fd0283c11ac0a0f07a10283c38840a0f02410283c055c0a0f0be70283c1e940a0f03930283c121c0a0f07190283c1a140a0f04f10283c08fc0a0f0d170283c182c0a0f000b0283c141c0a6f0d67029bc1e7c0a6f039b029bc0dfc0a6f0043029bc1eec0a6f07b9029bc01240a6f004b029bc214c0a6f079b029bc31640a6f0de7029bc13dc0a6f0469029bc02940a6f0d97029bc207c0a6f0777029bc20e40a6f0d85029bc00340a6f000f029bc34bc0a6f0d9d029bc34dc0a6f0061029bc21640dcd) (ReplayFast.packedGroup 3 0x22900b3c1f2402cf04e500b3c121c02cf067b00b3c131402cf064700b3c118402cf046300b3c327c02cf094900b3c388402cf023f00b3c090402cf017b00b3c05e402cf015700b3c10f402cf0d1700b3c11ac02cf061500b3c390402cf07a500b3c1e8402cf082500b3c29cc02cf039900b3c068c02cf039300b3c34a402cf04d500b3c1e7c02cf004b00b3c014402cf00eb00b3c341c02cf0cb900b3c1aac02cf064f00b3c32fc02cf0ac300b3c181c02cf01ab04b7404d6090e0135868b804d608de01358305804d61c4a01358235804d60c2a0135806f804d607f2013583d2804d60f42013581cc804d60a92013581c9804d600160135826a804d6040a013580288163a000f023b0003c13c4000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bd00bfc345c02ff07a500bfc1e8402ff082500bfc29cc02ff0d2900bfc1cbc02ff079f00bfc05fc0387045f00e1c341c1ab5017f811f805fe0482017f80bd805fe0452017f8437805fe08ea017f868b805fe0096017f8028805fe1ba2017f82bb805fe1472017f82c7805fe03f6017f80b2805fe07be017f81fc805fe040a0a2480b3c001c02cf) (ReplayFast.packedGroup 1 0x2ff086f00bfc11d402ff04ad00bfc139402ff064700bfc121c02ff0e2100bfc08fc02ff024100bfc001c02ff017b00bfc05e402ff015700bfc1d9c02ff))))
def a1 : List (Nat × Nat) := [(3,0xe283fc1e00e406782ec15c098048810407c030), (154,0x18d038a0f0074033c1800bb05702b01520a404f0260122088038810407c030), (169,0xbf21c508f03c01c20d006002b815209e04e02600e004101f00c005a010), (171,0x3fc1a80cf05d828013e084), (179,0x65d2fc07141fe0f006783001760ae05602a4130091038810407c030), (191,0x35897e4ba01c507f83c019e0c005d82b81580a904c02440dc05402080f8060004), (638,0x5f92e887141e00e106002b815009e04e02600e004101f00f0060019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f00b2c10ec02cb046100b2c118c02cb0d1700b2c121c02cb01c300b2c059402cf07db00b3c1a1402cf064900b3c192c02cf07c900b3c2db402cf0adb00b3c270c02cf047300b3c125402cf046f00b3c182c02cf065900b3c11ac02cf079b00b3c1e9402cf07a100b3c11a402cf039300b3c002c02cf077900b3c20e402cf016700bfc185402ff039900bfc010c02ff004b00bfc005402ff057700bfc003409b5016782438059e04820167811f8059e1a2e016782028059e1956016785f08059e0f3e016782488059e0736016780078059e1bb6004280b2c070c02cb048700b2c388402cb023f00b2c090402cb000700b2c05ec02cb017900b2c055c02cb046100b2c118c02cb022900b2c21bc02cb047500b2c11c402cb0d1700b2c059402cf0bbb00b3c059c02ff047300bfc1f2402ff0c9f00bfc141c02ff04e500bfc19ec02ff04eb00bfc12a402ff07a500bfc209402ff0a7300bfc348402ff079f00bfc32ac02ff060500bfc33ec02ff039900bfc014409a9016784378059e08ea016782388059e02ca016785dd8059e090e016787108059e047e016781208059e000e016780bd8059e02f2016780ab8059e08c2016782318059e04520167868b8059e08de016783058059e08d6016783098059e01be016783d08059e0016016780b3805fe0c2a017f81cc805fe0f76017f83dc805fe09aa017f83cd805fe00a2017f8234805fe10da017f8404805fe122e017f841c805fe15b6017f800f8136a02cf01c300b3c001c02cf024100b3c101402cf07e300b3c08240621016580e180596090e0165871080596047e0165812080596000e016580bd8059602f2016580ab8059608c201658231805960452016584378059608ea016582388059608da0165868b805960a2601658239805960f92016584a480596193e01658272805960cee0165833c805960cf6016583c5805960c8e016583cc80596098a016582928059602ce016580b2805fe095a017f80bf8127e0d86049f824f814de095605378005814de107205378327814de1c6205378028814de095e0537822f814de047a0537808a814de0d92048a8292c08a40a4b07c90292c13940a4b04870292c19ec0a4b04c50292c191c0a4b07670292c12f40a4b06570292c08fc0a4b02410292c05ec0a4b083b0292c11840a4b04630292c10cc0a4b0d170292c10140a4b09650292c32ac0a4b084d0292c083c0a4b04010292c068c0a4b097b0292c122c0a4b0c350292c03ac1585051382438144e04820513868b8144e08de051383058144e1c4a051382358144e01be051386a78144e07f2051383d28144e0f420513830a8144e1766051381c98144e0016051381cc8144e040a0513826a8144e00a2058e80e1c121c03870e2100e1c08fc0387024100e1c001c0387017b00e1c05e40387015700e1c1d9c038704bd00e1c10fc0387043b00e1c11840387046300e1c08a4038704f100e1c345c038701c30289c1f6c0a2706850289c11f40a2706490289c192c0a2707c90289c2db40a270adb0289c270c0a2704730289c12540a27046f0289c182c0a2706590289c11ac0a2707a50289c1e840a27079b0289c002c0a2707790289c11a40a2708390289c144c0a4b053f0292c184c0a4b04050292c04940a4b05050292c08240a4b01450292c12440a4b00150292c00b40a4b08030292c20240a4b00e10273400560ef200158355800560aea0015800a818020a27060b0289c11bc0a27046b0289c1e840a27000b0289c1e940a2703930289c345c0a2701470289c18540a2703990289c010c0a27004b0289c1f9c0a2708530289c37440a2706ab0289c15dc0a2703df0289c0fe40a2704a30289c07ec0a2701d100a64070e090e01c387108070e047e01c381208070e000e01c380bd8070e02f201c380ab8070e087e01c3821d8070e08c201c382318070e045201c384378070e08ea01c382388070e1a2e01c380e18144e0a7e051382028144e024a051382828144e0412051381888144e08e6051383e48144e193e051382728144e0cf6051383238144e098a051382838144e09d6051382548144e0f4a051383d08144e104a051386908144e0ade051383cf8144e00a2051386b58144e1a0e045e8283c1f240a0f0d170283c35340a0f0d390283c03ac08bd0311824380c46000e031183b380c46097a0311832b80c461c420311811f80c460482031180bd80c4602f2031180ab80c4608660311868b80c4608de0311830580c461c4a0311823580c4601be031183d080c460016031182b780c4600a20311822f80c46047a031184bd8083607f60b7080e1c121c03870e2100e1c08fc0387024100e1c001c0387017b00e1c05e40387015700e1c10fc0387043900e1c11840387046300e1c08a40387086f00e1c11d40387047100e1c11b403870d1700e1c051c0387011d00e1c04d40387047300e1c1f240387094900e1c327c038704e500e1c19dc0387067900e1c19ec0387078b00e1c191c0387079900e1c13140387016700e1c12b40387017f00e1c12ac0387016500e1c1b0c0387049f00e1c002c0387083900e1c38c40387064f00e1c12bc0387005100e1c117c0387023d00e1c0454038706c902454059610de0165823a8059608e2016580038059608e6016583e4805961292016582308059608c60165864f8059604520165827280596090e0165833d80596098a016580b38059602fe0165825580596073201658256805961a2e016581c98059609aa016580b28070e0ce201c3808b8070e010a01c38345836ba02cb010500b2c03ac02cb004f00b2c21bc02cb047500b2c11c402cb000700b2c11cc02cb07c900b2c252402cb046100b2c118c02cb0c9f00b2c08a402cb04e500b2c121c02cb067b00b2c131402cb016700b2c05fc02cb04ab00b2c12b402cb064700b2c388402cb023f00b2c090402cb017b00b2c05e402cb015700b2c26fc02cb083b00b2c08ec02cb04f100b2c068c02cb0d1500b2c38b402cb01f500b2c12bc02cb0e2b00b2c059403870d3300e1c26340915) (ReplayFast.packedGroup 3 0xd1700e1c052c0387014900e1c2eec03870c9900e1c01140387004f00e1c03ac038700fb00e1c04140387017f00e1c11cc038707c900e1c25240387048f00e1c13940387068500e1c19c40387061900e1c191c0387008700e1c120c03870acb0245405fe0ece017f825e805fe0cae017f8230805fe08c6017f811f805fe08de017f8305805fe08d6017f8309805fe0c2a017f83d2805fe02fe01c3819f8070e066601c383e08070e115a089880bfc059c02ff031f00bfc0c8c02ff032100bfc0ee402ff00c700bfc022c0af9016780678059e0ea2016782f98059e089a016783748059e00420a6c80b2c388402cb023f00b2c090402cb000700b2c05ec02cb017900b2c055c02cb076700b2c12f402cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x311855480c4602f60311823780c4616ee0311823580c460f4a0311858780c4600920311820180c46087e0311821d80c46087a031180bc80c4612e2031184ad80c4619560311866380c4603ea031182dd80c460f3e031180f880c4608ae031182fd80c460e2e0311830680c46001e0b3e80e1c11840387046300e1c21bc0387047500e1c11c40387) (ReplayFast.packedGroup 0 0x311868b80c46047e0311812080c460486))))
def a2 : List (Nat × Nat) := [(10,0x1c08d5e11e02a013c07c02000f806401c00b), (178,0xe283fc1e00cf06002ec15c098048810407c030), (179,0x6af0b804b01f0080038813408a03c01800bc05a029), (191,0x31a07142f81780b804b01f80f807803941c00ae05602a013008002400f0070030), (225,0x1c507e03e01e00e507003041620ae04f0260122080024010407c030), (262,0x2000ff07c839418a0b7), (392,0x31a07141ca0cf06082ec1600ae056828013009102080f806001f), (643,0x65d0e283c01ca0c002080f8060029), (649,0x6340e283c01ca0cf06002ec1600ae0548278130091038810407c030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d301b5c122406d7016101b5c2cd406d7047501b5c089c06d709d301b5c29e406d705b901b5c0c4406d7045901b5c277406d706a101b5c16ec06d7021f01b5c2d2c06d7045701b5c0fd406d7036b03d240fd601d603f5802680fd608e203f5855780fd6095203f5825580fd6018e03f586078390a06d7005101b5c130c06d7004b01b5c011c06d7004901b5c1e8406d7079b01b5c002c06d7046901b5c1dd406d7056f01b5c163c06d7083901b5c081406d7079f01b5c0dfc06d70da501b5c1b6c06d7056d01b5c19f4142d024b81208092e0bea024b827f8092e146a024b861f8092e04320c3680bfc21bc02ff047500bfc11c402ff000700bfc122402ff014b00bfc2eec02ff014900bfc2cd402ff023f00bfc345c02ff046f00bfc182c02ff046b00bfc184c02ff061500bfc1e9402ff038100bfc092c02ff017f01b5c2aa406d707ff01b5c2d4406d7061101b5c011406d704e901b5c12f406d7004d01b5c013c06d700eb01b5c195c06d705f301b5c059c06d7089901b5c008406d708cb03714092e10de024b823a8092e08e2024b80038092e0912024b80a58092e1776024b80a48092e02c2024b859a8092e0482024b811f8092e1a2e024b81a18092e137a024b812580dae14f2036b85fa80dae008a036b831380dae15fa036b832b812f20687017705704092e00a6024b80288092e009a024b80a58092e08de024b83098092e0c16024b81208092e0292024b83e98092e02e2024b80b08092e047e024b819f8092e137a024b853c8092e1746024b85fa8092e0b72024b81198092e078a024b822b82f2a02ff046f00bfc11ac02ff07a500bfc21bc02ff047500bfc11c402ff000700bfc122402ff014b00bfc2eec02ff0b3500bfc345c02ff07a100bfc0d0c02ff004500bfc05fc04970ad5052e405fe10de017f823a805fe08e2017f8003805fe0912017f80a5805fe1776017f859a805fe1a2e017f8237805fe08d6017f83d2805fe0f42017f81a1805fe008a017f8125805fe0d0a017f83ed805fe0c16017f8005805fe0c26017f80b6805fe02e2017f80b0805fe0806017f8278805fe1c42017f8400805fe02fe036b819f80dae06d603f586cd80fd61b8203f584b980fd6157a03f5825e80fd60c4a03f5855180fd614f203f580e980fd6162603f5859180fd611fa03f58119814ca06d7000701b5c122406d7033f01b5c052c06d7046f01b5c184c06d7014901b5c185406d7038101b5c182c06d7024101b5c1f4c06d7017101b5c058406d70e2101b5c274c06d70a2901b5c0c4406d7087b01b5c29e406d70ba301b5c085c06d705bb01b5c16e406d70aa101b5c08cc06d7045701b5c254c12110343830580d0e0016034380b880d0e0292034380a580d0e02c20343827880d0e1a2e034386bc80d0e02ca0343811280d0e014a0343811980d0e1b860343856a82e8a0497060b0125c11bc0497046b0125c1e840497000b0125c21bc049704750125c11c4049700070125c12240497014b0125c2eec049701490125c058404970b350125c345c049700df0125c0594049700450125c092c06870ad5052e4092e10de024b823a8092e08e2024b80038092e0912024b80a58092e1776024b859a8092e1a2e024b80b08092e0292024b83058092e08de024b82358092e0f42024b80058092e01be024b80b28092e008a024b808a8092e067e024b82458092e0c8e024b81a18092e09ca024a81a1c001c0687048901a1c0cfc0687086f01a1c11d40687047101a1c052c06870bbb01a1c2cd406870d1701a1c05840687014901a1c182c0687046f01a1c11ac068707a101a1c002c068700df01a1c05940687004501a1c04540687061301a1c17b4068707a501a1c18540687017101a1c38840687045901a1c0d0c06d70a7901b5c173c06d709d301b5c0fd406d7078306cd40d0e04820343811f80d0e0686036b862180dae00b6036b845d80dae005e07048125c001c049704890125c0cfc04970e210125c21bc049704750125c11c40497014b0125c2eec04970b350125c345c049701610125c05240497060b0125c11bc0497046b0125c1e840497000b0125c037c049701650125c01140497017f0125c184c049704670125c1e94049706150125c05b4049701710125c100c049703110125c366c04970dc1012540cfe02da033f80b880cfe1a2e033f842a80cfe18060a788125c2004049701150125c037c049704030125c13c404970d170125c25cc049709950125c0dac0497024b019fc0d1c067f0c15019fc12ec067f0a79019fc1f5c067f04e9019fc282c16250311812080c46081a031180b080c4613a60311851480c460ab20311863e80c4614f20311845980c4613aa0311829680c46085e0311821880c4603520311859e8201202ff048900bfc090402ff05f500bfc13fc02ff062700bfc28d402ff04bd00bfc142402ff065700bfc274c02ff0a79057e4059608de01658309805960c16016580b680596047e016580268059600a201658029805961796016581ef8059616060d908003c3884000f086f0003c11d4000f04710003c0904000f023f0003c345c000f000700b2c118c02cb046100b2c05ec02cb017900b2c10f402cb043b00b2c055c02cb016500bfc058402ff024300bfc25f402ff0b5f00bfc2aa402ff0c2100bfc1ffc02ff01c300bfc0c7c02ff0bbb00bfc05fc062304730188c1f24062309490188c123c062304e50188c1a14062306710188c1864062306470188c021c062304830188c122c0623039d0565405fe10de017f823a805fe08e2017f85dd805fe047e017f8120805fe0486017f85af805fe1552017f8610805fe0386017f80bd805fe1c42017f868b805fe08de017f8235805fe16ee017f83d0805fe008a017f8188805fe009e017f8075805fe01f6017f8082805fa063f0403018fc0904063f043f018fc10e4063f023f018fc05e4063f017b018fc118c063f0433018fc13c4063f03fd018fc2b5c063f0a41018fc0f7c063f0863018fc362c063f011f018fc04dc063f0b93018fc255c09ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4750226c12b4089b06130226c11ac089b00eb0226c012c089b00470226c11dc089b04790226c11c4089b0bbb0226c1224089b01610226c13c4089b023f0226c345c089b09d30226c29e4089b0ba30226c16e4089b02330226c092c089b09910226c0c44089b06650226c2774089b0e270226c16ec1705036b800380dae0912036b819f80dae01d6036b805d80dae00a2036b80bf80dae08e6036b823b80dae08f2036b843780dae08ea036b823880dae0296036b85dd80dae02da036b80b880dae0292036b871080dae047e036b868b80dae1a76036b812580dae06d6044d86db81136010a044d838e8113617ba044d8722811360952044d82558113612f2044d86898199206d70d3b01b5c090406d7) (ReplayFast.packedGroup 2 0x36b800380dae0912036b819f80dae01d6036b805d80dae009e036b802680dae02fe036b823980dae0482036b80a580dae0292036b83e980dae02e2036b859a80dae1c42036b843780dae08ea036b868b80dae06d6044d82568113608d6044d8309811360c2a044d83d2811361176044d82268119e1c3e0c388226c21bc089b))))
def a3 : List (Nat × Nat) := [(3,0x7141fe0f006782ec15c098048810407c030), (178,0x31a07142820c105f02ec1620ae05602a00dc04101f00e006000e), (191,0x6340e283fc1e00e405d82c415c098048810407c030), (293,0x6af0e285c01f00ce05702a014009e0488214100071037013c082030), (392,0xe284001fe0e407083501980c105d8280122084), (399,0xe283941c00c105f02ec1600ae0548280130091), (415,0x38a0ff07c83c01a80c105d82c4082030), (417,0x35419c0c506082ec15809f04c024408a041), (437,0x38a14107f83c01c80d405d82c415c09e04c0244100071027810407c030), (506,0x32e98d8ba21c50a083f01f00f0067033416c0ae05602a0100071030013c06002f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad5008ac05fc022b0241008ac1064022b0417008ac1d6c022b0e21008ac0584022b00c3008ac29a4022b0403008ac2cd4022b023b008ac25c4022b0115056b405fe0d0a017f8233805fe0e620472808ac1dbc022b04bd008ac25cc022b0373008ac08fc022b0241008ac05dc022b0175008ac086c022b010f008ac03ac022b0d17008ac2504022b017f008ac11cc022b0731008ac391c022b0671008ac23ec10550089805d80226000e00898061802261c4200898120802261466008982448022602c200898534802260806008984378022608ea008982388022608da0089868b80226093e0089826a802260112011583ed8045608ce011582398045608ee0115823c80456097a0115822680456094a011586fe804561bc601158361804561ad2046a8044c03ac011300510044c1224011301610044c29a4011304030044c13c401130089008ac045c022b01150105c2654041703090105c0afc041702d10105c29e404170b4f0105c22fc04170c3905894022610de0089823a8022608e2008985dd8022600a60089802580226008e008982448022602c20089853480226080600898278802261a2e008980448082e02e6020b81f48082e07d6020b81f68082e07ee020b80f28082e08e6020b823b8082e08f2020b810580dae095a036b85c180dae08d6036b84af80dae0f42036b86ac80dae06fa045c8105c03ac041700510105c36dc041705250105c116c0417023104bf407960c1601e5806f8262a0113086f0044c11d4011304710044c2eec011300eb0044c02ec011304890044c05840113023b0044c13c401130d170044c05bc011301e50044c0dac0113020b0044c135c011304730044c1494011304ad0044c2ccc011306130044c1e94011307a10044c30e401130d5d0044c0214011307b50044c1634011304510044c38540113008b0044c022410250525823b8149608f205258075814960176052580288149609120525859a8149610de0525823a8149608e20525811f814961a2e0525806f814961b6e05258042814960e3a05258568814961c8a052582548149612f20525857c8199209af0053026bc014409af004d026bc08fc09af046f026bc182c09af046b026bc184c09af00df026bc1e8409af0bcb026bc002c09af03df06c841356048204d580f481356062204d585148135611ba0a36824fc02ec093f0051024fc3884093f0007024fc1224093f0161024fc030c093f0a69024fc100c093f023b024fc21bc093f0475024fc11c4093f046d024fc345c093f0971024fc0ff4093f0ad7024fc1cf4093f0961024fc08f4093f036b024fc119c093f0473024fc37f4093f07a5024fc1b0c093f0259024fc2124093f0251024fc11ac093f000b024fc34ec1b01046780258119e09e2046782378119e0c16046782358119e0f4a046783d08119e1bce046780058119e014a0d7881b5c08f406d7080101b5c03ac06d7048901b5c2cd406d7086f01b5c11d406d7023f01b5c345c06d7094101b5c05fc06d7047301b5c11dc06d7047901b5c0dac08cf04ad0233c11ac08cf06150233c1e8408cf0d5d0233c127c08cf0467026ac116409ab096f026ac135409af0083026bc306c09af09e104c341356047e04d5859a81356091204d5823b8135608ce04d5822c813560cca04d5817b81356010a0ad0824fc03ac093f023f024fc2504093f00bb024fc1224093f04cb024fc08cc093f09e1024fc197c093f059f05d34119e092e0467817e8119e010a0ad081b5c03ac06d700bb01b5c014406d7048901b5c2cd406d7086f01b5c11d406d7047101b5c08fc06d70d1701b5c36dc06d7008501b5c1c7406d70ad101b5c391406d70e430255405fe047a017f8082805fe01f6017f8075805fe00a2017f8025805fe09e2017f868b805fe08de017f8305805fe08d6017f830a805fe01be017f83d2805fe0f42017f81c9805fe0016017f86b8805fe1af2017f8355805fe0ade017f82c7805fe03fe017f8052805fe157a017f8010805fe09f2017f8323805fe192a017f8578805fe0ee6017f8460833ca018700070061c1224018701610061c2cd40187086f0061c11d4018704710061c09040187023f0061c345c0187014b0061c0524018701710061c2eec0187017f0061c11cc018704770061c11e4018704bd0061c0dac018700450061c03ac018700c30233c2ffc08cf03430233c0cfc08cf09bd0233c2e8c08cf0bf50233c08cc08cf05f50233c13fc08cf07590233c289c08cf04e50233c19ec08cf06850233c3444187d00c384378030e08ea00c382388030e000e00c382448030e029600c385dd8030e166a00c3868b8030e02fe00c382398030e08ee00c3823c8030e097a00c381b58030e008a00c380758030e02e200c380a48030e02c200c3811d8030e1c4200c3811f8030e0186046786108119e0ffe046785aa8119e0c360467853d8119e09420467810b8119e091e046782728119e0d0a0467827f8119e0c8e046781888119e12ce046785ee8119e15a20467811982e8206d7065701b5c05c406d7024101b5c2bf406d701d301b5c175406d7033f02264030e02fe00c382398030e000e00c382448030e029600c381208030e047e00c380758030e0186036b856a80dae02ea036b80bb80dae14be036b839880dae14ba036b856380dae09ca036b833d80dae0d0a036b826280dae1a220c3e8061c02ec0187017f0061c11cc018704770061c11e4018704bd0061c195c0187086f0061c11d4018704710061c001c018704890061c052c01870bbb0061c05c4018704030061c2cd401870e210061c11b401870d170061c0cfc0187044d0061c0dac018708990061c030c08cf0dfd0233c1e9408cf06c30233c35a408d500c383428030e0eb200c380828030e01f600c3823b8030e08f200c3825e8030e0cae00c381208030e13a600c381888030e145200c3853c8030e042e00c383508030e146e00c3835e8030e0cca00c3810f8030e044600c385a48030e0eaa00c3806182452089b06570226c2bf4089b09730226c274c14f1) (ReplayFast.packedGroup 3 0x89871080226048200898519802260912008980b08022614d20089859a8022609e2008984378022608ea0089823880226047e0089868b8022601d60089807d802260112011583b78045615aa011580ba8045602ee0115820a8045608360115820c80456082e0115825e804560a12011583ad8045612e60115856e8045602fe0115808a80b46177602d1861f80b46187602d1826780b4605a20309823980c2603ca0309856c80c2607ee030981058210a05a3076f0168c12f405a309730168c08fc05a309410168c090405a301770168c05d405a3021b0168c122405a30b350168c345c05a307310168c391c05a308fb061c4082e09ee020b81ef825d2022b0d17008ac001c022b0489008ac0224022b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89008ac3884022b0007008ac1224022b0161008ac030c022b0a69008ac100c022b0b35008ac21bc022b0475008ac11c4022b046d008ac345c022b03fd008ac2b5c022b0961008ac08f4022b0045008ac2c3c022b0391008ac0e54022b07a5008ac1b0c022b025b008ac3634022b046b008ac002c022b046f008ac363c08e500898003802260186) (ReplayFast.packedGroup 0 0x22b))))
def a4 : List (Nat × Nat) := [(68,0x38a14107f83c01c80bb0570278130091027810407c030), (97,0xe283fc1e00e405d82c415c098048810407c030), (138,0x38a0ff07803901760ae0548278130091027810407c030), (242,0x18d02820b605702a010807102780f8070030), (261,0x38a0d005f02ec1700b70580280122087), (550,0xdda1c507f83e01e00d406082ec102041), (563,0x18d038a14107803801820bb057027813007002780f8060020), (618,0x1c507f83901c20d406082ec1600a80500260122084), (619,0x6340e285041a80c105f02ec1700ae05402780e204f02080f8070030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x855006ac08fc01ab0241006ac05e401ab017b006ac118401ab0463006ac30fc01ab00d50095c11cc025704d70095c0fdc03c900d582308035608c600d5868b80356187200d5856f8260a01070e210041c1224010700c30041c345c010702410041c10f40107043b0041c25f4010708550041c10cc010704350041c156c0107023f0041c05e4010707670041c1184010704630041c08a4010701610041c100c010709610041c274c010701e90041c0fdc010705190041c146c010700d50041c1714010701db0041c170c010704210041c10a40107042b0041c256c01070a8f0041c11940107012b0041c04b40a21005780038015e0912005781208015e01120057821e8015e0876005784be8015e0ece0057825e8015e0cae0057857e8015e166a0057868b8015e10de0057823a8015e08e2005787108015e0186005785dd8015e008a005780828015e01f6005780758015e0176005780278015e10aa0057811f8015e02f6005780bc8015e05a2005782198015e086a005782ad8015e08c2005782318015e0452005780b08015e0476005780a48015e02e2005780b68015e01aa005780e18015e183a0057802b8020e01060309849c82f52010700bb0041c21bc010704750041c11c401070bbb0041c08fc010702410041c05e401070d170041c020c061304d70184c260c08e500d584378035608ea00d5823880356177600d5824480356097a00d5832b8035615fa00d5868b8035610aa00d580b080356166a00d5811f8035613a600d5828c8035616a600d5828d80356047200d580ed80356046e00d582e180356084200d58232803560a5200d5810c80356044600d580bf8035601aa0309861080c2616aa0309817a80c26059a030980b381fca02ff089900bfc17f40d7900d5861f80356187600d5861b80356175600d582418197a018701610061c100c0187014b0061c0ff401870961018f40226000e008982448022602c20089859a802261c42008984378022608ea008982388022604820089811f802261a2e008980618022614d2008980448035617fe00d5806a805fe1776017f80bf80c26059e0309841f80c2605a20309853080c2602ea030980bb80c26082a0309820d80c2608320309820b80c2614ba0309856f80c260a12030985b380c260eb60309811280c2615c60309805d8011205a301610168c26f417e902cf812080b3e0bea02cf827f80b3e0a1204cc80bfc058402ff0a6900bfc100c02ff086f00bfc11d402ff047100bfc090402ff023f00bfc345c02ff0ad500bfc1bac02ff09d300bfc2f3c02ff01e900bfc0fdc02ff0a7900bfc2e8c02ff03bb00bfc17d402ff04ff00bfc189c02ff03c300bfc28b402ff04cd00bfc08cc02ff095100bfc12f402ff083d00bfc1cfc02ff021900bfc113402ff044900bfc2b4402ff004500bfc1d6402ff004d00bfc014402ff005300bfc03ac02ff047300bfc2f7402ff060b00bfc2f2c059d00d582448035602c200d5812080356047e00d584b88035607fa00d581a180356137a00d585fa80356077a00d582fa8035609fe00d581e380356078200d585168035617fa070a8044c3884011300070044c1224011301610044c030c01130a690044c2cd40113086f0044c11d4011304710044c09040113023f0044c345c01130a330044c022401ab0aa9006ac2d5401ab0217006ac1f5c01ab04e9006ac035402ff0bbb00bfc011402ff00bb00bfc096c02ff02d100bfc11cc02ff047700bfc128402ff096700bfc05fc061304e50184c1a14061306710184c29e4061306470184c0894061308f9024540b46155202d1800380b46166a02d1868b80b4610de02d1823a80b4608e202d185dd80b46008a02d1807580b46017602d1802780b46048202d1811f80b46091202d185aa80b4600ba02d1810b80b460c2202d180b080b461c4202d1823780b460c1602d1823580b460c2602d183d280b460f4202d181aa80b4602ce02d1816880c2606120357830a80d5e16b20357828482c9206ab061101aac1f6c06ab035f01aac0d4c06ab0b0901aac022c06ab06ff01aac01b40b150309823780c2608d6030983d080c2601d60309805d80c26009e0309830880c2615520309824480c2602c20309859a80c2609e20309811f80c261a2e030980b380c260c2a0309816880c2616b20309853c80c26166e0309811280c2603ee0d788168c184405a30b350168c345c05a302d10184c021c0613006f0184c0d940613048b0184c024c061306470559401be010e006f868b801be0d72006f8045801be00de0ae48168c345c05a303590168c238c06ad025b856a8096e03d20310806ac2d5401ab0217006ac058401ab0a69006ac100c01ab0b35006ac345c01ab0207006ac0ff401ab0ad7006ac1cf401ab0961006ac05fc01ab0477006ac11cc01ab046f006ac035404b7046b012dc2c3c0f49017f859a805fe0942017f84b382b4201ab0105006ac2d5401ab046f006ac182c01ab046b006ac2c3401ab07a5006ac1e8401ab0393006ac035402ff035f00bfc0d8402ff08ad05ab40356020a00d58028803560c2200d5825e803561a2e00d5808a80356010e00d5847a8035609ea00d5806d8035601aa017f8490805fe0ca2017f84568122a022b0611008ac12f4022b0355008ac3114022b04a5008ac2784022b09c3008ac13cc0c9d008980038022609120089859a8022610de0089823a8022608e20089868b8022601120115808a805fe1776017f8022805fe02fe025b856a8297202ff000700bfc122402ff0e2100bfc030c02ff016100bfc100c02ff008900bfc2cd402ff0d1700bfc21bc02ff047500bfc11c402ff011500bfc2eec02ff004500bfc08f402ff017300bfc0fdc02ff03ed00bfc090402ff0a3300bfc29a402ff04f100bfc135402ff044d00bfc12f402ff047900bfc189402ff047700bfc2a8c02ff047300bfc29e402ff01d300bfc2d3c02ff046f00bfc182c02ff071700bfc183402ff022500bfc27f402ff046b00bfc257c02ff053300bfc1e8402ff0b2f00bfc08cc0df5) (ReplayFast.packedGroup 3 0x5782dc8015e1442005782988015e080e00578209814b2000f0e210003c21bc000f04750003c11c4000f02410003c08fc000f0d170003c001c00af0b35002bc122400af0161002bc022400af0463002bc118400af0767002bc05ec00af0179002bc10f400af043b002bc12f400af02d1002bc25f400af0657002bc215400af0afd002bc030c00af0bbb002bc011400af004f002bc03ac00af00fb002bc041400af00570041c020c01ab00d50095c308402570b550095c1fd4025702cd0095c0cb4025708e30197403561a2e00d5806a804ae0d0a012b8233804ae0f920472806ac03ac01ab00bb006ac21bc01ab0475006ac11c401ab0bbb006ac1d9c01ab04bd006ac195c01ab0afd006ac345c01ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2230041c03ac0107004b0041c121c0107086f0041c11d4010704710041c11b4010702410041c07e401070d170041c015c010704ff0041c292c010709fb0041c060c0107083b0041c345401070b5b0041c10b4010701f50041c067401070aab0041c08cc0107046b0041c12ac010704ad0041c34fc010704cb0041c34f4010706c10041c1b5c051d) (ReplayFast.packedGroup 1 0x1070e210041c1224010701a30041c2724010700070041c153c0107051d0041c33440107))))
def a5 : List (Nat × Nat) := [(3,0x38a0ff07802ec15c098048810407c030), (43,0xfc07c03901ba0d906a03301900c505d82e0164098), (55,0x16004001e40e2061026811408203e01e00a403e019), (65,0xe285041f80f807803901c20d406603001760b805902b81580a904f0260122080038810407c030), (97,0x38a0ff07283041760ae0548280130091), (138,0x174025c0e006702b80e2064030013807c03001780b403e004), (191,0xe7e17c07e03e01e008003d01c00b803c), (301,0x38a0ff07203841980c105d8280122084), (359,0xe283c01c00ce0580280122085), (360,0x3fc1a80c105d827c122084), (426,0x2c00f8078038019c080038015009c04d022808003e019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163868b8058e1c42016380038058e028e016380a18058e08be0163802b8058e0306016382398058e02c6018b834281db20307046f00c1c11ac10a5016385d88058e1a2e016387108058e000e016380a38058e02860163822f8058e00ae016380758058e0912016382438058e047e016387128058e16c20163871e8058e08e6016382728058e1586016382458191a02c3048900b0c272402c30d1700b0c388402c3000700b0c051c02c3014300b0c117c02c3005700b0c054c02c3011d00b0c068c02c304f100b0c334402c3054f00b0c022402c3051d00b0c087c02c3016100b1c13fc02c70a4b00b1c27ec02c7083b00b1c345402c704d900b1c10bc02c7043100b1c0f4c0ebd0161868b8058608be0161807d8058601d60161800380586176201618096805860d0a0161855d8058612a6016183b6805860916016182418058608e60161844f8183202a70d1700a9c388402a7000700a9c051c02a7014300a9c117c02a7015300b0c015c0abd015382448054e0346015382438054e1c42015381208054e02c6015380e08054e116e015386418054e0f66015385fc8054e02a601618316805860846016182e480586136e016184d9805860a62016184a3805860f0e016180c280586032e016180c5805860a8a09b080a9c090402a70e2100a9c122402a701a300a9c049c02a7056500a9c1ecc02a70cd100a9c153c02a7008900a9c33d419c5014382448050e0346014382438050e04820143811e8050e0ef6014384e48050e0ab2014380448050e02560143850e8050e154e014385d88050e13d60143832b812f20257023d0095c090402570a9b0095c195c025704bd0095c2bd4025706250095c2ec40257061d0095c27e41549005780878015e0912005780d18015e090e005780038015e1c42005781208015e047e0057802b804ae0282012b810d804ae0ede012b80ba804ae02ee012b820a804ae082e012b845e804ae097a012b828f804ae03d6012b832b804ae044a012b8041804ae0fb6012b8619804ae1576012b835e804ae0c92012b84e1804ae0f6e012b824a81c4a010704890041c068c01070e210041c0904010704150041c105c0107051f0041c08940107021b0041c043c010700eb0041c121c010700070041c08fc010709410041c1e3c010700830095c11cc025707310095c1394025706470095c12140257082302414020e047e008381208020e02ee008380ba8020e01d6008380258020e028e00838041804ae07de012a80a0c043c028300eb00a0c01440283014700a0c1224028301a300a0c121c0283000700a0c38840283024100a0c272402830aa700a0c17740283008900a0c04cc02830bb100a0c10340283012d00a0c12f4028301ef00a0c1594028307db00a0c1a1402830c6d00a0c30cc02830abb00a0c254c028301f700a0c19240283075900a0c33540283048300a0c270c0283047300a0c1abc028307b700a0c12540283046f00a0c182c028304e700a0c2c040c2901338244804ce0346013384e4804ce154e013380a3804ce0bba01338044804ce18f60133808e804ce090e01338120804ce09fe013380d7804ce03920133868a804ce121601338440804ce0b36013380cc804ce032a0133850a804ce07a6013384d8804ce085e05408096c051c025b04890096c121c025b00070096c3884025b086f0096c11d4025b02410096c345c025b040d0096c0f1c025b05650096c07dc025b012b0096c11cc025b0e2f0096c1db4025b04ad0096c1394025b0c870096c12140c8d012b8003804ae1762012b85b0804ae023a012b80a3804ae0912012b8243804ae08de012b8305804ae026a012b830a804ae045a012b8265804ae0d22012b822a80c8a00af00eb002bc012c00af0147002bc121c00af0007002bc388400af0241002bc08fc00af00570095c05d4025701770095c22f40257054f0095c1024025700830095c11cc02570ac70095c1cc4025706850095c281c01a9008382378020e0106012b81cc8185201ab023f006ac090401ab0177006ac05d401ab0731006ac139401ab0ac3006ac122c0c8d008382448020e0346008387108020e04820083820a8020e082e0083828f8020e044a008385d68020e1a2a008380fa8020e090e0083868b8020e08de008383058020e08d6008383d28020e0f42008384c98020e0016008382ba8020e03fa05d6802bc0fe400af03df002bc047400af0147002bc122400af01a3002bc388400af09c9002bc015c0107062d0041c020c01ab0459006ac17d401ab08b5006ac14c401ab0b4b006ac20d401ab0133006ac05040fbd008382448020e0346008384e48020e1c42008380a38020e07be008381fc8020e00ae008383168020e0812008380878020e01f6008380758020e023a008382438020e000e008381208020e01aa008385d88020e1442008382988020e16960083825e8020e046a008382118020e0fbe0083832b8020e138e008381178020e0106012b83ed804ae1866012b855d804ae1132012b8324804ae19aa012b81ca804ae0ea6012b84e1804ae092a04e68041c121c0107023f0041c2504010500d5824480356034600d584e4803560c5a00d582048035607be00d582788035609fe00d5864480356035200d5841d803561a2a00d580da8035603ae00d585c68035609b200d581e98035607a201548041c0fe4010703df0041c0474010701470041c1224010704870041c001c01070e210041c21bc010704750041c090401070d170041c2ec40107040d0041c14c401070b4b0041c1c1c010703c70041c1594010704230041c1f7c010701f70041c0814010701430041c1adc010701350041c12b401070e2f02394015e0912005784e48015e0096005780d18015e000e005787108015e10de0057823a8015e08e2005781208015e03f20057868b8015e19a2005782a78015e04460057828e8015e01120057802b8020e010600d5827f80356149600d5868a8035603ea00d585558035608d600d580a9812aa011304890044c0904011305f50044c06441a29) (ReplayFast.packedGroup 3 0x18b811f8062e09e2018b82438062e1a2e018b80038062e028e018b80a18062e08be018b802b8062e0306018b82398062e08ee018b823c8062e097a018b832b8062e09fe018b86448062e0442018b80c5806560fb601958342806560d8a0195844c806560c92019584ae806560e9a019583b5806560c7a019584e18065601e6019583db81fa20317048900c5c20ec03170d1700c5c38840317000700c5c051c0317014300c5c117c0317005700c5c25a40317004b00c5c011c0317011d00c5c068c0317048700c5c21bc0317047500c5c11c40317023f00c5c38a403170e3d00c5c12b4031704af00c5c139403170e2700c5c191c031704ab00c5c342c09150163811f8058e09e2016382438058e0912))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a300b0c388402c3024100b0c272402c3016100c5c10240317062d00c5c062c032b053100cac058c032b041300cac108c032b041f00cac17d4032b08b500cac340c032b083b00cac3454032b083500cac16fc032b018f00cac24d4032b019d00cac26c4032b082900cac11140ff1018b82448062e0346018b84e48062e1c42018b80b08062e0c5a) (ReplayFast.packedGroup 0 0x2c3015300b0c047402c3014700b0c122402c3))))
def a6 : List (Nat × Nat) := [(43,0x38a14107803901c20c005d82dc1620ae0548278130091040010407c030), (65,0x7142820fc07803841aa0c005d82c415c0a904f0260122080038810407c030), (68,0x38a0f0070837419a0c005702b0140091), (106,0xcba1c50b803e01aa08003881b809e030), (149,0xe283f81f00f007203841a80cf0660280102041), (150,0x38a17007e03c01c80d406803301900c005d82c415c0a904f0260122080038810407c030), (153,0x1c507c83c01c80e106a03241800b105702a4140091), (160,0x7142820f907803901c20d406002ec1620ae0548278130091040010407c030), (161,0xe283f81e00e4070830015c0ac0500244102041), (169,0x7141e00e4070830017e0bb05882b8152098048810407c030), (176,0x1c507c03c01c80e106a03001760b105702a413c098048810407c030), (177,0x38a0f807803901c20cc06403001760b105702a413c098048810407c030), (193,0xc68141067830016c0ae04f026009e04502080f8074030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45f0041c01440107004b0041c0474010701470041c015c010704890041c121c0107023f0041c11bc0107060b0041c38940107046b0041c1854010700df0041c0584010707a50041c1e84010703990041c130c010703790041c3494010703930041c002c010707bb0041c1e6c0107079f0041c3164010704690041c20e41aad0011868b8004608be0011805d80046028e0011802b80046090e00118003800460022008383ed8020e0d0a008380108020e08e60083823b8020e1bfa008383b58020e08f2008381428020e04fa0083843f8323a002300830008c17d40023011d0008c122400230e210008c22d4002308350008c07c4002302410008c217c002301930008c063c002301230008c07d40023083b0008c067c00230d170008c117c002300eb0008c0144002301470008c015c002304870008c001c002304f10008c21bc002304750008c11c40023046d0008c08fc002301530008c13dc002303df0008c003c002304730008c11dc00230e410008c11e4002304ad0008c36dc002300850008c3864002307bf0008c1b0c002306bf0008c18841b61000f868b8003e08be000f80758003e090e000f811f8003e1282000f84378003e08ea000f82388003e16b6000f810b8003e00a2000f80258003e008e000f80248003e0912000f82378003e0c16000f82358003e0c2a000f806f8003e0f4a000f83d08003e0f3e000f85558003e0986000f81c98003e0016000f83dd8003e06fe000f86948003e17ae000f800780046002200b381d1802ce18b200b3849b802ce110a00b38691802ce117200b38331802ce06ee00b38695802ce096200b384cf802ce0bd606f08041c345c0107045f0041c02ec010701470041c015c010704870041c001c0107023f0041c020c016702150059c02cc02c7068500b1c008402c7047300b1c11dc02c70dfd00b1c1d3402c7066500b1c11e402c7027d00b1c01fc17bd0021868b8008608be002180878008601f6002180288008600960021824380086047e00218237800860c1600218235800860c2a002183d2800860f42002181cc800860726002186f3800860016002183dd800860f72002183cd8008608d20021841c800861b9e0021832b800860d8a0021844c800860c8a0021844380086127a00218045800861386002180108058e01e2016384068058e092a04e68059c3884016704890059c020c016701a10059c051c016704ff0059c20ec01670cf90059c07d401670d170059c117c0167010f0059c03ac016700bb0059c0144016700570059c121c016700070059c21bc016704750059c08fc016709410059c054c016701610059c11cc016704770059c3904016704790059c12b401670a090059c36dc01670e0b0059c0214016709450059c1efc01670c8b0059c02cc02c707d900b1c2a5c02c7039f06e94058607f20161827b805861a2e0161822f8058601d6016180288058600960161802480586023a016180a38058600ae0161824480586090e01618237805860c1601618235805860c2a0161806f805860f4a016183d0805860732016182f3805860986016181c9805860016016183dd805860c2e016183cd805860ade0161862c8058608d20161800f805861072016186aa805861aae016181f7805860f3e0161809a805861a5201618691805860bf601618116805860b560d2a80a9c345c02a7045f00a9c03ac02a7048700a9c08fc02a7094100a9c043c02a700fb00a9c014402a7011d00a9c051c02a7005700a9c122402a7000700a9c13c402a7086f00a9c11d402a7018300a9c38a402a704af00a9c11cc02a704ad00a9c282402a7047700a9c36dc02a7047900a9c382c02a7008500a9c1efc02a704bd00a9c1a2c02a70a9100a9c20cc02a7089b032b4020e1a2e0083822f8020e01d60083808e8020e028e0083802b8020e0912008382438020e000e008381208020e047e008385d88020e081a0083825e8020e078e0083832b8020e025a008384a08020e16c2008380418054e0432015382b98054e0ae2015381168054e026a015382398054e0eda015385d48054e0f16015385618054e19a6089a8096c2ec4025b04870096c345c025b07db0096c30cc025b0ab90096c2aec025b0adf06474020e00ae008380a38020e1a2e0083822f8020e0482008382068020e03de008387108020e0aca008380fb8020e0106012d85d8804b6097a012d832b804b6000e012d85b1804b601d6012d8243804b610de012d823a804b6047e012d80968054e16c2015382048054e0282015382398054e1c82015383b68054e095a015385618054e190e089a80a0c345c0283045f00a0c03ac0283048700a0c08fc0283094100a0c2ec40283004b00a0c09040283046f00a0c38040283046b00a0c159c028307a100a0c07f40ae9008385d88020e0096008382448020e090e008382788020e10de0083823a8020e04820083811f8020e1a2e008380c18020e08e6008387208020e158e008383b68020e1752008382568020e095e008382728020e0cee0083833d8020e0f16008383428020e1c620e3e802bc122400af0487002bc001c00af0e21002bc21bc00af0475002bc11c400af046d002bc090400af01f9002bc345c00af01a3002bc015c01070be70041c29540107085d0041c218401070ca10041c2134010701f50041c1054010704170041c1ecc01070b5b0041c050c0107051f0041c117c010702250041c012c0107008300a0c11ac028304ab00a0c12b402830d3f00a0c34f4028306c100a0c002c0ae9008384378020e08ea008382388020e16b6008382448020e0346008384c981e9200af0489002bc068c00af0e21002bc090400af0153002bc015c010701270041c0704010707b30041c159414010057868b8015e1c42005780038015e028e005780a18015e08be005782448015e090e005782788015e04820057811f8015e00ae008380c18020e08e6008380b08020e02820083845e8020e0e62008380f58020e0106068480b0c090402c3023f00b0c058402c7017500b1c05dc02c5) (ReplayFast.packedGroup 3 0x153840f8054e0f72015380fd8054e0f36015382348054e1072015386e78054e0cae015383628054e127a015380728054e046e015384818054e040a07de8041c0474010701470041c015c010704890041c001c010704f10041c3884010702410041c02cc010704730041c38940107008300a9c13dc02a703df00a9c17d402a708b500a9c067c02a7085f00a9c20d402a701f500a9c048c02a7018f00a9c064c02a701f10007402ce1a2e00b3822f802ce01d600b38243802ce047e00b384a0802ce00a200b38437802ce08ea00b3823b802ce1c8200b3823c802ce095a00b38504802ce1b6e00b38705802ce010a00b3822d802ce09ca00b383c5802ce0f7e00b38323802ce19a604848041c345c0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68500b0c054c02c3047300b0c11dc02c30dfd00b0c1dac02c3047900b0c0a1402c3027d00b0c21fc191d015383ed8054e1a2e0153822f8054e0096015382448054e090e015382788054e047e015382378054e0c16015380c18054e08d60153830a8054e07be015383d28054e0f42015381cc8054e0726015386f38054e0016015383dd8054e157a) (ReplayFast.packedGroup 1 0x2308010008c051c002300570008c121c002300070008c345c0023045f0008c02ec0023001100b0c100402c3008300b0c1f6c02c3))))
def a7 : List (Nat × Nat) := [(7,0x31a07141e00ec070034019a0ca06002c815c0ac04f0270130080038810407c03a01b00c0018006), (8,0xe283c01c80d406002ec1620ae0548278130091040010407c030), (16,0x31a07141fc0f807803801800ae0560278130080038010407c030), (43,0x1c507803901c20c005d82b8152098048810407c030), (65,0xe283c01c80c005d82c415c0a904f0260122080038810407c030), (89,0x65d0e283f81e00e006002ec15c0ac0548278130080038810407c030), (150,0xe283f81e00e00660320180080038010407c030), (160,0xc681c507003301900c005e02ec16e0ae050027813009104282000e205e02080f806000e), (169,0xd866340e283f81e00e006002ec1700ae0560278130080038010407c030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c182428070611de048a80ccc1f6c0333048700ccc345c033308d900ccc0da40333036700ccc12940333069904774020e0022008380a38020e00ae008382438020e000e008387108020e10de0083823a8020e08e2008382368020e04820083811f8020e0106019983b78066602ea019980bb806661156019983c780666032a01998239806660e62019983388066609f601998042806661b6a0199870c806661b6206be80cac345c032b045f00cac03ac032b048700cac08fc032b094100cac0144032b046f00cac182c032b0e0100cac11ac032b061500cac368c032b060d00cac179c032b067100cac2234032b024700cac2b6c14790083868b8020e08be008380758020e090e0083811f8020e12820083805d8020e0912008380088020e024e0083808e8020e00ae008380038020e1c42008381208020e136a008380418065608e60195823b8065608f20195838380656032a0199822c806660bea0199849580666116a019980cf8066610be019980c7806660322019984ff8066610d20199809f8066613660199829780666190a01998110806660f0e0199833380666195a019982a88066603ba0199870580666010a019983df80666137601998345806660f7a058c80cac345c032b045f00cac03ac032b048700cac08fc032b094100cac001c032b008300cac11cc032b047700cac11e4032b070700cac043c032b00bb00cac0044032b014700cac015c032b086f00cac11d4032b019500ccc0664038304ad00e0c11ac0383061500e0c1e94038304cb00e0c0bf40383049700e0c0c0c0383008500e0c1efc0383082100e0c2fac0af10199823b8066608f20199824480666136a0199868b8066608be019980758066601760199809380666028e01998243806661c420199812080666036a0199827f8066613fe0199848c80666027e019980cc807060f8e01c1828a80706010a01c184578070617f201c182c680706043e090a80dac11dc036b047900dac345c036b045f00dac03ac036b048700dac08fc036b094100dac0904036b040d00dac1db4036b0ba900dac1594036b04e500dac19c4036b082100dac0864036b064700dac116c036b0c8d0242406561a2e0195822f8065601d60195824380656047e019584a080656000e0195823b8065608f20195838380656021e019584378065608ea019580ca806d6095a01b5830a806d6099601b5817e806d605fe01b5824b806d6060601b58042806d60f7e081c80cac345c032b045f00cac03ac032b048700cac08fc032b094100cac11dc032b047900cac1c1c032b048900cac26d4032b010f00cac049c032b0e2100cac21bc032b047500cac062c032b04ff00cac27fc032b091900cac04fc032b096900cac1454032b01fb00cac0654036b04af00dac0664036b0e0b00dac1f1c036b04e500dac1a2c036b083300dac12140c8d019983e5806660ce2019982f38125a032b047700cac345c032b045f00cac03ac032b004700cac121c032b023f00cac11ac032b061500cac1e94032b05e700cac2ad4032b049700cac19c4032b068b00cac02141b5d018b823b8062e08f2018b825e8062e0cae018b868b8062e08be018b80758062e090e018b811f8062e1282018b83838062e0482018b82068062e0eda018b85d48062e0aca018b83388062e1586018b83458062e0432018b822d8062e191a089a8041c0044010704890041c26d401070d170041c117c0107010f0041c03ac010700470041c049c0107011d0041c051c010700570041c121c010700070041c3884010702410041c08fc0107046f0041c182c0107046b0041c1854010700df0041c1e94010705e70041c0e4c0107008300c5c1164031705f500c5c24ac031708b500c5c217c0317018f00c5c06440317086900c5c1e7c03170da300c5c07d4031709b300c5c0dfc03170aab00c5c1e1c0317066700c5c24dc031703a300c5c0cdc0317023900c5c198c0317033900c5c2064133d008382378020e08d6008383d28020e0726008382438020e1a2e0083822f8020e01d6008383058020e028e0083830a8020e0bce0083806f8020e0022008382448020e136a0083811f8020e1282008380878020e00a2008380238020e024e0083802b8020e000e008387108020e04820083830b8020e0316008383068020e0106019580c98065609fe019584ff80656027e0195828a8065603f6019585fc8065612160195810f806560aae0195832d8065606ee0195851e806560c8a034c80c9c11bc0327046b00c9c1e940327048700c9c182c032700df00c9c09040327040d00c9c07bc032705f700c9c1e7c03270da300c9c328c1b89018b82448062e090e018b848c8062e09fe018b82fb83802010704870041c345c0107045f0041c03ac0107060b0041c051c0107046f0041c1854010705e70041c0e64010700df0041c11ac010700110041c015c010704890041c3884010702410041c08fc0107008300c5c0864031701a100c5c04bc03170a8d00c5c1b3c03170e1300b1c185c02c7049700b1c182402c70a3b00b1c122c1815008382438020e1a2e0083822f8020e01d6008383058020e028e008382378020e0c2a008382f38020e0c2e008382358020e0f4a008381c98020e01be008380088020e0912008384da8020e021e0083805d8020e008e008380938020e00ae008380038020e1c42008381208020e047e008382b28020e19f2008384ff8020e081a0083809f8020e0a2a008380fd8020e156a008380418058e1b46016380428058e08a60163808f8058e128a016381168058e043e08808041c185c010703490041c0d1c0107066f067540046028e0011802b80046000e0011812080046047e001180b0800460106001180088058e02ea016380bb804b202c3048700b0c345c02c30c6900b0c25ac02c30a9f00b0c12f402c309a500b0c11e402c3047700b0c11cc02c3046f00b0c11ac02c3061500b0c1e9402c307a100b0c0e6402c3039300b0c002c02c3004300b0c1ee402c3004b00b0c1e6c02c30dcf00b0c11a41071) (ReplayFast.packedGroup 3 0x76b00e1c19940387047900e1c0a140387027d00e1c01fc191d00e5871080396091200e5809380396034200e5867c8039603ea00e583498039609fe00e584da80396048200e5811f803961a2e00e58237803960c1600e583068039608d600e5830a803961a6a00e583d2803960f3600e581cc80396156a00e582348039601c600e5848580396043e00e580d6803960aae00e5832d803960ad600e584868039606ee00e5841c80396071e00e5808f80396092200e5800f8161201c704870071c038401c703990071c066401c7093b00e14038601c200e380718039601ca01eb8362824920387039900e1c121c038701c100e1c254c0387095500e1c18940387073300e1c269403870af5051e407061a2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4890072c26d401cb00830072c1a1401cb07db0072c345c01cb045f0072c02ec01cb00530072c014401cb004f0072c011c01cb01270072c047401cb01470072c015c01cb04870072c001c01cb0e210072c04b401cb02150072c13fc01cb09ff0072c246401cb013f0072c145401cb01fb0072c2fe401cb00e500e1c11cc0387047700e1c37f40387) (ReplayFast.packedGroup 0 0x72c004401cb))))
def a8 : List (Nat × Nat) := [(8,0x38a0f007203001760b105702a413c098048810407c030), (65,0x7141e00e406002ec1620ae0548260122080038810407c030), (112,0x7141fc0f003801bc09e02f), (113,0x2e8071425c0fe07c03c01c00c0038015008203e01b80c005e02d), (114,0xe283c01c80d406603001760b105702a4130091040010407c030), (176,0x1c507f03c01c00c005702b013c098040810407c030), (177,0xd6017007c033019008003881b80a004f026011406002d), (197,0x32e87141fc0f807803901c00d406603201800a0048823810007102080f806002f), (201,0x35798d038a0f007203801a80cc06403001760ae04f8260122080038810407c030), (202,0x6af31a07141e00e006603201800bb05702b013e09c04c0244100071037010407c030), (204,0xe283f81f00f007003000e006002a0104078037), (218,0x32e87141fc0f907803901c00d406603201800a0048823810007102080f806002f), (224,0x76b07f03e018006e02f0104078037)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc370110c15cc044305710110c185404430cfd0110c0304114901eb8437807ae08ea01eb8238807ae177601eb8236807ae047e01eb868b807ae0f4201eb8361807ae095201eb8255807ae117601eb81cc807ae150602a680eec002c0ae901458244805161c420145812080516195601448072c388401cb04890072c068c01cb02410072c295401cb082f0072c07cc01cb085d0072c07d401cb0be70072c345c01cb045f0072c03ac01cb004f0072c013401cb086f0072c11d401cb04710072c2eec01cb04870072c308c01cb09c90072c244401cb00e500eec085c03bb045900eec237403bb093100eec147c03bb05dd00eec08cc03bb021f00eec070c03bb046b00eec12a403bb07fd00eec12ac03bb0c2f00eec25e403bb08db00eec198c03bb04ad00eec1b6403bb001d00eec032414d901c383d28070e0e86079e8072c122401cb0e210072c090401cb0be70072c068c01cb09110072c272401cb0c230072c295401cb082f0072c07cc01cb085d0072c07d401cb0d170072c117c01cb01050072c013c01cb004d0072c21bc01cb04750072c11c401cb0bbb0072c103401cb07290072c279401cb051f0072c18b401cb054f0072c088c01cb0aab0072c11ac01cb04a90072c1ff401cb04ab0072c30bc01cb04ad0072c1b6401cb0e2b0072c007414e90057868b8015e08be005780758015e090e0057811f8015e1282005780088015e000e005787108015e04820057829f8015e080a005780928015e00ae00e582398039608ee00e5823c803960e0e00e580e18039601ca01dd80ba807760f6601dd843c805120387048900e1c068c0387000700e1c38840387024100e1c1164038705f500e1c217c03870a6300e1c13b4038703c900e1c0efc03870cbd00e1c22dc028b048900a2c068c028b0d1700a2c117c028b00eb00a2c012c028b048700a2c21bc028b047500a2c11c4028b046d00a2c34c4028b046b00a2c12a4028b0d4300a2c12b4028b097900a2c3514028b06c100a2c1b5c051900e5868b8039608be00e5807580396090e00e5811f80396128200e580038039600ae00e582398039608ee00e5823c803960e0e00e5824480396034600e58008803961c4200e5804a803960eda00e580418039609ca00e5833d803961a2204ea804ac1224012b09c9004ac14fc012b0125004ac068c012b0241004ac13fc012b083b004ac32bc012b082f004ac0efc012b0145004ac061c012b0cb5004ac2e44012b051f004ac31fc012b052d004ac10b4012b0c3d02a14020e090e008381208020e1a2e008382068020e0eda008382b28020e09ca008380fb8020e0c8e008386438121200af0011002bc14fc00af0125002bc101400af0489002bc068c00af0e21002bc090400af046f002bc11ac00af00570041c1ecc0107087906984015e1a2e0057822f8015e009a005780288015e047e005780088015e08de005783098015e0c16005780298015e10de0057823a8015e08e2005785dd8015e090e0057806f8015e1796005782448015e0346005787108015e0482005784e48015e00ae008380938020e0aca08c6802bc122400af09c9002bc121c00af060b002bc037c00af0011002bc11bc00af0613002bc11ac00af053f002bc049400af0405002bc068c00af0d17002bc117c00af00eb002bc014400af004b002bc001c00af0e21002bc1e8400af0d31002bc002c00af0809002bc082400af00570041c1a34010706370041c0fcc129d005782028015e0912005782438015e0482005780218015e09fe0057841d8015e195e0057865a82192008704e30021c1034008705f90021c190c008701fd0021c08c4008705af02ba4004609120011824380046000e001187108004604820011811f800461a2e0011802b800460022004385f38010e10c20043810d8010e0ede004380ba8010e02ee0043825e8010e153e0043822f8010e025a004380758010e1282004383c78010e0086008382398020e0e62008382728020e0f16008383388020e0c8e008380428020e090a00838669815c200870d170021c015c008700070021c3884008704890021c0904008700110021c2f9c008708610021c1dbc008704bd0021c2a7c0087045f0021c03ac008704870021c08fc008701770021c05d40087012d0021c25040087021b0021c11bc0087060b0021c010c010708ab0041c380401070da30041c19c401070b6f0041c328c01070adb06604010e08de004382358010e1c42004382448010e0482004380088010e17ce004384308010e000e0043802b8010e047e004380bb8010e02ea004383b78010e097a0043854f8010e025a004383c78010e1a2e0043822f8010e00a2004383058010e0986004383cd8010e08d2004383d28010e01d6004382438010e1282004380258010e09e2004385b18010e0306004383d08010e0efe0043827b8010e1a9e004381fc8010e1c02004380058010e10720043830a8010e080e0043862c83552002300570008c1224002304870008c001c00230e210008c345c002301470008c0044008700830021c31a40087096b0021c36a400870a9f0021c12f4008709a50021c2bd4008704790021c1894008707330021c1dbc008706270021c11dc008709190021c11cc0087046f0021c18340087046b0021c1854008703910021c28f4008703990021c014400850083802b8020e000e008381208020e047e0083804180256012a00e580ba8039602ee012c804ac020c012b0d17004ac117c012b010f004ac02ec012b0047004ac1224012b0011004ac049c012b011d004ac015c012b0487004ac001c012b0e21004ac0904012b09b5004ac0394012b0459004ac17d4012b092b004ac22d4012b019f004ac217c012b018f004ac0644012b09ff004ac2464012b0869004ac20d4012b013f004ac1a4c012b09b3004ac14bc012b0515004ac3214012b0787004ac14e4012b01fb004ac17c4012b0551004ac08e4012b01dd004ac2f6c012b0233004ac26ec012b0943004ac1f1c012b093b004ac15e4012b0291004ac025406e1) (ReplayFast.packedGroup 3 0x1d8206800761866001d83b6800760c8a001d866a80076097a001d82b28007608e6001d84e18007603ee001d8237800760c16001d83db80076092a001d835b800760ade001d8309800760af2001d800e80396076604e6802bc122400af01a3002bc345c00af045f002bc03ac00af004d002bc012c00af0011002bc121c00af0007002bc388400af086f002bc11d400af0241002bc08fc00af00570072c2f9c01cb0a550072c217401cb082f0072c0394028b076f00a2c05d4028b017700a2c1054028b041700a2c1ecc028b078f00a2c13b4028b051f00a2c0efc028b022500a2c051403d7050300f5c101c03d705d700f5c07f403d701eb0110c15d4044301dd0110c1d1c044304ad0110c13ac0443))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f50072c217c01cb0a630072c13b401cb08b70072c0efc01cb03c90072c32f401cb0d310072c11ac01cb04a90072c350c01cb04ad0072c351401cb02910072c1b5c0d81001d802b800760d0a001d8244800760346001d868b8007608be001d80878007600a2001d800880076090e001d8003800761c42001d812080076012a001d855d800761762) (ReplayFast.packedGroup 1 0x1cb053f0072c049401cb04890072c068c01cb04870072c001c01cb0e210072c21bc01cb04750072c11c401cb046d0072c090401cb0d170072c116401cb))))
def a9 : List (Nat × Nat) := [(8,0xe283c01c80c005d82b8152098048810407c030), (14,0xe283c01c80e106a03301800bb05882b8130091040010407c030), (33,0x2e011e07203841a80cf066032018a0bc05682a813a08c04001c409e03e018008003e00e), (43,0x38a0f007203841800bb0570260122080038810407c030), (65,0x32e87141fc0e406a03401980c8060028012208002080f806002f), (74,0x7141e00e407083501980c906002ec1620ae0540280130091), (114,0xe284781e00e106683001760b105702a0130091038010407c030), (225,0x5d0060027013005802080f8060008), (238,0x8f017809e03e017808003e01a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b8395804ee1b620bfa808cc345c0233045f008cc03ac02330487008cc08fc02330941008cc21bc02330475008cc11c402330bbb008cc380403c90001802b80006000e0001800e80006047e000181208000602ea000180bb80006025a000183c7800061a2e0001822f8000601d6000182438000612820001824480006175a0001841d8000600220001829f80006080a00018092800061c420001843c800060ede0001810d8000601760001802880006009200018072800060282000185b1800060232000180f98000606ee00018235800060c2600018417800060f4a000183cf8000612f200018000804ee0432013b81cd804ee06fe013b82b8804ee177a013b86cc804ee148e0b74802bc004400af053f002bc049400af001d002bc122400af0e21002bc200400af0057009dc04ec028b045900a2c17d4028b085f00a2c20ec028b01f300a2c298c028b014500c5c26d403170a0100c5c04fc0a29014583ed805160a7e0145809280516080a0145868b8051608be0145802580516008e014584378051608ea014582388051617760145824380516047e01458072805161ad60145808c80516157a0145849f8051608d6014580ee805160f4a01458496805160f3e014580e180516155a01458697805161bce014586e681cca02770057009dc1f6c02770011009dc14fc02770125009dc10140277001d009dc345c0277045f009dc02ec0277004b009dc012402770489009dc121c02770007009dc388402770241009dc04b4027704ff009dc06840277013b00a2c20ec028b0caf00a2c20bc028b00e500a2c32d4028b011900a2c11ac028b07a500a2c1e7c028b0de700a2c0e6c028b0dcb00a2c365c028b00e106e34015e00220057829f8015e024a005782448015e1c420057802b8051608b2014582fa8051610be0145841d8051603e601458531805160282014584da8051614020145809f814520283001100a0c14fc0283012500a0c10140283001d00a0c345c0283045f00a0c03ac028300bb00a0c01440283004d00a0c012c0283004700a0c21bc0283047500a0c11c402830bbb00a0c12240283048700a0c039402830d6b00a0c04640283046b00a0c184c028307a500a0c25b40283079f00a0c19740283065500a0c37ec0283079b00a0c11cc0283046900a0c182c028301e500a0c20e402830d6306b24015e003a005780088015e090e005787108015e04820057802b80506027601418206805060282014582fb805161b6a0db2809dc1224027709b5009dc049c0277053f009dc049402770487009dc0904027704ff009dc32c4027701a1009dc32bc027708c7009dc280402770ce1009dc20bc027703bf009dc04ec028b083100a2c171c028b018900a2c1454028b019700a2c0634028b05bd00a2c10ac028b054504d84050609120141809380506003a01418003805061c42014185d88050603260141823980506036a018a802bc004400af053f002bc049400af0405002bc007400af0d17002bc117c00af0489002bc121c00af0e21002bc090400af005700a0c0854028304ff00a0c06840283083b00a0c32bc0283082f00a0c32d4028301f300a0c03940283011900a0c020c02830db506d9404661ad2046e8072c345c01cb045f0072c21bc01cb04750072c11c401cb0bbb0072c11b401cb0d6d03614020e090e0083806f8020e1a2e0083822f8020e00a2008382618020e021e008380758020e009a008380258020e008e008380248020e10de0083823a8020e08e2008385dd8020e0912008382788020e047e008382358020e0c26008383d28020e0f42008386d08020e12da008383cf8020e0f360083832a8020e0016008386af8020e0736008386948020e08d2008382ba8020e1a320083841c8358200af0d17002bc117c00af00eb002bc121c00af023f002bc250400af001d002bc004400af0007002bc21bc00af0475002bc2ec400af0707002bc015c010704ad0041c182c010704eb0041c11ac010704730041c25e4010707a50041c1e8401070dd7017b4015e0482005782068015e078e005780f78015e1a2e0057822f8015e01d6005782438015e047e005784a08015e000e005785d88015e0e0e0057800e8015e16c6005780088015e0a7e005780928015e080a0057805d8015e00a2005784378015e08ea005782388015e1776005787108015e08da0057802b8020e0432008382b88020e0462008382828020e0412008382b78020e0016008385238020e0d86008386b7830aa00af0bb1002bc2d8c00af0241002bc103400af0d17002bc117c00af0489002bc121c00af04f1002bc08fc00af0565002bc020c00af01f7002bc11cc00af014100c1400761a2e001d822f8007600a2001d8008800760912001d824380076000e001d84378007608ea001d812080076047e001d802b800760d0a001d800e8039601ca011980ba8046602ee011983d98046618e6011983988046615760119856d8046618ae011982398046618aa011982378046608d60e4e8072c004401cb0e210072c122401cb01a30072c090401cb001d0072c295401cb082f0072c07cc01cb0be70072c015c01cb086f0072c11d401cb04710072c11b401cb0c230072c272401cb09110072c2d6c01cb00e5008cc1164023308dd008cc298c0233051f008cc22dc0233021f008cc070c0233046b008cc12a402330d43008cc13f4023304ad008cc35140d7d00e58244803961c4200e581208039617ce00e580d180396122200e584378039608ea00e5823880396184600e585ad80396139200e5842e8039603ea00e5852a80396105e00e58236803961a2e00e58206803960a0600e5839480396023200e5828f80396198600e5811180396155600e5823580396095200e586a18039609fa00e58256803961a8a06be800ec015c003b0685000ec1224003b01a3000ec345c003b045f000ec012c003b0011000ec3884003b0241000ec14fc003b0405000ec0494003b00e5000ec0074028b07b300a2c21e4028b073100a2c34c4028b047300a2c11bc08d5) (ReplayFast.packedGroup 3 0x8382398020e1b6e008386bf8020e1c16008382548020e1a0a04aa802bc121c00af00e5002bc002c00af00df002bc21bc00af0475002bc11c400af0b5b002bc345c00af045f002bc03ac00af0051002bc013c00af046b002bc184c00af0615002bc020c00af0da1002bc200c00af0727002bc102411490001800e800061a2e0001822f8000601760001800880006090e00018003800061c420001812080006047e0001829f80006080a000180928000600ae000183b780006175a000180ba8000602ee0001843c80006025a0001800080506023201418239805060e620141864f805060ce20141827d805061b96013b8338804ee090e013b8437804ee08ea013b8238804ee08da013b86d6804ee0e8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x487002bc001c00af0c23002bc2a3400af040d002bc20bc00af085d002bc244400af0215002bc07cc00af01f5002bc015c01070db506d94015e10de0057823a8015e08e2005785ad8015e01ca0057868b8015e08be005780758015e090e0057811f8015e1282005780288015e008e005780248015e17760057806f8015e00160057802b8020e08de) (ReplayFast.packedGroup 1 0xaf0489002bc388400af0241002bc000400af0a55002bc2f9c00af001d002bc004400af))))
def a10 : List (Nat × Nat) := [(0,0x1c507803901800bb05882b8130091040010407c030), (14,0x1c507803901c20c005d82b8130091040010407c030), (43,0xe283c01c80d406603001760ae04f0260122080038810407c030), (114,0x38a0f007003001760ae054027813008002080f806001e), (140,0x1abcc681c507003301900c005d82b815009c04c0244108080038810407c030), (157,0x1ac4cba1c507803801800bb04f827013009104001c40bc04101f00c005e004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2782758009e09520e448010c20ec004301a30010c27240043082f0010c13b4004303bf0010c0f240043091300ce400461a2e0011822f80046021e0011811f800460482001180008004602f6001183b38004608c2001182318004604520011824480046000e001184378004608ea001180088008616c6002180108009e0a26002782398009e01660027866f8009e1a9e0027830f8009e090e002783838009e1a2e0027822f8009e01d6002780288009e047e002786db8009e010a0027837c8009e08b60027864680c62004300110010c0904004300010010c10fc004304390010c1224004300070010c051c0043011d0010c02cc00430473009a4004609120011811f800460482001180008004602f60011841d80046087e0011821c80046000e001187108004603460011842680046001e00118239800460a260011808e804d2001f02290007c1d9c001f04870007c1c1c001f0d170007c117c001f00eb0007c1184001f04630007c0904001f023f0007c1f24001f09490007c1394001f0ac30007c191c001f048b0007c1214001f04010007c1d8c001f0ac50007c08dc0fd10001824480006090e00018003800061c42000184378000608ea000182388000604820001868b800060022000185dd800060002000f86348003e090a000f83238003e09ca000f800780086061a002183628008605aa002181428008618e2002184a98008612aa0021807080086090200218399800860ede00218313800861236002185468008610760021823980086105e002182378008603e60021823580086003a0021802880086005a00218017800861436002186e7800860b02002183d08008612320716800ec1cac003b0917000ec200c003b056f000ec136c003b002704924003e0002000f86348003e047a000f84378003e08ea000f82388003e0022000f85dd8003e0912000f82438003e000e000f87108003e0482000f868b8003e022e000f800780076024e001d800e8008612d60021854f8008611b200218169800860f460021825e8008608f200218399800860ede002183138008608ee0021839580086151a0021848c8008608e600218417800860636002180f2800860e2e002180f9800860d020021850d80086005e0580800ec049c003b01a3000ec1f74003b08b7000ec1594003b082f000ec061c14c5000f80008003e0226000f808b8003e18d2000f811e8003e0022000f82438003e000e000f868b8003e001e001d84b580076153e001d864b8007615d6001d846c800760582001d8169800760f46001d81408007606da001d80b0800760016001d825e800761b9e001d8223800760c4a001d839980076005a001d82b1800760c06001d848b800760ade001d824980076004e04da8007c044c001f023d0007c1224001f04870007c3884001f02410007c068c001f077b0007c2724001f05590007c003c003b09df000ec06e41151000f87108003e0912000f80d18003e047a000f82438003e0482000f83bd8003e1392000f828e8003e18d2000f82428003e0c8e000f823e8003e047e000f80958003e154e000f80d58003e035e000f84f98003e061e000f81498003e058e000f86288003e050e000f85d88003e00160c4c8000c0044000304890000c121c000300070000c3884000302410000c08fc00030d170000c117c000300470000c012c000300bb0000c0074000300010007c2f9c001f000f0010c1f6c004306850010c015c0043012d0010c2164004301770010c200400430c230010c020c0043093f0010c039400430021008cc002c02330abd008cc11cc02330575008cc15dc02330dfd008cc367c04f9005780078015e0d0a005783ed8015e0912005787108015e0482005780008015e17ce0057800e8015e1a2e0057822f8015e0176005780088015e090e005780038015e047e0057810a8015e10a2005780ba8015e1002005780418015e01ca0057855e8015e0042005782398015e1bfa005783328015e04fa005781268015e120202508010c345c0043045f0010c1224004304870010c13c40043023f0010c060c00430021002bc0fec02a5000f82448003e1c42000f81208003e0002000f852a8003e17ce000f800e8003e0022000f82438003e000e000f811f8003e00ae000f822c8003e10b2000f84168003e02ee000f80cf8003e0ad2000f867c8003e03e6000f82768003e1846000f80418003e03ea000f80c78003e03e2000f8007804661b6a0db28007c0394001f086f0007c11d4001f04710007c2d6c001f02170007c345c001f045f0007c03ac001f00510007c011c001f00490007c2eec001f04870007c037c001f000b0007c1adc001f000f008cc11cc02330d7f008cc36dc023304a9008cc021417b1000f868b8003e08be000f84378003e08ea000f82388003e1776000f82438003e09e2000f80f28003e0cea000f81ef8003a00af0489002bc388400af0241002bc000400af0be7002bc007400af0d17002bc117c00af00bb002bc004400af0487002bc08fc00af0057008cc020c0233076f008cc05d4023308ab008cc046402770473009dc1cc402770c9f009dc19c4027704fb009dc04ec1b95008382448020e1c42008381208020e00020083852a8020e17ce0083868b8020e08be008380268020e008e008384378020e08ea008382388020e0022008385dd8020e1846008385468020e136a0083848c8020e13fe008384178020e12220083809f8020e03e6008385ad8020e0a2a008380fd8020e125a008385b48020e19ce04ae802bc345c00af045f002bc03ac00af0487002bc08fc00af0941002bc122400af0e21002bc090400af0001002bc2f9c00af001d002bc004400af0007002bc039400af00570041c1dbc010701750041c1e3c010701410041c11cc010707310041c020c028b04e500a2c19ec028b0d110275405061ace01188041c086c0107010f0041c03ac010700bb0041c01440107086f0041c11d4010704710041c08fc01070d170041c36dc010707310041c3914010700850041c2f240951) (ReplayFast.packedGroup 3 0x4330017c1534005f017b0017c20ec005f00110017c26d4005f09ff0017c04fc005f05150017c3394005f00270017c08a4005f07670017c121c005f07070017c10fc005f04390017c051c005f01950017c101c005f002f002bc04bc00af0553002bc0fac19b1002f841d800be19d2002f80ce800be14b2002f808f800be079a002f865d800be194a04c88013c068c004f0ce90013c0674004f03d50489400461a2e0011822f80046000e0011800080046086a00118219800460a9a0011811f800460482001180bc8004602f6001183b38004608c20011823180046091200118243800461c42001184378004608ea00118238800460022002780108009e01ca002780a08009e08e6002784a48009e0a0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f84da800be13fe002f809f800be0a2a002f8672800be004e002f848c800be0452002f83b3800be090e002f8383800be087e002f821c800be005e005783868015e1302005781f38015e07d6005785478015e106a005782e880652005f0e210017c1224005f00010017c10d4005f04630017c1184005f023f0017c0904005f01790017c001c005f) (ReplayFast.packedGroup 1 0xbe1c42002f8244800be0002002f821a800be08c6002f8230800be047e002f8120800be02f2002f8003800be0866002f82a6800be02f6002f841d800be0022))))
def a11 : List (Nat × Nat) := [(0,0x7141e00e406002ec15c098048810407c030), (7,0x32e87141fc0e50708300152080038810407c030), (8,0x1c507803001760ae04f0260122080038810407c030), (14,0x1cf8aa81c509701b809e03e01800bc052004), (16,0x3c01dc0ea070835019e0cc064030015c0a80500260122084), (19,0x1dc0ea07083781a80cf066032018c0a9050026012208e), (23,0xc681c507803001760ae0548260122080038810407c030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8381208020e146a008385198020e0496008380b88317a00af0227002bc000400af0e21002bc090400af014b002bc015c0107015f0041c2984010709cb0041c2f3c010703bd0041c17d4010704ff0041c0f1c010703c10041c28b401070bfd03e84015e0002005784b88015e00220057859a8015e000e005787108015e04820057811f8015e1a2e0057802b8020e08b2008385c08020e02ee008380d28020e02320083804180336184200cd817a80336065a00cd813380336065e00cd81958033605ba00cd830480336066200cd81dc80336161e00cd806680396138600e582508039601d600e58082803960dba00e58272803960dc204be8041c00040107014b0041c3884010700570041c0694010708370041c07dc010704030041c26a4010704590041c004401070b350041c001c0107086f0041c11d4010701f90041c345c010700e50041c11cc010700830089c12b40227046b0089c1e94022707a10089c2c3c02270b7b0089c012c1b09008380fc8020e000e008380008020e00220083859a8020e00ae0083822c8020e0806008380a58020e1352008387108020e034a0083841b8020e03ee008380728020e08e60083823b8020e08f20083825e8020e0cae008385c08020e12e2008381138020e10de0083823a8020e08e2008382368020e047e0083868b8020e01be008380418044e008a011385878044e072a011384b48044e0d86011386078044e04a6011381368044e02ba011383b58044e0e9a0113860882b5a010700df0041c07e4010700070041c0004010700110041c2cd4010700570041c1164010704030041c052c010709a90041c3884010701a50041c20dc010701f70041c039401070b810041c08fc010702410041c05dc010701190041c0ff4010700510041c15bc010702090041c020c022701210089c0644022701290089c137c022707910089c05ac022703e105cf4020e01be008380a58020e034a0083841b8020e03ee008380288020e0b1e008381028020e0ade008380758020e08e6008380088020e17020083822c8020e042e008381fe8020e0806008382788020e0482008382908020e1082008381eb8020e07b2008380418044a023301ed008cc06e409bd0083806f8020e00a2008382b78020e0412008382c78020e040a008382788020e086e008381178020e0a1a008382878020e07c2008380aa8020e088200838041804660752091c8089c08240227023f0089c2504022704730089c0ff4022709710089c21bc022704750089c26c4022705010089c08ac0227053d0089c06cc022705c10089c287c022703e10089c143c0227022d0089c1cdc02270a6b0089c1a0c0ed100e581fe80396040e00e5827880396047e00e5868b8039608de00e583058039608d600e585868039601be00e583d2803960f4200e583cf80396072600e58587803961af200e586ba8039606fe00e5802380396009600e580288039601d600e580588039602ba00e5849b803960eea00e58261803960b1e00e582b780396062600e5800f835ca00af0001002bc004400af014b002bc388400af0241002bc28cc00af03fd002bc25c400af0207002bc2cd400af0403002bc001c00af023f002bc345c00af002f002bc05d400af011b002bc069c00af0599002bc148400af01f7002bc0f3c00af01f5002bc134400af0835002bc2e2c00af04b7002bc0f2c00af0855002bc31ec00af03f3002bc080c00af092f002bc18a400af022d002bc071c00af04b5002bc26c400af00b3002bc011400af00eb002bc015c01cb0b470072c13a401cb079502634015e01d60057859a8015e09e2005784378015e08ea0057811f8015e00ae00e5823980396010600e584a080396095a00e583ca80396161a00e58263803960d2203008059c0e4401670a1904b44020e01be008381178020e047e008380288020e01d6008380878020e0b1e008382b78020e1282008382b98020e0412008383b48020e0d3e008382728020e0d060083811c8020e0c8e008381d58020e0b2a0484802bc345c00af046f002bc182c00af046b002bc2c3400af00df002bc1e9400af07a1002bc292400af0b0f002bc35e400af00cd002bc033c00af00b101a8400be166a002f8278800be0482002f811f800be1a2e002f8206800be1762002f8271800be081e002f8208800be0436002f820a800be082e002f852d800be117a002f8295800be0a3e002f80f6800be0432002f8568800be147e002f83b6800be08e6002f8237800be0c16002f8235800be0f4a002f83d0800be161e002f8583800be00160ad28008c09040023023f0008c090c16bd00018003800061c420001812080006047e00018244800060002001183b38004602f20011825e800460cae00118008800be153e002f84f5800be1536002f80d1800be13920aa68008c0004002307670008c12f4002306570008c09040023043b0008c10f4002304610008c118c002302290008c121c002300070008c345c0023045f0008c043c002300110017c1f6c005f06850017c1b14005f09530017c04b4005f06490017c2db4005f0cd50017c270c005f07b70017c1254005f05790017c1c4c005f02390017c120c005f040904d3400461a2e0011822f80046021e001180038004600020011821a800460866001182a680046047e001181208004602f2001180bd800460ece001182308004608c60011811480046091200118243800461c42001184378004608ea00118238800460e0e00118008800be1232002f80178015e1776005780108015e1316005782398015e0a0e0057866f81762005f00010017c0044005f0e210017c08fc005f02410017c05e4005f04890017c26d4005f017b0017c20ec005f09ff0017c04fc005f05150017c3394005f09190017c345c005f045f0017c043c005f00070017c10d4005f04330017c1534005f04610017c118c005f04870017c21bc005f04750017c009c005f002f002bc11cc00af07c9002bc252400af0cdf002bc19c400af068b002bc172c00af0085002bc36bc0c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d30089c243c022704d70089c16ec022704730089c115c022703f50089c1e94022707a10089c002c02270b7b06c240396002200e5859a803961a2e00e5802280396021e00e580758039600a600e5802880396009a00e5811f80396176200e585b0803960e4200e5806680396184200e585a3803960fee00e585458039605ea00e5815480396147e00e583c680396059a00e5854180396098e00e582398039609ca00e5833f803960fe600e5806380396179600e5832380396104600e580a480396065a00e580ae821da019b0bb10066c2d84019b00110066c0904019b00830066c1034019b040f0066c1044019b04150066c105c019b0a5f0066c14ac019b051f0066c30fc019b0219061b4020e0022) (ReplayFast.packedGroup 2 0x89c0004022700110089c3884022700070089c015c0227086f0089c11d4022704710089c2eec022700e50089c2e040227023f0089c0904022701770089c0694022701190089c16e4022705f50089c2cd402270d170089c01140227004b0089c089c022701490089c05c4022701690089c05b40227))))
def a12 : List (Nat × Nat) := [(0,0x38a0f006002ec15c098048810407c030), (8,0x38a0e10678304122041), (23,0xe283f81e00e407083381980c806082ec15c0a90500278130084040010407c030), (43,0x38a0f007203841760ae0548260122080038810407c030), (65,0xd5e1c50b803c01c20c105702a014009e0488214100071037013c082030), (89,0x3e01a00c105d82c0140098048821c082039), (102,0x7142e00fe07803901c20cc064030415c0a80500278122080038813c082030), (114,0xe283f81e00e407083301900c105d82b81500a004f024410007102080f8070030), (137,0x38a0f007203841900bb05882b813c09804882000e204f02080f806002f), (140,0x1fa0f807083501a00cd0640304140098)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d809080476023a01298094804be0f42012f8235804be0ce60d7a8094c11dc025304790094c12f4025306570094c2cd4025300b10094c2c7402530b1b0094c226c025303b90094c2304025307710341404860b1e0121820180486047e012181208048602ea012185c58048610de0121823a804861a2e012180ae8048602d6012184ea80486044a01218090804a60f4201298235804a60ce604ae8090c08fc024309410090c15dc02430b5d0090c12bc024306130090c18540243086d072140306023e00c180008030600ae00c184378030608ea00c1823880306177600c1800880306166a00c1868b80306008a00c180728030609fe00c1811f80306048200c180ba80306022600c1823980306034e00c1822c8030601d600c1802880306009600c1802380306009200c18003803061c4200c18236803060182012180f68048611460121811280486188e01218090804a603ee01298005804a60a4601298394804a60d82012983fd804a603ea01298293804a6044607c48090c08fc024309410090c1e540243058f0090c0814024301210094c13dc025303df0094c0574025303f700a840486047e012184a0804860f2a012182c7804860242012983d0804a608d601298339812ba024304770090c11e4024301290090c22fc024309910090c12bc0243025d0090c11ac1b0900c180728030609fe00c1811f80306048200c180ba803060b7600c1808f80306000200c1802b8030610de00c1823a8030608e200c185dd80306002200c1859a803061a2e00c1802280306022600c1823980306000e00c1807580306128200c183ca80306034e00c1822c8030600a200c1802680306009600c1802380306009200c187108030608da00c180fc803060b7200c18090803060fa600c18060804be08ae012f80b5804be025e013580fb804d6001601358291804d60e5201358360804d60ff6013580fa804d60a4e0135811181f12024300010090c21bc024304750090c11c402430bbb0090c2cd402430d170090c0114024304ff0090c08fc024302410090c05d4024301130090c11cc024300070090c03ac024309410090c1e54024304590090c0144024304030090c38840243084f0090c07dc0243058f0090c15bc024302050090c082402430121009ac0f84026b012f009ac0fa4026b04f7009ac0574026b0151009ac268410e1012f859a804be1a2e012f8437804be08ea012f8238804be1776012f8022804be01d6012f811f804be1282012f83ca804be00a2012f82c7804be025e013583d0804d608d601358339812ba025f04770097c11e4025f0b350097c345c025f086f0097c11d4025f04710097c2eec025f00450097c043c025f00eb0097c0144025f004b0097c011c025f01290097c22fc025f09910097c0c64025f03150097c0c5c025f0d410097c02c4025f0b8902bd404a608e20129811f804a6095201298309804a60f4a012986c2804a6095e0129871382c6a024307e50090c17fc024302310090c08bc0243044b0090c1684024303a9048e4047e0002011f802b8047e10de011f823a8047e08e2011f85dd8047e0022011f859a8047e1a2e011f80228047e01ca011f827f8047e047e011f81208047e02ea011f80898047e08e6011f80038047e01d6011f84a08047e0f2a011f80d38047e00a2011f80268047e0096011f80238047e0806011f82788047e1c42011f80fc8047e0292011f80b88047e02d2011f80b68047e0fa6011f808f804861146012185c5804860182012181f28048615f6012185d28048603be012180d481d2a023f0241008fc1f4c023f01a7008fc08fc023f0175008fc13fc023f0b35008fc100c023f04f1008fc11c4023f01f9008fc16e4023f00c1008fc2754023f0225008fc0474023f01f7008fc2cbc023f0a4d008fc1074023f0c89008fc2e94023f03e30529404760b1e011d808e8047e0f42011f82358047e0ce60d7a808ec08fc023b0941008ec15dc023b0b5d008ec35ec023b0613008ec1854023b086d07214030608ee00c1823c80306047e00c181208030602ea00c1827f8030608e200c182dd8030608ae00c1808e80306001600c183d08030608d600c1825480306095600c1855780306095e00c185218030601820a6c808ec08fc023b0241008ec05d4023b058f008ec0474023f07a1008fc11ac023f067306bd4047608ee011d823c80476047e011d84a0804760482011d80ba8047608b2011d810a804760eea011d808e8047e117e011f84c88047e05b6011f843681992023b0471008ec12a4023b0613008ec1814023b0d7d03d24044e03ca011380ae8044e07ee04d68072c000401cb00110072c2cd401cb0d170072c21bc01cb04750072c11c401cb00570072c2eec01cb00450072c043c01cb00fb0072c03ac01cb00070072c388401cb02410072c08fc01cb00e50089c17d402270b810089c05dc022701a50089c046402270113008ec3084023b061b008ec0bd4023b02a9008ec0914023b02c9008ec0cb4023b032f008ec1824023b0331008ec0b34023b048f008ec031c023b04a1008ec0374023b0bb5008ec1c84023b067f05f84044e1c42011380008044e000e0113802b8044e10de0113823a8044e08e2011385dd8044e01ca011380088044e17020113811f8044e0482011380bb8044e034a0113808c8044e042e0113859a8044e1a2e011380228044e021e0113807d8044e01d6011384a08044e0f2a0113808980476095a011d83058047612de011d83098047608e6011d806380476130e011d85da8047605f6011d840d8199202270e210089c0004022700070089c015c0227086f0089c11d4022704710089c2eec022700e50089c004402270b810089c08fc022702410089c05dc022701a50089c0464022705f50089c2cd402270d170089c01140227004b0089c089c02270113008ec23ac023b08dd008ec133c023b04df008ec0484023b0123008ec05ac023b016f008ec20d4023b04d7008ec082c023b0473008ec0fd4023b07a5008ec1e84023b000b008ec2dec1b09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc1823a8030608e200c1802b80306177600c1802280306021e00c1807d8030601d600c1800380306128200c183ca80306022600c182398030608ee00c1823c803060182011f82568047e0c26011f84c88047e0cca011f81818047e05fe011f840d8047e018e0bb4808ec345c023b0855008ec27dc116500c180008030600ae00c184378030608ea00c1823880306177600c1800880306166a00c1868b80306008a00c180728030609fe00c1811f80306048200c180ba80306022600c1823980306000e00c1807580306128200c183ca80306034e00c180828030601f600c1802880306009600c18201803061c4200c1808f803060182011d85c580476145e011d80fb8047614a2011d82c7804760ade) (ReplayFast.packedGroup 2 0x23f04c3008fc11bc023f0bd3008fc11ac023f0613008fc0f7c023f015d008fc0fdc023f07a1008fc1e6c023f00c7008fc3644023f0469008fc0924023f0839027940306000200c1807280306047e00c181208030602ea00c1808e8030608b200c1827f80306042a00c1800880306166a00c1868b8030610de))))
def a13 : List (Nat × Nat) := [(96,0x7141e00e407082ec15c09e04c0244100071027810407c030), (114,0x7141e00e407083201760ae04f0260122080038810407c030), (137,0x31a07142820d406082ec15c0a804f02100e204f02080f8070030), (142,0xf907803841a80c90608244082030), (143,0x18d038a12e07c035019c0c105d82b815009e04882100e206e034813808203e01c00c005e004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1298094804be081a012f8546804be16ee012f85ca804be025e013586c1804d609e601358622804d6107201358447804d6014e077e8097c100c025f01230097c276c025f0b130097c2ac40335012982fa804a609a6012985b1804a60efe08388090c052c005f0be704304007e0002001f80038007e1c42001f84378007e08ea001f82388007e0482001f811f8007e1a2e001f80088007e166a001f800f800be0452002f83b3800be02f2002f825e800be08fe002f80178048617760121802280486009a012180288048600a60121802b80486146201218239804860c16012184628048608e601218237804860c2601218235804860c16012184378048608ea012182388048617760121811f804860482012180bc8048602f6012182308048608c6012182018048609e2012185e58048609ee012181ef8048602ba012181fb804861b16012186c88048603fe0121858980486165a01218597804860012012180028048612960121854c8048614e604da802bc345c00af0be3002bc304c10a9002f8120800be087e002f821c800be0866002f8201800be0296002f81fe800be0e76002f82ed800be0e1a002f8420800be07be002f80ae800be1b16002f856b800be199e002f809b800be03da002f82098299a003f0001000fc0044003f0b35000fc089c003f0007000fc0904003f0057000fc1f6c003f0685000fc007c005f02010017c2ffc005f0a610017c272c005f0c490017c047c005f0bcf0017c11cc005f01ef0017c17d4005f04ff0017c189c005f03c50017c0f04005f0c6d0017c1cd4005f060b0017c2ebc005f0abb0017c12f4005f06490017c1cac005f00510017c043c005f0cd50017c270c005f058f0017c15bc005f05790017c15ec005f04950017c0ecc005f03ab02734007e00ae001f83428007e0fb6001f80008007e0022001f859a8007e000e001f82788007e0482001f811f8007e1a2e001f800f800be1842002f81b1800be0c22002f813c800be060a002f815c800be16f2002f8250800be0652002f84a9800be0726002f8587800be1786002f823b800be178e002f80ba800be023a002f8245800be021e002f8336800be1a96002f82bd800be0472002f811b800be01ea0b86800fc015c003f0685000fc1f6c003f0001000fc0044003f0b35000fc001c003f086f000fc11d4003f0471000fc0904003f023f000fc345c003f011f000fc007c005f0bbb0017c0114005f010f0017c00bc024304ff0090c05d40243011d0090c02cc024304730090c246c024300c10090c1204024308a30090c1b14024308990090c089402430d4b0090c15ec024300f30090c03c40243095d0090c040c1229002f8000800be0022002f859a800be1a2e002f8437800be08ea002f8238800be003e002f85dd800be008a002f802b800be0d0a002f8003800be09e2002f8710800be0482002f811f800be005e012180bb80486082a0121820d8048618e6012183988048615b60121855d8048618ae012182398048619aa012185698182a005f00010017c0044005f0b350017c345c005f086f0017c11d4005f04710017c007c005f0bbb0017c0114005f010f0017c001c005f00570017c047c005f0e210017c00bc024305f50090c0694024300b30090c2e04024301190090c030408e500b38028802ce08de00b38305802ce131600b38235802ce07be00b380ae802ce07ee00b383d0802ce00160d908017c1a14005f086f0017c11d4005f02410017c2b6c005f076d0017c1034005f04730017c28cc005f0c6d0017c0524005f01690017c315c02c9001f80038007e0002001f80088007e00ae001f808f8007e166a001f82018007e09e2001f87108007e0482001f811f8007e1a2e001f84b88007e0296001f81fe8007e1466001f800f800be08b2002f80ba800be0236002f80d3800be0b32002f808e800be1002002f8290800be03ee002f8268800be14b2002f85c5800be096e002f8059800be0796002f81f9800be008a002f82a3800be021e002f80c2800be0182002f8239800be08de002f8305800be15a6002f8235800be0f42002f825d800be0162002f824282552003f0001000fc0044003f0e21000fc0904003f014b000fc28cc003f0007000fc015c003f011f000fc2cd4003f0403000fc08fc003f01f9000fc00bc003f0b81000fc26a4003f0177000fc0694003f0837000fc0464003f01f7000fc007c024303950090c0e4c0505001f868b8007e003e0044808fc1a14023f0b3b008fc0384023f047303054007e021e001f80608007e08e6001f800f8182a018306850060c1f6c018304770060c1dac0183074d0060c246c018304790060c1204018306490060c1b14018306bd0060c270c0183063d0060c12540e25001f80288007e0ade001f82c78007e0986001f80258007e008e001f81fe8007e040e001f82788007e047e001f868b8007e08de001f82358007e161a001f83d28007e0f42001f83cf8007e003e00c186bc803060eea00c186ba803061ae600c180588030602ba031c802bc000400af0011002bc2cd400af0227002bc001c00af0e21002bc21bc00af0475002bc11c400af0241002bc08fc00af0d17002bc015c01830bbb0060c0114018300eb0060c03ec0183010f0060c0304023f0bff008fc2984023f09cb008fc2504023f0bcf008fc1e54023f05f5008fc13fc023f0627008fc0394023f0be3008fc2154023f0c61055340396047e00e584a080396187600e5861f80396130e00e584c880396018e00e5830480396064a00e5824b80396176a081c8060c0004018300110060c2cd401830d170060c21bc018304750060c11c4018300570060c2eec018300450060c043c018300eb0060c0144018300070060c09040183023f0060c07e4018300e50060c13fc018304590060c05d40183011d0060c0304023f0b47008fc1f5c023f04e9008fc0174023f0795008fc3334023f04c7008fc047c024304730090c11dc024304a10090c1394024306470090c12140243048b0090c031c024308170090c19fc052d) (ReplayFast.packedGroup 3 0x5f85dd8017e17fe005f82788017e1a2e005f82398017e08de005f83058017e08d6005f83d28017e0f42005f80978017e008a005f80948017e01ba005f83848017e090a005f819c8017e111e005f802f804d600c601358323804d60da201358279835e2025f03990097c2ddc025f06150097c052417cd0129811f804a6048201298121804a617fe01298239804a608de01298235804a60f4201298090804a60c2601298305804a6184201298304804a608f201298437804a608ea01298238804a6177601298278804a61a2e01298025804a6009a01298028804a600a601298261804a60efa012985e5804a60f360129827b804a607be012980ae804a607ee01298234804a61b22012980fb804a6000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13f807d804fe021e013f8390804fe026a013f860c804fe0916013f809d804fe014e013f831f804fe052a013f806382c2a027707b5040b404de0ce20137868b804de0f6a0bee809ac11ec026b0671009ac08fc026b0b63009ac1be40c31005f811f8017e0482005f81218017e1842005f83048017e08f2005f84378017e08ea005f82388017e0242) (ReplayFast.packedGroup 1 0x4fe1842013f8247804fe08f6013f8272804fe0c8e013f8242804fe0ce2013f8304804fe08f2013f85ff804fe047e013f805d804fe01d6))))
def a14 : List (Nat × Nat) := [(15,0x7141e00e105d82b8130091040010407c030), (23,0x72035019e0c505802a4140091), (43,0x7c83c01ca0e10628304082030), (47,0x197038a0fe07203801a80cf06403041760ae0500260122080038810407c030), (89,0x31a07142820d406082ec15c0a804f02100dc04f02080f8070030), (96,0x32e87142fc0fe07e03c01c808003801b809e03e), (114,0x35787142fc1780b803f81f00e406a03301900a804001c40dc04f02080f8070030), (143,0xe283f81e00ce05701c00de04f), (144,0x72035019e0c506082a4140091), (148,0x197038a14107f03901c00d406783201820bb0570280130091037010407c030), (151,0x5f806783141820a0048813808203d), (154,0xd5e6890e285041fc0e0066032013c08003881b8060020), (155,0x358997438a160070035010007f03c81b80c805e02080f8078030), (157,0x1ac4cba1c50bf05801c00d404001fc0f206e032017807c020), (159,0xcba1c50a083f81e00e006a033c1900a804001c40dc04e01f00e0060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb0014c308400530bff0014c13c4005304850014c191c005304e50014c00a4019f04730067c11dc019f091b0067c1994019f08830067c11e4019f04810067c1634019f04510067c226c019f008f031a400a6009e00298237800a60c1600298235800a60c260029830a800a601b6002983d2800a60f42002981c0800a614ea002986bc800a600520586805cc08fc017300b90067c0374019f00d70067c0344019f060b0067c247c08e500b98176802e6069200b9860f802e6019e0694804cc09040133009f004cc21bc01330475004cc11c401330121004cc2eec0133023f004cc090c01330bff004cc07e401330d17004cc026401730045005cc0e2c0173038d005cc0e640173012f005cc11bc017304ad005cc11cc01730477005cc11e4017304bd005cc195c01730605005cc2d6c017304ab005cc308c017307a5005cc1e8401730169005cc042c01730141005cc029c01730111005cc122c017302e5005cc312c01730647005cc1f5c01730087005cc13cc01730999005cc02e41b25011182378044608e6011184378044608ea0111811f804461a2e011180638044601160111858f804461c2e0111839c804460afa011181d180446110601118390804460222081680a0c345c0283089b00a0c0b9c028300c700a0c022c0283073902634042e097a010b84468042e094a010b81708042e05da010b81758042e13860b16804fc05241221009981208026602420099811f802660486009985ff8026610de0099823a8026608e2009982368026603f20099804c8027e0732009f81cd8027e025e009f82568027e013e010b83d08042e0d82010b8506812aa013f046f004fc11cc013f023f004fc03ac013f0721004fc043c013f0241004fc090c013f0c21004fc2ffc013f086f004fc11d4013f0d17004fc0284013f0647004fc1214013f048b004fc1304013f09c3004fc0434013f0671004fc1994013f0b1706dc40266047e00998075802660e420099805d8026610de0099823a8026608e2009985dd802661842009985ff802661a2e0099800b8026608ee00998074802660f4200998254802660216009980a0802660132009f837c8027e0f6a009f824b8027e17de02b2804cc03ec013300eb004cc027c0133009900a2c2574028b04f900a2c225c028b00c700a2c1e14028b0b0b00a2c18fc11050141815780506057e014180638131a021702b70085c0b14021700c70263403a608ee00e9811f803a601d600e98390803a6017600e9868b803a6014200e98323803a6090a00e98245803a601d2010b80538042e0df2010b809b8125a01d3010f0074c130401d309c30074c345c01d300a10074c11dc01d304790074c08fc01d300eb0074c1c8401d304030074c13c401d306710074c1d3401d306650074c1b5401d304c70074c352c01d3057b0074c33ac01d300c70074c02fc01d302390074c08dc01d302cb0074c2e3c0e0100a1823b8028608f200a1825e80286047e00a1827280286094a00a183a6802860cca00a1836881be2002f0051000bc21bc002f0475000bc11c4002f0bbb000bc2ffc002f04f1000bc11cc002f046f000bc182c002f0bd3000bc11ac002f0613000bc13dc002f03df000bc0574002f03f7000bc1e94002f07a1000bc005c1b21006f822c801be047e006f8120801be0486006f868b801be156e006f85f182a72002f0051000bc130c002f0473000bc11bc002f046b000bc1e6c002f0469000bc043c002f0d17000bc01bc002f009b000bc029c002d009b868b8026e1a96009b82bd8026e0472009b811b82e1a002f00eb000bc011c002f023f000bc02bc002f00ab000bc005c01370781004dc2ad4013704a5004dc1934013704f9004dc185c01370c95004dc031c098d006f8002801be009a006f8025801be047e006f868b801be01d2006f80378026e0efe009b837c8026e1072009b81a78026e09e6009b833e8026e018e009b81bd8160a00df04850037c191c00df00bb0037c011c00df023f0037c345c00df009b0037c028400df00170037c1e0400df0ab50037c195c00df06d10037c226c00df006f030b403a60f4600e981a4803a60fae04f2802fc21bc00bf0475002fc11c400bf0241002fc388400bf0001002fc048400bf0bbb002fc08fc00bf0243002fc308400bf001f002fc001c00bf0d17002fc182400bf0479002fc017c01d3048f0074c11ec01d304e50074c19ec01d306710074c191c01d304850074c03a4021700dd0085c19a402170b610085c12b4021702550085c30640217012f0085c122c021700450085c022c021700fb0406403a6000e00e98000803a6047e00e98120803a6048600e98610803a61c4200e9800f803a600be00e98247803a608f600e98272803a60c8e00e98242803a60ce200e9833d803a610de00e9823a803a608e200e98090803a6177600e985ff803a608da00e980fc803a61a2e00e9809f803a6008a00e983a4803a6070a00e981c4803a6071a00e981cc803a6073a00e98097803a6090600e98256803a6028200e9810b803a60bea00e9860c803a6033e00e98245803a6028a00e98053803a601d2010b80a88042e02a6010b80638042e021601558031805560e4201558279805560e72015584338212a021700c70085c08fc0217010d0085c042c02ab011100aac343c02ab008b02be4054e05160153850681812021b00a70086c100c021b04f10086c15e4021b057b0086c2384021b02390086c08dc021b00f10086c12bc021b0b8f0380403a6047e00e98086803a601d20153805c8054e0e42013a80a8c11c402a3056f00a8c082402a306cb00a8c181402a3024f00a8c364c02a3015d0590405160d820145850680a620283023f00a0c09040283024300a0c30840283048f00a0c11ec028304e500a0c191c0283048500a0c19c40283060900a0c11e402830bff00a0c345c028304e300a0c103402830b6300a0c2b1c02830ba900a0c186402830be700a0c0f1c0283072500a0c05240283016d00a0c20cc0283081700a0c0b640283048b00a0c0f7c0fd5) (ReplayFast.packedGroup 3 0x5f80978017e18de005f80228017e0252005f86bc8017e0d12005f8031813ca005302410014c3884005300010014c04840053023f0014c090c0053001f0014c001c0053086f0014c11d40053005f0014c13fc005304590014c06840053006f0014c027c005300990014c08cc005309e70014c0894005300290067c0e64019f012f0067c12b4019f0a090067c0374019f04e90173400a610de0029823a800a608e2002985dd800a61842002985ff800a6047e0029868b800a6008a00298026800a6009e00298087800a60172002980148033e01ba00cf806b8033e01a200cf83158033e095a00cf83058033e138600cf83098033e0c2a00cf82398033e120200cf83328033e0d7600cf8445813920053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f84378017e08ea005f82388017e0482005f87108017e0002005f80908017e1776005f811f8017e0486005f86108017e17fe005f800f8017e000e005f82788017e1a2e005f81998017e04d6005f817c8017e0c12005f81568017e0676005f81a08017e091e005f823c8017e1386005f80538017e08e6005f825e8017e092a005f82378017e08d6) (ReplayFast.packedGroup 0 0x17e0052005f83428017e08f6))))
def a15 : List (Nat × Nat) := [(11,0x197038a14107f03e01c00d406603041760ae054026012208404001c40dc04e02080f8078030), (20,0x38a0f0072035019e0bb0570260122080038810407c030), (47,0x38a0f0072035019e0c805d82b8130091040010407c030), (55,0x7141fc0f907803901a80cf0648304082030), (77,0x19702fc0c104202000fe06e02f010407c03c01d00e006c030), (79,0x1c80d4068033c18a0c10568280122084), (80,0x381197438a14107002000e206e02400c004001f), (92,0xe284b01fc0e407003501980c105702b013c08003881bc0c005e02080f0070030), (116,0x197438a14107f03e01c80e006a03301820bb0540210100071037012008203e01e00e006001f), (134,0xeac70331b17e438a17e072030417608404001fc0f206e032018407c01f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb868b8036e01b6010380788040e008a010385878040e0722010385dd8040e0f4a010383618040e08d6010382378040e095a010382578040e08e6010380058040e02ba0d8e8078c021401e304f10078c08fc01e30d170078c02ec01e300eb0078c043c01e300d70078c163401e309290078c15cc01e304730078c087c01e3022d0078c382c01e30a850078c139401e30a970078c122c0c8d00db800f8036e000200db82018036e000e00db87108036e10de00db823a8036e08e200db868b8036e01b600f18022803c6161e00f181c8803c6072a00f185dd803c604c200f1813f803c602ba00f185f182b5a01b70671006dc11ec01b708d9006dc13c401b7023f006dc012c01b700eb006dc043c01b700ab006dc15e401b700d7006dc11cc01b7048f006dc337401b703ad034d4035e08de00d780688035e08d607a08064c03ac019300510064c19c40193047b0064c08fc01930db70064c123c01930cdd0064c0b5c019300c9034d4034608de00d183058034608d600d18005803461af207a48055c1214015707a30055c0a04015702c10055c191c015704a506e7402a6000e00a98000802a6003e00a98002802a6005200a982fa802a6044a00a98054802ae02be0bf48054c02a4015700a50055c028c0157009d0055c025c015707a10055c12140157046b0055c191c0157046f0055c257408e500a9859a802a610de00a9823a802a608e200a98236802a61a2e00a9846c802a6011e00a981c9802a6161e00a98028802a601d600a98036802a612e200a98059802a608e600a986db802a616f602a08047c1b0c011f00b10140401b6047e006d8028801b601d6006d8087801b61282006d802f801b60c8a006d8056801b60162006d8054801b61386006d83c0801b60556006d814e801b612ee04a4802fc090400bf023f002fc0ce400bf02ed002fc1e8c00bf030b002fc0b0400bf0aeb002fc016c00bf0a1106c4400a6166a00298710800a610de0029823a800a608e200298120800a6047e0029868b800a6176200298206800a60a12002985b0800a6077a00298167800a6146a002982b2800a614ae002980a4800a60e7e002985dd800a608920029802e800a6010200298022800a616ca0029847a800a60df202de8002c007c000b00010002c001c000b04f10002c3884000b02410002c08fc000b0d170002c090c000b0bff0002c3084000b00050014c1dbc005301750014c05dc005304150014c106c00530b630014c00a400bf0685002fc31cc00bf026b002fc0be400bf02ad002fc1cc400bf0adb002fc13cc00bf0393002fc11cc00bf046f002fc2b4c00bf012f0022400a6000e0029811f800a6048200298002800a602ee002980ba800a6000200298121800a617fe0029800f800a60ede002985b1800a6175a0029810d800a6184200298710800a61a2e002980148017e073a005f80978017e08de005f82398017e0e62005f82478017e158e005f82728017e0ce2005f830c8017e0c8e005f80438017e15120ac08014c001c0053078f0014c00040053023f0014c0904005302430014c3084005301750014c1824005301770014c2ffc0053001f0014c1dbc00530b630014c2eb4005304f10014c38840053086f0014c11d4005304710014c345c005300090014c00a400bf005f0036c2eec00db0a5f0036c011400db00eb0036c03ec00db010f0036c04d400db06f90036c1c8400db048f0036c0c8400db04970036c2a440135005f811f8017e0482005f80bb8017e02ea005f85d68017e0486005f86108017e1a2e005f80158017e161e005f83d7836320057014b0015c18240057083b0015c345c005700bb0015c043c00570c2d0015c1be4005705790015c3284005702650015c125c0057021905f5400a604820029820d800a6082a0029811f800a602ee002980ba800a60ede00298278800a61a2e00298338800a6194600298134800a605ee00298155800a60e620029856d800a609e600298587800a608e60ad28004c08fc00130d170004c2dbc0013026f0004c0c94001306f904934001600020005811f800160482000581218001617fe0005800f80016000e000587108001610de0005823a8001608e20005868b800160242000585dd800160052000583ed8001600be0005827f8001608b2000580d08001600de0005804f80016000a000981c580026071a000981cc80026025e000981788002605d20009814f8002604a2000981718002605de0009823780026014e000980458002608e60009858f800261336000980478002601e6095c8002c0904000b0e210002c0004000b005f0002c13fc000b01a10002c027c000b00070002c01bc000b04590002c00a4000b06850002c21bc000b04750002c11c4000b01210002c2eec000b023f0002c090c000b0c210002c2ffc000b001f0002c13c4000b0d170002c0114000b00bb0002c043c000b00ab0002c08cc000b09e70002c0894000b00af0002c18ac000b09c30002c1254000b00cf0002c1c7c000b00050004c11cc001304770004c1dac0013091b0004c1994001304790004c120400130bdf0004c12f4001308990004c01b4001306890004c162c0013008b012c40016009a0005868b8001608de000583058001608d600058309800160c2a000583d2800160f4200058480800161af2000583d380016001200058002800ae005606f48067c0c1c019f03450067c13a40d3900af868b802be05e200af816a802be069600af848080da201570d170055c01140157010f0055c0144015706850055c1f6c01570bff0055c018c015700990055c11dc0157074d0055c246c015704790055c1204015704bd0055c2264015704a50055c19ac015705790055c15ec015700f30055c03c40157095d0055c040c12290099868b80266008a009980878026617fe009982398026608de009983058026617a6009982358026609ee009983d08026601360099805380266015e0099805580266094a07808031c0c3400c702f10031c0b5400c70c710031c0d2c00c702c30031c1f5c0e09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7a50081c098402070b0502354019611b20065833880196166a0065811f8019600fa00658075801960206006583b48019619ba00658332801960ae2006582b980196075e00658032801e20207023f0081c03ac020709410081c043c020700530081c01440207004d0081c011c020704f10081c345c020704730081c11bc0207060b0081c11ac020704c30081c1e9402070b9b0081c1e6c020703930081c0dfc020704690081c24dc020706630081c0ce4020704bd0081c15ec0207009b0081c1294020704f70081c215c020706870081c03d4020706470081c2224020703fd05f64036e015200db80028036e166a00db800f8036e000200db82018036e000e00db84378036e08ea00db82388036e08da) (ReplayFast.packedGroup 2 0x6780428019e166a0067811f8019e1a2e0067805d8019e01d6006780878019e0b1a006784948019e0ae6006781168019e00ce010385428040e0cc6010386ef8040e04de010381368040e01f205de8032c080400cb0b350032c345c00cb00650081c011402070b0f0081c0e440207))))
def a16 : List (Nat × Nat) := [(2,0xe283c01c80cf05d82b8130091040010407c030), (4,0xe283f81c00cc064026010007e03881b80bc04802080f8078030), (20,0x7141fc0f007203801a80ce06603201820ae04c0244100071027810407c030), (21,0x14106783301900c1054828013009104202000fe07103701840bc048022810407c030), (47,0x71425c0fe07203801900ae05602780fc064030013c07c030), (49,0x38a12e07f03c01c80cc05702b015009e03f01c00dc03e), (50,0x38a0fe07803901c00df06a03381900c105d82b814009f04c023810808003881800bc04f026010407c030), (51,0x7142820fe078036019c0c806082b813008003881840bc04f026010407c030), (54,0x1c50a083f81c80e006402b815809e04001c40dc06002f813c07c030), (71,0x5d207f038013c098030017c09e018), (76,0x1c08cb81c5070030415c0a8048821010007f037013808203e01e00e8070030), (84,0xe283c01c80d406402ec15c09804882000e205f027810407c030), (85,0x71423c0fe070027813007e030013c07c020), (87,0xfe07803801980ac05402000fc07002f011408203e), (100,0x32e87142820f0070032015c0ac04f02000e206e030013c07c030), (103,0xe801c507803801980ae03f81c00de060), (104,0x6340a083041760ae04c017809e03e01d00c004001f), (107,0x6340a083041760ae04f02600bc04f01f00e8060020), (109,0xe283c01c80d406402ec15c09e04c0244100071027810407c030), (120,0xe285041fc0f0070035019c0c105d82b813c09804001c40c205e027810407c030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778026801de00a200778029801de00fa0077805d801de021e0077804e801de01460077812c801de109200778138801de0fae0077803f801de0e5600778228801de00d200768051c345c0147023f0051c1c7c014704590051c13fc014704f10051c0e4c01470dd50051c11cc0147046f0051c182c0147046b0051c130c0147079b0051c2e6c014704690051c0dfc014700a30052c15e4014b057b0052c026c014b059d0052c13dc014b00f70052c215c014b06e70052c081c014b08d105864028e090a00a381a58028e12aa00a3803f8239a013b0459004ec13fc013b0d17004ec0da4013b027d004ec0c1c013b089d004ec2244013b0345004ec0e4c013b0dfd004ec1f5c013b04e9004ec026c013b0473004ec1cac013b0c91004ec13dc013b046f004ec2f341619006b8003801ae023e006b859a801ae003e006b8000801ae0806006b8710801ae10de006b823a801ae08e2006b8236801ae1a2e006b8054801ae01b6006b803580276008a009d8587802760f5e009d8107802761776009d8349802760506009d80a58027602ba009d85f1805ca00d706850035c08fc00d7007d0035c02ec00d704670035c11cc00d70dfd0035c1d3c00d707650035c199400d702590035c212400d704510035c1cac00d70069003b4019600620065822c8019609fe0065800280196166a0065800f8019600020065820180196000e00658278801961c420065811f801961a2e00658032801ae02be006b841f801ae17ea006b8112801ae012e006b805d801ae01d6006b8087801ae00d6009d84a080276010a009d83ca802760b1a009d82b8802760ae6009d837c802760462009d8116802760c2e009d854a802761bbe009d81398027604ea009d807c815ea012f0d17004bc0114012f0b0f004bc0e44012f07a5004bc291408d5006b846c801ae08b2006b827f801ae042a006b859a801ae01d6006b8087801ae00d6009782bd8025e046e0097804e8025e0af20097804b8028e047200a381c882e1a013b0671004ec08fc013b0477004ec1da4013b0665004ec11e4013b0573004ec202c013b03a7066b4025e021e009782bd8025e08b20097827f8025e1a2e009782398025e0136009782378025e09ee0097807a8025e1316009781038025e15ae009782cc8025e161a009785f18025e04320097847a80d1a00d700eb0035c01f400d7023f0035c1e8c00d703490035c0c2c00d707d70035c020400d7044b0035c1cac00d7006b003b40196000a0065859a80196003e00658000801960806006580038019610de0065823a8019608e200658236801961a2e006580328025e011e009780788025e008a009785878025e0722009785dd8025e0f4a009783618025e08d6009782378025e095a009782578025e08e6009780058025e02ba0d8e8047c001c011f001f0047c0194011f00010047c100c011f0e210047c21bc011f04750047c11c4011f0d170047c2364011f008f004bc0114012f0b0f004bc083c012f0391004bc0e54012f0bbb004bc0984012f027f004bc052c012f015d004bc2f8c02e5008f83388023e09e2008f80258023e00a2008f80758023e01ae008f80558023e08e6008f823b8023e1b6e008f83b28023e0e9a008f823c8023e0542008f84228023e04ae008f862b8378200cb00650047c0294011f00a30047c0274011f00970047c1e84011f04850047c11ac011f06470047c11bc011f095d02394019610de0065823a8019608e200658236801961a2e0065804780196161e006580258019600a20065807580196015600658058801960f42006581508019608d6006586db8019608e6046e8018c001400630b350018c007c006300010018c001c006304f10018c08fc00630d170018c00c400cb0bff0032c308400cb061b0032c0cc400cb02a90032c099c00cb03290032c0c9c00cb02f50032c182400cb048f0032c037400cb03930032c2c3c00cb00a70032c128400cb00bb0032c03ac00cb010f0032c1be400cb071f0032c1c8400cb0b470032c20cc00cb05f5004d400c6100200318002800c6166a0031800f800c6000200318201800c6000e00318278800c61c4200318437800c608ea00318238800c61a2e00318032800c6023e00318081800c602be00318085800c600620111802d80446008a01118587804460f5e011185dd804460506011185f182b5a00b7010b002dc388400b70d17002dc02ec00b7005b0088c112402230c250088c16c4022302710088c1cfc022302830088c17d402230cc90088c2f8c022303ff06014016e021e005b805d8016e0216005b80af8016e0fb6005b87108016e1a2e005b83048016e0682005b823c8016e0af2005b82bd8016e11fe005b803f8016e1bca005b86148016e17ea005b819e8016e17c6005b81ff8300a006302410018c08fc00630d170018c0ccc006303690018c09f4006303070018c224400630ab90018c016c006303930018c2c3c0063072b0018c17d40063092b0018c011c006300510018c02ec0063010f0018c163c00630bdb0018c37f40063057b0018c00c40135010b80af8042e044a010b85fa8042e0bea010b866a82aea020700070081c047c02070b350081c007c020700010081c100c02070e210081c21bc020704750081c11c40207046d0081c345c020700a90081c036c020701030085c011402170b0f0085c1ebc0217020f0085c2eec021706930085c0a0c0217014b0085c057402170be300b94040e0d0a0103823d8040e047e0103803e8040e0176010382338040e08e6010386fe8040e0eca010382478040e04b2010384248040e0e56072c806dc1f6c01b70d17006dc0da401b7027d006dc0c1c01b702bd006dc0e4c01b70b0f006dc2dfc1a8100a983ed802a6157a00a9815e802a6014602c28032c001400cb0b350032c007c00cb00010032c001c00cb0e210032c345c00cb00290032c085c00cb05f50032c02a400cb00db0032c057c00cb083f0032c2fd400cb07f10032c0194020700670081c011402070b0f0081c0e44020707a50081c291408d5) (ReplayFast.packedGroup 3 0x6b003bc1be400ef0045003bc2c3c00ef07af003bc083c00ef0391003bc2eec00ef025f003bc09ec00ef014b003bc057400ef0be300b9401ae0482006b811f801ae168e006b802e801ae00ca006b859a801ae1a2e006b81ad801ae0ce2006b813b801ae0942006b81c9801ae161e006b823b801ae1502006b80878026a00cb0bff0032c303400cb04850032c0aec00cb035b0032c191c0fd9004980188012608b20049827f80126042a0049840080126000a0049859a80126003e0049800080126000e00498278801261c42004984378012608ea004982388012608da0049811f801261a2e0049803280126023e00498035801260402004980af80126107e004985fa80126012e00498112801260092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7781ae801de04f200778182801de12a600778250801de1786007784e1801de072600778587801de08ee0077824a801de021e0077804c801de11ee007782bd801de0136007781fe82cc200d702410035c08fc00d70b470035c017400d700650035c13a400d70b350035c100c00d704f10035c21bc00d704750035c11c400d70d170035c1e5400d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31811f800c61a2e003180188012609fe0049822c80126009200778308801de168e00778274801de00ba00778032801de00d6007783ed801de0d0a007781a9801de06c6) (ReplayFast.packedGroup 0 0x318002800c6166a0031800f800c6000200318003800c609e200318710800c60482))))))
def a17 : List (Nat × Nat) := [(24,0xe283c01c80d405d82b8130091040010407c030), (45,0xe285041fc0f006a03201820bb04f826012208003801b80c204f02080f8078030), (50,0xe283f81c00ce066017c0a804e), (53,0x38a0fe07003381980c105d82b81400980488210100071027010407c030), (71,0x7141e00bb057027813009104001c40c004f02080f8078030), (84,0x36183f81e00e004f01c00be04f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8020800fe06ea003f8023800fe01f6003f824e800fe172e003f81d381d52005b01270016c15941409001b81208006e0912001b80d18006e14fe001b80df8006e0426001b85f48006e03c6001b84f68006e10de001b823a8006e1812001b83d48006e1bde001b827b8006e08e6001b81c98006e0006001b841d8006e081a001b85cc8006e000a001b84d88006e1346001b82988006e13b206308003c345c000f04e50003c19ec000f06470003c122c000f04830003c1f34000f00eb0003c2504000f07010003c02fc0d210005857480016030209b28001c121c0007023f0001c345c000705f50001c1d6400070a270001c13940007067b0001c191c000704c50001c122c000704830001c2b0c000700eb03e6400061c420001812080006047e00018003800060002000380028000e0006001b83b38006e02f2001b825e8006e0cae001b800482a7a000700010001c08fc000702410001c001400070aa90001c090c00070c690001c08f4000704030001c001c00070e210001c345c000700190001c25ac00070a9f0001c325c000704bd0001c2154000703ff0001c377400070a030001c11e4000706250001c1ccc000706270001c2004000704770001c1874000704730001c23140007046f0001c11ac000707a50001c006c000700030016c0854005b06630016c00c4005b07a10016c00fc005b06c50016c31c4005b0dcf0016c00b4008b001d0022c163c008b06130022c0814008b014b0022c046c008b01c90497400fe1552003f8634800fe1a2e003f808b800fe0102002a8018c057c17e9002b83d1800ae090a002b857a800ae1382002b825e800ae0582002b8055800ae0976002b803d8318a000704790001c11dc000704730001c11bc000703ff0001c13c4000702410001c2ec4000706090001c174c000701d50001c075c00070b2b0001c26cc000704230001c108400070b150001c1f840007022d0001c26b4000706130001c19d40007000306624006e03ee001b80058006e199207a0800cc31a400330485000cc191c003304e5000cc08fc00330241000cc2aa400330243000cc00fc0033023d000cc388400330d17000cc007c00330009000cc120400330657000cc29bc0033091b000cc11cc00330017000cc12f4003309a5000cc2bd40033046f000cc182c00330459000cc069c0033011d000cc189400330733000cc185c0033046b000cc1874003307a5000cc1e6c00330697000cc2a9400330469000cc228c00330b8b000cc20e400330225000cc288c0033079f000cc1cac003307a1000cc0dfc00330d87000cc006c003300190015c01ec00570c670015c201c00570b7d03c04005e0482001787108005e047a0017800f8005e047e001785548005e0486001786348005e002e002b81a0800ae1576002b81b7800ae00b2002b85c0800ae034a002b808c800ae154a061c800fc1e4c11790017811f8005e0482001785548005e0486001787108005e00120017832b8005e097a001783138005e1762001785148005e17020017808c822a20013023d0004c2bf400130a9b0004c27dc00130c61055340016000200058003800161c420005812080016047e0005800f80016000a000982318002608c2000980bd800260062000986108002600120017803580ca2001300070004c0014001307670004c1184001304630004c007c001300310004c2ffc00130b630004c3084001300010004c13c400130e210004c090400130d170004c0024002f0685000bc09ac002f02f9000bc0ab4002f07c9000bc2b6c002f0473000bc11bc002f046b000bc04bc002f0c6f000bc2c3c002f04f306bc400260ece000982308002608c6000985ff8002616c6000980228002618420009812080026047e000980bc8002600ee000980bd800261a2e000985b0800260012001780978005e08de001782398005e0f92001782478005e09ca0017830c8005e0c8e001783928005e090a001785498122a00130d170004c0024002f0b0f000bc1ebc09c1000986108002617fe000985b18002616c2000980048005e047e0017868b8005e026a001780158005e091e00168022c3084008b0bff0022c0904008b04610022c08fc008b01790022c01dc008b07670022c118c008b04f10022c345c008b06710022c0c9c008b0ca30022c0cd4008b02ab0022c09a4008b02f70022c1f24008b0adb0022c0e54008b04f30022c11cc008b046f0022c35e4008b012f0022400c6048200318000800c6003e00318002800c608c20031811f800c602f20031803b800c60ece0031825e800c608fe00318114800c6000e0031868b800c604860031859a800c60062005b85188016e08e6005b82378016e0c16005b82358016e118a005b83d28016e161e005b86ef8016e00b60466803bc345c00ef0be305b5400c600020031811f800c6048200318121800c6166a00318002800c602f2003180bd800c60ece00318230800c608c600318114800c6003e00318201800c6000e00318338800c616de0031855c800c616e600318651800c60f920031856d800c6011e00318239800c6107e00318237800c6198200318235800c607be003181fb800c616720d8a8002c007c000b00010002c001c000b0e210002c0904000b023f0002c001400630031003bc2eb400ef0175003bc05dc00ef0077003fc308400ff006b0194401de047e00778120801de0062007780bb801de02ea007783b7801de000a0077859a801de003e00778000801de000e0077868b801de00920077803b801fe15be007f803e801fe161e007f86ef801fe17e6007f805d801fe0fb6007f8613801fe13320340803ec08fc00fb0241003ec05dc00fb0175003ec1e9400fb046b003ec11bc00fb0473003ec1cc400fb04e5003ec191c00fb0485003ec2b2400fb0d8d003ec297c09c10077811f801de048200778018801de02ee007780ba801de000a0077859a801de003e00778000801de1572007785308023a0093023f0024c0904009301770024c05d40093076f0024c086c00930b630024c22bc14c1) (ReplayFast.packedGroup 4 0x1fc121c007f023f001fc03ac007f0941001fc0414007f0489001fc006c007f04ff001fc20ec007f0459001fc0004007f0241001fc3884007f0213001fc068c007f0a7f001fc26e4007f002d001fc1ea4007f0473001fc11dc007f086f001fc11d4007f0def001fc0e4c007f0c09001fc06fc007f0be9001fc078c007f09ed001fc08ec007f0035001fc1e84007f003f0022c0ac4008b04970022c0acc008b02b50022c270c008b04e50022c0ee4008b049b0022c011400b3084d002cc0a6c00b306b5002cc001c00b301cf04f74011608b20045827f8011610de0045823a801160482004587108011604260045824480116034600458016801161812004582438011608e20045825480116012a004586a98011610a20dec801fc00d4007f07a1001fc037c007f07a9001fc11cc007f0477001fc11e4007f0471001fc345c007f08f3001fc2644007f0ded001fc21340951001b80008006e0482001b87108006e0426001b82448006e0346001b853f8006e1372001b80168006e0f52001b82398006e08ee001b823c8006e10de001b823a8006e1bde001b81c98006e1812001b827b8006e037e001b85f48006e03c6001b84f68006e047e001b868b8006e0036003f83ed800fe0d0a003f823d800fe0eda003f83ac800fe1236003f8247800fe1076003f8240800fe0c92003f85cc800fe1132003f835e800fe1386003f8002800fe011a003f81ce800fe092a))
def a18 : List (Nat × Nat) := [(0,0x1c507802ec15c098048810407c030), (1,0x32e87141f80f8064030010a0800388104070030), (2,0xff07383901a80cf06382f81760b7), (3,0xd620fc07c03981c80c004001c409e04502080e006002d), (4,0x39f87141fc0f007083501820a00488204082030), (11,0xe283f81e00e407083201820980488204082030), (12,0x38a0fe07803901c20c105e02b8130091040810407c030), (13,0x38a0ff07803901c20c806002ec15c0980488200082030), (15,0x4001fc0e106a83141820a0), (21,0x3761b0c38a0fe070033813c09803f01b80c005002780f804000e), (22,0xee06a034019e0c505f028013e091), (24,0x3781a80c105d827c122084), (31,0xe285041fe0f007203841800bb0570260122080038810406002f), (36,0x1c507f03801aa0c104c017c09e041), (59,0x1f20e507003501900c50608260082030), (62,0xe283f81e00d506703041300800278104060018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x987001ac0314006b008d001ac03ac006b00fd001ac15f4006b038d00204006e0912001b82438006e0002001b81098006e1c42001b84378006e08ea001b81208006e047e001b868b8006e00360035801a8016e0452005b82318016e08c2005b80bd8016e02f2005b821c8016e087a005b80ab8016e1812005b83d48016e1bde005b827b8016e07be005b82398016e0f92005b84a48016e09ca005b833d8016e0d0a005b83388016e0d16005b83238016e098a005b80278016e0916005b80e58016e07f6005b84d78016e029a005b8211814ba009f00850027c2b0c009f008b0027c03bc0b190035800d800d6090e00358000800d6042600358437800d608ea0035868b800d6006a004f82078013e0ec2004f827b8013e07be004f86ff8013e0f52004f86f78013e08e6004f83988013e0d0a004f83388013e007e004f80e58013e07f6004f80a78013e029a004f81e681372007f0085001fc1cc4007f04e5001fc08fc007f0241001fc05dc007f0175001fc2b1c007f067b001fc1314007f0647001fc086c007f068b001fc0354007f048b001fc03bc007f008b0227400d6003600358244800d6000200358109800d61c420035801f800d60d0a0035801a8013e13fe004f86ff8013e0eb2004f823981c6a006b003f001ac1a14006b001b001ac1224006b0487001ac0004006b0213001ac3884006b086f001ac11d4006b0241001ac345c006b0c09001ac1ea4006b0def001ac11cc006b0393001ac37f4006b0759001ac246c006b00bb001ac02d4006b083b001ac2a34006b0481001ac0104006b0211001ac0e74006b039b001ac386c006b06bd001ac2134006b0deb001ac0114006b093f001ac00d40511003f800d800fe0912003f8243800fe0002003f8109800fe1c42003f8437800fe08ea003f801f8013e13fe004f82fb8013e1bfe004f83ab8013e0e36004f82358013e08e6004f83d28013e1bf6079e801fc1224007f0001001fc084c007f0e1d001fc26fc007f09b9001fc006c007f04f1001fc3884007f086f001fc11d4007f0c09001fc1ea4007f0def001fc13dc007f03df001fc00fc009f04ff0027c0684009f083b0027c0114009f05550027c326c009f01cb0027c0fec009f01d90027c076c009f014f0027c0534009f09b10027c26cc009f03cd0027c05f4009f01c50027c06b4009f08350027c0674009f09af0027c0f6c009f03dd0027c0fc402b50045827f801161076004580d08011608b2004581ef8011609e2004582048011603a6004584f7801161726004585278011603a20045842d8011613660045809c81362007f086f001fc11d4007f0c09001fc0f7c007f04f7001fc1ea4007f0489001fc26fc007f09b9001fc084c007f0241001fc00fc008b01cb0022c27d4008b03fb0022c203c008b014f0022c0534008b01d90022c271c008b05b70022c26c4008b022b0022c0114009f083b0027c1034009f0a8d05cc401160726004583d48011608e6004582438011604820045868b801160bea004581e1801160eb2004585138011618ee004586fa801161bd200458272801160cf600458069801160f2e004586888011601d60040801fc0e4c007f0473001fc0f7c007f0489001fc3874007f0487001fc13c4007f086f001fc11d4007f0471001fc0904007f0d17001fc1554007f0409001fc074c007f09ef001fc293c007f0159001fc08dc007f01d1001fc073c007f09b3001fc30f4007f09b1001fc04e4007f022f001fc2354007f0443001fc2d6c007f0535001fc0104007f0235001fc02ec007f00eb001fc03ec007f0cdd001fc0214007f08d7001fc3764007f048b03234006e0912001b82438006e0002001b87108006e10de001b823a8006e0482001b811f8006e0346001b853f8006e0036003f8114800fe08c6003f8230800fe02f6003f80ab800fe1812003f83d4800fe1bde003f8239800fe0726003f83e4800fe09ca003f833d800fe0d0a003f8323800fe098a003f801f8011601d600458561801161a9a0045865f801160916004586fa80116036206c8801fc345c007f0041001fc1f34007f0211001fc120c007f01e3001fc074c1299001b81208006e1c42001b82448006e0346001b853f8006e037e001b80008006e0426001b84378006e08ea001b868b8006e1372001b85f48006e13da001b80f18006e005a001b83d48006e1bde001b82398006e0726001b823b8006e08f2001b825e8006e0036003f832b800fe09fe003f822c800fe00b2003f86f6800fe1a2a003f81cc800fe03ea003f8020800fe008e003f8027800fe01f6003f8082800fe007e004584cb801160fb60045844c801160d7a00458453801160afe004584ae801160c5e004581dc80116071e004582d3815aa007f0d17001fc21bc007f0475001fc0004007f0241001fc3884007f0213001fc1224007f01a3001fc29fc007f09b9001fc00b4007f0def001fc0e4c007f001b001fc0164007f0ded001fc0e64007f0041001fc0414007f00fb001fc03ac007f0459001fc13fc007f07a9001fc11cc007f0477001fc3024007f01bf001fc2fa4007f01e3001fc27b4007f0487001fc08fc007f003f0022c2504008b04ad0022c011400b70497002dc0c0400b702ff002dc139400b703b9002dc001c0935005982448016609fe0059841d8016608b2005980d18016604820059842680166012a09108003c19ec000f06b50003c001c00b301cf04f74011608d60045824380116047e004584a08011609120045841d801160482004581098011603460045853f80116137200458016801160f52004582398011608ee0045823c8011610de0045823a801161812004580df8011617d2004580f18011613da004582788011601020045840580116159e004580228016601b20059832f8016609160059824180166073a005981dc8016601960059846180166114e00598330801660f3e005985c2801661846005986f580166043a0d088022c1ea4008b04730022c11dc008b04790022c345c008b08f30022c2644008b0ded0022c21340c25) (ReplayFast.packedGroup 3 0x5b82b2827fa00b30489002cc068c00b3001b002cc121c00b30001002cc084c00b30e21002cc21bc00b30475002cc090400b30c09002cc1ea400b30def002cc37c400b304f7002cc0f7c00b30473002cc121400b30477002cc191c00b30479002cc139400b304bd002cc1cc400b30759002cc1dac00b30657002cc272400b3083b002cc197c00b30059002dc085400b70035002dc103400b7089b002dc274400b706ad002dc0fec00b70089002dc064400b709d9002dc268400b7084d002dc248c10bd005983d48016608e6005983988016608f6005984378016608ea005986f780166072600598243801661c420059868b80166091e005983328016600b2005b8479837b2006b0393001ac345c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x598109801661c42005984378016608ea0059802d801660f52005986f88016608e6005982428016600b2006b83e4801ae0c8e04e4802cc000400b30e21002cc084c00b30489002cc016c00b307a9002cc11cc00b3086f002cc11d400b30df1002cc006c00b300590035c1a1400d706c50035c12041235005b80d18016e0482005b80938016e0f66) (ReplayFast.packedGroup 0 0x166003600598244801660002))))
def a19 : List (Nat × Nat) := [(3,0x1cb4d6217c07f83f01f00e406a033c1800be05d82dc10007d03a01c409e04502080e006002d), (13,0x7141fe0f006002ec15c0980488200082030), (26,0x18008003c81c40dc04f0248104060019), (31,0x197438a0f806a82000e206102780c0040019), (34,0xcbc6350e283fc1fa0e406a033c1920be05d82dc140091), (39,0x1ac4cba0cc06402000f207103701840bc04f02280c0040019), (44,0x7141e00e106002ec15c0980488200082030), (45,0xe2838419e0be05d828013e091)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41811f801061a2e0041816880106011e004184de801060776004182fa8010609fe004181e280106078e004182fb8010614f2004182dc8010608ae004183ab801060e36004183818010608d60041823980106136600418296801060f4a004185e08010608ee004183ac8010617520041810e801060c46004181bf8010609ca0041833d801060d0a00418323801060f9e004186038010609160041856180106114200418073801060212004182ce817f2006f0001001bc006c006f0039001bc00ec006f0b9d001bc084c006f0e21001bc21bc006f0475001bc345c006f0c09001bc1ea4006f0def001bc13dc006f03df001bc0fdc006f0473001bc11dc006f0479001bc12f4006f0657001bc00dc0083005d0020c1f6c008306850020c254c008304a50020c1cc40083074d0020c01fc008300410035c023c00d704a10035c226400d70dfd0035c1d3c00d706390035c022c00d703b90035c041c00d706b10035c16cc00d702370035c0e9c00d70ccb0035c053400d709150035c0f3400d70b490035c137400d7021d0577401761c42005d8000801760036005d801b801760f52005d82398017610de005d823a801761bde005d8604801760072005d801d80176173a005d812080176047e005d868b8017600ba006b810d801ae02ea006b80bb801ae082a006b820c801ae082e006b8398801ae0f62006b8272801ae0ce2006b8323801ae007e006b8245801ae180e006b8610801ae1596006b8247801ae010e0618802ec388400bb0001002ec006c00bb0037002ec1ea400bb0473002ec11dc00bb086f002ec11d400bb0def002ec302400bb0039002ec2e7400bb0213002ec090400bb023f002ec07e400bb0d17002ec010400bb008f002ec01ac00bb0b55002ec128400bb005d0040c1394010306710040c191c0103048b0040c01fc010300810042c2bb4010b0a7705a0401ae0426006b8047801ae10de006b823a801ae1812006b85ce801ae047e006b868b801ae00d600858272802160cf600858338802160c8e008580428024e09160093803f8024e01160093803d8024e01de009384a08024e098a06fc803dc1c7400f7068b02c6401ae0426006b8047801ae10de006b823a801ae1812006b8020801ae0f52006b8239801ae08ee006b85ce801ae1236006b8035801ee00f60093822c8125a011f033f0534401ee0f52007b8239801ee0ed6007b83a6801ee0ed2007b823b801ee08f2007b825e801ee10de007b823a801ee1812007b81ef801ee0072007b801d801ee173a007b8109801ee1a2e007b803d8023e094a008f86ec8023e0c72008f80778023e1016008f80408023e1242008f832f8023e0926008f82658023e11aa0dec8040c122c0103007f0040c0ee40d49007b83b5801ee0ed2007b868b801ee0c8e007b8245801ee00fe007b81dc801ee00f6008180698020601b2008184f0802060faa00818045802060126008181db81aca00f703b9003dc1d3400f70769003dc11dc00f70479003dc08fc00f706ef003dc33bc00f700ed003dc03f400f70109003d401fe07ee007f81ef801fe09ee007f8201801fe09e2007f8241801fe174e007f8594801fe14f2007f80f0801fe1622007f82138053200f703b9003dc032c00f7070f003dc229c00f70069003dc193400f708b1003dc169400f706cd003dc0e9400f1006b823d801ae00b2006b8120801ae1a2e006b8206801ae091e006b8035801ee10e608548035c1dac00d7074d0035c1d9400d707690035c11dc00d704790035c12f400d7086f0035c11d400d704710035c08fc00d70d170035c01ac00f70647003dc197c00f704a5003dc376400f70639003dc02d400f700ef003dc02dc00f700bd003dc2bfc00f708ed003dc2f4400f70c0b003dc314c00f70b190538401ae10de006b823a801ae1a2e006b8245801ae018a006b8379801ae00d6007b825c801ee0d4e007b807e801ee01be007b8348801ee095a0b0c8035c13c400d704830035c2bc400d70b290035c173c00d701230035c06f409dd00598120801660bea0059827f801660a120a348020c0fdc008303df0020c100c008302410020c08fc008302430020c26e400830a0f0020c26fc008309c50020c305c008305cd0020c05c400830df90020c103400830a55053e400de10de0037823a800de1812003781fb800de07be0037827b800de080600378109800de048200378566800de03d2003784e9800de13d20037856b800de1bee0037853c800de1bf2003783e9800de0b7200378188800de08ae003784ee816ea00370001000dc084c00370e21000dc21bc00370475000dc09040037023f000dc12240037001b001bc00dc0083017b0020c05e4008309ff0020c1ea400830df10020c11cc008304850020c1f24008306470272400de00b20037800d800de091200378243800de000200378109800de1c4200378120800de00820037801b801ae0d0a006b8706801ae00d6007b84ff801ee1156007b8398801ee08e60e0e8035c006c00d700010035c016400d70e210035c010400d700370035c383400d706850035c121c00d705f70035c1d6400d704730707400de090e00378437800de08ea00378120800de047e00378035800de02ea003780bb800de0ec2003783c7800de11560037803d800de08e6003783b6800de09ca00378338800de0c8e00378704800de090a003783d2800de006e007f8256811aa00f70e070702401ae0912006b8093801ae090e006b8109801ae10de006b823a801ae136a006b84ff801ae139e006b828b801ae0bee006b809e801ae1366006b8098801ae0eae006b838d801ae08d6006b8239801ae0f4a006b86fd81e7a008304890020c121c00830e210020c21bc008304750020c090400830d170020c1ea400830def0020c37c4008304730020c0e4c008304850020c11dc008306470020c11e4008304e50020c12f4008309530020c1da4008307310020c1d64008304a50020c376400830a8d0020c02ec008300410035c084400d703990035c37cc00d70ded0035c04941221) (ReplayFast.packedGroup 3 0x41821a8010608c6004182308010602f6004180bc8010601860041816880106011e004186fa801061812004183d4801061bde00418239801060f9200418272801060d0a004183238010600fe004182458010607720041837980106018e00418247801060c32004184ac801060ce2004180f4801060022004184e9801060ab60d76801bc006c006f0001001bc13c4006f0e21001bc0904006f023f001bc00dc00830bff0020c090c00830041002ec2eb400bb0ad5002ec05d400bb0177002ec1d8400bb0343002ec142400bb04f7002ec052400bb0a1905df40106006e004185ff801060402004180008010600360041801c801060806004185ce801060426004187108010610de0041823a801060482))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d80768017601fa005d8034801760122005d8300801760c5e005d82d2801760d9a005d81d2801e20083089b0020c1214008306470020c13940083047b0020c10340083048f0020c0464008306a70363400de00020037800d800de0072003785ce800de042600378710800de10de0037823a800de04820037811f800de1a2e0037801b801060866) (ReplayFast.packedGroup 1 0x5d82728017608ee005d8250801760ed2005d823c801760e9a005d811f8017619de005d81dc801760e1e))))
def a20 : List (Nat × Nat) := [(13,0x38a0f006002ec15c0980488200082030), (27,0x38a0ff07802ec15c0980488200082030), (32,0x39f99741fc0f807203841a80d006403141820a004c02100fc0710370140060019), (44,0x1c5078038019c0ae0500278122085), (46,0xe0465d0e2833810007d03c81c40dc04d02080e0060019), (61,0x6b10b002000c2058028013c08a020), (63,0xed61c507f83501820be05d82dc0fc07c), (71,0x7141fe0f907803501820be05d8280082030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d002ac041400ab00fb002ac03ac00ab0051002ac122400ab0487002ac08fc00ab003d002ac0154011b04e50046c19ec011b06850046c191c011b09410046c122c011b04830046c0e74011b0b450046c0ee4011b07470046c0234012704a70049c3104012705e30049c187c012706830049c23041265008d8028802360c16008d80c180236120e060c802ac345c00ab086f002ac11d400ab0989002ac117c00ab0047002ac012c00ab0053002ac25a400ab001b002ac11dc00ab0479002ac12f400ab055d002ac03ac00ab0051002ac122400ab0487002ac11c400ab046d002ac246c00ab0765002ac1d3400ab076b002ac120400ab09ab002ac00cc00ab04a7002ac0e5c00ab006b002ac192400ab09c3002ac022c00ab0899002ac1af400ab0495002ac0154011b02590046c2124011b0d3b06e4401560772005581cb8015608ee0055823c801561a2e0055822f80156020a0055807d8015600aa008d8023802360912008d811f802360122008d84ce802360b22008d833280236011a009382f08024e120a009383aa8024e074e009381c38024e195209148048c08e4012301010048c27bc0123062f0048c08dc11d1008b83b58022e08ee008b823c8022e097a008b83b48022e0102008b82b88022e0ae6008b80428022e1242008b80438022e091a008b84c38022e017e008b83328022e101604e68043c11dc010f04790043c1bdc010f00cb0332402160916008586778120a010300730040c037c010300750040c12b40103061f0040c11ac0103095f0040c1a8c0f41006b8323801ae0fb6006b801d8120a007b01e30469400ee0c8e003b8245800ee0ed6003b8075800ee1882003b8677800ee01be061e8019c014c0067004b0019c1224006704870019c08fc00670d170019c11bc0067060b0019c060c0067060d0019c11ac006703970019c0e0c0067095f0019c34d4006707a50019c1e8400670033001dc1eac00770bf7001dc002c007707bb001dc18ec007703b5001dc31640965001b82438006e10de001b823a8006e1312001b811f8006e1a2e001b82398006e0c1e001b82378006e0c16001b83068006e072e001b81c18006e08d6001b84af8006e1a6a001b80198006e0f4a001b83d08006e0f56001b855a8006e076a001b85fb8006e0016001b83dd8006e0c76001b86538006e18b204b28000c3884000302410000c000400370213000dc006c0077003d001dc122400770039001dc016c00770e11001dc17dc007708ab04e6400e6007a00398244800e615520039811e800e610de0039823a800e6048200398604800e60f5200398239800e608ee0039823c800e6097a0039801b800e6082a0039820c800e60ef60039854f800e60f5a0972801bc1ea4006f0473001bc11dc006f0479001bc12f4006f086f001bc11d4006f0c09001bc00f4006f0489001bc08f4006f0213001bc0904006f0037001cc2a7c00730973001cc08341c39003783d4800de08e60037823b800de08f20037825e800de0cae00378437800de08ea00378604800de007a00378244800de18d200378109800de034600378699800de1aa200378693800de08c600378230837d200370001000dc388400370241000dc08fc0037001b001bc2e74006f0037001cc121400730647001cc139400730039001dc2ffc00770243001dc00ec00d70bad0035c1e4c00d707610035c2d0c00d7083f0464400ee047e003b8120800ee17fe003b8121800ee0806003b8109800ee09e2003b801d801ae00e2006b827b801ae07ee006b8034801ae0062006b803c801ae02f6006a803cc0f7c00f30d17003cc215400f306d3003cc20441365007183ae801c60e3600718018801c60eb204728035c100c00d702410035c0fdc00d700690035c00c400d703c50035c0f1c00d702cf0035c052c17c9003b8109800ee0482003b868b800ee044e003b84e5800ee1892003b8018800ee08e6003b81e2800ee078e003b838d800ee08ae003b801d801ae088e0854801dc0fdc007703df001dc08fc00770241001dc272c00770031001dc05ec007703c7001dc0f1400770403001dc284c00770be5001dc07b415ad00398000800e60036003985ce800e6006e00398242800e60c8e00398272800e6007600398201800e6042600398710800e610de0039823a800e604820039868b800e61812003983d4800e61bde0039827b800e607be003981fb800e608e6003983e4800e60eb200398398800e600d200398020800e60072006b85f1801ae10aa006b8223801ae15ae006b8388801ae0fa6006b83f5801ae0b76006b8593801ae1366006b83a2801ae039a006b8632801ae0ac2050a801cc2e7400730485001cc191c007304e5001cc1ea400730473001cc11dc00730479001cc254c007304bd001cc129400730883001cc084c00730403001cc21bc00730475001cc3024007303f7001cc1cc400730069001cc1f240073091b001cc120400730759001cc11ec007300390035c13c400d704710035c090400d7023f0035c345c00d7089b0035c022c00d7005d0035c308400d704a10035c199400d7048f0035c048400d7083b0035c2a3400d709e70035c027c00d702330035c37b400d70bdd0035c039c00d700ef0035c234400d705890035c1c5400d70b9b0035c01c4150d005d83238017609ca005d823b8017608f2005d84a980176097a005d8252801761106005d8490801760ed6005d83a680176047e005d868b801760e0e005d86ec80176180a005d8077801760cca005d82b9801761016005d805f8139a008304850020c11dc008304790020c254c008306470020c1394008307310020c1d64008307c90020c3884008302410020c345c00830a290020c010400bb0aa7042a40106090a004183238010609ca0041823b80106002200418250801060ed20041843a801060e62004183e4801060eb2004181208010614520041848d8010609020041844d801060082005d810a801761146005d83328017600ba06c68034c0f7c00d304f70034c2e9400d304250034c109c0299) (ReplayFast.packedGroup 3 0x8b80758022e0096008b82448022e090e008b84378022e08ea008b8045802560e0e009580468025608fa009583248025601260095824580256113600958490802560c7a07228049c1dac012704870049c11dc012704790049c1c1c01270d170049c117c012700eb0049c1da4012705730049c1d340127047b0049c1224012709870049c02fc012706650049c123c0127080b0049c237c012706410049c128c012704850049c02b4012700f303f4402360ed6008d823b8023608f2008d8383802360ed2008d832380236090a008d8245802360c8a008d857980236130e008d84058199200ab0d17002ac21bc00ab0475002ac262400ab045f002ac011c00ab004b002ac014c00ab0969002ac006c00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x530045c25a40117001b0045c11dc011704790045c12f4011706570045c043c011704870045c1d940117074d0045c1dac011700330045c129c0117008b004ac1f6c012b06c5004ac1924012b063d004ac270c012b0495004ac1edc0e45008b83b58022e0e9a008b823b8022e08f2008b825e8022e0cae008b84d58022e1a2e008b822f8022e021e) (ReplayFast.packedGroup 0 0x45c345c0117086f0045c11d4011709890045c117c011700470045c012c0117))))
def a21 : List (Nat × Nat) := [(0,0xe283c01760ae04c0244082030), (13,0xcb81c509b04782300c005d02d815c09e04c0104070030), (25,0xc681c50a0830016c0ae04f02600a804101f00e0060004), (27,0x38a0f006a02ec15c09e048820408203f), (28,0x38a0f005d82b814009e048820408203f), (29,0x7033581974c6c1c50a083e016c0ae04001f40e204f01e00ec070030), (30,0x3fc1fa0e4070835019e0be), (32,0x197438a0fe07803841bc0c104c024410007e02080e0060019), (42,0xe283fc1f00f007203841a80c005d02d815c09e04c0200082030), (46,0xed465d0e283f81f00f007003041000790278104060019), (52,0xe2837c1a80be05e02ec1700b7), (53,0x7033581974c6c1c50a083f01f00f005b02b810004f01e00ec070030), (56,0x1ac038a0d406082ec16c0ae04f824408203f), (60,0x7c83c01a80c105f02ec16e09f02080e806c030), (64,0x31b047819e0b60570278130071037813c076020), (66,0x3b59ac0cba1c50b803f01f008003881b809e030), (67,0x1da8d6065d0e285c010007d03881b409e030), (69,0xd601c507f03e01e00e106a03401800ba05b02b814009e04c0200082030), (70,0x703358197438a17e0b803f81f0080038813c07c030), (72,0x70235783fc1c80d4067830017c07d03d81e408203e01d80e0060019), (73,0xdb46b032e87141fc0fd07083501a00c005002000f2072038810407c030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd170009c21bc002704750009c26240027045f0009c01440027004b0009c121c002704710009c11b4002700230009c11dc002707650009c1d340027076b0009c11e400270013003ac003400eb0073003ac34ec00c10073823b801ce08f20073825e801ce0fb600738324801ce13860073824a801ce0cb200738256801ce054600738423801ce08d60073862b801ce18b20073831d8257200c307db0030c192400c309c30030c125400c304bd0030c372400c308950030c212400c3000b0030c18ec00c306ab0300400960cb200258237800960c1600258235800961b92002583cd8009608d208388006c12f4001b07db0006c1924001b09c30006c1254001b06590006c192c001b04a70006c0bcc001b02630006c0a94001b046f0006c002c001b07790006c15dc001b00150006c11ac001b000d0012c1e6c004b04db0012c11a41071001382448004e0346001387108004e0002001380238004e00460013823b8004e08f2001383b58004e0eca001383ac8004e0f920013868b8004e10de0013823a8004e13120013822f8004e01d6001380288004e0096001382438004e0ed2001380128004e094e001381cb8004e00aa001380398004e01be0013803a8004e0cbe001382568004e0916001382358004e072a001383d28004e0f420013831d8004e0f76001382ba8004e0d46001380098346a00ab07c9002ac246c00ab0481002ac11dc00ab0479002ac1dac00ab074d002ac1d6400ab0d17002ac117c00ab010f002ac03ac00ab0489002ac068c00ab0487002ac090400ab0053002ac013400ab008d002ac11f400ab0649002ac024c00ab048b002ac226c00ab0921002ac18f40e45005383b48014e0ae2005382b98014e0f920053848d8014e0902005384d58014e08ee0053823c8014e097a005383b58014e010a005384908014e010e005382468014e130e0053805f8014e0cca005384058139a009b083b0026c2724009b01a30026c21f4009b062d0026c078c009b0cf506404009608ee0025823c80096048200258237800960c1600258235800961a76002583d0800960ae6002582b880096001600258116800960ade002582c7800960762002581d48009614da0025832980096123a00258309800960916002584c2800961c0606148011c345c004700010011c21bc004704750011c26240047045f0011c01440047004b0011c1224004704870011c3884004702410011c08fc004704730011c183c0047046f0011c182c004703970011c11ac004707a50011c1e84004703930011c002c004707bb0011c18ec004707ef0011c31640047079b0011c11a4004708390011c008c004b04610012c1d9c004b017b0012c2db4004b06010012c1f6c004b00df0012c36ec004b0cb303c44008e08e6002383058008e08de002382358008e0f42002380058008e0c1e002380258008e0c76002383c08008e0cae002381208008e047e002380298008e0fb60023844c8008e00460025803980096119a0025835180096001a0025826d800960e660025803081802004704730011c182c0047046f0011c11ac004707a10011c002c0047060f0011c012c0047063b0011c01440047004d0011c09040047023f0011c36ec004707890011c15bc00470c230011c051c004700250011c008c00ab0613002ac2d3400ab067d002ac200c00ab0917002ac2f1400ab06e5002ac136c00ab0459002ac1f5c00ab006103734014e08e6005383058014e08de005382358014e0f42005380058014e0c1e005380288014e009a005381208014e047e0053806f8014e0d52005386dd8014e0f12005382b78014e1846005380a38014e0046005383098014e0cfa005384018014e122e0053826d8014e0e66005381bd8014e14da05828023c345c008f086f0023c11d4008f09890023c117c008f010f0023c0414008f00eb0023c014c008f004b0023c011c00ab0489002ac272400ab0487002ac08fc00ab055d002ac006c00ab0099002ac0e5c00ab0097002ac139400ab067b002ac1a1400ab0647002ac250400ab0081002ac015401470aa70051c120c014708150051c0274014704850051c27b4014709e30051c11840147048f0051c1864014700cb034740276104e009d807f816a200ab0d17002ac21bc00ab0475002ac121c00ab0489002ac262400ab045f002ac012c00ab0099002ac025c00ab0685002ac020400ab00eb002ac08fc00ab0941002ac139400ab0647002ac011c00ab0053002ac006c00ab0055004ec122c013b0463004ec118413190097868b8025e10de0097823a8025e13120097822f8025e008e009780258025e00a60097800d8025e0aba009782448025e1392009783e48025e00aa009784f68025e0bba009785538025e04460096804cc122401330487004cc21bc01330475004cc26240133023f004cc129c03050097868b8025e10de0097823a8025e13120097822f8025e008e009780258025e00a60097800d8025e08ee0097823c8025e021e009782438025e0eca009783a68025e0ed6009780198025e094e0097864e8022e1236008b82408022e0ed6008b83a68022e08ee008b823c8022e1a2e008b822f8022e021e008b80828022e01d6008b82438022e0ed2008b83838022e0ae6008b82b88022e01160097804a8025e1242009780438025e0d8e0097831e81c8a012b0485004ac120c012b063d036f4022e0ed6008b83238022e090a008b82418022e0c8a008b86768022e01fe008b84788022e0c66008b82c982e120067060d0019c0e440065001b82398006e0036008b81c88183200ab0d17002ac21bc00ab0475002ac262400ab045f002ac043c00ab00fb002ac03ac00ab0053002ac014400ab004b002ac011c00ab0487002ac090400ab023f002ac25a400ab001b002ac11dc00ab0479002ac01540117008b004ac1394012b067b004ac1a14012b0647004ac2504012b0707004ac1214012b048b004ac2074012b0d0d004ac0e84012b0061004ac233c012b060d004ac12bc012b061f004ac129c012b046b004ac29cc14c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9890005c117c0017010f0005c03ac001700510005c012c001704870005c2004001704730005c183c0017046f0005c182c001703970005c11ac001707a10005c258c0017000b0011c27cc004701b70011c18ec004701cd0011c06ac004704990011c1474004706570011c079c0047054b0011c008c008706bd0021c1b14008700e10021c02c40dbd002381208008e0ec6002386118008e13e6002380d58008e1392002380d18008e0bba002380dd8008e08e6002383058008e00160023806f8008e0f12002382b78008e0b1e002380928008e028e002382058008e0412002380218008e18b60023827f8008e07ca002384328008e0312053a8009c3884002700010009c1224002701a30009c011c0027) (ReplayFast.packedGroup 1 0x2384f98008e03f6086a8005c1224001709c90005c068c00170e210005c1774001702230005c2a9c001700010005c011c001703fb0005c345c0017086f0005c11d40017))))
def a22 : List (Nat × Nat) := [(5,0xcb81c507c83c01c20d406002b813c0980488200082030), (6,0x1abccbc11e07802e815c09e04c01c00a804f01f00e8040004), (9,0xd601c507c03c01c20d406002b813c0980488200082030), (13,0x65c0e284d823c11806002e816c0ae04f0260082030), (17,0x7c83a01c20d806a033c17c0b704e824406c017), (18,0x74037698d025c0ae037019009e03e01d80c0024004), (25,0x6340e285041800b6057027813005402080f8060004), (35,0x7141e00e106a03401800ba05b02b814009e04c0200082030), (38,0x1fe0fd07203841a80cf0628280122084), (41,0x1ac0cba1c50b803f01f008003881b809e030), (42,0x358197438a0f807083501800a004882000e206e02080f8076030), (48,0xd5e5d209704781e009e04c01c00dc06402a013c07c03b01800bc040004), (57,0x1974c6c1c508f03c015c09e04c01c009e03e01d80b8040004), (69,0xd6065d0e283f81f80e406002000e205c02080f8076030), (74,0x1dace046af0bf03f81f806e02a013c08203b), (76,0x7142820c005d02d815c09e04c0104074030), (78,0xd6217e0be035010007f03e81b80c804f02280f807803b)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1835 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1835 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1835 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1835 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1835 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1835 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1835 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1835 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1835 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1835 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1835 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1835 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1835 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1835 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1835 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1835 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1835 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1835 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1835 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1835 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1835 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1835 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1835 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1835 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1835 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1835 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1835 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1835 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1835 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1835 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1835 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1835 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1835 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1835 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1835 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1835 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1835 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1835 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1835 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1835 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1835 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1835 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1835 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1835 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1835 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1835 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1835 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1835 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1835 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1835 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1835 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1835 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1835 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1835 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1835 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1835 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1835 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1835 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1835 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1835 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1835 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1835 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1835 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1835 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1835 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1835 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1835 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1835 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1835 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1835 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1835 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1835 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1835 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1835 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1835 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1835 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1835 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1835 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1835 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1835 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1835 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1835 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1835 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1835 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1835 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1835 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1835 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1835 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1835 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1835 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1835 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1835 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1835 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1835 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1835 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1835 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1835 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1835 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1835 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1835 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1835 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1835 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1835 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1835 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1835 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1835 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1835 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1835 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1835 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1835 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1835 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1835 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1835 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1835 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1835 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1835 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1835 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1835 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1835 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1835 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1835 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1835 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1835 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1835 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1835 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1835 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1835 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1835 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1835 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1835 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1835 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1835 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1835 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1835 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1835 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1835 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1835 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1835 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1835 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1835 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1835 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1835 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1835 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1835 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1835 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1835 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1835 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1835 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1835 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1835 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1835 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1835 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1835 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1835 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1835 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1835 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1835 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1835 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1835 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1835 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1835 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1835 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1835 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1835 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1835 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1835 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1835 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1835 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1835 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1835 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1835 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1835 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1835 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1835 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1835 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1835 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1835 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 58, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1835 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11386) : outRef i%2≠0 → outRef i/2<1835 ∧ newAt (outRef i/2)=i := by
  by_cases he0_89 : i<5696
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
        · by_cases he77_83 : i<5312
          · by_cases he77_80 : i<5120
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
          · by_cases he83_86 : i<5504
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
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
  · by_cases he89_133 : i<8512
    · by_cases he89_111 : i<7104
      · by_cases he89_100 : i<6400
        · by_cases he89_94 : i<6016
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · by_cases he92_93 : i<5952
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
          · by_cases he94_97 : i<6208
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
        · by_cases he100_105 : i<6720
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
          · by_cases he105_108 : i<6912
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
      · by_cases he111_122 : i<7808
        · by_cases he111_116 : i<7424
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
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
          · by_cases he116_119 : i<7616
            · by_cases he116_117 : i<7488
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
        · by_cases he122_127 : i<8128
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
          · by_cases he127_130 : i<8320
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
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
    · by_cases he133_155 : i<9920
      · by_cases he133_144 : i<9216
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
          · by_cases he149_152 : i<9728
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
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
      · by_cases he155_166 : i<10624
        · by_cases he155_160 : i<10240
          · by_cases he155_157 : i<10048
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
          · by_cases he160_163 : i<10432
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
        · by_cases he166_172 : i<11008
          · by_cases he166_169 : i<10816
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
          · by_cases he172_175 : i<11200
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
            · by_cases he175_176 : i<11264
              · have h := routePg175 ⟨i-11200,by omega⟩
                rw [show 11200+(i-11200)=i by omega] at h
                exact h
              · by_cases he176_177 : i<11328
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11386 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11386 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11386 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11386 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11386 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11386 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11386 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11386 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11386 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11386 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11386 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11386 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11386 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11386 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11386 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11386 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11386 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11386 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11386 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11386 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11386 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11386 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11386 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11386 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11386 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11386 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11386 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11386 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 43, newAt (1792+i.val)<11386 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1835) : newAt i<11386 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_25 : i<1600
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
      · by_cases he25_27 : i<1728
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
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
