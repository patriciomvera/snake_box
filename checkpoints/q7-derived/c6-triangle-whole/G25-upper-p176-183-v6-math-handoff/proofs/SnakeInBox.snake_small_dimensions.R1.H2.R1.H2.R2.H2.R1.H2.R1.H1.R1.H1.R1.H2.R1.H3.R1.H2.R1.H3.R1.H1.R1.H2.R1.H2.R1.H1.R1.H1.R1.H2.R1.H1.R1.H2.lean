import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xad52b4aacf2b2bac7ab0d3ed4fb63ff8fb8580579e64155f05e615ed5388f325c454d0608d4d7aca8cd44d8ab52aca49ec46e0a424afab47ace6b2853091db1752b27ac693530ef9352ac98237475c23347542324752b18ac1c5c73304cc00eaca262894221173c2050e1838411d01ed else (if page < 2 then 0x847e11e813a04d8132b9e67aebadae8ab92add2b6aad6eb33ae86b737381cd4adc97285cdd4fd53e54fa509ab05ae3ab70ad5eb2fac86b103d9cf7c3d99c067008e3b3924e3a391cc4b6c29aff6d62b6fad5ab2e16b85e8179dc096b05bf5120847f068c1a26a79a980679a92ad92b5e else 0x98c2800a1fa557618986961a246a5aad6ac5d1a48c5d164905d117475d2a3fc8f2e3e28fba2d1891a1c69bc6097825a6e88e9e3368cd63648d8e3168dfa31f8d5a612921a56e95c61ac86aa56a86a6488922607d920207b8af62bc8afe2ba8ae622e88da23088be17f85fa17d8476124)) else (if page < 5 then (if page < 4 then 0xaaee7659dc29eda7ae69b9a72649a8a25e9a8525f69506540a7864149036410904a2b16f41bb670ce24b892a9ac89229a8873a1cda7d21ca84ee13aa69a138a67699c827a09d826a9bda6f1aab6ad1ab36ac600d9955a656989a6369d9a64989287f9fde637a012623a23262d9fe68ec else 0x7385cd5730dcb07245c5a6dcdb1665358b859796484da51f24634f833930cdc3188a4a270489717ac4860f3033c06a2985a62aa96a62ea97ab3698caa62acfab4695aa57aa87ab52913a9fa906a44a915a9c6ad5a2668a2a2868a5a14ea3da152a3ea04e81aa8daac4a87e7dfa876abf) else (if page < 6 then 0x51c947151ad466514544d4f3d3bb4edd3ad4e6537b4a1927149b926d49b1269499524a492523348c51233b90ee13b58ec33ae4ea03a1ce7839a0d9035a8d383388b2c2c24b032bb4ad42b38ac82a30933670e9976a15e4178f5e367871dfe77e9de676d5da47671d917615d6d7505cf7 else 0x4da1ac647b91876a91aa37574cd87334a49291da9d6a7012f6294e31506980831053065b717a826e49b8461165a596565845e09a90ec43740dc422605c8155052818c052c133afaebda7805deb7459b8d6e09b506d3db426bc9ae86b85adf6b75ad56b49aca5f45696525d48551ed473))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa6daab4aa9257fa9eaa78a71aa5e91529b4a6ce9b2a93aa4a7e31a8497765c6a4d65dca38e5d09eee8e294b275894568d194ae8759486750a1d2435913693791466c9a34e862913e6c7a18285b9afa44586ba1938616183860217b826207f81520527fe5fd57ec1fa4815dfa57e59d65 else 0x71a5be52cd5d5a7565b5576540706bdde127835e15a581bcea381803a1c96d578f1e31afaabe7af86bd9af62bd7af56bd4af4ebd2af46bd0af3ebcd78bc04006023d7a2b0510324e79c8a76a1ca7a8fdb27469d9274d06dab4e7919e3e9f9ab02abe9beaab59be69c9aace6caa6e29b7) else (if page < 10 then 0x9e6de72859aa80a2a6014702181a8eddaeb017574e93540b43e9a86361a9f8e7915235a0a5b6d3245934af7a4526ad62352cb5e0a927a6de8a7a34400e5e578815e8579f1fc840edd492d15b3b43e6bdb3db1501421283f3fe260485ba16daa410d3005801e5b3549c4f5528a6001d32 else 0xb742d910e58ea63b04f314445740a8093d0a662560fd5d0689923f47fc2911a2ea1e3878a5fe9f9a60391d82a687a2964a4ba49883aa16f9dea225a31a8c2958a94fa5569d092920c3962e58d89b20a28a66a38a0ee10a83120b382861d2828283ca10283ea30e95089a22698112707)) else (if page < 13 then (if page < 12 then 0x6be5c6a48612196cd894a7269c6c624547d0f360164a4277e7f5dc2f46a1cf8102512e2d11774078c96ba0969af8f35fcf68d10eb8305fe4949500e8d357a5a1ba03a7d6a154a37603080bdf13a921c3ba430bf524ec1879ed6a080e7897c8432260811588f158004d41ad1314538431 else 0x9e4a6e40c1abdf44a493741f5c7447a11e774c1bfe87aa7fd9b75adb6b718977fac02f6352be39d103fc839d6be751a83624f08fa7055c5b889d12846b0936af998dd9cf1d427185bffa0b1bfa2766375828e01a75c1c6d5125d5b5275af86f99b566d5d3d74a31be774c58025b3d49e) else (if page < 14 then 0x46511f4064a36e63859028e626a05e89d4c30a90013ef02e20f704ef10b8d72414526a142a34b8ec23b698bd6c04cc09c74a902ea78b8a9a33d8a7791825105269474a86634e44b0571168c501422d8d8141851b103453e999d7369275500066237095d1bfb90560b8a3e8bda8c01d47 else 0x23e0f62143e01c31516298cbe0a882ed87ea0744dea961bf3a7328278ab1c9627c1d6eaac094e06ad6bd64ad7eea3c601864b5929a09962c852e869a3720296fc5c948cc0e2017a96d0086ddf72eae4a8995936a9005d6906b6a56139454d02ee38189884414111fb65b1cbfe64b9bfc)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x90d170238da2823f698c091b1a6ba47e83d98181a483fa6bda195a40959e7554cfcdb33e3689e141297e4f144f2aab99dc046012353de934a57cf5c23d454541790758e42891a26c6416480ed72cdceec366850c43610d9393681b7946756167a5ec889827d13916273e3e3f02591c9e else 0x95602b07bdd7e479daa5533f21d9a911ef6843de7d48da2618de4ebc809610e7af6885a4edebf2335ebe897de473fee19289118d002f18e213d57f9a5444e016a64f015b63ae7e4aa4951a1be96f7118e26c5cfa3ee56288829fd1973239ea2f5fce929a402153cf7d3f2916715f9b8e) else (if page < 18 then 0x6f5cc43977952e10a44fe412d6ee79696ec8c4a70013f03dba52e94a31c96a438467baa5c69438fc8b694545f3e97f444281b671f3169bf94a8a5968c0a4052e1e38c69a8b9a784698264a9fbd745057267b909406d08f4852933a8f060aa822426582f9e848cc6258798903369f28c5 else 0x94fd531647e0af79dd6475a8ea696eb1a6850e42d29aa17a32790a447271f5994aa5d28fe6921a4785a18fedc927de5dca91ea85500b1e81783cfa85911e939da562b0aae35862c5d7679b2bdc7406aa37cf546508ea18702304ff021e05a155007416312983e4106e140907040e18e5)) else (if page < 21 then (if page < 20 then 0x79216cb8a9df5034faad2a0ce9287e11f6da756831a07dbb77cae5367e15f6ba2221be6ecdd267df0659a8423e98fa23e7aade85aa91e6759d2e67da059f817ccaa26a8c9de8779eaa1a89e64c80fa645a90eaa0afa63687ee640688328a08f3a3f5a1ea6d34ce18ba2ff44ed0a7631e else 0x68d682ba2be969a5d28286f09bbf3e69a41694e77f7cee0b0a0796e88ffa58958c9efe58960bf8cfe8d6589962daf32bcb4aa12d6901de6b53c59e7a5adfe3809231581be2bb7a824307a4227d7a39e9b6f540917f0de897b71f0e7eca5b29f917eda81a8f985200b6323d5f68cae39b) else (if page < 22 then 0x8a318b91499ca05f7e5af3e00be504c150f74ee87c3d84305091009853945ab67b0c7e7c2ddb65fca1d8981d127a32689d8ac9c9068d8982a1e643241c4df98e81c078e741aa8e55d6c065a3048638f6a0fca0fd770e01b06d55e0336c42f0fedb929f0a3ffa5b1a2b68f5a2c68e2910 else 0x9fe260c640ca98400a3189e55c145a79f0685d9e79a4817e3976966c0650eea3a4844c2565cf677c19066e7e16034f58a17225cff7485c9392867e58e25d278e1c59b53adcf56e659e48f6443062b059c9c21f0a7ae1eb97d4687b960e3852f9e93a6ccdb3589f2a20856e7485b52841))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x2f63a57b9238408edaa013f50893b893d03646aad7c31f080409d2e9c5a2507dd98ad9401e8b81763616bf958871cdbbc1509d17025991d6ee0b346f1cd977b04be47815fefa391fc764358e42cf649153592ce0bc8c0425e97a17954a11962a9ce78e99489e520178799aa1800e887 else 0x5e7def17929e548c42360115c45879d614d558555c8d6e0fc6f010316f299df5d2d2d59ed245f940e35d7a3508388a5e8274b0ec48cedada2c481a962c80b201044f667f1a2127c5e9e0008fd55e9856ba78c9658ead72ea0717da8a19d7257fe7ff680c500023e9e2a0180b87cb63e5) else (if page < 26 then 0x3190b795528c0103c0f012f10bae3d80c2b31200ea2d466350734b5c2d80592926c4fa141c15a140c5273da48a138a40898f6c39c8efc3b043e8fb4017c95d43ee8804276340674d8dc8c9d3dc82e552a7f35ede821c57a5fd45677ed1fdf7aa8120556d8277f302fa7a5a32893a232c else 0x420957c7df4534629cdba5a695563da053749ccb5d7a4840b58b8b77587d8bf553e2635504b8f5e823968e482fc54ce3553f241768d7e87340fe87856119cf3be555a54b5a570470c76a24cba664cd9327acdad67bf21df64bd9306400af24e7dea30ad97542eb101b798df4e7decc45)) else (if page < 29 then (if page < 28 then 0x8994b963708b7201a806e8c800fe11208a37be9efb8fad3f943e08da646d91a3c10e18383e3ea556100038408e804654f64adc0677da633d03d1a453a3434e36995e95874b5e6951f77a205a583678c8a52b4dc73ca8bbf55e99d53e2d01555002468951a51369e339691010e4051e8f else 0x7b7d5e28dbd75d5f5a36984f8d585d6c1265580d0268763bb8db4f0084584e68ef00da04b410c021590c7c159d4682e3778d4e6006455eec7a5d9087bb638664628777482280644e228645108d5879eea7af107a8ad95327efda55148e74a58800eb3ffda5622a5b7d13e630c8f20076) else (if page < 30 then 0x50483553a2c97e3a285180ede34643008a7166953f15a81d1630df6878518c204b012b3f78129049555967fd2998adda5016756741688b5b25fce2a041d6fa388d916645d912355deb68c0575c69263838e0a39a691a11c79a5f82845d088681d9193558d553529fc58e29a527c00535 else 0x2bec53758bc555d8c615a01c389758c5091d8c4453d2a77b9525054bd47e7089ed9631c00063318ce40845157c0e3668dd1e38a6ba70561bd5a86909022)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xacd9681acdab36856d46904158988f31e62324c53100067e460cd43a85196de82314df79fd9576cf9f6767594e26ce608b5c11964677152e76fd9595c0e4a6145546a658e02097ae99466559ae3eb5d9415159cf164453d675c9ec9c019659cee2b62e45ef413a27d2549104d8e099de else (if page < 2 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab3689e6b36acdab36acdab36770ab36acd9b13acdab36acdab368af2b36acdab36acdab368afd6faacdab3677b1a32acdab36acdab366d71b76163c124021dd959f19ffb89eab36acd841154399c2776ab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acd9bb1acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acd8186acd9e53acdab36acdab36acdab36acdab36acdab36acdab36acdab362852b36acdab36)) else (if page < 5 then (if page < 4 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acd855aacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab367e3ab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 6 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acd8be8acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab369b86b36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 10 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36)) else (if page < 13 then (if page < 12 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 14 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 18 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36)) else (if page < 21 then (if page < 20 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 22 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 26 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36)) else (if page < 29 then (if page < 28 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36) else (if page < 30 then 0xacdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36 else 0x2b36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36acdab36)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x28212fa084b682129a0847e8211da084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c0082800c00400104078038018008304102041018e08204082039c1040810407f0204101f80c70408203f01cc101f80f4063fc08203f017c101f80bc03ffc08203f01bc101f80dc05ffc08203f01dc101f80ec05f3b08fdd81ec07601bbb03d80ec05737097cdc23f3605b00f8070037019009802d3605b01d807c03801b80c804d6e07701b805e080c405a0299784b65e12997847e080fc06202fde02f015809ef015809c01f2d08fcb423bac05e02d015de02d015802fb01780b40572908fe7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809e3e11d8f8467f00f805c01f6c03e01d00df601f00e806fe01d00d802eb807c032017dc03e01900bfc032017003cf017807c01f3c05e00f003cf017803c0173c03e00f005cd016807401b48064012007,0xb260b100afa0ae40ace0ab80aa20a3e09da0976091208e308b408850856082707f907cb079d076f0741071306e506cf06a00671065b064505e1057d054e0520050a04f404de04b004820455043f042903fb03ce03a1038b035d032f030202d402a7027a0264024e022101f301c6019a016c013f011300e500b70089005b002d0000) else (if page < 2 then (0xc904c824411352099048822724122089043d4824411208799048822410f810aec081f40c2041bf85f6fe161bf853efe141bf84eefe12fbf847efa161be8506040fa07b02eff03e81ec0b7790a0ff03b815c06ffc0f207701bff037813c05fbc0ce04f017ef035813c05ff40da04d016da422f610a7d8428361097d8423f6108ed84233fc0be04f00fff030817c03f840be04f00fff030817c09f840be057027fd02e813403bf40c205d00ee102e813403b840ba05b00ee102c8124033e40c2059024e1028813c093840a204f026d3c2834f097d3c23f4e06701b80bc050027812801d9e06f027803f3c0be04f007e781bc0be04fcf037813c08f9e06f028813f6813408a00d9a04b0228037140ca045002e2815408a005c5032815408b8a055026811714092045002e28194092045a084ee82137,0x9a009710942091308e408b5089f0870085a0844082e0818080207ec07d607c007aa077b074d0737070906db06ad067f06510623060d05f705e105cb05b5059f0589055b052d04ff04d104a304750447041903eb03bd038f03610333031d030702f1028d025e022f020001d101a201740146011700e800b9008a005b002c00160000) else (0xc105f82ec13f820bf05d82bf0417e0bb05bfd02f81780bb05902a8135f60bb04d80efec17e0bb01dfd82f417603bf605f02e016e0b2053025af81700b7059029812c036f605c02dc1640a604b00dbdc16e09701bfb82dc14e097bf05b825c06fee0bf05b825ee416e09701bdc82dc14e037bf05c82dc06fe20c10588247c41620a9048f882c415a091f105882bc1237e0af055823fb415a0ab046f582ec15608bbf05b82bc14fce0b7053821f9c15e0a7043f382bc1520a7e10608284123c20a104c824704142099048f0828413a091c105082741234209d04c82470414209f048d0827c132091a104f8274123be0bf050827efc14209f04bdf828413e09bdb05d827c1377609f04d822eec13a09b045ed827c13a09b9f04e826c1177e0b704f825f5c16e09f04bdb827c12e087d705b826412f6e09904b821f44142091047d8828412208fcf057824411f9e09f048823ebc13e091047d0827412208dcd056824411b9a09d0488236b413a091046e6824411a08bad04882341173a091046822e84132091044e482a4122089,0xc5c0c2d0bfe0bcf0b790b4a0b1b0aec0a960a4009ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x2020f907883a7c41d20c9054fc83c41d20a9f907883a4193e20e90738326020e106e8286020e106f8287fc1be0cf04ff0837c1ae0cffd06e833413bfa0e106e8337f41ba0db04efc8364192099e106c8324133f20d906b8327c41c20d1048f88344192091f10688334123e20d10678247b81bc0d0067832818c08eee06f034019e0ca063013bb81bc0d0067832811c04edf067831c09fda0cd06282377419a0c5046f6837419a0c5cd065831411bda0cd0658317ac19e0cb045ed833c19608beb06d833c1979e0cd065822fa41920c5044ec832418a089e906c832418b920c70628227a41920c7062ec832418e0c5e7067831c10fae0cf063821f3c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045d5064831408b9a0c90628216000c105f02f01700b00504041820a1020e082e4142041c105e82840830106082fc083820bf0508107fc17e0af04fff82fc1760b7bf05d82dc15ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bb,0xc620c320c030bd40ba50b760b460b160ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e2088c083607e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703780349031a02c3029302640235020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6e81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b66033b1018d580ae9c04f4a0259f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a0058083c41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20f18083fc1fa0f1ff07b83bc17f0107f83ec17f0107e83d41bb0107e83ec1ebfe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac177fe0fd07d82efe41ee0e906cc041fe0f907bff83dc1ae0b7ff07b839c16ff20f707382dffc1f20f705bc041e20ed058f883b41d20d18083c41de0b1f107783a41a3e20ef06782bffc1e20ef057ff83c41de0cf8083f41e20edfd07883b419be20ed07582b7c41da0eb066fe83c41da0eb,0x91308fe08e908d408bf08aa08950880086b08560841082c0817080207ed07d807c307ae07990784076f075a07450730071b070606f106dc06ac067c064c061c05ec05bc058c055c052c04fc04cd049d046d043d040e03df03b003810352032302f302c4029502660237020701d801a80179014a011b00ec00bc008d005e002f0000)) else (if page < 6 then (0x1f80cc05701f009802ef806602b80f004c0177c032015c07802400bb301900ae026012005df00ba05701e007402ec805d02b809003a0177f03e015807e03c00b3e019c0ac03c0138059fc0cc05601f809802cf806402b00f00480166402e815804801d00b3e015c0ac03c00b8059fc0f805401f80f0028f806702a00f004e0147f033015007e02600a3f01980a803e0130051f00cc05401e0098028e006602a00c004c0147c032015007802400a3301740a802600e8051900ba0540120074028fe05702a00fc02e0147c02b815007801700a3f81f007e03c008ff81f809e03f01f003dfc0f804f01f80f001efe07002780fc06000f7f033013c07e026007be019009e03c012003d900ba04f012007401ef805702780f002e00f7c02b013c078016007bf815009e03f00a003dfc0f804e01f80f001cf806402700f004800e7c02b81380780170072d813c09c01b0078039fc0f804c01f80f0018f806402600f004800c66032013004c0240063e017409803c00e8031f00ae04c01e005c018c8057026009002e00c7c02b013007801600632013c0980240078031fc0f803f01e00279e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05f,0xeb50e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8086f082607ea07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031102c8027f023601ed01b101680152013c0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xf606b015f7033811f4819c04f9408a025da065022e90328117681a40cb740b601bf605d02df702b805ec815c02f740aa045b2055022d100c8054026012008a004fa04101ec101e8076080f405b0407a03b8203900cc101c80a6080e406fd4073c8057300ae6025f4067c80cfb01b80ced0148097a01900ad601b005d600d005ec01a00b9c02e0078a015002c500680162802400b18016c00bc00bda8eafb08d5ffc0fc07c01f80f8078fe07c01f80f0073fe07c03800fc0780307f03e019c07e03c013be01c00ce03c018009dfc0f806601f80f004cfc07c03300f80780267c03801980780300133f81f00c803f01e0091f00e006401e00c0048fe06703200fc04e0247c033819007802701238019c0c80300138091fc0cc06401f8098048f806603200f004c0247003301900600260123f81f00ba03f01e0075fc0f805b01f80f0036fe07c02b80fc0780177c038015c07803000bbe019c0ae03c013805dfc0cc05701f809802e,0xb3c0b1b0afa0ad90ab80a970a760a550a340a1309f209d109b0098f0938091708f608d508b4089308720851083d082a0817080407f107de07be079e077f075f073f0720070006df06be069d068a067906690651063905f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xe90728317ac1cfce0e5db065826fec1ba0dbdf06e836f641ae0c7df06c835f5418a095f506a8317741aa0c5d906a83176c1abae0d5e406a03301900c50427203501980c80628113f417a09dbd0568277f41820bdc105e8277f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a6e4152099f906082e704172099f905c82dee416e099b905b82a7041720b7f405e02e01640a404a528257d417b7a095bd052fa82e7d416766095b3052de82ceec16e0b3ad054829674132095ab04d822e6c11e08bcb046822eac11a08b9b046822e3c11a08bc7053821e9c12e087c7044821e9c112087c505282171412a085c50468217141120858b043c582161c10be40ea065,0x824080207ed07d807b6079407720750072e070c06ea06c806a60691067c063305ea05c805a6058405620540051e04fc04da04b80496047404520430040e03ec03ca03a8035f034a03350320030b02f602e102cc02b702a20280025e023c021a01f801d601b401920170014e012c010a00e800c600a400820060004b003600210000) else (0x36d1abc1ac0d402b0153581a1c19c04eb5057f04c0063961c0c1c8064e2c6ed0720193581a1c19804ceac72d07501aaaa022810800a00268832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e38a0ce06071418004ee202eb8803ae202db88036ed60fe03f76b07e01f3b41d079f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c0048e011407802000e806800be20cf05f02bc1540918003e41ca0d806282e2000c205e02c014007c02000f806801d3a03d00f807803b015006bf01da0e706602b3b817c0b0057829811dc507283378a0e5064d0018008002080f80600208f013c07c02000f806802dc506683263c05e01f008003e01a00b58010006102f01700a0020fd07c83d7ec1d60abed07582afb41d60cbfb07683afbc1da0ebef073829fdc1de0e7e9073829fa41ce0c7f7074839f9418a0a5f50728317b41ca0c5,0xb260ada0aa80a760a440a1209e009ae096f093d08fe08bf089a08770854083e0828081207fc07d707b2079a0782076a0752073a0722070a06f206da06c206aa0692067a0662062305e4058d054404fa047d042603ea03a1037e035b030402ad028a023301dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 10 then (0x3f01da0ea0720330159980ac04e0234114084ea05d02b015608a8003f41f40ec06e4001f20e806a8314171c506482175883540c205f027df810007f03b01840b603e01df8833c17c0af0530246d007803801a40cc06402472035019006e0290138048014004e282dc06f0006082f816009d04cd54017807c01e004a001fc0c204101e00e006002f010710167c505d80eff41ea0cc0640314109900a804c022410c084e283301900ae05400b80510007883b81ca0c50587140ca04d9d02e807c03b01c80a8035c402080ff811ac7901980c80628257880c5022f503681960ad04882378a0f8066032013007800c7141f80f806603200f80788003e01c20dc06a03401900a004c7703a01ce0d706782dc14dda0eb05802bc14c08e8003841bc0c904c8246aa002800c004d006602801380910470228110084bc05802b41540a40466602b013808f0468213401900b0054028013009104602134018a0b0050024410b6004001840bc05c0248114041d58e0606a03301938811e02f010403e01a00cd700f806002e81680a804c9701b807c030017808f761abf761b0c0be04f00ff4038b81bc09e02fe0068030016009e04e024411c08c0107c83c41dc0ec06802c2800c004001fc08203c01b8083801be0da06b033813dd40da067032c115d40da066032c115f80fb077837ed207203501980c802286808802400a00300128a022009002800c004c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060,0x115a111110c8108c104f10050fe20fa30f3f0ef60e9f0e300e0d0dc30d840d130cfd0cda0c910c480bf10ba70b840b2d0b0a0af20ab60a930a4a09f3099c092b08d5088c0842081007a00757070e069e065505f105b2055b050404ba04a20463042403a7035e02fa02b102750239020a01c00176012c00fa00c80096006400320000) else (0x25006801c00c00520240044a007003001480980480089601b007803001680900197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700f806002f015003a3005801c00800320140044600b0038010006402c0148c00e004001900b00500119e0c9058028013209104747007802000e806802800cc002040fc07c03c01c00c1da0cd06282c01400910474001e20ec06782bc123b80c505e02741340858003f41e80f107582ee000f907b03d01920b8dc05e02741340940466e028013a09a04a02330017e0ba05b02b813dfc0c005f82e816c0aefe06002fc1740b604f7b03781b00d7063025a30058010006402c008dc05e028013a0940464041fc0fc07c03801810007e83d01d80dc05e70030014209e04e0263a01700b00548290111940aa04d023811808bfa07703b01d60ca0557603701a00cd0650232000f907b03d01b00b8f907b03d01d00d805c7d03781b80db065026bfc1f40f6077037817d0007f83e81ec0ee05f7c03801b20d606a0323801b20d606a0320131700a004c8258128088e006e83681a80cc04e7e03801ba0d406602737817c09f04d025811da00b00488238118088ee05802bc1540a60474001e20ee07603a01a1e20ee07603a01a00b0e806c03401920c60446c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e04658028012208e0460222000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e2000ff07b03b81bc0bebe050027c1340960476f028013e09a04b023b1814c096047022010ff00e907303901900a8,0x131e12c71270121911c2116b111410bd1066100f0fb80f610f0b0eb40e5d0e070dbd0d740d2a0ce00c970c4e0c050bbc0b730b2a0ae00a970a4d0a0309ba0971092808df0896084c080307ba0771072706de0695064c060305ba0571052804df0495044c040303ba0371032802df0296024c020201b8016e012400db009200490000))) else (if page < 13 then (if page < 12 then (0xd0c0c80246b106b03500ac054ba20ac05400b00517e81580a801600a343833819804e0266002000b004101e00dc03e01900a70236183540b4056e046af06b81680a97c04001f40f407902e00f358033815c04e01757e06c03141700a004c8250017c506682165804d01e00bc05a02a014e582b81580abc505c0280132096042c001c20dc06c033c14004f97013c07c03001780a804df00e003c01a80cc0640304700b803c00f807403200c94012407003001480980491e027810406e01f00d0066f008003c81d80e804901c50408c02600b00380100078e017007602000f807402900078839419e0c50587f83c41c20d50678316000f10770324152091f10708314182091042ff03f01f00e004081065806c01e00c005a023b805682a414c0910446c03141700a004c8216000ff07c835416e099a002ec10004101d80837019a0c104e8268123aa0b60540104073fc0f7073035816dcc0b6054029c10dc80ac05402941097409e04e026c115fc0fc07d8368175ac0b604f025c10dac0b604c025c10da809c04c0254109f80f807a83901a9c4067813e000ff07e83d01b80bbb002000c205e02781240400198c012407002000c80580291c03e818408a02000e8017fc1fa0f107703401600ad8003f41e20ee074033c19b1c02e00f004001d00a002e3807b02d80f004001d00a7c839c1b00d00678324111a00c906082a414009104767832414c096047022010f7c04001f40f407402e00f25c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c,0x12c812a31264122511e611a7113710f810b9106210230fbd0f9a0f430f140ecb0e740e1d0dc70d700d190cc20c6b0c140bbd0b730b2a0ae00a970a4e0a0409bb0972092808de08950859081d07e107a50769072d06f106b50679063d061a05d0056c051504be0468041103ba0363030d02b70261020a01b3015c010500ae00570000) else (0x8003f81f80f1074034019c0cc05802b81598e0ae054029eaa00a403200a004f57358eb1011eb1009f100fe07d01070234383380fe05f02a63405702a006e027c6c5d105702a006e027d620e00306af07001fc0be054027ed833417609d04a0233e41ce0cf06482dc15ff20ee073833c1920b70536b032e8714098048d5c1c50260122f808003e81cc0d803cf406282f01700b204c8217a001c80b405602a00480140060025f810007f03e81b80b604f01f73e376fc83c41c20cf05782a6000c205e028013407802000e8050019f20f105782a4148088f605d82e016e0a604f80dbb51abc0d40660327c83c41dc0e8070833c1610006102f01600a0038010006402c0149b02d807c03801b8098027d00dda07f037819009fabc1c006002d01580a9e20eb06e033c19a08ced46af011cb809e03e01d80c005e02d013702357804fb51c0efc08003f81cc09e03ef907883b81a00b705782a7b51abc0e406a03301935881680ac054e046af03f817c0a804fff07c83c41dc0d006482c3811abc0c205f02a013e3c05e01f00ec04001f00e805bf41e20e106c0274123c20b00488238118088d5c1c5042eae0e2819758835c0b4054c6c0b605700d805dc501c8064bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e003065c05d00eb1a02d806d8d015c02e,0xfb40f290efa0ebb0ea30e8b0e730e430df70db80d6c0d470cfb0cb20c690c130bd40ba20b580b020a8f0a2b0a1309ca094d090408ae086f0819079c074506f906ad0664063f05db05b6059e055404fe04b20480043403de0392032e02e5029c02770252022001e101bc01970172014d0128010300de00b90094006f004a00250000)) else (if page < 14 then (0x25006502280e006002901363405b02b8150027940114070030014809800b0006082f81700af04e8247a01abc2fc08003f81f40dc06402f015007d8d816c0ae03f810407f0006082f81700ad0500247a01cc0b805b02c015c0a90526a82d813004101cf5638183981c80660326002000c205e027812408203c0178067000fa06102f014009a04101f00e00418007d03081780a004d02080e00600209b04a016c07601f00dc0600290130022f017007c03c010007c03a01a00700337017807c030017809804001f00b003a0008203b01c00bc05a024010003343833013806a033019009801cb001fc0fa0610278134041980a803501980c804c0144780bc04101b807c03200efd066828013a09a048f883341760ad0520247c419e0bb0578298123f20d7067832416e09ff906b82ec16e09f01b4b00fa06501800b40551802c010403a01900b4a00d003701780b40532801b80bc05a02900473f07f03f00fc07cba409e04c007803174813c09c00f0072e9027013001c00c7c835414009904b78832415a0a904cd5507f02b80fc02eaaa0cc057013005dfa0fa078838419bfa0d504e8268123c0c04780080037010407c03c01c00c005e02a00758419c08003f819c0bc05002780f801d6c05e02c00f806e026010007c03200ee006c030017a09e04e026412c020bf02000fe07d035817809e03e8f015c09e03e010007c03200e8f017807c03b010007c03a00e8003e81840bc05000e80640192e03700dc06002f014807c01d0007083781b00cd0628282f008003f81e40e806801bf141f20e706b02f81700b70590278131cf8e2a06f02780be5806c02280f006002d002c001820be05c02c013a091ba05702b015609bd6206102f815009fc407c82476017009d04c8244111fa0f4075837019a0bbe204a023006102480c005202000cee02f013a09a04a02475881a80cc064,0x155a150314c4146d14161389133d12e61283124711fb117e1101108410060f8a0f0e0e9e0e380de10d8b0d340ceb0ca20c590c100bc70b7d0b330ae90a9f0a600a2109e209a30967092b08ec08ad08710835081d079307150698062805c4056004fc0499043503de0387030902ca0273021c01e001a1017e013500ec007b00320000) else (0x23c05e01f008003e013e046af02f815009e01f8f018409e03e010007c03400e8003fc1f20e806c02e016c09e04c822010d6004001840bc05c02800671a02b8150041018c001f20e806482e0140099048f883401820a00488230111a00cd06082c013a0910445f010007d032817008a03cf907883b01a00c906082c23c03e010007c02600ed5c1c506aeae0e281840a204fd6065d0e283301910007883941a00c50587b839c1820be05782b411dab838a0559b02d80ec03e01b809802dac0cba1c5032eae0e283963005802480a404001900a6b032e871400bfe0d705f02e016e0b204c80db5416c0ae02080ffe817c0bb0550268075fe0fd07a03701820bbd6065d0e282171b17e416c0ae02080fee816c0ae02080ffc41dc0e506803141618d015c0ac02080c7b81d20e705802bc15808e0457b83981be0d605f82dbf81f60ef06d02ebb41d60b605802bc15008e0436b032e87140c2051027eb032e87140abea0d80648280132091a002000c204101f00e006001de283000a200f8003e41d00d705f02e016e0368c016007002000c805000fdac2000fa07602ec0f20758c01e40aa037010007c033f00e006c8320131fe0fd06082f81700b005065c05d02b815802bfd07883a019a0c1048eb00e282140cbab838a005d6065d0e28356f016008203e00f807403201600758029c0ce04001b80c205e027812408a02000755402780bc01e00480030417c0b8056827c123b20c906282c01400910474b00d803c01800b405200cb002000c205e02a8114041a00c5058024411c085f907382f816e0b205480db811abc2c008003e81840a004f01000671a02d815c04101feec030817c0a804f,0x132612dc1290122c11a1114a110b10a710510ffb0fa40f4e0f040edf0ea00e610e170dc10d9c0d450d130cee0c970c650c020bc60b7d0b340b020ab60a7a0a3109f2098f0946090a08a7085b082907e0077c074c06e80691063805e105a5054f051004c704950470043e03cf033702f802a1024b01f4019d015400fe007e003f0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x7e83e41760b805902901297e04001fc0f407902780f806f6003e81840bc05802080777816e0a004f826811d8008003f81d80dc05e02080f8060020bf01fc0f407903b01b808203ee283d81700b7059029812dc507c83c41d80e4068033c1600418003f41ca0dc06282f3f41e20ee0740340161fc0e006f833813dc50268017c41ca0b805802a4111c80c505602a014b0007f03e41e80e807302e016ddac1fc0fc04081072c17409c04dfc83c41aa0c506082e01539702740ba03980f807802a8e015408a03b010007c03b8006c02080ec05e02d0148082000ff07d03b81bc0b78f017806e02f010007c03200eff07c83a01ce0d8060f002fc1620ac03000b35784781c00d402a013c07c02000f805801dac0cba1c5072e002fc0c2055020f56381955025c06402780f805e02d0148013b51abcaa812e039019009e03e01d80c005e004ed46af037819009e02fe202fc17bc407f82fefc08003f81e80dc04f020807f0009e04101f00f0070030010007c0278004101f00f0070030017808c04000ed6065d0e2858010006102f016009e020cba1c50b0038010005e02a80838a0e106a827c123fe0f907a03601820b78003fc1f20f406c02dee804001820be05c02b4038010c680ae04f010407f5541c009e030007ae8026003174013c01eba009c00e5d008f02780ae04f01f00880400190075d02d3808ae916a4045748b4e09e011007a000f907883a01b00d005c02c2ec13e09b0430212000f907a03c41b00b8054e5c09702e815c0ac03700f806000e8003f41e80f10668277f41d80db068033c19a08cbc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d7e01580a802080c6c012c04001840bc04d02280f006002d0148083fc1bc0d0067832818c0af048c001840bc05c02800f004001d00d00537607140b4056,0x14f714a1143d13e6139d132012bc126511f411aa11611125110210b9107d10190fda0fab0f550efc0ea50e420df80d940d4b0d020c750c430c070b7a0ae00a940a710a4e09ea096d08f00870080a07cd0784073a06d4069506560631060c05e705670542051d04de047a043e03e70374032a02d4025801e901aa011200af00320000) else (0xe283ac1b60bc05d82c815409a8c018409204100e8064011e20ee06802f815e0a00488213ac1b60be05d822c075d00c505b82c01520910450213b5155438a0d5ba010006082f81700b000f00734019e0c5058028012208cfb06f83581a9dc0d005f02c015e0a004882132412208a044e8033c1600a0048823010955415c0a801700a3401920b0056828012208ef106682a414009f048d55064027809001ead048823410d8a0a904882281133e0910478212000ff072035019e0be05bff83e41dc0e406f03501820becf048823c1095f8aaa012af048823c109a00cd05802a41400910474502181094006002000fe04101d80e0041780a004e825011e08bef05702b015608dd6217e06a02000fe07d03701900a804f01f6b12e8027810804f00780135885f810007f03e81b80c805e02a00fa3c06102f010407c01f00b003bf41b60be05d82c813e03aff07d03e41dc0de05f5e02480dc05e02000f806402800ea703380dc05e027813408c00eff07e830416009f04ccb80ce04f01f00c005e0290077c83c41c80d406603141520a4048fc83c41d20d40660314109b0838a0d4d601c505702700c205d02400bb8a0ff07c813ba41ce0de068033c19404ebf45d105602a004b74813c09c04c007802babc1c006a03301900c1f40c205e02c014008203e01c00c00418d8ba20ae0540104063e20eb05e02c015a0a40466282f01740a004f02741280858003641ac0d4064030417c0b80580277fc1f20f106082ec1400918003fc1f20f406f835c1718a0c105d02b815a091042f0037c1b20d40640263fc1f20f106683041232e01f00c005e0230077020e2833819806102f807f8814002080f0060020cb863409602e815c0ac0360104078024c6812e06082ec13409601f00e806c030017803b8a0fe06702840fc04e,0x14a0143c13e51382133912d612a4123e11e811b91156112710d11092103c0ff30fb40f850f490f1a0ec30e600e310e0c0ddd0d870d650d010cb80c7c0bef0b960b160ab20a5c0a1309a4094008f70893082307cd07a80742071206bc067d063105e50569051d04c7046403e60390033902e3029a0251020701ae016400e4004a0000)) else (if page < 18 then (0x1fe0ee073036c1ac0d0067833419004ec004001840bc04f024810407c03c00cff03f41f40f807a038019a0c004ee001f40f207602c010407c0380185f023808003e81b009a02000e8032c015c09e04101f007c03a0190076b10b002000fa06102f0140092020bf02000fe07902f016c076037d005b827413209104702201097e04001fc0f205b02780ec06fc506e83341600a80500260123dc0ed07582f816c0b005782a2f017007c03b00f807403200ef807802000f807402600e0064001fe0fd07703901bc0d405f4001fe0f907703901bc0d405f7f02780c005e02a010007c0357c0b705902a413208701b4b00d804d01800b405201de283fc1d60be05d82c815b0007e83e41de0e40648306000ff07e83901a80cf05f7f83f41e20cf06682bc1231c030813405a02000e80665807d03580c005e02d0126f033c1760b7050027c1090007f03841aa0c5050027a5807d02680c005a0290065c027c13a099048821fe41d00e705782b4153abc1c007902d0164033abc1fc06102f815009f2802480dc05e02d014ea83141760a004f82777015a0a004e8250123e20e106e03601820918c018409202900e8067841b80d8067827c123f40c105d82dc1540418e01840b603b00e80679f83f81f007e03c7e83e41d60dc060dd02d815c04101fdb827c132091042eaf07001cc0c12e03f813c07c03001780a801dda41f80f80408184083dac3880fe07e0082e800b404a012005001ad80bc03e01c00dc04c02000f804fb81d40b005782b014c08e0454e817407f03e80f80760320157e833415a0a9048f8833c15e0910460223a01b00d00678324132087cb80ba05b02b81580a800600234018a0b0050027c122088cc04e025c12208f0468212000f90788324140099048f883341600a004c824411dc80cc06403141700a004c8220109ac438808102080832f8714083f20f607a03c41b00b8,0x1589150c148f141f13af133e12cf125c11f81195113110cd106a10080fa70f430edf0e7d0e270dd00d790d220ccb0c750c1e0bc70b710b1a0ac30a7a0a3109e50999094f090608bd0874082a07e10798074e070f06d30697065b062905c50579053a04ee047e041b03b7037b033202dc0276022001ca0173011d00ad006e00490000) else (0x1b40d906482671a050416c0ae05402100dc04f01f00e0061978c6c0ba057027808203fcf06482b414c0960488234111bc0cf05f02dc13e09a04502132e030015c0ac018e802f81700b705902c014009104380da000f907b03a01b1dc0e406e835019e0cd062823809d820ad05481072f02e816c0ae01980bae80278138098040010407c03801b80c0040008f707382e01600a90527c02d813004101ce5e2fc82e816c08002080f8070030013008002d74013c09801b805f81197438a05a02b7203301900c505e02e01640a40424001f20f606a82e01330007e83b01cc0cd05d8276000fd07883b81c80c906282c01230007e83e81ca0c505e4001fa0fa06a8314179978ba20ba05b02b81580a8034010407000e8003c41dc0e706482c012397438a0e502af2033c17c0b705802bc109ac438807e03e01c35816c0a704c025f8a0e706382f81700b70595a02b01500660120050018009dc0e706f033c19a0c5048823811a084ed610007703901bc0d405f01f80f18007f03b018409e04101f00c005e020e2833413e091018f703901bc0d406783341900c5058028012208e0427c83d81e80e806c02a71b174415c0ac02080c6e8046013809801c008002c008cd04f82741239781740ac02080f79f07140d4066c8054029c13008904276a3a09abf2e87141c006a03301838b1ac0cba1c50726a033c1760b7050027c109c505702140980480174b80dc04f01f00c005e029003ef035814009f04e826011c08baa811e02f00ec06e02000f8038009c08d8611e06d03580bc04f01f007c03a01900774008f01c80bc05401f00dc04001f00e8038009b40cc05f02e81600ac050027c138091047021f57071416c0ae037013007c03001780a404800eaa805e02e00f807801f00e806401c00c00263405b02b015004902280f8076030017803b0010004902080e006e03001780b40530006102f013408a04101f00b4052020e046af0b002000f607703081780a0020dc05e01b80c005e029010007c03200ee0465d0e2858010007d03081780a0020d6216003f81f40c2054028012408a020e806af0bf01fc0fa06e03201840a803e,0x185d182e17a1174816e51682164315c61589151914ea149e140413bb137f12e512a6126711f711ad115610e5109b10510fc40f6d0f3b0ee50ea60e6a0e130db10d340cc10c440c070b630b1a0ace0a680a3909fa09c8097f095a090e08cf0879082f07cb076806f5065b05c1052a04900403037602f9027c01fc0180010000800000))) else (if page < 21 then (if page < 20 then (0x1c80d806a034019e0c605802bc1500a104f82381160860424001f20f1075039017c0b705780dbfc1c80be05802bc15408ee406782ec1600af04f82132f07141fe0f906a830414009f04e026412203e01c00c0039c407f83f41e30007f83c41d00d006682c2000fd07b83d01be0d405e4001f20f106a033c1920c50580212000f107703501a00c506082a41090007e03841bc0da06a03401980c9ff07c83c41c80d006682c3e41e20ee072034019a0c10587703901bc0d4068033c19a08e0276a033c17c0a004f8264109f20e10680334182099fd07c83c41a80d006783141600848003c41dc0d406803141600a90427f83f41f40f1072035017c0b7e406782c015e0ad053022fb81c80de06a034019e0c9047013be41c20cd06082c014009e04e82440c1c80cf05f02ec1600af0425d00e2027403c010e106e835819b0007c83c41dc0d00568246000f9078833c15a091f9078838419e0ad048fc83c41d40e9ba05b02cffc1c20df06a4001f20e106f034019a0a08003c41dc0e406803341600a9e283c41c20dc06c03501a00a0f1077839015fc80de068033c1940c605782135019e0be050027c13a084e106f835019fe20ef072033fab81cbb51d040e5fe0f10778393fc1be0d4067ff837c1a809fe2839819a0af055821b7c1a80cf04fed03581a9d40e607276839ff083341780b005482741239c0ae04f023c10be20ec0740384182091ec06082c015a0a40467e83e41e20ed074039016f0007c83c41dc0d00548247f41f20f106782bc123fe0eb072035c19e0be05d82dfc41ca0b805802a414d7e8ba212c05602a009a03c01800ab8803de046af0b002000fe06102801340400198f00f807602000f807402c00ec0040010407803700f8064028008e20274132091,0x1421136312f2129c12461185115510fe10a710360fc50f540efe0e9b0e2b0dd50d8c0d1c0cab0c480bf20b820b050aaf0a700a4109ea09a009570928090608d70880081c07b80789072606d006a10672065a0635060605d705a8055e052f050d04eb04d3047d044103f803af0359030202b90256020d019a0184010400a000300000) else (0x37683f81f00e004081078a10007e83c41c80d406783241610007c83d01ae0c705c4001fa0f9077839019a0c5060f142000fd078838419c0cd060c001fe0f1076034018a0b0e283e419c0cc064026409dc5057824409d97017409e04e020008203e01c00c806002a0107a03b81c80c506082c015e0a104a02381080418003f41ca0e006a033018a0c105c02bc122041cb05d02b0157dc0de06082c015e0a004f82133418a0b0050027c12208e0447c83c41dc0d00648304161ac428207d03c818408203b01bf883841980c80628304123fa0f107283801a80cc0628304139c502700c7e41e20e406403141820b005482441098d815c0ac0540104063a00c506082c013e0910444001820be05682641230007f83f01ec0ee07502f81757e8ba20ac05401040637441820ae02080c7589740aabda8d5e5d02aaf1025804d01780b40538d038812c05702b009a02f014f101e20c1048e402a01300970448213541820ba056027c13609802080bf5418209f04c0180083f20f1073835418a0c1d706282e0140099042e2827412208d0436a83141780b80500274132091e282f81700b705802a413e091043e783141600a0048823f781a80be050027c13a08e0426f836c1780a004e8253c41c80d4062830414009d0488238109c507f83e01c00d4060828013e0990477883901a80c506082801320910470213fc1a80c1050027c13208e0426b00e283381980c80276af09701c80dc06401f00c005e02d014808801c004ce06282c015c0a004f024410ba20b805b828013a0990488234109f00e507003501900c506082d814009d04c8244109e20e406a034418a0910426282c01400910470217c41c20de06a03241820a004ef883941a00ce06282c015d978c6a0fa05e02c815409a01d7e83e41e20e406d833c19bfa0f9078839019e0cd05de082e816e0a004f827012c08e045554027807c01e004e284e807c03c01d80c805401abf03040fe0760370178082031f106682c015e0a004c824758197438a0f105f02bc140091,0x171a16ce165d161315af154b14f4149d146d13d3133c12a41275121211af115910f3109d102d100a0f8d0f410eeb0ea10e3d0df10db20d8d0d5b0d110cab0c7b0c320bc20b790b300ae70aab0a4809d7098e092b08e2086507e7076a070706bb061405b10541049d044703fe039b034502df0289023301c30184012000bc00660000)) else (if page < 22 then (0x2e807141a80c105d827c13a08ece01edd005b02600bc03e01c00dc06402f014808003e00eed465d0e281fc0f6066032015af81780bb05902b413a08b01d4001fa0db05e02ec14009dd6065d0e283f819c05f00fd0010004101f00f006002000cf803801a40cc054026012008a004d621c507c81bc0c802fe8070235787102f817804001f40f20618003fc1dc0e406f02f81760b7d5e0fe02f815009e01faa804500b8028013740aaa007aa812e037019c07c03001780b401c004fe066032017404101f80bfb51abc29c0ce03701900bc054028013c09200eed60ec06e0304102061020eae2bf071427605e027810407c03c01c008003e01a8003c41dc0ec072035018a0b00488213b51bb42020c103e01e00e4070fa06082f01760b704d00ebc41a00af050027c12208cfe070037c1aa09eaa80238003e41ec0e807282e3f41ee0f5075036816fc407703781a00cf063023b5887102f00e003c81d80abbb43880f8070020408374023809e04e013407602000a7f839c1c80db06a033c17c0bb05bf101f60e706e035c19a0bc05d82e016409d04a7142c00fc07c03301900c104882000c205e02800834385801f00cc04001840bc0500100077e41e20c105f02f0140091e2835413c06102f813ffc1e20c105d82e0140091d601c5066032000b0006082f81780a905002472e87141980c8032f141980c805600b000bb80c10568274128091ee07583781ac0d0067832011c08be046c3070017c09e01f8e00f004001d00980339418a0b805802a4111ac42000d006782e01600a904882200f0070cf062830416009d048822010dc503281680ac054009002800d8d8ba212805b02b81580a803400c2e8027813805b00ddd004e026010005c02080f806002000640017008203e01c00c004001d00a00338a0810274001e20ee07203401920c506082b6000fd07883b81c80c906283041230007c83941ae0c5060eed0e283fc1f80f807603a019e0cc0640204083cfc1fc0fc07c0204083bb438a0fc07c03801980c804081077683f81f80e00408106000fd07c83c41d20bb,0x17b2174c17371690162a15c71570151714b3144413f81378131412c81289126411e4118e10f4109b0ff40f760f100eba0e640e280e100dc60d7d0d260ccd0c810c1b0bab0b130a6e09ee0998094e08f808b90862082307d90790072006d4068a064105b4055104ed047a043b03bb033e031b02aa023901ef015501090096004a0000) else (0x1c507f83ec1f00f107203501820be05b82bfe41e20c105d82bc14009fc103f810407f74038a0c105b823803c018e283000fa06102f013408203e01c00838a0bb05b82741320918003f01f20f1077039c1980b00566b103f81bc0c804fe406a033c19a0cb05f02dc108036f107703901bc0d006782f815e0910426783281760af04d0230117fa0f1072035019e0cd062827411808b0424001fa0f4073037018a0bce283e817c0bc05d82c811603afd07083501a00c105e02772e03e81ec0c104200e806dc50b404a00f007003300e0060029002f141f20e1067033413c01ee2838419a0c104f010406201ecbc5d106803041600ae05602a014009104382000d004101f00f00700300064600ae04701c0080032014e283e41c20ce066817fab1abc0e7bc0d406782b814009f047021008203fd601c5067021409dc507502dc15e0a70455d006a831418209f04c024408202f00e5f80628304122084027010407bc5070033019006002af141c00cc06401940c1c507f03801980c803f01835807141ca0558003e41ca0e006a032018a0c104c4001fc0f107283141600aeff078833418209f048ff83c418209f0488183fc1e20d4064830413e091d5e16106702000fe06402f01500a004f026810405e00ed5e17e07f03e00fa07803201840a8041017eaf0e283f81c00cc06402780bfc507e03c41d20de0678330190091042013b5899782fc0ba05701fc0fa06f03501900bc041d4066032018a0c105d02b815a091cb80ba05702b013c09c01f00c004000cbf40ac04e010407b9701740ae056027813806e01f00f00640300077c03bc1d20e406402a2000fd07883b81c80d406683141600910427c03c41dc0e9072032017c0b005782381090007f83f01f00e405f02c015e08e0424001fe0fc07c039017c0b0057827c1090007f83b81bc0d405f02ec16fc507f83f41c00c105f02ec13c09cff07e83041700b004f8246fc02a010007902480c0040019ff07b03c41c80d606a030417d9c0cc0608138099c20ce066030409c04ce2830416e0a004f826411dfc0e006f835419dd40cc065826c1150007f83e41e20ee07203801a80ce06082e01600a9c6c5f908003fc1f20ee07203501820be01b4001fa0f907883b81a00b0,0x198518fa18a41875181c179e175416e316a4163415b7156114d71480141c13c6136d12ef12981234113f10e8109e10790ffc0fbd0f730ef30e8d0e430df90da20d700cff0ca80c5f0c160bc00b0c0a7f0a19098e08f40884080407c5072b06e2065705cd054f04d1046d03fc03a6034002dd02a10258020101c5018900e400570000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x31b155015c09e027803c0090007e83e41e20e006a03301900c506082841230007e83c41b20cc06483141820a004e02441090006082ec1700b004f82465c07f02780f806002f014801ff01980c806281f00aa045db46af07c83841b20d402a013c08203e00f807403200ecb81c408003c41a00c005882b8122020ba45a707c02780f001ebf455507c02b00f002cba455507c02700f001ced46b02aa87141cb0007c83c41c20d406603041220848003e41e20e4070835015e0910426af09701c80dc06402780f806002f01680a404401f0026af2e815541c0060f1077039c1a00cc05802b0153bc0d006282f816e0b0050027c1300910474001fe0f1072035019e0c505802b4109c5066032017409c02080f6000e106a033c1920a004ce802c013a09904882381099e0c905b829813208e043f2035019e0c5058028013a091e28138093f20f106783141820a902080c3811abc19c09e03f817c0a9ac0cba1c5058026412204edd85d02aa04781c80d4060817808203e00f803ae815541f00e003c0183b51abcaa812e037019007c03001780b401c004c6c0b6057027808203fee07203841a80cf066823809dda8d5e5d22aa8260031c504f813b589748aaa09c00e60827413208f0424001840bc050024810407c03c0180080033dac1be0d406082e00f8078c5060828013a09a042c001fe0e406f035019e0be05de783141600a004882172f07141fc0ba057021408203fe7e6af0bf03f81f80f803c01b80c806102a00fa380ec068033419404101e008003a01a00cf3032018e097c681c505b02a0122084037013807c038017e3409b04b82500b605702a00dc04501f00e006002f014ca00ca04501c00c0052008d6265d0b0033019008003f81840bc05402800800331c030814409a04501e008003a014bf40a804c0104073c80cc06403141820a004c824410e084cb813605d02d815c0a801c005b8a0ff07e83941c00d406082735707141980c8aaa1c507f033019007ec1057821407fe20ee07503a01c80d006602c0159c506a8217f01c00d406603041780a004e82501199741980c8062815408b8a0c105782b41540858003fc1dc0e406f035017c0b7,0x18be186517cd173516de167a1624157014f014a41458140c13cd135c12eb123711f81195110b108d10360fdf0f890f330ed00ead0e4a0df10d980cfe0cb20c180bcc0b690b1d0afa0abb0a7f09f5099c095308ef08a6084007a6071b06ec065f05ab055404ad043c03fd0380031a02b60284023802090199017600f900ad00640000) else (0x17e01e20d004f824411c04101cf883901a80cf06282a41400910426502a813e09d048823810c084d606a03401940c005d02b81580a004f82741300910438213fc1e20e707203581a80d0067832418c0bf053028013e09d04c0247c41a80cf06282bc14009d048e5e31b17442580ba05702b015000ccb812c05d02b81580a80066c028013e0990488228109b00a004c825812208acb812e05d02d815c0ac054013c07c030e284b81c00d506602e815c084030013c07c030f106782a414009d048f503a01c80b805b82c0152088f107383381980c9063024409dac438814108083f01e20790208082e887102580ce06602b81580a80277102f007f03c81d00b0041f1073833c1920b905b80df5887101c20c003e01e408202f014c001fe0f107403401600add506282e014009904b4001c20de0680334140099cf06282c015a0a004e8247401980cb06482e41400990488238109e20ee07203801a00cc06483141800b605802bc15009e04e02641220840107883b81d40e406803301920b0057824411c08de4067832416e0b0057826411c08d0426af2aa87141c00cc0640182aa833013c04c00f7283141600a904c8246aa833019004c0245550660260098018cba1c5066032000bc507e03301900ac02080f6e9030414204f017808802400f00255404c824411200600270232e955038a14e037014009e01f00d805c01dcfc1f00e406a033c17c0b704081e0083bb41f00e4070035019e0be05b8204083cfcc6a13607c02fc16c09f03c015c082037013005b901bc0d006783301940c605c826411c0849002200c004802000a0048018009c08d5e0c004001fc0dc06102f014008203e01800831b02d815004101ceb12aa071425c06e01f00c005e02d014803a000ff07c83a01ae0c98003e81840bc05001e008003a01a00a7883241700b00548290123dac2f00fe07c02000e805801bfe83c41c20d006682ec161f20f707203781b60cf05f02ec16e09f04200ebf81ee0de06b034019e0ca050027c13408ecba1c506603200d4066e7e5f80e284001e20ee06002bc12207e03e01e00820318003fc1dc0e406f035016e0af8103f810757174038a14e08e046013c09c03701780b604f020808003a0190076362fc95501800b605702b015007f027810407c03c018008001c0048003e41ce0d7064c001e20ec06803141820afbf05540788300162091036010407c02d010003c0090007c83d01e20e8072033018a0990424001fa0f1067831415a091,0x1c411bdb1b6b1b081a4a1972190f189c184317ed17a41724168c164315e0157d150a1497144013ea1377132012d71280122a11ad10bb10240fa70f4e0f0f0ec60e870e480e090db20d3f0cf30c590bd90b590ab20a2809b9091208d3084607fc077f072906c3066d05d6054c0500044c03e803c602eb021001d3017c00d500570000)) else (if page < 26 then (0x2aa05040bc04f02280f807802000f8074035c08d5e16004001840bc050027808003a019e046af06002000c205f027811408203e01870232e87142c0080030814009e02000cf02357955023c06102a013c08203e00f806400955023c0dc06282f013a085030813c07c02000fd540a082100bc04f022810406e01f00ceec2aa071423c04f01f008003e019d5e0e002f815009e01fe046b032e8714180080030813c08203c0178067811abc0c205a02c8114033550180080037013c08203e01800bc03a01900247009a03b010007c03a0198003fc1c80d406782ec13f55038a11c030813407802000e805000d97438a14106a02000c205e02a012008203c01c007c03a0198e01840b604100f80740338d038a12e06a030417c0bb05c02c815c0a8037010407c030017803b8a0e505e02e016409c04c6ec0e2847809e03e010007c03a01900765d2e8071423c09c02f00f804001f00c803ae8050413809802280f007002000f803c00b8d02820c105d817807c03a01800bc04001f00c803b1a02d813005e01f00e006402f014808003e00ecba1c5070017c09e01fd5c5540e284b823c0e005d82dc13a06e02b013c07c03001780b404402000f806402597038a0d006002e816009e04c024411c06002080f807003700ef402e815501c20de05f82c014209804882380e405e02a010407c03700e8038009c80d0067831417c0af05682465811c01e00c005a024010007402800bc505d82dc15a0a9048cb0078030016809003600bbf45d10e284b02500ac05400f0070030011ff03d01b80bc04101f00f007003001055408c00e005202000f806402800a002460180080024811408202d01480640292e09402b815004f02480f8070030011c001fe0e406a033c1760b782021f1070833c15a099048e5d0e283c41c20cf0500264122081027810758997438a17e066032010007f03e81b809e03ef106783141520a004c8247819ac438814107c03c410006002080c005e02dd005802bc14009d048822358830010007f03e81b80c805e02a010407c03c01c00c3c41920b7054824410be20cf05782741320910426d03501920a004c821f1a17402820d005b02b81500a004e824411c08401f00e006002d0076d83001780bb05b02c815c0aa04f02740758d0afc14106802d815c0a8050027412208e04200f807003001780b405200ef106783141400910470216e016c0a004f026410bc80cf06582e81600af05602a411c084aa813a05d027c13a09b04200f807603201680138a12e070035415c0a004f827410806002780f8061ac428208003f81f40bc04f0228104077e20ea05b82c0152091042e362e884a015c0ac05400dc060008e284041f40de06a03401980ca06002c415c0ac05502a012e08e0426a83141520a004c8247601aa0b7050027c133c507883501a00c00578280132091,0x20421fb51f281e9b1e1b1d811ce71c671bf41ba81b0e1ab51a1b19c4196d18ed182c17d516fa16a3162315961509146213c8137c126d119f109d103a0fbc0f730f1c0e8f0e130d930d150c970c400c2c0be30b560abc0a6609cc097608c20879082307da06ff06750580052a04e1046403ca032502a5024f01dc010300ba00710000) else (0x1c00d0066830015e0ad04f026412208e0420082fc05001800ac0540200082030ff072033c1760b00578213811ac0cba1c50a082000c204f01f008003e00ebf00d006782bc12208802080f6c0080030813c09a02000f8077fc1c80d4068033c19a0c605d82dc11c08401b6340a003901a80cf06603141800a004e826412208402080f8061b0c1fc0e002f813c03fc508f03801aa0b8050026409e03e010007c01dabc1fc0e0054017c0a804f01465d2fc87141740b604c013c08203e01c007c03a019e407083501980c505802b41400910470212000c205e028013407802000e80640198d01820ae02080c75785801fc0cc06402000c2054028013c04001d00cf141c80d406782b814009102080c71a07142820fe070033816c09e04c021009e04101f6340e283801b80cd06082d813c098048820009e04101f00c37419a0c5058028012208ee285001820b0057826010a08002080f0061980c806002000c205e02a01400820380180074033c507282bc13009102080e7901a80cf06282bc15a0a0048f2035019e0c505782a4140091ba011804e02600b004100465c09d04b81740ae05602000dc04f0228104070030d506283041740a004f02741239702820dc05d02b814009e04a02440dc04f02280f807803001046008a038010006402c005d0064830415a0a004e82478a0df06a02f81780bb05c02df58858010006102c014009e0450107f839c1c80d4067831c17c0bb05bfc83941c00d4064031418209802080c38a0fe070035418209802f813c0838d02820c105d82b813005e02780f8074030010007f8a12e07f03901c00c805702b013c07e032018009e03e0186340e285041a80c105d82b815009e04201b809e04101f00e0061c5070833c182091020f3e2aa071425c06e02780f806002f01480123c05e02780f805e02000f806a000ff07c839418a0b7d5e11e07003500a804f01f00dc05e02000f80671a87141fc0e505d010407f9701740b602080fffc1c80be05b82c015e08e0425550e28214098048ee072033c17c0af0548244109ac0cba1c506783301600a904882332f17e41740ae02080ff2e02e815c04101fe3605702780fe04101fe36057027813004101f80631b02b815809e02080fc059c507f83901a80d006782f81760b7056827411c084cb811f06783141800b0057820008203e00f8064011c08d5e6342aa030415e09e04e026012208003081780a004f0228104078038d6265d2e8071413808003081780b405001f00f007002000f8066e8027813809804001840bc05b02800f0041c507f03b81800bf05b02c015e0ad04f027412208c04482139019e0b705802bc13e084ff072033c16e0b005782135798d038a141070030415e09e04e026012206002f010407c019,0x1f491eb21e4c1df61d5c1cf61c921bfb1b2d1ae11a4919e3193c18b2183517f6174f16de163715761520149513f1139a133712d4127b11d4117110a3104c0ff60f920f1f0eaf0e320dc10d1a0c5b0b8d0b430ab60a520a08096e091508d60873083407d1075e071206d30687062e05d505300489039402c60239017a012400ce0000))) else (if page < 29 then (if page < 28 then (0xe283c419e0c905802b415209104765d0e283801980c8060020008203e01c0074033ac0cba1c50b0030010006102080b405201f00eeaf32e9740aaa1c50a0838018008001e00e004001d00cd5409b04b025011c06802d814009104701980c804101f00e006e03001680a403c01d0050012e8155023009c04c00e006e0290100028009e20cf056827c132091c6855409b04b825011e06782d815c0a8027811407c038018008003e0049603b81a00c905c02a412204101780b4019abccba5d02aa87142c00e0060020004001900978839016e0ad0548244109e20e406282ec15a0a904882138a0ff078838419c0c105702472f174425c12c09403fc1a80d006782b81500a004f824410803e01800b65c04f01f00c005e023cba1c50a080f007002000e8064027c5070833c15e09102080ff8a0e106782b813e09102080ff2e871423c0f107083381820ae054827813209101f008003f970aa81c509b04b8258128070830413209102080f80700300168076aa04b025010007883b81a00b001e00e006002d0148077fc1e20e106a033818a0c105702472e07141c20c105602a4138099048810407c030cba5d00e285041a00b0050027813809804882380780380106af32e1740aa81c50a083841800af04f024408203e01c00c005a02900edd0070830015e091040013c08203e01c007402755025c06e02780f805e02d01480135783f80de06402780beaa0300100065022810407c03001680a6aa04a018004101f00e0060029012007403200a0027f83c41c20d006783141600a904278838419e0c5054826412355028205e027811407c03c01c00c005a029010007c03a004e2839019a0c105702b413c09104201075787141fc09e037813c09002f00f65d2bf07140b403700f805c015c50a0833c09e03e01e00ec06002f010007c03b8d81820b6057010406c031e2838419e0ae04c82440820318e04601c20c1048810407601f00e80678418a0c10578244083fe0f1072038419e0c505802b4109c507f83c41c20cf05d82dfc0122041ba05540e2050418009101f00c005a029010007c03bc409d04b00d603e01800b404801aed46af0e202000fe06402080c005fac0ba05540e2038419209e048820009c04101800bc03e01de046882e80710190091027810406002f00ff102820f8070032015c080024010405c01f00ce5d2e8071019009e04e02601000410185d00e2047813c09c04c013c08397838a0e006a03301900ba0540278138084040013c07c0280107142820e5070027813806002780f8078020c6c1c507283801740b605702b013c09c037018009e03e01e00c32e02e816c0ac054020008a04101f00f0070030015007402c00a00468030415a0a004c824411dc80ce06603141820ae0548278132091020e5e32e97e4ba01c50a083f8182080037017809e03e01800bc04001f00ef203301900c506082bc152099048f203841a80cc06483141820990488210083c08cba5d00e2830013c09c040015008203e01e00c0044004cba5d00e285041c009e04e01800a804f01f00f0041dc0d006682ec15e0a904c824411c084,0x234822d7223d21a320ef1fc61f391ef01e081d7d1ce31c8d1c2a1bc61ade1a941a2119ca196618a517ca171616a6160c154b146313c91356130a128a11e31173111d105c0fde0f6b0f050e6d0e140db00d320ce90c790c220c000b590ae80a7509b40927088f080f07a906db0650058204a7045103c702df026f01e50124007d0000) else (0xe283e01e20e006a030416c09d04c82441098d8ba212808003fc1e20e406a031416c0b005702b01220840184001fe0c105b82c013a091d5e65c0e285041fc0e4070035019c0c1057027813a091040013c08203e01c7141f00f107203801a80c005f02ec16e0a904f824410803ad6065d0e283e01e20e006a030017c0bb05b82a413a091d6065d0e283c41a80cf05f02ec16e0ad050824411808ac6c0ae04f027008203f00e65e09b037815c0ac054028013e09d047021008203e01e80e3ab1c0cbf455409702b015006402780f806002f00265c09703fc1a80cf05f82b81580a8050027c10804f01f00c32e03901b80c506002b815a094048821010005e027810407c03800f80737687141f00f1070035415a081020c001fa0f106783141580a9048ff03f41f00f107603801a80cf062830015a09d048f6a3579974ba01c507c038013c098040014009e03e010007ffc1c80d4068033c1920c504b024411c089d5e141070035009e04501f00e004001f00c805801d0007e83c41dc0e406802b0152091e8071731b16a025c0ae05602a013804f01f0070024004ed471735798d025c0ae05602a009e03e00276a3579974c6c5d00e284781fc0ae04f02600a804f01f0080009c08d5e55408f01780a804f01f008003e01900700138a0fe057027810a04101fc001e20e406a032018a0be0578244109cfc1f00e106783141800af04e024410204f020f3f0e283e01c20c10570264122081020c001fe0fd07883901a80d0067032018a0b00570278123e20e407083501980c506082b015209c048c001ec0ee06f030017e0b6057027b8a0c0057826412204101ff141e20cd06082bc13e0910427141e20d505f02d81600af050027c13809804702138a0c10570278132091042010407fe20e006a83381820bb05b827c122084e283e01e20d406082f81760b704f82478a0cc06082d815c09f048810407ffe0f107203781a80c105f02ec16fabc1e20e407003781a80c105f02ec16e07e0307141fe0d0067833417c0bb05b826411dc506002b813e099048810407fe20d806782dc1600ad04c825012208e046e3406002b813209102080fffc1c80e006a033c1900c706002f81760b704f8270130020c6a1c507c03801980c906002f81760b7057027c122041018f141fe0f106783301920be05d82dc15c0ad04f8244109e20e406082dc15e08e0427142c00f807883801a80c806082bc13e09c04c82441000610107c03801a80d006703201820b005702a413c099048823f5798d038a14107283041600ae04f826412208401f00e0061c507c038018209904882178a0c906082bc122041d5e5d008f038013c098030015009e03e011008003a00eff07883901a00cd06082c0153c507f83241820ae0488104063974aa81c50a0838019c0c906082b813c098048813c08203e01c0074032004cba5d02aa07142820e004f027013008402780f807803801071419e0c90608244083abccb8141070030413c098048817c09e04502080f803a012e283c419e09102f813b2e050418205e01f00c005e02000f807403200efe07c03c41c80e006f03601a80cf06683201800af05682a012c091fe07c03c41dc0e006803241800b00548247579740aa81410700278114084027811407c03c0100074018004,0x2528249d23cf2378228321c42110205c20031f421e9b1dda1cf21c7f1c1b1b771ab61a2c19851914186017d31705165e1607158914ef146f13bd133312c2126b1207116210f110740ff60f850f150e7b0dfd0d990d0f0cb60bf80b370a850a2f096308b207f1079a0750069c063905d504e0041f03d5031402ca0230015800ce0000)) else (if page < 30 then (0x65c2aa03801bc0c005702a013e09c04c013c08a04101f00e005bda8d5e5d00e2838018009c04c010407c03801800bc05202400f002bb51abcba01c50b004701c00c0056827013009102080f806002f00f6af2e815f8aaa11c07001f404001d00a76a357974038a16008e038018009c04c020008203e01800bc03d978c6a10007f83b81c80d406782dc0bc03e01e00c804001f00e803a5803c01800bc05a02400e802fe41e20e106a033c132091ed46af32e974838a12e04f013c07c03001780b4052022d6065d2e807142820c805702a00bc04f01f00f007003001680a404001f00e804b5898d038a12e07c830015c0ac054027813804101f00bc01dabccba5d00e283841a80c004f027013209102080f8078030d621c509703e40c803e01800bc05a02900750422c07301e00e006c02400e805c00dabccb81c506002b815009e04e026012208e02080fa000f106a034019e0c505802a410997438a0f1064030015a0a904f027013009104701e357997038a0c806002b815209e04e026012208402080fb1a033c1800b105702a013c091027811408203e0026b10e283301900c005702b015009e04c01900a804101f00f0009974c6c1c50a082b81580a804f027010a04f01f00c00418d019e0c005702b015009e04e013c08a04101f00f0060004d625fa09702b015009e032013c07c03001780132e07142820c005b02b81580a804f026008203e018714122079020c001e20ee068032418a0c1050024407803701800bc05a029f1068032418a0c1054827412208fd0062830415a09d04c024408397038a0f407883bc1d00e4070834019a0c105b82b81580a404f027013209101f00f006000ecb80f807703901c20d4066832018a0c105b82b81580a804f0270132091042010407c03c01b65c08003e01c80e106a03341900c506082dc15c0ac04e0260122084037016008203e0076c332e04041e20c1057013c08203e01e00e003e01d00cd0409a04502080c005a02900e805357030016c0b1057024409e04502080f807001dbf00cf06002c412204f022810407c038017807c0097e01c80e006a033c18a0c00578278138098048821008203e01beae2aa07142820e006002dc15c0ad04f024411a04101f00c003bc507c03901820af04e824408203fe2830415e0a004f024408203fcbc0f107203041600af04f023808203fe2830015e09102080fc039dc0e406082ec1600af0470213701b40ba05782b415609e04e8250123abccb80e006002e816c09e04c020009e04502080f8071fe0f106a030415e0a004f8210083f00f107483901a80cf064831415e09f048f141f00f107083501800af04f8246000c105e02dc15e0a0048f203141820af0540284122084020c001e20d4067832018a0ba05782ac130091044f4832014e0a10488224109fc0f807883b81d00e006a034019e0c506002c0109fe0e406a034019e0c906282d813c0980488238113fc0f807883801a80cf06603141800af04f0270122020ba21c509603fc1c20c00578244100041e283fc1a80c1057027c12204101ff141a80c1057027812204101f80735787141f00e406a030415c09e04882040c004101f00738a0ff06a03301900c1057027c122084040010407c03800e7141fc0f1072030413e091042f141fe0f1072035018209f048f141c20c1057027c122041ff07883901a80c806283041520910427023769ac0cba1c50a0838010004f01f008003e00e,0x26eb261d2542246723e72319223e21da218420d01fce1f0d1e4c1dbf1d411c9a1c291b821ace1a27195918a517e4174a16a3167315b4154414e113b8128f117310bf104e0fb40f0d0e3f0d710d000c9c0c1c0bc50b620ae50a3109c1093708c6086f07ff07670711066d05c905180498042703b60302024301df017b012400a70000) else (0xed46af32f18d8c6a5d02aa04b025011e08c04001fe0e406a033c17e0ae04c01c80c806102a013c09a04101f00f006002e01680a404802000c8048009abc38a0f806a030015c098048810407c02fcba1c507c030015c0ac0540260100078030817809a04101f6af32e87141c80e106a030013a091042010407c030d5e65c0e283501800ae04c024408203e9704b00d603e01e00c005e02d014803bb51abcaa812c09404781c0066027811407c03c01c00c005a029010007c03200e00378833c1920a904e824411dc506a030015c0ad04c024408203ed5e65d2e807142820fe07c83801a80c0040010407c038017807c03200a0047141a80c0057027013009102080fb5798d8ba213609704b02500fe07e83e41e20ee07403901a00a803c013c09004501f00f007003001780b4049978c6a0ff07c83c41d00e406a034019e0c004f810405e02d014fc83c41c80e006f035019e0cc06483141580a904e0244109abc2fc0fe07e03901c00a804001900c005402780f8051ac0d5e65d2aa87141fc0fc0700324180080037019008203e01c00c35783f81c00ae02f815009e02ef907883901c20d4067832418a091042013fe41e20e406a033c18a0c0056827813809804882138a0d4064030015c09102080fbb51abcba011e04f02600c2054027810407c004d6217e04001fc0fa06402f015009e03ed5e17e072038010007f03e81900c005402780fb769974ba41c50a083e01c00ae04f026010007802780f804197025c0b705702b013a07f02f013c08203e01c00c003600ef907883b81a80d0064031415a0910427883b015a0a404e8247e41e20e106a033c13a091cba1c507c83c41a80d0067833019008403f7f83e41e20e5068033c18bf00e9072032018e0a8e7e65c0e283e01a80c005f82b81580a8050027c12208402080f80798d8ba212805b02b81580a802480c38a0f907883901c00de06a034019e0c805802a413008e042010757997438a14108083e01e20e006a032015c09c03c013c07c020,0x16e41505147813b7131012901212110310ad103c0f470ed60d790cab0bed0b390a5e09f8096e08ca086607cc074c06b205f1053004b3046a04140387033102e8020d019a00ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1955 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11244 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000800000000000000000004000000000600000000000000000000000010000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011004100000180000010001080008000400001000000000400120010a0025001621102040010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11245 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11245 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11245 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11245 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11245 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11245 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11245 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11245 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11245 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11245 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11245 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11245 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11245 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11245 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11245 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11245 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11245 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11245 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11245 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11245 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11245 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11245 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11245 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11245 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11245 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11245 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11245 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11245 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11245 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11245 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 35, refAt (1920+i.val)<11245 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1955) : refAt i<11245 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11245, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1955) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11245, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1955
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3784d9800de084200378138800de053e00378659800de011600378290800de051a00378349800de0fae003782c1800de090600378133800de008e00378797800de08b60037822c800de01aa0037832b800de02520037801b80b62008f03d50023c07e4008f09b30023c26ac008f08e10023c308c008f03430023c268c008f0e450023c122c008f0c9b0023c0a54008f001f0023c09ac008d008b84418022e0892008b82228022e0882008b82328022e1bc6008b87778022e1732008b82108022e0542008b814f8022e1966008b811f8022e0472008b822c8022e08b6008b806a8022e0cae008b80948022e006e008b87938022e05b2008b804682112006f02a1001bc0a7c006f04d5001bc1d64006f008b001bc1bfc006f06cb001bc30fc006f0c45001bc18bc006f0037035140b6608ca02d9844180b66089202d9822280b661da60f268094c1194025300d50094c0a840253029f0094c371c02530dcb0094c1d4c0253008d0094c19ac0253068d078d4025605d20095879a802561e620095878f8025608420095827a80256084e00958233802561b520095819980256024a0095814e80252024b01370092c26dc024b09a50092c07e4024b08550092c26cc024b01db0092c1484024b01250094c04a405b304ff016cc105c05b30415016cc076405b301af063d404a603f2012981ef804a6132a01298100804a60aa6012984d0804a615ea012986048268a024b01db0092c07e4024b09b30092c1484024b01370092c26dc024b09a50092c2154024b0c230092c0d0c024b0ce50092c268c024b091d0092c04a4024b084d0092c1414024b01af0092c31e4024b09470092c31dc024b01c304d040256066600958174802561e3e009582138025609ea00958798802561e6a00958441802560892009586d48025608ce0095842a802561e6e0095852b802561e7a0095879f80256088a009585cc8025608ca0095811f80256047200958018802561496009583ac802561b920f268018c36a4006302e90018c08e40063023f0018c220c006304490018c1114006304670018c3c7c006304f50018c215400630f310018c3cdc00630b990018c269400630f350018c0204006301370018c39bc006302a10018c109c00630bd10018c26dc006300eb0018c01fc0063007b0018c295c00630f3d0018c3cfc006304650018c0a7c00630031004ac0254024b07530092c0234024b008f0092c1bec024b04cf0092c19e4024b066b0092c1a34024b00230092c18dc024b04ad0092c116c024b06a5022c4025608420095827a8025608ce009582328025611060095822480256053e0095804a804961b8e012586e48372a012b04a5004ac1954012b099f004ac32cc012b060d004ac1f3c012b07c9004ac2304012b0125004ac0354012b0095016cc10ec05b306e70177404960e260125842a80496123e012582c58049608720125813280496003e0125807d804960b1e012580928122a006308830018c112400630a570018c1084006304650018c0a840063029f0018c00c405b307e9016cc1d4c05b3008d016cc023c05b302e3016cc0b8405b302dd016cc1a3405b30aed0652400c6110600318224800c6088a003182fc800c60c1600318064800c600fe0031852b800c608420031827a800c608ce00318232800c6053e00318659800c60e2600318410800c60f6a0031801880b6609aa02d983ac80b6605c602d9817080b66191a02d9860580b66124602d88018c1194006307130018c03ac0063007f0018c1084006304270018c32cc00630dc90018c3ca400630bc30018c1ab400630ae10018c116400630031036cc2ddc0db108218232820860e26082182338208605420821814f820860132082186b5820860d5a08218570820860f920821804582086006208208199c1e9c0667007d0199c01e406670da90199c3c7c066702e90199c07e4066704270199c13d406670f310199c3cd4066708830199c1124066704670199c215406670f370199c295c06670f3d0199c3cfc066704a50199c111406670b990199c26cc066704210199c076c066704650199c0a840667029f0199c32cc066707a50199c333c0667000b0199c1f4c066703330452c0a74114b09ef0452c1484114b028d0452c229411ab048b046ac265411ab0a83046ac26ac068508a58306822961d7608a581af81a4a0687099501a1c1f5406870413027f40cce0f4e033383d280cce19660333814f80cce1e3e0333821380cce09ea0333879880cce1e6a0333844180cce0892033386d480cce08ce0333842a80cce1e6e0333852b80cce1e7a0333879f80cce08ca0333822280cce17320333800580cce1cba0333800680cce04b20333803f80cce1bc6033383cf80cce087a0333803c80cce199e033383bf80cce10a6033383d080cce01920333817480cce03f2033380ed80cce0542033383da80cce06660343811c80d0e18460343872f80d0e0bfa0343823f80d0e0ea60343830380d0e0872034383db80d0e035e0343813d81472066700c90199c32cc066704650199c1e9406670ccf0199c1ed40667007f0199c378c0667079f0199c10f4066700790199c1dfc066708530199c34b40667000b0199c1e9c066708830199c1124066708d50199c0ccc06870e5501a1c116c06870343045242356196608d5814f8235608ca08d58005823561cba08d5857283cca05d30f1f0174c109c05d304f50174c3cc405d30f350174c220c05d304490174c36a405d304670174c215405d30f370174c295c05d30f3d0174c3cfc05d304a50174c195405d3099f0174c111405d30b990174c09c405d304650174c3b3c05d30cb30174c11a405d3032f0174c18dc05d30b530174c133c05d306390174c120405d307350174c1d6405d307530174c198405d306290174c2ddc05d3046b0174c3d0405d3029d0174c29fc05d308d50174c3d0c05d304890174c180405d302ad0174c0b4c05d302e907a2c10fc1e8b034707a2c0d7c1e8b0a4907a2c01c41e8b007507a2c01e41e8b007b07a2c01f41e89) (ReplayFast.packedGroup 3 0x4782338011e08ca004786e48011e1e4e004782678011e0cd6004787738011e0c6e004783e48011e01360047822d8011e194a0458801bc220c006f0449001bc1114006f0487001bc0d7c006f0485001bc2094006f043f001bc295c006f0465001bc378c006f01f9001bc2e64006f0467001bc109c006f09b3001bc1084006f0441001bc32cc006f0eef001bc00dc008f029d0023c303c008f05210023c116c008f028d0023c26ac008f08e10023c0d0c008f07d70023c160c008f05550023c099c008d00378441800de089200378222800de088200378232800de090e0037852b800de1bc600378242800de1dde003781af800de087e00378221800de104a003780fc800de173200378233800de084e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb990018c1084006301db0018c3b3c0063029f0018c32cc006300790018c01ec0063007d0018c01fc006300810018c03ac006300950018c10fc006304870018c1214006304430018c00dc006301370018c26dc006301250018c3cb40063029d0018c08fc006300310023c011c011703750045c0ddc01170a990045c1f5c0117092302414011e06be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf1f0018c0ba4006301f90018c109c006304f50018c3cc400630f350018c220c006304490018c119c006308550018c3cdc00630a570018c3cf400630f3f0018c11140063) (ReplayFast.packedGroup 0 0x18c36a40063))))))
def a0 : List (Nat × Nat) := [(24,0x1abc38a14106a030015c098048810407c02f), (146,0x8003e41e20e406a033c1980c906002b815809f04e8260122084), (148,0x32e955038a17e097038018008003f81f408203e01800bc05a029), (372,0xd5e1c507c03501800ae04c024408203e), (417,0x8003fc1f20f107703b41d00e406f033016e0ac)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4250045c01f41bdd00398221800e6087e003983d1800e60c1a003981af800e6005e0039878f800e61b5200398233800e603b600398232800e605420039814f800e61966003984da800e61b82003980f2800e6028a0039825e800e60c160039876a800e6137a0039814e800e606b20039819c800e606760039813f82a4a006304a50018c00bc006304670018c3c7c006304f50018c2154006302710018c36a4006301db0018c119400630ecf0018c220c006304490018c32cc006301590018c32c400630dff0018c2f540063049f0018c09440063085f0018c041c006300950018c11a4006306370018c133c006304810018c00c400730775001cc207400730447001cc1e8c007307a5001cc292400730753001cc198400730361001cc02c400730ccf001cc2ffc00730471001cc004c0dc500318767800c61b5200318233800c603b60031878f800c6005e0031827a800c610aa00318659800c61962003180ac800c617aa0031824f800c610be0031804a800c608d20031831b800c6099e00318083800c604a2003186ff800c601fe00318232800c6110600318224800c6053e00318018800e6088e003983a9800e60072008b82448022e0572008b81698022e087e008b81b08022e06b2008b85248022e1c020070801cc36a400730467001cc0564007304f5001cc215400730dff001cc220c00730449001cc1114007300390045c022c012f035902424025603f2009580f38224a01170da90045c0564011704a50045c19540117099f0045c119c011704270045c26cc011702710045c076c011704650045c3b3c011702a10045c32cc011704690045c18dc011704cf0045c1204011707350045c1d64011706610045c1cdc011706290045c1f0c01170b770045c11ac01170c010045c166c0117029d0045c30a408d900398233800e609ea0039842a800e61966003986d4800e603b6003980ac800e6093e003986ff800e6084e00398767800e60542003983d1800e606c20039801c8022e084a008b80388022e053a008b86078022e06b2008b84e58022e17b602e6801cc0944007307a5001cc11940073000b001cc239400730ccf001cc041c007304f5001cc119c007302a1001cc0a7c00730079001cc01fc00730575001cc378c00730259001cc1e7c00730979001cc10f400730265001cc214c0073058b001cc3804007300d3001cc034400730753001cc023c0d0100318659800c6088600318300800c6087e00318305800c60f46003183d2800c606b2003181b0800c60016003183dd800c600e2003183dc800c600f6003183cf800c6087a00318429800c61c020031837d800c604ca003185e981bf2005f04670017c3c7c005f04f50017c2154005f02710017c36a4005f01db0017c1194005f08830017c1124005f04450017c32cc005f0f310017c3cd4005f0f370017c2e64005f0a570017c00c4005f044f0017c197c005f044b0017c111c005f04430017c1804005f043f0017c182c005f060d0017c0d7c005f00710017c01f4005f007f0017c179c005f0de30017c1c84005f079f0017c10f4005f002f001cc269400730137001cc23340073097d001cc02741931002f8018800be089e002f8225800be088e002f8221800be087e002f8300800be1e6a002f8441800be0892002f86d4800be08ce002f878f800be09ea002f842a800be1e62002f879b800be14ae002f8232800be1966002f8222800be1732002f8306800be06be002f8038800be00fe002f86f1800be0f3e002f821e800be0c16002f8138800be0cbe002f803e800be0bce002f8017800e60e420039803c800e60f4e0039838d800e6084e00398150800e6053e003983d2800e61da20039876d800e60016003983dd800e617a2003983d0800e610a6003980a0800e6199a0039825d800e60cf60039804b800e60072008b80068174a00630f350018c220c006304490018c36a4006304670018c3c7c006304f50018c215400630f310018c3cdc00630a570018c111400630b990018c1084006304270018c11940063029f0018c32cc006304a50018c3cf400630f3f0018c0ba4006300310045c12240117043f0045c182c0117060d0045c1e9c0117035f0045c01c4011700c90045c03ac0117008b004ac0494012b029d004ac08fc012b0239004ac0b64012b0637004ac025405bb04d5016ec1ad41b8d02d9826780b66090202d9839b833e2012b0465004ac32cc012b045b004ac025405b307b50023402561e4a0095805c802560cd607348045c3cd4011708830045c112401170da90045c119c01170f1f0045c13d4011708550045c3cc401170f370045c295c01170cb30045c111401170b990045c00c4011704890045c18340117035f0045c01c40117007d0045c182c011703470045c10fc011707a70045c0ba4011701f90045c109c01170f3d0045c3cfc011709b30045c076c011704650045c0a840117029f0045c1e94011707bb0045c022c012b09ef004ac1484012b028d004ac1714012b0693004ac1c34012b0583004ac1e7c012b0341004ac10f4012b0853004ac3014012b04bb004ac00341cb9008b81af8022e08ca008b86598022e0f4a008b83dd8022e199e008b80388022e01d6008b80648022e00f2008b83d38022e1106008b82248022e053e008b814e8022e047e008b811c8022e0f6a008b86f68022e1b8e008b80238022e0c6e008b872a8022e099e07528023c109c008f02710023c1194008f0cb30023c116c008f04590023c3c64008f0f1b0023c2ddc0cc1003186d4800c61e3e00318174800c603f200318213800c609ea00318798800c61e6a00318441800c6089200318233800c610aa0031879b800c614ae0031879e800c61e7e00318252800c6088a003185cc800c6136600318210800c603b600318232800c61966003180188011e084a004780388011e053a004781a68011e06be004784978011e0a42004780928011e090e004783068011e0bf2004783d28011e199e004780058011e006e004784ca8011e196a0a82801bc2bec0915) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8d878f8023609ea008d842a802361b52008d8213802361366008d82108023603b6008d8232802360542008d86598023602b6008d80fe802360b96008d86e0802360796008d824f802361716008d828f80236053a008d860f8023604a2008d827e80236073a008d820980236051a008d821280236076a008d81d68023604c6008d81cd8023600f2008d803e802361422008d82bd80236090e008d8306802360f4a008d83d1802360912008d866780236001606a0801cc00c400730f1f001cc00bc007300ff001cc119c007304f5001cc215400730421001cc109c00730da9001cc076c00730465001cc220c00730449001cc0a8400730443001cc18040073043f001cc1834007307a5001cc002c007300390046c04f4011b0f370046c23bc011b0d710046c309c193900398232800e60c0200398221800e6087e003983d2800e6001600398018800e60c1a003981af800e6005e00398233800e61e3e0039827a800e610aa003986d4800e6084e003984d9800e604e2003980ed800e61d9e00398150800e6053e00398148800e61966003983d1800e60072008d8045802360c16008d876a8023606b2008d81a3802360662008d819a80236066e008d80468025e011e009780388025e00f20097803d8025e00fa0097803f8025e0f9a009783628025e0afe0097879d8025e1066009782768025e019a009787728124201170da90045c32cc0117015b0045c172c011703cb0045c127c0117029d0045c09440117) (ReplayFast.packedGroup 0 0x2361106008d822480236088a008d859380236088e008d80178023608ce))))
def a1 : List (Nat × Nat) := [(23,0xe283501800ae04c024408203e), (24,0xd5e1c506a030015c0ad04f024408203e), (27,0xc6c5f92e802d813005e01f00e006402f014808003e00e), (28,0x1abcc681c506a030015c09e048810407c030), (35,0x76b357997438a17e07f03f01c00c906002000c805e02a010407c038), (69,0x7703801a00c906002a413c09c04c824411c04101f00c005e02d), (70,0x6350e283501800ae05602a413c09c048810407c030), (74,0x3e41e20d00678324132087), (364,0xe046ed32e87142c00e0040013c040019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f004dc01f40137007b004dc01dc01370255004dc110c01370601004dc25f401370603004dc1bf40137060d004dc182c01370de3004dc034c013706c5004dc1bfc013706fb004dc30ac01370ae306fb4025e08ce0097827a8025e10aa0097809c8025e0ad2009784d28025e08420097845a8025e17ae009781fb8321a00730467001cc3c7c00730427001cc00bc00730031001cc04e400730d5f001cc32cc00730da9001cc37cc00730883001cc112400730445001cc2c9c007302a1001cc32ac007304f5001cc2154007309a5001cc03fc007301db001cc145c00730421001cc12e40073039b001cc1fe400730c27001cc01c40073007f001cc26cc0073039f001cc0764007301b5001cc1ccc007301b7001cc06ac007309e3001cc129400730655001cc119400730e6b001cc3c1c00730c17001cc0f3c0a710031878f800c6005e0031807f800c608ce0031827a800c610aa003186d4800c6084e003184d9800c60842003180ed800c608ca00318441800c6089200318222800c6196600318018800e60072009781348025e12ea0097852b8025e1b66009783a08025e126a009785ea8025e093e009780fe8025e0b96009781e58025e0f4a009783d18025e164e009781288025e09fa009781ce8025e0736009785c58025e0a3e009783f68025e053a0097860f8025e199e009781cf8025e0826009782948025e076a009781d68025e0776009785088025e002a009780468025e0c4e0097812c8025e0a36009780f38025e12fe009787018025e135605368046c32cc011b001d0046c01e4011b05670046c0d4c00dd00398252800e60caa003984cf800e61e3e00398017800e601fe00398233800e609ea0039842a800e61b5200398213800e6136600398210800e603b600398232800e61d9e00398441800e6089200398150800e619660039801c80236088e008d822580236011a0097809e8025e074a0097879b8025e11de0097879f8025e0a2e009786138025e146e009780d78025e193e0097804a8025e04fa009782348025e0c6e009782678025e0902009784af8025e08ea0097839b8025e016e009783748025e08d6009781ef8025e03d2009785168025e0d06009781fc80762011b00390046c111c011b00310046c3c7c011b002f0046c03fc011b0da90046c119c011b04270046c26cc011b04210046c076c011b04650046c3b3c011b08830046c1124011b04450046c0a7c011b0cb30046c2c9c011b008d004bc025c0137009b0068c122401a3043f0068c183401a3060b0068c1e9401a307a30068c0d1c01a303590068c333c01a300710068c01ec01a300c90068c034402a301f900a8c079c02a3009500a8c147402a3059300a8c074c02a301ab00a8c268402a309a300a8c0a2c02a3022b00a8c04a402a30dbf00a8c2f8402a30a4b00a8c1adc02a30c0f06fd404a605420129814f804a60ea60129819b804a6011e0129837d804a60afe012981bd81a0201a3029f0068c11a401a302fd0068c292401a307e906df4026e1106009b82248026e088a009b85938026e088e009b82528026e08ce009b82138026e1366009b82108026e04e2009b82328026e0882009b814f8026e1966009b80688026e090e009b84128026e090a009b81ac8026e00e2009b803d8026e00fa009b803f8026e0102009b80648026e01d6009b865f8026e1dde009b82348026e03f2009b80f38026e012a009b828e8026e0b26009b80e98026e0356009b84d08026e1346009b81458026e02a2009b81158026e1e5e009b822d8026e1506009b86dd8026e08b2009b81318026e0252009b83978026e013602dd83d480b760dce0c448131c0a7c04c708330131c249c04c700b90131c1e1c04c70c4500f2408ae079e022b811c808ae0ef2022b811581f5203cb0dcb00f2c30940ea5015182138054608ce015180f3805460b26015184d0805460516015186598054611060151822480546088a0151859380546090a015181ac8054600e20151803f8054600fa0151803c80546090e01518223805460896015182108054608ca0151814f80546199e01518005805461a5a015182ba8054610660151812e8054604b2015180a88079618e601e58241807960fae01e583508079606ee01e5804981b7201a308830068c112401a304450068c2c9c01a304470068c129401a306550068c267c01a304670068c109c01a309b30068c108401a304f50068c119401a302a10068c32cc01a307a50068c1e8c01a30ccf0068c002c01a300d100f2c109403cb007100f2c0a7403cb0c0f00f2c0d2c03cb0c2700f2c3bd403cb046d00f2c2a0c03cb01f900f2c106c180500d18232803460f4a00d1800580346088e00d18667803460f4600d1844180346089200d1822280346164e00d1823380346053e00d186598034600f200d1803d8034600fe00d18052803461b6e00d182ba803460efe00d18696803461bc600d182418034604b200d1812e80346152e00d18009803460f3e00d1821e8034610a600d186dc8034615ca00d180688079602a201e581ac80796173e01e582348041a02a304f500a8c109c02a3046700a8c07e402a301e700a8c0f3c02a3009500a8c147402a306a700a8c164c02a3051b00a8c213402a301ab00a8c268402a303af00a8c268c02a30151043f4041e0016010782528041e0c6e010783e18041e099e010782408041e0e6e0c348068c108401a304f50068c109c01a304670068c119401a304450068c182c01a305f90068c122c01a303a90068c033401a301f90068c079c01a300950068c147401a306a70068c164c01a3084d0068c06ac01a309a10068c268c01a30151043f4033608d200cd816f803360fd200cd826a803360f860bc2804bc00c4012f0039004bc0234012f0883004bc1124012f0445004bc2c9c012f0447004bc00bc012f0467004bc1194012f0ecf004bc1104012f0da9004bc32cc012f0145004bc3ba4012f0ef1004bc32bc012f043f004bc121c012f0485004bc11a4012f0425004bc1224012f063d004bc01fc1ddd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2984d1800a604fa002984af800a6065e002985a9800a61abe00298659800a61be600298441800a6089200298222800a6164e00298655800a60ff200298613800a600e200298040800a600fe0029803b800a6035a002984d0800a6051600298282800a604b2002981c3800a6049e00298128800a613c600298130800a6094a0029832a800a604b600298138800a608ca0029814f800a60f4600298551800a6013600298524800a6005200d3830d8034e05a600d38275830ba01a301390068c1ccc01a301db0068c0f3c01a307730068c08e401a30c17029c400a6065e0029831b800a616a600298267800a60eb2002983a9800a60c62002983e1800a6087200298389800a60052058a804dc02040137) (ReplayFast.packedGroup 2 0xa6007200298767800a61b5200298233800a61e3e0029827a800a610aa00298017800a60062002984d2800a601fe002980ed800a602720029828b800a608420029825c800a6073e002981cd800a6054200298213800a61366002980ec800a6036a002980d5800a6036e00298068800a608d20029831b800a6099e002983a9800a60eb2))))
def a2 : List (Nat × Nat) := [(20,0xd5e5d00e283501800ae04e024408203e), (24,0x6af0e283501800ae04f024408203e), (28,0xd5e65c0e283501800ae04e024408203e), (70,0x11f060020008203e01e007403400c), (75,0x1c5070836c1b00d406803281920c005702b01540a804f826412e091), (77,0x31a17402820d005b02b81580a8050024411c084027812008a04101f00e006001e00e806002400a), (102,0x1abcaa81c509703e01980a803c013c07c03001780b405000e), (104,0x1f20f107403781b00d6067832819209f04d026412208e), (131,0x76a3579974aa81c50a703800c804f017807c036017), (148,0x65d0e284a00d403801800a4048005), (242,0x32e955038a12e037013c07c03001780b405200e), (277,0xff07c83c41dc0eb07403781b60d804f0264110086)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b0017c09a4005f0da90017c119c005f029f0017c0a84005f00290017c069c005f09b30017c2e24005f08550017c0fa4005f03ef0017c068c005f01a50017c0f94005f01db0017c3b3c005f02910017c32cc005f002f004ec3704013b03cb004ec03f4013b049f004ec146c013b0031004ec25d4013b0bdf004ec13f4013b0763004ec2684013b0aa7004ec133c013b0a9f004ec2b3c013b0637004ec08e408d1008b81508022e0052008b81f68022e07d2008b81f58022e053e008b80d18022e034a008b82338022e08ca008b87678022e1106008b82248022e088a008b86d48022e1966008b804580276013a00d180688034e164e00d3806980646088e0191861e806460ec60191855680646099e0191831b8064608d2019181e7806461102019180a8806460cd60191855a80646032201af8244806be09b201af821f806be0c1a01af81ac806be0f4a01af83d1806be149601af86df801c20323029500c8c133c0323063700c8c32cc03230ed300c8c24f40323007f00c8c116c0323007100c8c08640b71015180a280546048a05e08069c220c01a704490069c111401a70b270069c119c01a704650069c0a8401a7029f0069c32cc01a704430069c180401a70ed50069c10fc01a7060b0069c1fa401a700870069c2ac401a707a50069c0d6401a7030f0069c002c01a700710069c01fc1dd500d1804e80346011600d1823380346005200d185c48034610aa00d181508034607d200d181f780346053e00d180d380346034600d180d2803460ece00d1813b803461b5200d180ed8034608ca00d1844180346089200d186598034602b200d1865880346012e00d1824f80346088e00d1871680346088600d18300803460c0600d1837e80346184e00d1821f803460c1600d183d2803460f4600d180058034619de00d1844e8034606c200d183dc8034600e200d183cf8034600f200d1803d8034600fe00d1804080346087a00d1837d8034610a60df0804ec022c013b0467004ec00a4013b0b89004ec2154013b029f004ec0a84013b01a7004ec068c013b01a5004ec1d9c013b0277004ec220c013b0449004ec1114013b0ee3004ec30f4013b0763004ec2ab4013b0097004ec2c9c1db1009787678025e0ec6009782678025e0c6e009782348025e155a0097823c8025e0cf2009786d48025e08ce009780ed8025e08ca009786598025e02b2009784e58025e1392009783f88025e053a009781048025e0472009781028025e084a0097822c8025e16620097822d8025e08e60097807581a9201170da90045c119c0117029f0045c0a84011700290045c069c011709b30045c2e24011708550045c0fa4011703ef0045c068c011701a50045c0f94011701db0045c3b3c011702910045c32cc0117015b0045c00bc01170dc10045c0f2c011700fd0045c127c0117051b0045c0944011700310045c2f7c011704fd0045c2684011703870045c2a9c0117039d0045c0e6c011705ad0045c2b3c011700390045c2ca4011707630045c133c01170a9f0045c18dc011702390234400e609be003980c8800e6045a074c8018c170c00630395042f400be1b52002f80ad800be08ce002f814f800be0542002f8014800be034e002f84d9800be1712002f842a800be07da002f81f4800be0346002f80d2800be0ece002f81f2800be03b6002f8767800be1dba002f83b1800be1dbe002f8267800be17be002f831b800be1342002f8234800be079a002f8440800be0f2a002f80fd800be0442002f8122800be159e002f82db800be154e08768014c36a4005304670014c076c005304650014c0a840053029f0014c32cc00530f1f0014c13d4005308550014c00bc005300ff0014c00a40063044f0018c112c006304470018c110c006306010018c10fc006300390018c00c4011709a50045c04e401170df30045c31fc011705690045c32ac011705170045c18340117060b0045c09440117035f0045c01c40117007d0045c01fc01170c710045c378c011708cd0045c1e7c01170ebd0045c25f40117043d0045c1e8c0117009d064c400c61e3e00318014800c6089e00318225800c6007200318223800c60e3600318017800c608ce0031827a800c610aa003186d4800c603b600318232800c6053e003180188022e17aa008b879b83b6a00730447001cc119c007304f5001cc215400730da9001cc09a400730975001cc37fc0ee900318014800c6089e00318225800c6088e00318221800c6087e003183d1800c606c200318232800c60c02003183d2800c600160031838d800c6005e00318233800c61e3e0031827a800c610aa003186d4800c6084e003184d9800c603b600318150800c6053e00318659800c6006200398305800e61daa0039876d800e606b200398658800e6093e003983dd800e60f7200398038800e60f3e0039803c800e600f60039803f800e601020039821e800e610a60039875b837c200630da90018c076c00630dc10018c1ae40063008b0306400a61e3e00298017800a601fe00298233800a609ea0029842a800a6084200298213800a61b52002980ed800a6054200298018800a6134a0029809c800a60a2e00298014800e6146e00398463800e6035e00398627830b200530f1f0014c00bc005300ff0014c36a4005304670014c076c005304f50014c2154005300310014c04e4005305170014c109c00530d5f0014c0a8400530cab0014c37cc005309a50014c1294005309b30014c1084005304650014c3b3c005308830014c1124005304450014c110400530cb30014c2c9c005304b90014c0e7c0053039d0014c0e6c005301d90014c1fe4005305050014c06d4005301ab0014c06dc00530c270014c268c005300710014c09f40053007b0014c01f40053007f0014c0324005300390014c112c005300970014c0344005304690014c18dc005309290014c18f4005304cf0014c12040053095f0014c2494005307530014c1cdc005300b70014c00a401a706390069c1e7401a70e590069c2ae401a704870069c379414fd) (ReplayFast.packedGroup 3 0x9d81af802760016009d81ad802760f76009d83dc8027600e2009d83cf8027600f2009d803e80276087a009d82ba802761a5a009d842980276001a009d812e802760872009d844f802760a82009d819c8027604ce05808045c0e9c011703dd0045c12dc011703a30341400be1b52002f8233800be053e002f8150800be0052002f80d3800be1366002f85c4800be10aa002f80d1800be034a002f81f3800be03b6002f8767800be1106002f8224800be1966002f8045800be04d2002f80178027614ae009d83ba80276088e009d83b180276099e009d831b8027608d2009d84e5802760fe2009d811c802761392009d810280276159e009d824f802761342009d82648027603b2009d80d98217a005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xecf004ec056c013b0c67004ec2f54013b0141004ec0444013b0525004ec2174013b00f9004ec022c013b0bdf004ec2684013b0aa7004ec071c013b0281004ec2b3c013b009d0068c111c01a307630068c133c01a306370068c11a401a303cd0068c08e40f29009d8127802761966009d8221802760c02009d821f802760c1a009d83d2802760f4e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29f004ec0a84013b0029004ec069c013b09b3004ec2e24013b0855004ec0fb4013b03e9004ec0fbc013b03eb004ec068c013b01a5004ec0f94013b01db004ec1194013b) (ReplayFast.packedGroup 0 0x4ec00bc013b0da9004ec119c013b))))))
def a3 : List (Nat × Nat) := [(20,0x7141a80c0057024408203e), (23,0xe2830015c09e04e024408203e), (24,0x2e015a0a904b824411a088), (28,0x7141fe0eb05d82dc15409a), (69,0xdc05802b415209d04a024411808b), (75,0x6af32e87141c80cc064030015a09e048810407c030), (78,0x1c506002b815209e048810407c030), (168,0xf907883841b80d8067826412204f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f004bc0a84012f01a7004bc1d9c012f0277004bc119c012f01db004bc1194012f0ecf004bc0a44012f0cb3004bc110c012f0601004bc10fc012f060b004bc1e8c012f07a7004bc0d84012f0345004bc01c4012f0077004bc01ec012f007f004bc0324012f00e1004bc03ac012f0efb004bc378c012f0469004bc1e7c012f09cb004bc1fc4012f043d004bc0a74012f0239004bc08fc012f028d004bc0814012f045b004bc1164012f065d004bc2684012f0669004bc0354012f06a5004bc3be4012f0287004bc33a4012f0b5f004bc023c0921008780148021e001a008783d98021e1d9e008781508021e1b52008780458021e088e008780438025e02720c848045c0a84011703ed0045c0fa40117029f0045c068c011701a50045c09dc011704650045c32cc011707630045c2ab4011704cf0045c19ac011704f30045c18dc011704690045c0f34011707950045c0a74011702390045c08fc011704250045c116c011704590045c03ac1e35008784418021e0892008782228021e010e008b85938022e0052008b80068022e0f66008b81308022e08ce008b85c48022e10aa008b81508022e07da008b81f48022e0ece008b813b8022e1b52008b80ed8022e08ca008b86598022e0886008b83008022e087e008b863f8022e00e2008b803b8022e0192008b80458025e079a009783ca8025e03f60097849b8025e053a0097811c8025e052a0097877b8025e08b6009783348025e01aa07f68045c1294011706550045c267c011704670045c3b3c011702a10045c36a4011704690045c18dc01170ef70045c12040117029d0045c39941145008786d48021e02b6008780148021e001a008783d98021e0ece008782528021e0542008781f68021e07d20087814f8021e034e008780d18021e034a008785c48021e08ce008782328021e1d9e008786598021e1be6008786f58021e1bd2008781d38021e0dde008785ec8021e00e20087803f8021e0192008786348021e005e008782348021e098e008787338021e0c6e0087867d8021e11fa008782ff8021e0576008781878021e014e0ab88017c0f34005f01fb0017c24dc005f096703784003608ce000d8014800361712000d842a800360542000d81f78003607d6000d814f800360346000d80d2800361b52000d80ed8003608ca000d8767800361106000d822480036088a000d865980036005e000d80068021e04d2008785ea8021e010e008b852b8022e0eea008b840e8022e1732008b845d8022e07ba008b82238022e0f4a008b80a08022e0d06008b861e8022e0ec6008b86678022e04ba008b84218022e099e008b82b98022e0c6e008b803c8022e08d2008b84e58022e053a008b811f8022e00de008b81b181162010f02690043c119c010f029f0043c0a84010f01a70043c26cc010f0b890043c2154010f03ed0043c0fa4010f03ef0043c0fac010f01a30043c0694010f03e50043c076c010f0c670043c0504010f01110043c1494010f085d0043c022c010f09750043c2f7c010f07630043c2684010f04cf0043c2a9c010f06370043c2b3c010f04690043c08e4010f03cd03ca40036005e000d8150800360052000d81f68003607d2000d81f580036053e000d80d180036034a000d81f28003608ce000d8232800361d9e000d8441800361b52000d865980036001a0087809e8021e010e009782238025e0ec6009782678025e0c6e009782348025e079e009780a88025e0d760097851a8025e0d12009784408025e0cd6009781ea8025e07be0097807b8025e156a009782418025e08b2009782d68025e01e60097810c8025e084a009786468116a010f04670043c00a4010f0b890043c2154010f002f0043c36a4010f01db0043c0034010f0bd50043c025c010f009d0043c0a84010f029f0043c068c010f01a50043c1194010f0ecf0043c32cc010f04430043c1804010f0edb0043c10fc010f060d0043c182c010f07e90043c021c01a3008f0068c2ac401a307a50068c0d7c01a303590068c0c3c01a3000b0068c01c401a3007f077340036012e000d804e80036005e000d8150800360052000d81f68003607d2000d81f580036053e000d80d3800360346000d80d2800361712000d83b38003604ee000d8232800361d9e000d8441800360892000d8222800361b52000d8659800361732000d800680346187a00d183b180346155a00d18267803461db200d1831b8034604da00d181a68034606be00d1849780346187600d1823480346090e00d18306803460bf200d1831280346047e00d183d280346108600d182448034619de00d182a380346150200d184ca800da001b009d0006c220c001b04490006c1114001b0b990006c025c001b002f0006c0a84001b00290006c0fb4001b03e90006c1d9c001b02770006c1194001b0ecf0006c0a7c001b0da90006c32cc001b04470006c110c001b06010006c10fc001b060d0006c182c001b07a50006c1e9c001b035f0006c002c001b07bb0006c01c4001b07b90006c01e4001b007b0006c01f4001b007f0006c3b44001b079f0006c20cc001b043d0006c214c001b00d10006c33bc001b05750006c34b4001b000d0069c3c5401a70f390069c11a401a7045b0069c08e40f5d00d1865980346088e00d18221803460c1a00d181af8034600e200d1803f8034600f200d18232803460c0200d1800580346005200d183b380346094a00d1832a80346133e00d181508034607d200d181f58034604ee00d18233803461d9e00d186d4803460b9a00d180a0803460bc200d1857380346048a00d18696803461e2a046c804bc0274012f002f004bc097c012f0467004bc00a4012f0b89004bc2154012f0767004bc1294012f02a1004bc0fbc012f03eb004bc0a7c012f01a7004bc068c012f01a5004bc09dc012f0da9004bc076c012f0465004bc220c012f0449004bc1114012f0159004bc22ec012f00970068c2f5401a301410068c111c01a30b990068c110c01a3043f0068c1e9401a30cef0068c39a401a3029d0068c272c1ccd) (ReplayFast.packedGroup 3 0xd381e2814ea01a304470068c110c01a3060b0068c180401a301f10068c1ebc01a30eff0068c180c01a308bf062040266013200d183348034612fa00d183d78116a013b0345004ec0d1c013b0cb3004ec0a74013b023f004ec32e4013b0459004ec3104013b030d004ec16741b89009781508025e053e009780148025e0346009780d28025e08ce009782328025e1d9e009786d48025e19660097804b80276088e009d83b180276155a009d8267802760c6e009d8234802761396009d814e802760472009d811f80276084a009d822d8027608b2009d80758027616e20cac804bc36a4012f0159004bc021c012f0883004bc1124012f0445004bc2e64012f0029004bc0034012f07b3004bc0984012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9980758026600fa0099803d8026600ea0099803b8026604c2009982338026608ca0099814f80266088e00998221802660c020099821f802660c1a00998305802660f46009983d380266068e009981a2802661de60099877e802661d7e0099823480266013a0099804c8034601a200d3822d8034e181e00d3806a8034e0af200d384be8034e052a) (ReplayFast.packedGroup 0 0x26619660099844180266089200998222802661732009985938026600e2))))
def a4 : List (Nat × Nat) := [(6,0x7141800ae04f024408203e), (23,0xf907a03c41b00b605802b81520a4), (67,0x1c506002b815209c048810407c030), (69,0x197438a0f107003541800a903c010407c030), (75,0x38a0c005702b4138098048810407c030), (76,0xd5e65c0e283d01e20e006c03301900c005702b015009f04e026010807802a010407c030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbad0014c28c40053084f0014c31f4005304270014c1d0c00530f0d0014c082c08d9002581508009607d2002581f6800960e3200258267800960c6e002582348009608b60025811c81e52001b00070006c1eac001b04470006c220c001b04490006c345c001b0da90006c056c001b04670006c076c001b0ecf0006c0a84001b000d0012c10fc004b04890012c0174004b00250014c151400530bad0014c28c40053084f0014c31f4005307430014c082c005304270014c3c34059900258441800960892002584bd8009617820025868b800960542002586d5800961ca20025816680096048a0ee08006c220c001b04490006c001c001b0d150006c0d6c001b0e710006c0d84001b07ab0006c111c001b0da90006c056c001b04670006c076c001b0ecf0006c0a84001b0cb30006c1e94001b005d0006c0024001b05450006c2eb4001b0a310006c3744001b0ee10006c0a7400d900098441800260892000984bd8002617820009868b800260542000986d5800261ca20009818380026048a0ee08003c0a84000f00290003c2e24000f03eb0003c0fbc000f03e90003c0034000f00090003c04dc000f00070012c31bc004b01050012c049c0aad000780048001e0542000780148001e07d6000781f78001e001a0007809b8001e1176000784418001e0892000786d48001e08ce000786338001e14ae0007845e8001e125e0007812f8001e0f66000785c48001e10aa0007814f8001e0346000780d28001e04ee000780ed8001e08ca000787678001e088a000781488001e04aa000786598001e1732000780388001e00ea0007803d8001e00fa0007803f8001e0106000786478001e004a0007861e8001e0ec6000785568001e099e0007833a8001e0cee0007804e8001e0c6e000782418001e08d2000780438001e087e000782438001e090a000786398001e0912000783eb8001e0c76000780108001e1dce000780498001e000e0097824781622010f0ecf0043c0a84010f029f0043c00a4010f01a30043c0694010f0cb30043c36a4010f02910043c1194010f04670043c076c010f02770043c0fac010f03ef0043c2e24010f08550043c0024010f000d0043c04dc010f08bd0043c319c010f08bb0043c220c010f092f0043c1124010f0a570043c1114010f0b990043c01c4010f00750043c01ec010f007d0043c01fc010f00830043c1ecc010f0c8f0043c0094010f07630043c133c010f06370043c11a4010f0c3d0043c2ab4010f009d0043c120c010f04f30043c19e4010f03ed0043c0fa4010f07a70043c292c010f0e6d0043c1224010f04d90043c1834010f0087004bc0a74012f0c0f004bc03cc012f045b004bc1164012f07af004bc1ac4012f096b06484021e1966008784858021e11fa02f88012c22ec004b029f0012c111c004b06050012c1c84004b0c710012c110c004b06010012c177c004b02510012c0ce4004b043f0012c1834004b060b0012c008c004b05170012c155c004b07a70012c0d1c004b05e70012c0934004b025d0012c15fc004b0a070012c2bbc004b03510012c02b40ea90009801480026001a000983d9800260ece000982528002605420009814f800260346000980d28002608ce0009844180026089200098222800261b520009800480096004a0087852b8021e0eea0087840e8021e1be6008782238021e0f46008783d38021e1732008786fe8021e053a008784e58399a004b000d0012c00a4004b02a10012c0094010f013906424009600120025801480096001a002583d9800960542002581f68009607d20025814f800960346002580d2800961d9e00258441800960892002586d480096004a008784ba8021e126a008783b18021e0f46008783d38021e099e008781ad8021e0c6e008786fe8021e08d20087814e8021e079a07948012c0024004b02690012c00a4004b000d0012c1ecc004b07670012c1294004b02a10012c0fb4004b03e90012c0a7c004b01a70012c068c004b01a50012c2e24004b02770012c1194004b0ecf0012c36a4004b0cb30012c37ac004b0de90012c0e9c004b06ef0012c2f64004b002f0012c11a4004b04c70012c399c004b06370012c01bc004b04810012c0324004b06290012c23f4004b05ff0012c0aec004b030f0012c029c1571000980068002604c200098233800260052000985c48002610aa000981508002607da000981f480026053e000980d3800260346000980d2800261b52000980ed8002608ca000987678002611060009822480026088a0009865980026010e000980048009604b60025809c800961be6002586418009618de0025859380096184e002581278009600e20025803d8009600fe0025804080096012e0025822380096187a002583b180096155a00258267800960cf20025831b8009608d2002581e78009611020025844380096052a0025812680096004a0099852580266087e009986448122a004b024d0012c1114004b0c370012c39b4004b04d90012c186c004b002503724025e01020097803d8025e0886009783008025e0c060097837e8025e087e009783068025e0c160097845f8025e0c8a0097804d81e8a001300870004c00a40013000d0004c1ecc001302a10004c0fb4001303e90004c0a7c001301a30004c069400130b890004c1d9c001302770004c119400130ecf0004c220c001304490004c1114001304410004c36a400130cb30004c2e64001300970004c2c9c001300710004c01dc001300750004c01fc001300990004c30f4001307630004c2ab4001304cf0004c19d4001306770004c19e40013066b0004c18dc0013079d0004c11a4001300d10004c10fc001304870004c1214001304890004c3b9c00130e6d0004c001c001300090069c2ee401a708530069c123401a7047b0069c234401a708b701b2403460cf200d1826780346088a00d183d1803460f4e00d18525803461cda00d182448034609b200d1830680346116e00d1846880be2013b0679004ec133c013b0443004ec1804013b043f004ec292c1cd9) (ReplayFast.packedGroup 3 0xd877080036053a000d84d280036000e000d8137800361106000d822480036088a000d865980036088e000d868c800360886000d83818003609be000d866180036087e000d863f800360782000d8593800360f46000d83d38003600da000d851980036068a000d803a80036109a000d83cb800360a4e000d812c800360246000d82b5800361346000d81268003610f2000d8550800360a4a000d84d0800361366000d808482f7a00130da90004c056c001300070004c119c001301db0004c3b3c001308830004c1124001302a10004c345c001307ab0004c2f04001304470004c0f040013044b0004c113c001304a50004c19540013099f0004c00940013000d0004c00ec001300090014c15140053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8784418021e0892008782348021e0c6e008782678021e0f96008780148021e087e008782448021e0e8e0087868d8021e00aa0e768014c112c0053044f0014c1294005304650014c32cc005307a30014c1e9c005303610014c0d6c005302d90014c032400d9000d86d4800360542000d82338003603b6000d80ad800360012000d808a800360e12) (ReplayFast.packedGroup 1 0x21e001a008786d48021e0542008782338021e03b6008780ad8021e00120087808a8021e0e12008787708021e053a008780038021e1bba008781378021e1d9e))))
def a5 : List (Nat × Nat) := [(3,0x38a0c0057024408203e), (4,0x1c506002b815209e04e0260122041), (6,0x197038a0d406002b815209c04c0244082030), (18,0x32e87141e20d505c02a40fc078), (20,0x1c08cba5d00e2838018009c04c0200082030), (67,0x7141f00d406002b815209c04c0244082030), (78,0x35898d0bf412e05702b015006402780f8060004), (104,0x6b131b174038a12e08e04601980c805702b015009c04c01900c204f01f00c0040004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9983d3802660f46009981a28026606c2009987678026608d20099815080266053e009986598026607c600998712802660c1a009981a3802661d7e00998779802660c1e0099818e80266063e00998524802660b3a0099833d8026609760099849980266067a057c8049c0d14012703610049c3b3c012704690049c18dc01270da90049c119c012701db0049c0a840127029f0049c32cc012705e90049c13d4012706210049c06a4012707090049c129401270c310049c0564012704810049c01b40127060d0049c01d401270ebf0049c22dc061d000d8003800361d9e000d8441800360892000d8150800361b52000d868b800360f56000d85e080036088e000d80068024e07d2009381f68024e0e32009382678024e0c6e009382348024e08b6009381e28024e043208808006c001c001b07ab0006c111c001b08830006c1124001b097b0006c2f04001b0d170006c0024001b026f0006c36a4001b04670006c076c001b000d0049c016c01270093004cc1514013300d3004cc357c0133009b004cc026401ef0489021f4034e085200d3821383c32013705a9004dc0f140137044b004dc113c013704a5004dc0ea401370467004dc0a8401370da9004dc26cc01370f21004dc16cc01370097004dc1ffc0137045b004dc2a0c013706370014402661b52009980038026604de0099800480266110600998224802661a2e009985e08026612f6009983d580266088e009980068026608ce0099802d8026601260099822580266089e00998252802661ce2009981b0802661a2a009982328026600ba0099804c8026e0852009b85068026e1366009b804b8026e08b6009b81658026e1506009b831b8026e099e0cec804cc002401330883004cc112401330445004cc1e9401330485004cc36a401330007004cc09bc01330d17004cc2f040133097b004cc1eac01330447004cc003401330467004cc016c01330093004cc16a4013303c5004cc112c0133044f004cc129401330d15004cc39c401330345004cc0d84013303a9004cc2e64013301db004cc0a840133029f004cc32cc01330f0d004cc109c013309b3004cc3c84013305b3004cc344c013307ff004cc025c013302c9004cc2a0c01330ebf00364025e13560097811c82c62012704670049c2154012703c50049c0ea4012704e90049c076c012704650049c0a84012709b50049c36ac0127045b0049c18dc012704cf0049c1f2c012709b30049c3c8c012703e30049c2dbc012701d90049c19f4012709450049c2e9402dd005b84418016e0892005b84bd8016e1782005b81508016e053e005b80d48016e1ca2005b811c832d2001b00070006c1eac001b04470006c112c001b044f0006c1294001b06550006c220c001b04490006c39c4001b03610006c3454001b097b0006c2f04001b0d170006c1114001b00090006c2e64001b026f0006c119c001b04650006c3b3c001b0da90006c32cc001b04690006c22bc001b06370006c26ac001b020b0006c36ac001b0b190006c133c001b05450006c0a74001b07cb0006c357c001b02d90006c032400d9000980038002604de000986d48002608ce000980ed800261d9e000984418002605420009814f8002602b60009800480036022a000d838480036001a005b81f28016e034a005b80d18016e034e005b83a78016e1366005b86f58016e0782005b85198016e17be005b84268016e1342005b85538016e03e2005b802d8024e0fe2009382098024e082e009380438024e1a320093856f8024e004a009383008024e00ae04828043c137c010f079703a64016e08ce005b80048016e0542005b86d48016e02b6005b80ed8016e022a005b83848016e000e005b81378016e001a005b83a78016e0782005b85198016e109a005b814f8016e034e005b84d98016e07ca005b80d18016e1bd6005b80d28016e17be005b84d08016e154e005b80f88016e1106005b82248016e088a005b85938016e0ece005b82528016e0caa005b86ee8016e1d9e005b86598016e098e005b84578016e14fe005b802f8016e010e02b88006c0a84001b0da90006c056c001b04670006c076c001b00090006c0454001b07090006c001c001b0ddd0006c3b3c001b08830006c1124001b0cb30006c2694001b0ee10006c0a74001b000d002dc00ec00b7093b002dc018400b70489002dc180400b7043f002dc111c00b707a3002dc1e9c00b70087002dc016c01270f0d0049c109c01270dff07954016e1b52005b80fd8016e079a005b80ad8016e04de005b84418016e0892005b81508016e00ae005b802d8024e0dea009382418024e14660093843b8024e0752009383668024e0f2e009383838024e1346009382938024e10f2009384d08024e084e009382018024e131a009382978024e02d205388043c1804010f04470043c112c010f044f0043c119c010f04650043c0a84010f029f0043c11a4010f03050043c0bf4010f06370043c0224010f00a70043c133c010f06290043c3474010f025106b2400361b52000d81508003608ce000d80ed8003602b6000d800480036022a000d8384800361dc2000d80038003604de000d8441800360892000d80068021e010e009380fd8024e0472009380498025e087e009782448025e0e8e0097868d8025e00b20097802a8025e00be0097843b8025e0752009783668025e08b6009783838025e13460097831b8025e10f2009782678025e0f9609a08049c36a4012702a10049c119c012701db0049c056c012700090049c0454012707090049c3b84012700870049c08e4012701fb0049c0f340127000d0049c0a74012709a50049c001c01270ddd0049c09bc012708830049c112401270cb30049c1e8c012707a70049c00a4012703610049c0d140127035b0049c18dc0127006d0049c116c012700750049c017c012700570049c016c012706f50049c180401270a330049c21dc012704830049c1e5c012703a90049c1b34012705270049c1c1c012709a30049c0964012708790049c15ac012709a10049c09340fcd) (ReplayFast.packedGroup 4 0x49c001c0127026f0049c220c012704490049c1114012700090049c2e64012704670049c0034012701150049c3774012704470049c110c012707750049c1c0c0127060b0049c10fc012707a30049c1e9c01270093004cc0d1401330361004cc18040133005f004cc016401330d19004cc137c013309a5004cc36a4013301db004cc119401330ecf004cc0a84013309b3004cc0264013708af004dc0c9c01370655004dc12940137075d004dc1d9401370701004dc026c01ef0273007bc108401ef0b6f007bc197c01ef01d9007bc1bac01ef0f09007bc0a7401ef059902e34026e064e009b84d98026e06c2009b81d48026e134a009b86598026e07c6009b81908026e0162009b83738026e0656009b841e8026e1346009b82958026e0356009b80918026e03b2009b82938026e04ba009b80968026e160e009b83c18026e0402009b81138026e053a04f8804cc36a401330467004cc26cc01330007004cc09bc01330883004cc112401330445004cc002401330b99004cc003401330115004cc377401330447004cc110c01330775004cc1c0c0133060b004cc10fc013307a3004cc1e9c01330093004cc0d8401330601004cc016401330d19004cc2694013301db004cc32cc01330b19004cc0a740133006d004cc026401370421004dc38a41ae50099803e8026600f60099803a8026600ee009986d480266134a009984d98026616320099811b80266087e))
def a6 : List (Nat × Nat) := [(4,0xe2830015c0a904e0260122041), (6,0xe2830015c09e04e0260122041), (45,0x38a0f9078835019e0ae04f021408203f), (67,0xe283e817c0bb055027c10c084), (73,0x197038a0f807203501800ae04e0260122041), (75,0xff07c83c41dc0d406782f81760b7), (105,0xcba1c507c83c41ca0d4068033c10807e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb990000c119c000304650000c0004005304290014c109c005307cb0014c2534005300d30014c19ac0053068d0014c303c0053005f0014c12240053043f0014c1e8c005307a70014c3554005300a70014c02a405f10001823380006134a0001813780006110600018000800a61a360029821f800a60052009b802f8026e00ae009b824181802005304670014c26cc005303c50014c13a40053044b0014c113c005304a50014c1954005302a10014c0264005306370014c133c00530029004dc120401370749004dc0a74013700f3004dc2164013706c3004dc106c01370065004dc20bc01370b6f004dc283c013701d9004dc29ec1345006584ca81482000304670000c26cc000304e90000c112c0003044f0000c1294000306550000c2694000308830000c1124000304450000c2e640003026f0000c119400030cb30000c137c000303a90000c1b34000300970000c268c0003027d0000c04bc0003083d0000c149c00030a830000c0964000301210000c000400cb043f0032c122400cb005f0032c026400cb06c30032c18dc00cb03630032c133c00cb04810032c257c00cb006d0032c1cdc00cb00b70032c032412090001822580006089e0001825280006150600018441800060892000182228000617320001814f800061966000183d1800060f4e000180148000606c2000181a2800060c6e000180368000608b60001822c8000600ee0001803a800061bf20001802f800060b3e000182b5800061a8a00018244800060c1600018000801960cf60065821c801960b2e0065805a8248200770093001dc112c0077044f001dc129400770061001dc003400770467001dc269400770007001dc377400770115001dc220c00770449001dc111400770009001dc2e640077026f001dc36a4007701db001dc119400770ecf001dc0a8400770cb3001dc1bd400770747001dc22ac0077043f001dc182c007707a3001dc1e9c00770361001dc0d14007700d3001dc26cc0077009b001dc026400770269001dc00ec00cb093b0032c019401ef0637007bc292401ef0709007bc186c01ef0f0d007bc0b6401ef04cf007bc120401ef0271007bc030c01ef00c1007bc1d4c01ef082b007bc165c1be900d381508034e053e00d380d48034a0137043f004dc1e8c01370361004dc1e9c0137044b004dc113c013704a5004dc195401370467004dc269401370da9004dc076c01370ecf004dc32cc013709b3004dc026401370637004dc133c01370029004dc12040137029d004dc03cc013709cb004dc3394013706c3004dc183401370a0d004dc2a0401370475004dc1484013708d1004dc000c0137028d004dc00cc0e190099822d802660472093e8049c01840127000d0049c119c012709a50049c001c01270ddd0049c0454012708830049c1124012704450049c002401270b990049c09bc01270da90049c076c012702a10049c0a7c01270cb30049c111c01270d190049c110c012706010049c1dd4012707030049c137c012703a90049c10fc0127060b0049c01640127005f0049c1e8c012707a70049c1b34012703610049c0d14012709a30049c04bc0127083d0049c149c012702590049c024c01330429004cc109c01330757004cc06a401330f0b004cc2e3c013304a5004cc25dc01330a83004cc093c0133006d004cc19ec0133007504994024e000e009381378024e08ce0093808a8024e134a009383668024e1346009380978024e0a4e0093812c8024e07520093826f8024e107a0093813e8024e078a009386ee8024e1b52009380ed8024e13660093804b8024e0126009984bb802661832009980e2802660c9a0099833e807620127045b0049c18dc01270da90049c119c012701db0049c0a840127029f0049c32cc012705e90049c13d4012706210049c1c2401270b430049c129401270ceb0049c056401270a830049c15b40127007506be40186001a0061823380186134a00618003801861bba0061844180186089200618222801860012006185cc8018604de00618232801861d9e0061815080186053e006186d480186196600618234801860c6e0061826780186012600618225801860e92006183e5801860e6a0061849280186089e0061822a80186094a00618240801860e6e00618314801860132006186198018601360061801d80186127600618030803de0eea00f7840e803de055a00f7815c803de05fa00f781f1803de157200f78524803de068a00f78713803de018600f78060803de05ee00f78458803de19c600f7867581caa01370469004dc18dc013704cf004dc1f2c01370925004dc11540137026f004dc119c01370c33004dc112c0137044f004dc119401370735004dc129401370481004dc18a401370737004dc267c013709b3004dc220c01370449004dc32cc01370029004dc10fc01370489004dc346c0137005f004dc22bc01370b19004dc08dc0137046b004dc0d8c01370905004dc032400d90099822580266089e00998234802660c6e0099823280266099e0099839a802660c520099839b802660f96009984928026608aa009984cf802660ea60099844180266089200998222802661732009981378026608ce00998659802660dea009983a38026611560099845780266087e0099830580266175e0099811b802660f46009983d38026614920099814e8026608d6009981b080266068a0099867e8026619da00998610802660d3e00998060802660c360099819f837d201270ecf0049c11a4012706370049c133c0127000d0049c119c012709a50049c001c01270ddd0049c220c012704490049c1114012700090049c2e640127026f0049c1194012702a10049c36a4012704470049c3464012704430049c1804012707750049c1c0c0127043f0049c017c012707a30049c1e9c012703610049c024c01330429004cc109c01330757004cc0ffc01330401004cc2d04013304a5004cc195401330481004cc22bc01330629004cc082c01330b19004cc08dc01330a89004cc3554013306eb004cc029c061d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298221800a60c02002983ba800a6087e0029802f800a60f4600298457800a606c2002980f8800a615d20029814e800a61aaa00298375800a6014e030e8000c119c000300070000c003400030ddd0000c0454000300090000c36a4000301db0000c3b3c000308830000c1124000302a10000c0184000300930000c00ec000303c50000c0004005302690014c24ec00530a570014c1dd4005307090014c272c005305a90014c08e400530029004dc100c01370405004dc349c013703a9004dc0f4c0779002984d2800a60542002984d9800a60fe2002981f1800a6040a00298367800a61342002984d1800a6035a00298331800a603b2002980a6800a6038a084c8000c220c000304490000c11140003) (ReplayFast.packedGroup 2 0x2983b3800a6094a0029832a800a60e9e0029814f800a60542002980d3800a60346002980d2800a604ee00298441800a6089200298222800a6173200298137800a608ce00298232800a608d200298263800a60c6e00298267800a609020029838c800a60c5200298223800a61a32))))
def a7 : List (Nat × Nat) := [(0,0xe283501800ae04e0260122041), (20,0x38a0f807703801aa0c005702a013e09c04c01e008203f), (50,0x10007e83e41e20ee07403901a00b7), (76,0xed60f907883b81c80de06a02f80fc078), (105,0x65d0e283e41e20e506a034019e07e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb90001c1e94000707a30001c1e9c000702830001c26d4000703610001c0d1400070ccb0001c1b4400070d7b0001c0994000700030003c303c000f00bf0003c126c000f0dcd0003c260c000f05f50003c01e4000f00810003c33cc000f03370003c0d9c000f06d70003c107c000f075b0003c0124000f0ae30003c0014000f0a970003c03641285000382338000e1b52000380ed8000e0542000380008000e041e000380ab8000e0e860003808b8000e0e12000385b68000e0f4e000381a28000e08ca000387678000e1966000384578000e08da000381948000e05a2000381528000e0caa0003822b8000e0f3e000382528000e09460003821e8000e0e36000383ae8000e10a6000385048000e1992000383c68000e049a05188000c220c000304490000c001c000300010001c003400070003001dc38bc00770bc1001dc2dd412f5000d8767800361106000d815080036053e000d86d480036034a000d80d18003607d2000d81f6800360e9e000d800480036026e000d845e800361a32000d838c80036099e000d831b8003608d2000d81e2800361102000d810c8003608b6000d856f8003600ae000d8241818020013074f0004c0a84001303ed0004c0fa4001308830004c112400130d170004c1eac001304470004c1c64001304cf0004c18dc001304690004c116c001303c50004c08641101000380008000e000e000382338000e0542000386d48000e00060009808a80026026e000984d280026192e0b508001c0004000700070001c09bc00070da90001c119c000701db0001c119400070ecf0001c220c000704490001c32cc00070d170001c1eac00070bc10001c25ec00070d150001c111c000704df0001c0f54000703a90001c0d6c0007044b0001c113c000704a50001c000c00130f0f0004c016c001303c50004c034c00130d410004c26cc001300990004c025c001306370004c00a4001304cf0004c0b64001300c90004c0024001b000d001dc01b400770a57001dc357c0077010b001dc2bdc1ce5000d86d48003604de000d8441800360892000d85e08003612f6000d80ed800361a2e000d83d580036088e000d8069800361366000d804b8003600b6000d822580036089e000d8252800360caa000d81508003606be000d81b1800361a26000d83618003602b209de8004c215400130da90004c3c3c001301db0004c056c00130f3707814000e0896000382278000e094a0003832a8000e133e000381ad8000e0002000380038000e04de000386d48000e08ce000380ed8000e08ca000387678000e1106000382248000e1966000382348000e115e0003831b8000e1356000381058000e1b560003858c8000e099e000382408000e053a0003811b8000e0e92000383e58000e1cea0003839b8000e19f2000382358000e10aa000386888000e0192000381b18000e14ae006c8000c001c00030ecf0000c220c000304490000c0a8400030da90000c000400070e2b0001c38bc000704470001c345c00070bc10001c0f0c000700030004c0fa4001303ed0004c1c64001304cf0004c18dc001304690004c116c0013021904404000e000e000380008000e1c56000382238000e0896000382278000e094a000384418000e0892000387178000e1ce2000384bd8000e17820003868b8000e04de000386d48000e08ce000380ed8000e0542000386598000e0006000987788002600b6000980698002610aa000984d980026012e0009822d800260c6e00098240800260012000d801480036001a003b8134800ee14ae003b824f800ee1e26003b804a8217a0053029d0014c2a0c00530a810032400360896000d8227800361106000d8224800361a2e000d822d800360c6e000d823280036099e000d839a800360c52000d839b8003606c2000d84bd8003608ce000d865980036001a0029815f800a606b200298036800a601920029820e800a6120a00298058800a6059e0029850680b22001b044b0006c113c001b045b0006c18dc001b04650006c133c001b07350006c18a4001b07370006c1294001b06550006c0d84001b04670006c32cc001b005d0006c0b54001b03590006c01b4001b00c90006c35d4001b09050006c0c04001b0a0d03614002607520009826f80026078600098274800261b52000980ed8002602b60009807e8002611ba000980fd800260a86000983f88002618ca0009842680026076a0009820982d92000700070001c000400070e2b0001c111c0007044b0001c113c000704a50001c19540007099f0001c220c000704490001c38bc00070bc10001c25ec000703a90001c0f0c000704e90001c39c400070d170001c09bc00070da90001c119c000701db0001c119400070ecf0001c32cc000704690001c22bc000706370001c26ac0007020b0001c36ac000707510001c2c64000704cf0001c1204000709a30001c0a74000702370001c1d24000707cb0001c1cd4000707370001c18a400070abf0001c11ac000708550001c2414000709a10001c38c4000700c30001c038c000708d90001c11d400070d130001c000c001300cf047b40006000e000186d48000608ce000180ed8000608ca000187678000611060001822480006088a0001815080006053e0001800480006173200018006800061bba00018000800a604ee002983b3800a6034a002980d1800a6034e002981f4800a607da002983a7800a6136600298014800ee078a003b8440800ee0432003b810d800ee1342003b801d8017e0e32005f82678017e0cd6005f82798017e0c6e005f822d8017e181e005f802f8024e09120093821f8024e0f46009383d38024e00c2009386aa8024e04d20093852b8024e040a07f08030c029c00c300a9017c400ee094a003b8441800ee0892003b8222800ee1732003b8232800ee088e003b868c800ee0886003b8300800ee0eea003b821f800ee00be003b83d1800ee0f4e003b822d800ee1686003b831b800ee0c52003b801d80186053a006182ae82a0a00770361001dc3554007706eb001dc029c0621) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5190006c3a5c001b093901f14001e08ce000786d48001e0002000780ab8001e05420007808b8001e03b6000783848001e041e000783a18001e1af6000787678001e08d2000782258001e089e0007831e8001e0c6e000782678001e124a0007822a8001e0ea60007839a8001e12ca000782328001e1106000782248001e088a000786598001e1c9a000786e18001e1b5a000785938001e00de0007803e8001e1d26000783d28001e0f46000783d38001e1b0a000786b481e22000709650001c20b400070da90001c119c000701db0001c0a84000700010001c083c000701570001c1d0c000701170001c1c24000704650001c0a7c00070cb30001c111c000704430001c180c0007043f0001c25840007) (ReplayFast.packedGroup 2 0x770c0f001dc32cc00770363001dc1bdc007700eb0037400360542000d860d800360482000d853e80f8a000f00030003c36a4000f04670003c076c000f02a10003c0004000f020f0003c055c000f07430003c045c000f07090003c26ac000f00070006c1514001b))))
def a8 : List (Nat × Nat) := [(0,0x1c506002b8122041), (1,0x32e07141f00d406002d813c09c04c024408203e), (3,0xe283fc1f00d406002d813c09c04c024408203e), (4,0xe283c41aa0ae04f01e008203f), (6,0x7141fa0f107203841a80d006782ec160084), (20,0x37683f81f20f107703901c00d005d82dc102041), (29,0x3a01abc18007f03e81b80c805e02a010407c038), (48,0x3301900ae030814409e02e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58650800161902000580a280016093e00058107800160e86000584d5800161af6000585b680016000a009381f18024e189a009386ff8024e1dc2009386498024e09fa009381198024e046e009383c28024e0736009382948024e03560093829b8268a000b01db0002c083c000b01570002c1d0c000b01170002c1c24000b09ab0002c2db4000b0d7b0002c0424000b01cb0002c0744000b01cf0002c2134000b05b10002c1e14000b05610002c06c4000b02330002c14dc1345000386d48000e08ce000380ed8000e0542000380008000e041e000380ab8000e0e860003808b8000e0e12000380018001618ea0005808880016112a000580028024e13220093824e8024e00b6009380368024e1296009383198024e029e0093825f8024e1342009383328024e1e260093826d8024e070e089a8036c119c00db08950036c076c00db02a10036c083c00db01570036c1d0c00db01170036c1c2400db005f0036c154400db0d1f0036c331c00db04ef0036c23a400db092b0036c108409fd005f82338017e112a005f80ed8017e0542005f81078017e02ae005f83a18017e022e005f83848017e0da2005f84e98017e0722005f86838017e109a005f80958017e16d6005f80e08017e082a04fe802dc076c00b7020f002dc055c00b70743002dc045c00b70709002dc35ec00b70239002dc18ac0091000586d48001608ce00058000800160006000581508001618ea0005808880016112a000580a08001603b6000581078001602ae000583a180016022e0005838480016000a005b84a58016e1a06005b80a78016e031e005b874c8016e0a46005b80df8016e1d3a005b81f18016e0a92005b81048016e03da005b85b48016e1cc6005b831f813ea000b0da90002c119c000b00010002c000c000b02a10002c31d4000b01110002c2254000b01410002c076c000b020f0002c055c000b07430002c045c000b07090002c001400b70e99002dc06fc00b70e9b002dc2c7c00b706d102a84001612ca000587678001608d20005831b80016099e000586d48001608ce00058000800160006000581508001618ea0005808880016112a00058126800160282000584168001603b6000581078001602ae000583a180016022e000583848001608ca00058659800161af60005874b8001607c6000581398001611a60005802480016053a000580028016e0896005b839a8016e124a005b82278016e08aa005b82528016e133e005b82408016e08d6005b839b8016e0c52005b84828016e06c6005b8064801ba000b04690002c18dc000b04650002c111c000b0005002dc110c00b70aa5002dc10fc0f490049808b8012603b6004980ab801260e1200498107801261dc20049874e80126125605228002c111c000b04430002c10fc000b07a70002c1e94000b06030002c2584000b06050002c0d74000b09650002c1194000b029f0002c32cc000b006f0002c3aa4000b00750002c33cc000b065f0002c1534000b00ad05e24000e1b52000382338000e03b6000381508000e0002000381078000e02ae000383a18000e022e000383848000e0006000584a580016029e000580028012613220049824e801261e420049800380126097e004982a2801260ac604fe8002c119c000b00010002c045c000b0da90002c055c000b020f0002c000c000b02a10002c076c000b07090002c1d0c000b094b0002c053c000b05230002c340c000b0cb30002c0014009305450024c127c00930e990024c3a5400930d510024c353c0093039d0024c10840093073f0280400161d9e00058234800160c6e000582678001608ce0005800080016022e000586d48001602ae00058107800160006000581508001603b600058384800160e86000584a580016029e000582918001604ce000580c7800161a06000584168001608ca0005814f800160522000581418001600920005860780016000a005b82258016e0e6a005b83ac8016e124a005b82278016e08aa005b82528016e1252005b83168016e133e005b83218016e00ae005b82358016e0dee005b801d8016e01d2005b81a58016e06b6005b844c80aba00af01db002bc0a8400af0743002bc090400af0b21002bc29f407c50005860780016196600058223800160c0a000582218001606ba0005821f800160f4a000583d1800160f4e0005805f80016002a000581a28001606b600058425800161b9a0005803b8001600f2000580418001619fe000583ec800160ba20005821b80016083e0005835080016085e000583ed8001615c6000581b7800160022000580028015e135e06588024c11a4009306370024c133c009304650024c0a7c00930cb30024c22bc009302bd0024c0b44009302a50024c0b34009302b50024c0c2c009304550024c1954009303610024c0d140093035b0024c0054009309250024c1294009304a30024c111c0093071b0024c1d74009304430024c10fc0093079f0024c10f4009308530024c2b6400930cf10024c282400930cff0024c10bc0093001d0024c1e2c0093006f0024c165400930ac10024c037c009304a90024c03d40ac9000386d48000e08ce000380ed8000e0542000380008000e041e000380ab8000e0e860003808b8000e0e12000380018012613220049824e801261e4200498003801260a8a004986a7801260a32004982b18012607c60049827f8012601f607388003c091417c9000386d48000e08ce000380ed8000e0542000380008000e041e000380ab8000e0e860003808b8000e08ca000387678000e1966000382348000e12ca0003831b8000e099e000380018001e08960007839a8001e0eb2000784928001e089e0007822a8001e094a000784948001e133e0007800380126115e00498316801260c860049801d8012608d6004983f6801260092005782a28015e093e0057874a8015e1aa2005786a78015e0842005780848015e0e7e05008024c119c009301db0024c0a840093020f0024c055c009307430024c045c009307090024c26d40093000d0024c154416d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d307954001608ce0005815080016022e000580ed8001602ae000583848001619420005864080016028a0005824f80016020600058107800160e860005823280016000a009384a58024e1a06009380a78024e031e0093874a8024e0a46009386bf8024e0212009380e58024e039e0093827d8024e109a009382d88024e08320093808e8024e0a06009380e98024e03620093829b8268a000b04670002c0a84000b01170002c076c000b01570002c1c24000b0ca10002c3204000b01450002c127c000b020f0002c1d0c000b00050049c3a6401270e950049c108401270d7f0049c042401270b1f0049c1cfc012705510049c36040a01000582338001605420005808b8001603b6000580ab800160e12) (ReplayFast.packedGroup 2 0x2c119c000b01db0002c0a84000b020f0002c055c000b07430002c045c000b07090002c1194000b0c810002c3284000b01450002c040c000b049f0002c00140127049d0049c0744012703e30049c20bc01270c490049c0254012701e70049c147401270c4d0049c217c0127))))
def a9 : List (Nat × Nat) := [(1,0xe2835018009e04c024408203e), (2,0x1c507883501800af04f0264122020), (3,0x7c83c41c80e106a02bc122084), (36,0x4001e20d4067832018a0ba0578260122089), (43,0x38a0fd07883b81c20d406782c0122084), (45,0x1fe0f9078835019e0c50578260122089), (47,0x1c507f03f01e20ed06002ec16c0af04f027412208c), (54,0x1c507f03f01e20ed06002d815e09e04e826012208c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f006fc1d0c01bf00af006fc07fc01bf049d006fc331c01bf0205006fc04d401bf09a1006fc231401bf092b006fc136c01bf09d9006fc0e4c01bf049504dc4033e041e00cf808b8033e03b600cf805a8033e09fe00cf827e8033e082e00cf85538033e026a0434805ac055c016b0153005ac0814016b085f005ac148c016b014b04d0401be0dde006f83b3801be094a006f832a801be0542006f814f801be0346006f80d2801be04ee006f8232801be1966006f8234801be098e006f831b801be099e006f8240801be0e32006f8314801be0c0a006f8692801be06ba006f853f801be115e006f847e801be00de00b58187802d6019200b580538261a00db020f0036c076c00db01930036c07c416d9000781508001e053e000780018001e0346000780d28001e1b52000782338001e03b6000780008001e041e000780ab8001e0e860007808b8001e196600078003801b61322006d824e801b6016a006d80368033e022200cf80858033e146e00cf86538033e09fe00cf81c8812fa00db02a10036c119c00db00c30036c055c00db020f0036c076c00db049d0036c264400db03ef0036c0fac00db029f0036c068c00db01a50036c0f9c00db07430036c045c00db07090036c225400db00af0036c08e400db0acf0036c01b4019f0b6d0067c18cc019f014f0067c063c019f04db0067c148c019f04bf0067c3aac019f0387027d4030e0b9a00c380a08030e048a08ca805ac055c016b020f005ac076c016b049d005ac0fb4016b03e9005ac0f94016b0743005ac045c016b0709005ac0044016b0545005ac127c016b087b005ac1464016b00af005ac08e4016b01ff005ac02d4018706330061c053c0187018f0061c136c018705230061c12fc018703870061c054c09f500b582a8802d60da200b58495802d6029200b582db824da015f01570057c083c015f01db0057c1274015f09910057c045c015f09930057c272c015f092b0057c12fc09fd001180ab80046041e001180ed80046093a001184c8800460e860011808b800460e12001182e680046139200118122800460c92001183298004609fe0011846580046097e0011820b800461d360011821a80046112a001180a78004609fa001181c381ce2000f02a10003c0a7c000f00030003c068c000f01a50003c1d9c000f02770003c36a4000f00010003c055c000f04670003c076c000f04650003c3b3c000f0cb30003c11a4000f04c70003c18dc000f08750003c0d6c000f04cf0003c1c64000f0ab10003c111c000f04430003c10fc000f07a50003c1df4000f0a090003c001c0023025f0008c3abc00230e530008c01e4002300110057c026c015f006f0057c343c015f024d06bb4026e1d9e009b82348026e0c6e009b80018026e0ece009b82528026e0902009b82678026e0e32009b82238026e0886009b832a8026e08ce009b86d48026e0002009b81078026e1966009b814e8026e181e009b87338026e01e6009b86098026e0c1a009b81af801c2002300010008c097c00230eaf0008c000c002307670008c1294002306550008c0a84002303e90008c0a7c002301a30008c069400230da90008c055c002304670008c32cc002305cd0008c0504002306250008c2a1c00230c510008c30ec00dd000781508001e053e000780018001e0346000780d28001e1d9e000782348001e0c6e000782678001e15620007843a8001e08ca0007838c8001e088e000782218001e087e000783d28001e14120007813b8001e0ece000783be8001e098e000781ad8001e094a000781968001e08ce000780008001e022e000786d48001e03b6000780ab8001e0e12000781078001e1966000783d18001e06c2000781a28001e000e001182a280046093e001182408004610f60011828c8004604a20011813780046049a00118488800460f1a0011805780046002205f28003c000c000f0ecf0003c11a4000f06370003c133c000f07190003c111c000f04430003c10fc000f07a30003c0d84000f02a10003c0a7c000f01a30003c0694000f0ab10003c21d4000f04650003c2824000f02770003c1d9c000f077d0003c0d6c000f04a50003c1954000f00010003c119c000f0cb30003c377c000f0e4d0003c394c000f007900374000e0002000386d48000e08ce000380ed8000e0006000780038026e02720c808003c36a4000f02a10003c119c000f00010003c000c000f00b70003c2694000f01db0003c083c000f01570003c1d0c000f01170003c1c24000f0d050003c024c000f009b0003c1084000f0007005a402de026e0c74805ac076c016b020f005ac055c016b0743005ac045c016b0709005ac2254016b0101005ac06e4016b00fb005ac21ac016b01bd005ac27fc15a10007808b8001e03b6000780ab8001e0e12000781078001e0e8600078003802d6093a00b58625802d6040a00b5827e802d61e5600b581c381ce201370da9004dc0004013702a1004dc119c01370117004dc076c01370157004dc1c240137020f004dc1d0c01370003004dc024c01370007004dc1274013709a5004dc0f8c01370f03004dc0744013701c9004dc2254013709b9004dc0e4c09b5009382338024e03b6009381508024e041e009380ab8024e0e860093808b8024e0e12009384d28024e16da009380c98024e13f2009387518024e1d32009387528024e07c60093849c8024e0266009380988024e0126009b844a8026e0212009b80e58026e039e009b84a08026e109a009b84dc8026e1342009b81cb8026e0362009b82918026e1346009b820c814da012704670049c0a84012701170049c076c012701570049c1c240127020f0049c1d0c012703e30049c24e4012707250049c3a64012700490049c3a6c012705490049c148c01270093004dc29a4013709b9004dc0e4c0137040904d34024e112e0e048001c0a84000704670001c0004000701170001c36a4000701db0001c055c000707090001c083c00070cb30001c0014000700030049c09bc01270eaf0049c377c0127086d0049c097c0a89) (ReplayFast.packedGroup 3 0x786d48001e08ce000780ed8001e0002000781078001e02ae000783a18001e022e000783848001e1d9e00078003801be1a0a006f83d9801be13f2006f8036801be00de00cf806f8033e026e00ce806fc055c01bf020f006fc076c01bf049d006fc264401bf0117006fc1c2401bf0743006fc01b401bf0d05006fc2b4401bf088f006fc02d401bf00af006fc13fc01bf042d006fc07fc01bf04bf006fc16dc01bf093704954033e02ae00cf81078033e03b600cf824e8033e132200cf808b8033e0e1200cf83a18033e00da00cf86828033e019e00df844a8037e015e00df80ff8037e01be00e3827f8038e085a00e3825f8038e0b6e00e3849b824aa01bf0117006fc076c01bf0157006fc1c2401bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7090037c001c00df0ca10037c000c00df06370037c133c00df07190037c111c00df04430037c10fc00df07a30037c0d8400df08750037c390c00df07670037c32cc00df0cb10037c370400df060d0037c182c00df07890037c0d6400df0dcf00384001e0542000780018001e07da000781f48001e053e000780d18001e034a000781f38001e07ca) (ReplayFast.packedGroup 0 0x37c119c00df02a10037c000400df01170037c36a400df01db0037c055c00df))))
def a10 : List (Nat × Nat) := [(1,0x1c506a0300122041), (3,0x1c50600260122041), (8,0x7c83c41c20d506783301900c50578278138091), (54,0x7f83c41c80cf057827c122084), (55,0x1da838a0e10600278122041), (73,0x1c507c03c41a80c0057827c130091), (77,0x38a14007c0380180091040810407c038), (87,0x8003e41e20e406783301900af04c0244112084), (90,0xf107703b41c80af056824411c08d), (91,0x78835019e0c5057827c13a091), (97,0xf907883841aa0cf062827813a091), (111,0x1f20f407883601ac0cf066032018a0af050027c130091)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718150801c600020071852f801c6172200718252801c606b600718001801c615fa00718767801c608d20071831b801c6099e007183b1801c6088e007183d5801c61966007186b1801c6090200718511801c608860071821f801c60f4a0071805d801c60c0200718005801c61c0e00718039801c6150a0071832a801c609c600718457801c6065a00718760801c61492007180ae801c6142600718724801c6135a007181f2801c607ce00718733801c6123200718306801c61cb600718015801c6006a0071801e801c61bae00cc8037c3b3c00df04690037c18dc00df04cf0037c000c00df0afd0037c36a400df00010037c057400df08830037c112400df04450037c110400df02a10037c0a7c00df0cb30037c092c00df05e90037c13d400df06210037c06a400df05c90037c2d3c00df0a1f0037c1d2400df071d0037c131c00df04a50037c24a400df063d0037c18e400df04810037c04fc00df01950037c111c00df04770037c0d6c00df06550037c110c00df06010037c1eac00df0d630037c128400df043f0037c30e400df07a50037c1e8c00df00bb0037c381c00df04e30037c01cc00df08af0037c2a1400df0b170037c204400df06050037c1e4c00df003d03504000e1b52000380008000e02ba000387678000e05420003814f8000e03b6000381518000e1a62000387068000e1c12000385dd8000e1522000385e78000e0006006f80a1801be1956006f8438801be1462006f850b801be1b1e006f85ea801be1112006f871e801be09fa006f81cf801be00de00718123801c61052007182e7801c6136600718513801c6159e01d48037c32cc00df03190037c0b6c00df02ed0037c242c061d000380008000e053e000381508000e0546000385dd8000e1c1a000386988000e1b52000380ed8000e02ba00038001801be048e006f8414801be0b9e006f84d9801be13ce006f8286801be1602006f8037801c607c60071856782cba00df0da90037c076c00df00010037c057400df00030037c0a8400df02470037c173c00df07f10037c26cc00df050d0037c271c00df04130037c105c00df028b0037c383400df09e70037c272c00df0b010037c30ec00df02890037c0a3400df08830037c112400df04450037c0a7c00df02a30037c296c00df0bcd0037c2e6400df08290037c2a4400df0bbb0037c382400df0cb30037c0e0c00df03890037c394400df07090037c2a7400df00730037c094c00df00eb0037c001c00df08b30037c017400df0b850037c2ab400df07630037c133c00df06370037c116c00df04590037c2cb41081005d86598017600e6005d803e80176088e005d839080176100a005d81a7829ba000f007b0003c01e4000f08830003c1124000f0cb30003c2a64000f07a50003c1e9c000f07a30003c335c000f06d70003c381c0c35000380008000e1c1a0003814f8000e0542000381518000e179e000382ff8000e15220003852d8000e1776000386d48000e1c12000386988000e03b6000380ae8000e1d9e000386598000e08d20003817d8000e058e0003818c8000e05660003831b8000e00ba000381ad8000e099e000382288000e08de000382238000e0886000380018001e1692000785788001e00fa000780648001e000e006f809f801be1d92006f8633801be10d2006f8176801be05b6006f83c3801be021a04748003c11a4000f05ff0003c113c000f06370003c133c000f04510003c11bc000f04470003c110c000f043f0003c2924000f02b30003c0aec000f0e070003c335409c9000387678000e08d2000380008000e1c1a0003814f8000e0542000381518000e179e000382ff8000e089e0003831b8000e099e000382288000e08de000382238000e08860003821f8000e1492000381ad8000e1776000381638000e00ba000386988000e0632000385488000e14b6000386d48000e1c12000380ae8000e1966000381c18000e0496000381c48000e09ca0003854e8000e05760003870381cc2000302a10000c0a7c00030da90000c119c000301db0000c0004000701570001c045c0007020f0001c1c24000707430001c000c000f01a50003c0fa4000f00070037c01bc00e30d050038c04e400e30df30038c2b4400e30c850038c31bc00e303870038c0e7400e305230038c16d400e303fd0038c102c1715006f8233801be0542006f8000801be022e006f86d4801be03b6006f80ab801be0e12006f8003801be1942006f8001801be07da006f81f4801be07d6006f814f801be0346006f80d2801be07ca006f8107801be0e86006f8232801be1966006f8037801c61322007181e7801c602a20071824e801c611020071824f801c6016a0071827e801c609fe00718216801c6073a0071825f801c6154e0071821a801c6029e073c8037c119c00df02a10037c000400df01170037c36a400df01db0037c055c00df07090037c001c00df0ca10037c390c00df00030037c1d9c00df04a50037c195400df03e90037c0fbc00df029f0037c068c00df01a50037c09dc00df020f0037c1d0c00df04650037c3b3c00df0cb30037c11a400df032f0037c18dc00df08750037c24a400df0b530037c133c00df07190037c2ac400df04470037c110c00df043f0037c1e9400df07a30037c1df400df0a090037c01bc00e3049f0038c094400e300710067c2b3c019f0a7f0067c22bc019f0b6d0067c026c019f06030067c053c019f0e2d0067c148c019f039d027e4026e06c2009b86598026e122e009b803c8126a00e304670038c0a8400e300010038c045c00e30da90038c076c00e301570038c1c2400e300070038c328400e300030038c3b3c00e304690038c18dc00e304cf0038c1c6400e304470038c110c00e3043f0038c1e8c00e303610038c0a7c00e301a30038c069400e30ab10038c21d400e304650038c282400e302770038c1d9c00e3077d0038c390c00e3020f0038c1d0c00e30cb30038c340c00e30d7b0038c180c00e306050038c0d5c00e3091b0038c005400e300790038c026c0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4e3005ac01cc016b08af005ac1d2c150900718767801c608d20071831b801c61b5200718150801c600020071852f801c6172200718252801c6090200718001801c6099e00718511801c60ec600718223801c608860071821f801c60f4a0071805d801c60c0200718005801c61ac6007183d5801c60caa007181ad801c6065a0071857e801c61966007183d1801c61d8200718703801c609c600718039801c6115e00718542801c607b60071826e801c600e200b5805a8033617260a18805ac1204016b00bb005ac111c016b0601005ac002c016b02a1005ac0f94016b03e7005ac0fac016b0e67005ac254c016b0919005ac168c016b0297005ac014c016b0605005ac1c84016b00150217401c61b52) (ReplayFast.packedGroup 2 0x16b0001005ac04fc016b0ecf005ac11a4016b0b91005ac18dc016b04cf005ac1d8c016b0447005ac110c016b043f005ac2924016b07a5005ac36a4016b02a1005ac297c016b04a5005ac1204016b0655005ac0d6c016b0ab1005ac32cc016b0277005ac0fac016b03ed005ac3524016b0cf7005ac01e4016b))))
def a11 : List (Nat × Nat) := [(0,0xe28300122041), (1,0x1c506782b8122041), (3,0xe285041820b605702b015009e04e02600d005e02080f806000e), (46,0x65c05d02b815809e04e02000d804101f00f0070030), (55,0xe283e015c09e04c024410a041), (56,0x7141f00cc06402b813c09c0488210082019), (77,0xe800c004001fc0e405e02a010407c03700f807401c004), (90,0x7141f00d5066032013c09d048813c08203e01e00c005e019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd630051c10fc014707a50051c1e9c01470aa50051c0d6c01470af10051c01d4014700790051c01fc01470e790051c35740147056f0051c15cc0147061f0051c197c014700ad0051c3c541a6900698150801a6053e006980d2801a6085200698234801a60c6e00698267801a6110600698224801a604de006985bd801a60f56006985e0801a612f600698223801a6077e006981e8801a61a8200698492801a61c6a0069845781152000f00b50003c0a84000f029f0003c01c4000f01a50003c36a4000f01dd0003c10a4000f0ecf0003c11a4000f06370003c133c000f00030003c0004000f015d0003c001c00d3029d0034c303c00d300690051c111c0147044b0051c24940147044f0051c1154014704a50051c267c014708af0051c120401470e490451401a6000200698003801a600d200a386078028e053a00a3805a8028e054200a3814f8028e00e200a380d28028e00de00a382d48028e1d9e00a380018028e019a00a384168028e08d200a3831b8028e196600a382218028e0c0200a3821f8028e0f4a00a383d38028e0f4600a380058028e154a00a380518037614fe00dd819380376063600dd866c80376015a00dd800e8037611ea00dd866f81e0201470ecf0051c000c014700cd0051c1804014704430051c10fc014707a50051c002c014700710051c10a40147006f0051c000401470dbd0051c0a840147029f0051c069401470da90051c07740147015d0051c32cc01470e150051c29d4014709ad0051c27cc01470e490051c1f940147060b0051c0744014702030051c1404014705a70051c12cc014704070051c0664014701950051c066c014703bd0051c142401470a510051c09ac01470d4106684001e016a000787678001e0006000780668001e05420007814f8001e00e2000780d28001e105a000782148001e00de000780008001e1b7a000782348001e0c6e000782678001e08a20007857e8001e1106000782248001e088a000782208001e1966000780038028e019e00a382258028e0ea600a382378028e0e6a00a383ac8028e124a00a382278028e08aa00a382528028e125200a384578028e090200a383348028e0c8600a3839b8028e014600dd8526803761cc207a48051c11a401470afd0051c32cc01470bb50051c1b04014702ad0051c2ef4014702a90051c002c01470bc30051c028c15b900cf86598033e088e00cf82218033e0c0200cf86b18033e087e00cf83d28033e0f4e00cf83d18033e001600cf85528033e1c0e0af08003c02d4000f02a10003c0a7c000f00710003c0694000f006f0003c16a4000f0ecf0003c000c000f00cd0003c10a4000f00010003c36f4000f0da90003c0774000f04690003c18dc000f04cf0003c2bf4000f015d0003c220c000f04490003c1114000f0cb30003c08f4000f0e150003c29d4000f09ad0003c27cc000f0b210003c2e64000f07e50003c295c000f01d10003c0734000f02030003c0a24000f05010003c169c000f00730003c12cc000f04070003c01e4000f007b0003c0664000f01950003c066c000f03bd0003c1424000f0a510003c0ea4000f02810003c39f4000f0d5b0003c001c019f07a50067c1e8c019f04470067c3354019f0bff0067c002c019f077f0067c219c019f0eed05f6402d61d9e00b58001802d6019a00b58150802d6053e00b58038802d6034a00b586d4802d603ba00b58000802d602ba00b58441802d6089200b580a3802d6049200b5805a8033e098600cf81378033e12f600cf84758033e07a20aae8066c2f3c062900b58150802d600e200b586d4802d6000200b580ae802d6028e00b580ee802d6053e00b580d2802d6049200b58261802d61ab200b58475802d6039e00b583b8802d610ba00b581d0802d6049a00b58129802d604fe00b58001802d614ee00b586f3802d6105a00b58214802d61d9e00b58234802d60c6e00b58267802d6196600b5805a80336181e00cd80348033600d600cd854380336060e00cd815e80336059a00cd815a80336063600cd822a803360caa00cd81a280336124a00cd82518033619b200cd83c5803360f1a00cd841c80336088e00cd801e803360c0a00cd812c8200a016b0da9005ac0004016b006f005ac0a84016b029f005ac01c4016b01a5005ac0774016b0249005ac0574016b0147005ac130c016b08eb005ac27b4016b028f005ac273c016b0279005ac3564016b0253005ac09fc016b0003005ac29dc016b0de7005ac10a4016b0ecf005ac11a4016b0637005ac133c016b0afd005ac220c016b0449005ac32cc016b00b50066c02ec019b044b0066c1d4c019b07350066c1d64019b09250066c257c019b044f0066c1154019b09290066c267c019b08af0066c11ac019b06f70066c0374019b00eb0066c0394019b00f10066c1634019b0e550066c0d54019b0a4d0039402ee196600bb8223802ee088600bb8300802ee1ac600bb821f802ee0f4a00bb83d3802ee0f4600bb870382bc2016b0da9005ac0004016b0249005ac000c016b0de7005ac051c016b0071005ac3b3c016b0469005ac18dc016b04cf005ac0a84016b0281005ac1a6c016b027b005ac02d40177044b005dc2bcc01770735005dc19c4059900b58000802d6028e00b586d4802d600e200b580ee802d6054200b5814f802d6034a00b58124802d6098600b580e7802d60ee200b58126802d600de00b580ae802d611d600b584f6802d6051e00b586ac802d604a600b58214802d61b7a00b58659802d6088e00b58761802d6088600b586b1802d612ca00b58301802d6087e09688038c01bc00e30ecf0038c11a400e306370038c133c00e300030038c2bf400e300010038c0a8400e30da90038c297c00e30b910038c131c00e307630038c2ac400e30a230038c129400e304470038c120400e304430038c180400e307ab0038c358c00e3043f0038c1e9400e30a490038c002c00e30071005ac02d4017703e3005dc0a1401770405005dc100401770b41005dc1f0c01770f11005dc33dc0177060d005dc00f41785) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa384ce8028e074200a382dd8028e0daa00a3813f8028e0b8e00a38051802b6089600ad8237802b60e6a00ad83ac802b6124a00ad8227802b608aa00ad8252802b6125200ad8457802b6090200ad8334802b60c8600ad839b802b6095e00ad806582b7201470da90051c00040147015d0051c3b3c014700710051c01a4014700070051c0f64014701dd0051c04fc0147006f0051c0434014704b30051c2674014702a10051c10a40147029f0051c069401470e830051c28ac0147076f0051c2174014703a10051c1b54014705c70051c2124014702570051c094c0147024d0051c000c014700cd0051c20b401470dbd0051c09cc014704690051c18dc01470afd0051c32cc014704470051c110c0147) (ReplayFast.packedGroup 2 0x1e00de000787678001e08d20007831b8001e099e000782288001e0006000786d48001e0002000780ae8001e05420007814f8001e1966000780388001e0852000780ee8001e034a000780668001e00d2000780038028e027e00a381ec8028e021a00a383b78028e145600a382598028e10ba00a381298028e1d06))))
def a12 : List (Nat × Nat) := [(3,0xe283e01900ae04f0260122041), (93,0x32e030415c09e04e026010005e02080f807800e), (102,0x38a0f806703200f004e), (103,0xe046c332e03801820ae04f0270130080027810407c03c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4180388010600d200418764801061106004182248010600de0041809f801061456004187658010614ae00418222801061732004181298010607b20041812f80106084200418234801060c6e004182678010600060041857e8010602ba00418659801060506004186f3801060492004185b180106142a0041833f8010605020041814480106037e004180fb801060ee2004184d08010604a20041851b80106051600418020802460896009183a9802460e6a009182278024608fa009187468024600e6009185ac8024600f20e548020c220c008304490020c295c008304450020c2e64008304470020c110c008306010020c10fc0083060d0020c182c008307a50020c1e9c008303470020c024400830c0f0020c2a4400830a870020c0c840083032b0020c24b4008308c90020c010410650091822380246196600918039802460dbe009186698181200e304690038c18dc00e304cf0038c220c00e304490038c09bc00e30b7b0038c1eac00e30bc10038c25ec00e304470038c0efc00e303d10038c350400e309250038c38d400e308af022a401a6000e00698213801a61d9e00698234801a60c6e00698000801a60542006986d4801a600d2007180388024608960091822780246094a009180488027e053a009f853f8027e0112009f84d682a3201230ecf0048c11a4012306370048c133c012300710048c000c0123044b0048c11f4012300690048c113c012304a50048c1204012307370048c001c012304270048c2494012304550048c09c4012306610048c1d64012307350048c1d4c0123006f0048c2bf4012300010048c220c012304490048c1114012304410048c32cc01230f170048c0244013f08af004fc027c01430af10050c0b6401430a4d0050c03141ca9009f82348027e0c6e009f83148027e1966009f83608027e0d7a009f81568027e0016009f859a835d2012302a10048c0a7c012301a30048c36a4012301df0048c109c012300030048c2bf4012300010048c0574012308830048c1124012304450048c32cc0123023d0048c26b401230e130048c277401230b990039401c600d200718150801c6053e00718003801c6034600718416801c6084200718213801c61d9e00718234801c60c6e00718001801c615fa00718000801c61b5200718659801c6088e00718221801c60c020071821f801c60f4a007183d3801c60f46007180388024601460091814e80246181e009185488024614fe009182e38024606420091819380246154a0091800580246094a0091866c80246151a00918058802460eca0091800e80246014200918147802460bb6009180488027a014704470051c110c0147043f0051c1e9c014707a30051c0d1401470d630051c11a4014706370051c2bf401470cb30051c033c01470af10051c0c8c014706090051c0c9401470b0f0051c01dc014700c90051c2e6c130d00718223801c608860071821f801c60f46007183d3801c60f4a00718000801c61ac600718300801c600d200718150801c6053e00718003801c6034600718416801c61b52007180ef801c6084200718213801c604e200718037801c61d9e00718234801c60c6e00718001801c602ba00718659801c6047a0071853a801c6135a00718146801c613ba00718547801c6151a00718305801c60c1a007180388028e152200a380058028e011200a382528028e19b200a3832f8028e006a08da8044c1954011304810044c228c133d00718223801c608860071821f801c60f4e007183d1801c6068a007186b1801c615fa00718659801c6019e00718578801c61d7e0b0e8034c0a8400d3029f0034c001c00d301a30034c108400d304270034c09c400d3006f0034c3b3c00d304690034c18dc00d304cf0034c000c00d30afd0034c36a400d300010034c057400d308830034c112400d304450034c110400d30cb30034c051c00d30de70034c01a400e3044b0038c1d4c00e309250038c198400e3044f0038c11f400e304550038c22bc00e30c0f0038c022400e300710051c094c01470bff0051c359c01470beb0051c292401470bbd0051c2fb401470a570051c0d14014704850051c3afc15e100718441801c6089200718222801c617320071831b801c6099e00718225801c608fa00718227801c6094a007183ac801c6125200718321801c60e6a00718338801c6181e0071857e801c61966007180388028e087e00a385268028e091200a382428028e00e600a3865e8028e00fe00a382b88028e106600a381bf8192a011302a10044c0a7c011301a30044c1084011304270044c000401130da90044c25b41c8d0071831b801c6099e00718225801c608fa00718227801c6094a007183ac801c6125200718321801c60e6a00718338801c6181e007183a9801c615fa00718441801c6089200718659801c60f4e007183d1801c61caa007181ad801c6068a0071803c801c6003600718050801c601ca00718039801c6106e00718502801c60aee007185ab801c606fa0af88034c36a400d300030034c000400d30de70034c0a8400d3029f0034c001c00d301a30034c20b400d304210034c109c00d30ecf0034c32cc00d304470034c110c00d306010034c10fc00d307a50034c1e9c00d307a30034c0d6c00d303450034c01a400e30c0f0038c2a4400e303210038c22bc00e3000b0038c135400e306550038c186400e304a50038c128c00e30cd90038c1a5400e3001d0038c006c00e300a10038c20dc00e30c0d0038c2d5c0f0100698223801a608860069821f801a60f46006983d3801a60f4a00698000801a61ac600698300801a61b5200698001801a61bce00698003801a6084200698767801a608d20069831b801a615fa00698150801a6053e00698659801a615e20069803b801a600ea006986d8801a60c0a00698034801c60c1200718192801c6161a00718524801c60fd200718044801c609ca007185e5802ea00d300790034c110c00d3043f0034c1e9c00d306010034c002c00d30cd90034c34dc00d306550034c02fc115d) (ReplayFast.packedGroup 3 0xa18429802861a5e00a1801e833c2013f0447004fc110c013f043f004fc1e94013f0da9004fc3b3c013f0001004fc01c4013f0469004fc18dc013f0003004fc0a7c013f0cb3004fc027c014303230050c2c3c0143080904854027e1b52009f87678027e0002009f80388027e088e009f83008027e0006009f857e8027e1966009f80398027e00fa009f803f8027e1e76009f82218027e087e009f83d28027e105a009f82348027e0c6e009f814f8027e1cf2009f85528027e1066009f830f8027e0cbe009f8485817720123013f0048c077c0123015d0048c08f4012309ad0048c39ec01230ecd0301401060542004186d480106000e004180ef8010600020041876780106084e0041814f801060346))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91822280246173200918129802460842009181388024600060091857e802461966009182238024608860091830080246087e00918306802460c16009183d2802460f4e009180488027e013e00a1814e80286181e00a185488028614fe00a182e380286115e00a181908028605a200a1815280286151a00a183f4802860f3e00a1814780286087a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9180ef8024600020091876780246084e0091814f802460346009180388024600d200918764802461106009182248024600de0091809f802461456009187658024614ae) (ReplayFast.packedGroup 0 0x918020802460542009186d480246000e))))))
def a13 : List (Nat × Nat) := [(32,0xe283e01c20ae04f0260122041), (52,0x1c507c02b813c09c04c024408203e), (56,0x7141f00f107203501820ae04f01e008203f), (68,0x1c08dda0fc07c0380102041), (72,0x32e07141f00ae04f0260122041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0056c2e64015b06ed0056c028c015b07a50056c1b04015b0a4d0056c027c015b0bb50056c218417fd00a384418028e089200a382228028e173200a386598028e00de00a3821f8028e013e00a3800581222014300a70050c02a40143061102374027e088a009f86598027e087e009f85268027e090a009f82448027e00e6009f803f820ca00df07a70037c34241a15004b86d48012e135a004b80008012e000e004b84068012e1052004b801f8012e0082004b81e48012e048e004b80018012e15fa004b80ae8012e1106004b82248012e088a004b81508012e1966004b81f18012e160a004b81c58012e071e004b84cd8012e143e004b85cc8012e0e12004b80ca8012e10ae004b84078012e0122004b852b8012e1dae0072801fc0104007f044b001fc113c007f0da9001fc0004007f0007001fc091c007f0003001fc0574007f0883001fc1124007f02a1001fc0784007f05c9001fc051c007f0de7001fc297c007f0a77001fc2d54007f0a13001fc2964007f08cb001fc12cc007f08eb001fc36f4007f0b5d001fc0944007f01d1001fc0424007f08b9001fc2664007f084d001fc0a24007f09c7001fc0a2c007f004b001fc303c007f0a91001fc1f84007f032f001fc18dc007f0b53001fc114c007f04cf001fc1d4c007f0735001fc1d64007f0631001fc00fc00df0bff0037c002c0d6d003f852b800fe088a003f85cc800fe00d2003f821f800fe090a003f8412800fe0912002384198008e0046003f801f8161200d307a70034c2fcc0f45004b84418012e0892004b852b8012e088a004b85cc8012e0082004b80018012e15fa004b86d48012e0002004b80ae8012e1966004b80398012e16b2004b803c8012e1ba2004b83d38012e04a60cd68020c0004008300070020c0f2400830da90020c091c008300030020c2bf40083015d0020c0a840083029f0020c111c008304430020c18040083043f0020c1e94008307a70020c1e8c008300410025c109c009704f50025c1084009701df0025c068c009701f90025c298c0097076b0025c2f9c009707990025c26b4009708d70025c10440097027b0025c078c009701b50025c2684009709a30025c318c0097027d0025c002c0097006f0025c23d400970a8303c040106088e0041822180106087e004183d1801060f4e004183d2801060002004186b1801060c02004186d480106000e004181238010602ba00418150801060082004b80348012e1522004b80058012e0096009f859e8027e0142009f85c88027e013e00a382528028e07d600a3851d8028e150600a3845682682014302a10050c36a4014300010050c091c0143015d0050c2cf401430a910050c303c0143043f0050c1e9401430cb30050c09cc014305e90050c0774014309e70050c36f401430a590050c29e40143060b0050c2a0c014304a50050c33640143061f0050c197c0143001b0050c00f4014308b7069a4027e0542009f86d48027e0002009f81238027e02ba009f859e8027e0006009f85c88027e07c6009f82528027e143e009f85fe82a0a00970a910025c110c0097043f0025c1e9c009707a50025c000400970d630025c001c009702a10025c36a400970cb30025c203400970b910025c003c00970d3b004f4003e0c02000f80058003e0792000f81238003e04ee000f83ee8003e07d2000f81f68003e19de000f83d88003e0a76000f83018003e0dfa000f814a8003e001e004b83e98012e0096075a804fc36a4013f09ad004fc0004013f0007004fc2034013f0b91004fc1294013f0a91004fc110c013f043f004fc1804013f03c9004fc091c013f0003004fc0574013f0ecf004fc0a84013f029f004fc0f8c013f0b05004fc092c013f038b004fc0e3c013f099b004fc287c013f060b004fc1c24013f0195004fc2ff4013f0857004fc203c013f0091004fc1834013f009f0050c133c014304810050c1c74014300f30050c11dc01430bb30050c2fd401430e570050c00f41e39009f85c88027e0f4a009f85488027e0016009f86598027e0d5e009f831b8027e08b2009f80798027e114e009f85a28027e188e009f85a38027e1362009f83e38027e007a0e168048c265c012302050048c0854012307d104d0401a6008200698223801a608860069821f801a60f4e006981ad801a60f4a00698000801a61ac600698300801a600060069857e801a6053e00698659801a600e6006980348024600de009185e780246062e00918189802460bfe0091805e8024608fa0091805d8024614960091866a8139200df04470037c110c00df043f0037c1e9400df06010037c002c00df00bb0037c35bc00df0d390416401a6000200698223801a61ac600698001801a615fa00698659801a608860069821f801a60f4e006981ad801a600e60069803c801a60082006983d1801a60f4a00698300801a6000e0069814f801a61b5200698414801a6101a00698005801a617220069805d801a60ed20e0a8020c111c008304430020c10fc008307a70020c0d6c008307a50020c000400830d630020c180400830da90020c001c008302470020c000c0083015d0020c0a8400830cb30020c0784008305c90020c051c00830a5f0020c29dc00830b550020c284c008309c10020c279c00830dbd0020c29640083028f0020c124c008304b30020c23ac0083060b0020c0944008301d10020c211c008308b90020c2ca4008309990020c088c008304df0020c22cc00830b610020c2e8c0083000b04834001e00060007857e8001e0002000787678001e1106000782248001e088a000781508001e053e000786d48001e08d20007831b8001e099e000780378001e000e004182138010603be004180d18010600e20041803480106027e00418764801061456004187658010617320041852b801060082009180488027e0896009f82278027e08fa009f82528027e013e00a1814e8028614fe00a1804480286135a0a8c804fc112c013f044f004fc1294013f0883004fc1124013f0445004fc1104013f0cb3004fc3c5c00e5) (ReplayFast.packedGroup 3 0x2470058c02b40163044b0058c113c016300030058c2bf40163015d0058c220c016304490058c111401630cb30058c1d8c01630b850058c2ab401630b310058c0f8c016304cf0058c19ac0163038f0058c287c016306370058c0284016308310058c2ff40163045b0058c2e64016304590058c2dc401630cad0058c03ac016300ef0058c01cc01630b9d0058c29340f4d00ad80d382cfa009700410025c001c009708290025c36a4009700010025c20340097003f0025c1d8c0097066b0025c0284009702a10025c0a7c00970b850025c1a34009706790025c133c00970aad0025c30f4009703c90025c000c00970afd0025c220c009704490025c1114009704410025c32cc0097004b0056c1f74015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x635005dc247c0177044b005dc113c01770ccf005dc002c01770d2d005dc2f8c0177077f005dc1ed401770579005dc15d401770cc1005dc0db4153500b58064802d6089600b58227802d6196600b583d2802d60f4e00b583d1802d61c1e00b58667802d617c200b583da802d60b420ce08058c0a7c016302a10058c0004016300070058c36a40163) (ReplayFast.packedGroup 0 0x177))))
def a14 : List (Nat × Nat) := [(3,0x7141f00ae04f0260122041), (7,0x1abcc680ff07c83c41c00d5062830415c04f01f008003e019), (17,0xd006702780f807003001780a404800e), (31,0x38a0e106402b813c09c04c024408203e), (32,0x65c0e282b813c09c04c024408203e), (37,0xe283fc1c80c80570278138098048820008203e), (52,0x1b68d5e5d007c83841b20d404e02600a804f02080f803e00e), (55,0x3589974ba01c504f027013008003081780a003e01e00e004001f), (72,0x3fc1f20f107203601a20c105802b414808c), (79,0x6362e8830415c0a8040019c09e04101f00f007000e), (80,0xcba0cc06401840a204f), (81,0x1ac4cba1c506082b815009e04e026010006703081780a004f02080f807801f), (86,0x10007c83941c00c80628304130045), (88,0x197438a0fe07003501980c80570278130091040013c08203e), (90,0x32e974038a141070035013c09c04c021010004f02080f8078038), (93,0x32e87142fc16009704b023c0e004001fc0dc05a02780f807803001780b4052024011008003e004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecf0004c11a4001306370004c133c001300010004c001c00130e850004c2eec001300030004c2bf4001302a10004c0a7c001300410004c1d9c001301a50004c28f4001307190004c34e4001304c70004c111c001304430004c180400130d630004c10fc0013000905a540106000e004186d48010600020041800c801061d120041842d801061d0a0041809d801061776004180018010615fa004180ae801061d9e004184418010608920041822280106054200418659801061432004181f18010614aa0041828a80106109e0041849d801060ac6004181268010604a200418087801061732004180398010600f60041803e80106007e0041822580106089e00418780801060a1e0041859181442007f0447001fc31c4007f0443001fc05fc007f0e39001fc182c007f060d001fc1bf4007f034702be400661d9e00198234800660c6e0019826780066000200198003800661d0a0019809d800661776001980018006615fa001986d48006602ba001981508006616720019811e80066031a0019859d800661d0e001985c880066098e001983b18006607ca001981f38006604ee001985c48006607d6001981f680066094a00198223800660c520019842d80066088600198300800661ac60019821f800661696001980048006601120019873380066162a001982d180066077e0019848a80066147e001982d58141a001304690004c18dc00130cb30004c2bc4001300c90004c33f4001305a10004c029c061d000780018001e1b52000780008001e02ba000787678001e1106000782248001e0542000786598001e000e000981238002607920009802080026007e000981378002600c6000980338002616f6000983d5800261782000984bd8002600120019868a800661d1e001982238006609d2001981e88006607520019822580066156e001986a08006619b60019822780066028e0019871a80066094a00198719800661ca20019822d8006610020019850c800660c6e001982678006605b20019839a800660eb20019839b80066018200198065800660032004b80fc8012e14c6004b83b58012e0e5a004b82088012e0d2e09a0800cc112c0033044f000cc116c00330637000cc18a4003304cf000cc114400330a19000cc0d140033015d000cc2964003303e3000cc11bc003309e7000cc22dc0033059f000cc0a3c003302bf000cc006415b9004181238010602ba0041815080106053e0041809f80106143e004180208012e084e004b82108012e03be004b80fc8012e14c6004b86a18012e135a004b846b819fa008300b10020c04fc008302470020c0574008300410025c02b400970a590025402c602ba00b18123802c6079200b18348802c6027e00b181f2802c607d200b181f6802c6147600b186a4802c60a7600b180c0802c602f605b68025c0f8c00970a190025c043409650041809f8010602ba004181418010613aa0a5e801fc0004007f0007001fc0f24007f0da9001fc091c007f0003001fc2bf4007f015d001fc220c007f0449001fc1114007f0441001fc0a84007f029f001fc32cc007f0041001fc112c007f044f001fc1294007f003f0025c109c009704f50025c1084009701df0025c068c009701f90025c298c0097076b0025c2f9c009707990025c0a3c009709ad0025c235c009704110025c09ec009701e30025c06d400970a830025c19fc009709a10025c25b40097040f0025c103400970c630025c2e640097055b0025c0ec40097004b0058c1e94016308230058c1b04016306bf0058c10fc01630a4d0058c1224016300730058c01d40163007f0058c37840163056f0058c129c016303370058c1e6c01630e110058c10f410a5004b84418012e0892004b82228012e1732004b86598012e199e004b8025802c6087e00b18526802c6090a00b18244802c600e600b18005802c600f200b1803f802c60aea00b1834e802c604b200b180b68122a00970ccf0025c32cc009707a70025c1e8c009700b50025c0d14009700730025c012c016300b1005ec1b24017b0717005ec191c017b00c1005ec002c017b00a7005ec1fec05fd00b18441802c6089200b1812c802c612c200b183f9836d20097044b0025c113c009708830025c11240097066b0025c181c00970be10025c1d4c009707350025c11fc00970bff047a400fe0082003f8225800fe089e003f8252800fe1b52003f8000800fe000e003f8123800fe0006003f80ae800fe0542003f814f800fe007e004b80568012e0146004b8025802c6016200bd80ee802f613ce00bd84f4802f614f20a828058c36a4016300010058c091c016300030058c0a84016307630058c133c0163066b0058c18dc016300f30058c1164016303db0058c106c016300b1005ec0fac017b0a3b05b3402c6048e00b180ae802c607c600b185fe8287a01470bcf0051c184c08dd004b814f8012e0542004b80008012e000e004b86d48012e048e004b801f8012e015a004b80258028e008200a381e48028e000600a3857e8028e110600a382248028e088a00a382208028e196600a380588028e04ee00a383ee8028e034a00a381f58028e147600a3838c8028e1a7200a385568028e134200a382678028e0cf200a383358028e051600a384568028e0c6e00a382568028e014200a3822d8028e08b200a38051802f61e3600bd8360802f601de0b9c8058c0a7c016302a10058c0004016300070058c36a4016302470058c00fc016300ad0058c012c016300410058c112c0163044f0058c000c01630afd0058c0574016308830058c1124016304450058c110401630cb30058c02c4017b05e9005ec0774017b09e7005ec36f4017b0a59005ec0a3c017b0a79005ec295c017b0b99005ec01cc017b0075005ec01e4017b007b005ec01f4017b007f005ec0324017b00eb005ec02d4017b043f005ec32fc017b0485005ec2094017b0487005ec1224017b0eef005ec116c017b0459005ec195c017b08cf005ec04a4017b0dcb005ec02ec017b06c1005ec1afc017b0861005ec22dc0f51) (ReplayFast.packedGroup 3 0x19822580066174e001981b48006606e2001981b580066089e00198320800660c5e0019843e81982001300010004c001c00130e850004c2eec001300030004c2bf400130da90004c057400130ecf0004c0a840013029f0004c32cc001304690004c18dc001304cf0004c002400330429000cc1d5c003301a7000cc284c00330a5d000cc1f2c003304c7000cc129400330275000cc131400330089000cc111c0033035b000cc120400330705000cc358c003300c9003940026000200098003800261d0a0009809d800261b52000980ae8002605420009800c800261d120009800480106053a004182e38010614fe00418252801060ece004185c88010610c60041838f8010616460b208004c00640013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x198659800661d0e001987448006610b60019852c800661432001981f1800661732001982598006614aa001981398006613ce0019849d800660ac6001980398006604a2001980878006603960019812680066051e0019803b8006600ea0019803e8006600fe001980418006618e6001986a5800660f4e001983d180066152a001986a6800661266) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19812380066000e001980ae800660792001985fc80066053e00198150800661d0a00198056800660276001985dd8006600060019857e8006611060019822480066088a) (ReplayFast.packedGroup 0 0x660002001986d4800660012))))))
def a15 : List (Nat × Nat) := [(3,0x38a0ae04f0260122041), (4,0x1c507c032015c09c04c024408203e), (12,0x38a0d406402b8138098048820008203e), (31,0x65c0e284b02500f807883501820ae05602a013e09101c00c0018008), (81,0x65d0e2833819004e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9852b80026090200098300800260f8a0009813a8002601120009831480026018e0aba8003c000c000f0da90003c0004000f015d0003c001c0013013b0004c00240033026f000cc2dec003300190019c091c006703c90019c2adc00670bf90019c1c44006703b90019c0f6c006707450019c34640067003f0019c3a44006700330020c1084008301df0020c07e40cfd003f8150800fe07d2003f838c800fe0f5e003f8267800fe08b606368019c0a7c006702a10019c0004006700190019c36a4006702470019c001c00670e850019c02b4006700090019c0574006703c90019c2fe4006707450019c13a40067013b0019c09bc00670ab70019c0eac006708830019c3a4400670bab0019c216c006703e30019c296400670a190019c299400670973026d4006600120019800080066000e0019874280066000600198767800661b5200198234800660c6e00198267800660032003385c4800ce0e9e0033838c800ce1c760d18800cc000400330009000cc2dec0033026f000cc001c00330ecf000cc36a400330e91000cc0c1c00330059000cc015400330309000cc38e406150009800080026000e00098742800260276000986d48002602ba0009815080026053e000980048006607b2001984988006600660019800c800fe048e003f81e4800fe156e003f8056800fe17f2003f80c6800fe030a003f8266800fe1d12003f84e2800fe07c6003f852c800fe12ba003f81f5800fe155207e48019c04ec006702a10019c0a7c006704270019c13d4006701a30019c216c1455001987678006608d20019831b80066099e00198003800660012001984988006604be00198000800661d0a0019809d8006605420019814f800661b52001985c880066098e001983b180066094a001982238006608860019830080066087e001985a58006600320033853f800ce031a00338743800ce1352003380d4800ce10b60a2e800cc000400330ecf000cc11a400330637000cc133c00330763000cc111c00330d63000cc180400330e85000cc2e44003304a5000cc120400330655000cc0d6c00330bbb000cc000c00330afd000cc32cc00330073000cc0324003300eb000cc0064006708af0019c02e4006700d50019c1684006705790019c15dc0067030f0019c029c1211001980008006605420019814f800661b52001987438006603520e8a8004c0004001300070004c04ec00130da90004c0574001302a10004c0024003304f5000cc077c0033085b000cc29540033070f000cc06fc003300190019c091c006703c903cc40066000e001980048006609ea0019842d8006600020019809d800661b52001980ef800660b2200198441800660892001980ae8006610ca0019852b8006605420019852a80066037e0019814f8006603460019859b80066084200198742800661d9e001986598006600320033814e800ce181e00338288800ce05e60033815e800ce056a00338193800ce064200338173800ce051a00338468800ce006608da800cc3b3c00330469000cc18dc003304cf000cc001c00330009000cc13d40033085b000cc00040033013b000cc36a4003301df000cc164400330883000cc11240033015d000cc219400330a57000cc111400330b99000cc145400330251000cc0a8400330a55000cc09340033029f000cc068c00330b37000cc108400330427000cc3a1400330bbb000cc000c00330afd000cc110400330cb3000cc01cc0033007b000cc01f4003300c9000cc00fc0033044b000cc1cd400330925000cc113c00330455000cc1294003308af000cc1204003302d9000cc19a400330737000cc2ae40d790009800080026000e00098742800260276000986d48002602ba0009815080026053e0009800480066048e001981e480066015a001985fc800660032004180208012e07ca004b81f38012e0ece004b85c48012e0fba004b80d28012e07d6004b81f48012e07da004b851d8012e094a004b842d8012e1342004b84568012e1506004b80c68012e0f62004b83888012e122a004b84268012e09b6004b82d58012e0a26004b81cd8141a008300010020c36a4008302470020c001c0083015d0020c0f2400830bf90020c0a7c008302a10020c3a14008300ad0020c04ec00830e870020c3a240083085b0020c296400830a190020c0f8c00830a550020c1454008309e70020c093400830a410020c09440083010f0020c042400830a790020c282c00830a830020c2244008304a50020c113c089500198000800661b520019800480066048e001980038006602ba001981e48006617f20019814f8006605420019874280066015a0019809d8006600060019800c8010607ca004181f3801061712004181f58010607d2004181f68010614760041827b8010610b60041829d80106134200418456801060082004b85848012e0b6e004b82d78012e030a004b83fc8012e17ba004b83888012e0fbe004b83478012e0422004b810a814fa008302a10020c0a7c008300190020c0694008300090020c010400970aad0025c30f4009707190025c36a4009700010025c091c009703c90025c13dc009702890025c220c009704490025c1114009707dd0025c2e64009700070025c28f4009703ed0025c0fa400970bbb0025c000c00970afd0025c32cc0097018d0025c1ec4009707110025c295c009700730025c01dc009700750025c01ec0097007f0025c2a6401a1004181508010607d2004186d480106000200418123801060792004181f6801060a760041844180106089200418222801060fba004185cc80106000e004185c48010610b60041851d80106147a0041814f80106034a004183b38010604ee004181f28010602ba004185fc801061d0a0041809d801061776004180018010615fa0041865980106088e00418221801060c02004186b180106087e00418039801060f4e004185a58010600fe00418064801060082004b85848012e0b6e004b86b08012e030a004b813a82f72008303c90020c0634008307b10020c1c4418d5) (ReplayFast.packedGroup 3 0x198146800660406001982038006614a2001980c380066184e001984a880066003200338044800ce094a00338227800ce0cbe00338225800ce088e00338302800ce121e0600800cc20b4003307a5000cc2a94003304cf000cc32cc00330073000cc017400330079000cc112c00330d79000cc3a0400330bc7000cc2f84089d000986d48002600020009800380026078e000980a180026156600098150800260006000986ea800261d9e000980668002608d20009831b80026099e000981978002602ba0009844180026089200098659800261722000983b18002607c600098558800261656000982528002616a600098223800260c0a000981428002614260009852e800261886000985f4800261682))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x981e38002602860009855980026054200098001800261baa0009811e800261d9e000980668002602ba0009850f8002608d20009831b8002615fa000984418002608920009814f80026001200198139800660852001980ee800661b7a00198444800661c2a001984f980066135a001987248006614ea0019852b8006604a600198144800660a02) (ReplayFast.packedGroup 0 0x261b520009800080026000e))))
def a16 : List (Nat × Nat) := [(3,0x1c50570260122041), (4,0x7141fe0f806a032015c09e04e024408203e), (31,0x32e87142000f907a035416e07e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f000cc1e7c0033043d000cc0fbc003303e9000cc17ac00330c85000cc2c2c00330603000cc0d5c00330d63000cc129400330003000cc2bf40033023d000cc063400330835000cc2acc00330a53000cc02240033072106c84004e0002001380038004e0286001380048004e1d0a0013870d8004e10b6001385858004e1b52001380ae8004e1112001387678004e08d20013831b8004e099e001383b18004e088e001383018004e06ae001386b18004e1722001382528004e00060013857e8004e0542001386598004e1452001385138004e14fe0013870e801ca001300010004c001c001301430004c000c00130da90004c0574001302a10004c0a7c00130a1f0004c0024002704270009c1084002701df0009c068c002700ff0009c361c00270a270009c1dc400270bb70009c12d4002703990009c223400270c6d0009c06ec002700170009c004c0033029d000cc2fec0b8d001386d48004e0002001380ae8004e0012001380ef8004e000e001380a18004e0006001381508004e143e0013814f8004e0346001382138004e144e001385db8004e08420013807f8004e0ee20013825a8004e111a001381cc8004e18da001380dd8004e002e001381e38004e0a5a0013812b8004e04f6001381288004e04a6001386c68004e1b0e001381388004e1d9e001382348004e0c6e001382678004e15fa001386598004e0026001982258006617920019839a800660eb20019833080066124a001982278006608aa0019825280066115e001982408006617960019839b800660f6e0019832880066166a02b88009c32cc002704470009c110c002706010009c358c0027043f0009c182c002707a50009c1e8c002703590009c2394002700730009c01dc0027007b0009c01fc002705670009c202c0027025d0009c004c00330015000cc1e7c00330605000cc10f400330803000cc214c0033001f000cc1bec08e10017811e8315a001300010004c001c001301430004c000c00130da90004c0574001302a10004c287c00130ecf0004c11a4001306370004c133c001303c70004c220c001304490004c0a7c00130cb30004c033400130009000bc1d9c002f01a5000bc069c002f0c85000bc3154002f0719000bc21d4002f04a5000bc297c002f0ab1000bc221c002f0259000bc111c002f0bff000bc1204002f024d000bc30dc002f0443000bc1804002f0d63000bc2ad4002f043f000bc182c002f07a5000bc0d64002f0021000bc20fc002f06e1000bc00ac002f0b9f03e14002600020009800380026028600098001800261b52000980ae8002605420009850f80026078e000980048005e002e001981ec80066074a001985db8006617aa00198444800661456001980f08006614360019859e80066143a0019812182e1a002f0009000bc0004002f0007000bc050c002f0003000bc36a4002f015d000bc0a84002f0a1f000bc3b3c002f0019000bc10a4002f01dd000bc36f4002f0889000bc094c002f00170019c387c006700330020c0a74008305c70020c1c7c00830b230590400ce019a00338234800ce0c6e00338267800ce08a20033857e800ce1966003380198010608960041839a801060eb20041823780106124a004182278010608aa0041825280106125200418457801060902004185e5801060c860041839b8010615ba00418076801060196004182bc80106121205768019c220c006704490019c295c0067082d0019c32cc006704470019c110c006706010019c10fc0067060d0019c182c006707a50019c1e8c006703590019c35bc006700730019c01e40067007d0019c01fc006706a10019c3cec006708330019c18140067092d0019c34cc006700d504574005e000e001786d48005e0002001780ae8005e0286001780048005e0032001784448005e04a6001782148005e0006001781508005e143e001786de8005e03ba001781398005e1d9e001780668005e08d20017831b8005e099e0017857e8005e053e001781248005e14ee001782d38005e002e00338607800ce00d600338725800ce063600338183800ce05e60033822a800ce0caa00338042800ce124a00338252800ce0c32003386e9800ce0d2a003383f2800ce05ce003381a3800ce122600338274800ce1d8a0033859183b1a002f0da9000bc0774002f0001000bc001c002f0143000bc0924002f0c53000bc0a04002f0003000bc29dc002f015d000bc2224002f0253000bc10a4002f02a1000bc287c002f0dbd000bc3b3c002f0469000bc18dc002f04cf000bc2bf4002f0883000bc1124002f0445000bc1104002f0cb3000bc00cc002f044b000bc1d4c002f0735000bc1d64002f0925000bc113c002f0455000bc1294002f0929000bc18f4002f0639000bc267c002f08af000bc1e74002f046b000bc190c002f06f7000bc03ac002f00e5000bc039c002f0041000bc376c002f0573000bc295c002f0e59000bc395c002f025d000bc005c009700150025c01cc009705f10025c120c00970c270025c21bc009703d105694010608d20041831b801060c720041844180106089200418222801060882004185ad801060586004185f7801060582004185e180106087a08528019c001c006700030019c2bf4006700010019c32cc006704470019c110c006706010019c358c0067043f0019c183400670dd30019c1e94006707a30019c182c006703590019c01cc006700790019c01ec0067007d0019c01fc006700810019c1da400670de30019c37640067079f0019c10f410a50019800080066000e001980a1800660006001986d48006602ba0019815080066143e001987678006608d20019831b80066099e001986598006614be001985c8800660ec6001981f18006616620019825280066088e001981428006614260019852e80066168200198240800660112001983008006604ea001982628006615760019807782cca001300010004c001c001301430004c000c00130da90004c0574001302a10004c287c0013023d0004c375400130009000cc39ec1cfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6370009c133c002703c70009c000c00270afd0009c0a840027029f0009c2e44002707630009c2ac4002704a50009c111c002704430009c180400270d630009c180c0027043f0009c0d5c00270a490009c004c003301a7000cc321400330b97000cc182c00330439000cc007c0033023d000cc06340033001904394007e0caa001f86598007e14fe001f84578007e00e6001f803f82fda00330007000cc000400330009000cc3a1400330e1b000cc36a40033015d000cc050c0033085b000cc2224003302a1000cc0f1c0033029f000cc004c003301a7000cc221c0033024d000cc315400330259000cc3b3c00330469000cc2e440033063d000cc18dc003304cf000cc1d8c00330447000cc110c0033) (ReplayFast.packedGroup 2 0x260002000980038002602860009815080026053e000986d4800260012001387428004e1c360013842d8004e0026001982138006603460a268009c001c00270da90009c00040027015d0009c050c002700090009c3a1400270e1b0009c216c002708890009c2c2c00270bbb0009c098400270ecf0009c11a40027))))
def a17 : List (Nat × Nat) := [(4,0x38a0f8057024408203e), (11,0x3fc1e20e806803041600ad)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x380048000e0006000b80058004e10b6001382f48004e11520e368005c000c001700090005c0004001700070005c050c00170da90005c057400170b0b0005c22241c6d000380048000e0002000380038000e0286000380018002e1b52000b80ae8002e0542000b850f838f2001300010004c001c001303c70004c050c001300030004c2bf400130da90004c0574001308830004c1124001302a10004c0a7c00130cb30004c0024001702470005c222c0017000b0009c2eec00270bf90009c004c004303e50010c1f74004301a50010c069c004303eb0010c0fa400430a3b0010c256c00430c550010c320c004309a10010c096400430c270010c16dc004308ad0010c2ce40043018d0010c294c004304e70010c295c004309f70010c0064004307190010c0284004304cf0010c13cc004306370010c1164004300f30010c02cc004300730010c032408390019863580066009a0b948009c050c0027015d0009c0a840027029f0009c004c003301a9000cc2cf40033085b05124004e0286001381508004e1d0e001387448004e10b60a268005c36a4001702a10005c0004001700070005c0024001700130005c050c001702470005c222c001703c70005c000c0017015d0005c0a7c00170cb30005c287c001700190005c0f94001707670005c1f74001701a50005c069c001703eb0005c0fb400170a3b0005c13dc0017095b0005c3154001704a50005c29cc00170b970005c221c001709a10005c0a24001702950005c16b40017024d0005c22b4001705bf0005c059400170a830005c2cc400170a530005c002c004304470010c00fc004307190010c2ab4004304cf0010c19ac00430b710010c18dc004300a10010c15e4004304590010c03bc004306db0010c23cc0043061102374002e1106000b82248002e14ae000b86598002e0886000b83008002e087e000b83068002e0c16000b83d28002e068e000b81ac8002e0afe000b80058008600560d6c800cc000400330007000cc050c00330003000cc36a40033015d000cc0a8400330a1f000cc002400330013000cc091c0033088b000cc220c00330449000cc32cc0033082d000cc006400430b3d0010c289c004303e30010c286400430a590010c094c00430bb70010c09cc004309e70010c36f40043028f0010c29e400430a570010c0084005b0a910016c2a0c005b04a50016c113c005b044b0016c111c005b04430016c1804005b043f0016c1834005b060b0016c1e94005b07a30016c0d1c005b0d6f0016c244c005b00410016c1814005b07930016c00f40d41002186d480086054200218000800860012002181238008602ba0021800c80086167a002180038008602860021800180086143e0021850c800861116002181f18008613ce00218147800861b7a0021851380086176e002181298008614b20021800980086078e0021857e8008611060021822480086088a0021865980086003e00218051800860042002d81ac800b6184e002d8242800b60c16002d82fc800b60082002d83d2800b60f46002d8221800b60912002d8667800b60906002d8016800ce002a00338350800ce00a604d28010c000c00430da90010c0004004300070010c050c004300090010c091c0043088b0010c2bf4004303c70010c0574004302a10010c287c004300190010c2cf400430a590010c289c004302530010c0f8c00430dbd0010c2864004309e70010c0a3c0043001f0010c028c004308830010c112400430a570010c29e4004302730010c2edc004300130010c0a7c00430cb30010c01cc004300790010c01f40043007f0010c0294004300c90010c03ac004300210019c0104006700330025c133c009706770025c19ac009706370025c11640097045b0025c195c009700b90025c3234009707150025c1c2c00970f1b0025c0b5c009702f50025c0bac009702c50025c023c00970379005d400ce019200338052800ce00fe0033803d800ce089600338227800ce15fa00338224800ce053e003383a9800ce0e6a003383ac800ce0cc200338492800ce196e003380198012e0906004b80258015609120055879280156087e0055838a8360a0097007f0025c1124009704450025c15c40097002d0025c121c0097060d0025c1e94009707a30025c333c1b15004181e88010602f60ab68019c03ac0067007f0019c110c006706010019c395c0067060d0019c182c0067045b0019c18d41441002180758008601c2002180648008600f2002184418008608920021852b8008615fa0021814f80086196600218010800ce099e00338335800ce0c6e0033822c800ce08b60033832b800ce017200338385800ce0af20033878d800ce0c5e003381b6800ce0eda0033806c800ce107e0033805980ada004300c90010c02940043007b0010c2bf40043029f0010c1cd4004306610010c3c14004307a50010c360c00430ccf038a4007e1106001f82248007e14ae001f814f8007e1966001f82238007e0886001f83008007e0c16001f81ac8007e00e6001f803d8007e00fe001f80408007e0f26001f85d08007e0752001f80bd8337200330001000cc001c00330143000cc000c00330da9000cc0574003302a1000cc287c00330009000cc004c00330247000cc222c003303c7000cc2bf400330883000cc112400330829000cc203400330815000cc20bc003303e3000cc2cac00330acb000cc100400330c43000cc34ac003304d7000cc295c00330235000cc309c0033028f000cc139c0033019f000cc1c8c00330d93000cc0edc00330529000cc0064003f0adb000fc18dc003f04cf000fc1d8c003f0ab1000fc2fa4003f0447000fc1814003f0bff000fc180c003f03490592400661b5200198000800660012001981238006605420019800380066078e001982198006604f6001980ae8006609ae00198147800660006001985098006604ea001980a18006615fa0019814f80066196600198039800660192001986a3800661a7e07ca8009c050c002702470009c222c002701e10009c278414bd) (ReplayFast.packedGroup 3 0xb82408002e16620d0c8004c20b4001300010004c06740013019b0004c0654001301990004c04fc00130ecf0004c11a4001306370004c133c0013029f0004c0a84001300030004c29c4001302a30004c2bf400130e190004c36bc00130da90004c092c001305e90004c1884001301a90004c1d24001304c70004c1294001304470004c0d6c001304810004c110c0013043f0004c1e94001307a30004c292400130aa50004c2824001300070004c180c001300090005c29fc00170d0d0005c029c001700a90187400261376000986088002616fe000986a08002613b60009830280026098a000980598239a000f07a50003c2584000f06d70003c1c5c000f001d0003c337c19d5000380008000e000e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x980cd80026032a0009809f800261d9e00098234800260c6e0009826780026053e00098150800260006000985388002605460009857e800261c32000986d7800261b52000980ae800260012000b87278002e0852000b83ab8002e0ec2000b86a98002e09ae000b85358002e0f96000b85f48002e094a000b813a8002e041a000b82e38002e088e) (ReplayFast.packedGroup 0 0x9800080026033a))))
def a18 : List (Nat × Nat) := [(1,0xe282b8122041), (3,0xe046af2e8027813006102f011408203e01b807403200e), (4,0x1c507c035014209e04c024408203e), (12,0x19701740b605702b015004f01f00e0060016), (15,0xcb81c506a03041700ae05602a010006e02080f807800e), (32,0x3e41e20c105d82dc140091)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e9000dc0a7c00370e19000dc36bc00370247000dc02b4003709bb000dc0f2400370a71000dc0a8c00370afd000dc32cc0037018b000dc205400370723000dc215c003706f9000dc2adc003706f3000dc14a400370281000dc203c003703b9000dc2dcc0037001b000ec142c003b07b1000ec204c003b09a1000ec111c003b0215000ec0a2c003b0a01000ec2e14003b0c15000ec133c003b066b000ec17f4003b0637000ec1164003b0adb000ec00740043043f0010c121400430a4f0010c2c0c0043081f0010c009c0043036b04b1400260c4200098252800260bd2000986d48002600060009814f8002605420009800080026000e0009870c800261b5e0009812380026015a000984dd8002614e200098151800261d9e0009865980026032a000985fe800260012002183f580086166200218541800860042002b8223800ae0e92002b85c2800ae155a002b8267800ae0cd6002b831b800ae0142002b822c800ae127e002b878d800ae01de002b8481800ae173a002b836d80ac2004300010010c0654004301990010c04fc004308830010c1124004304450010c001c004300030010c36a4004302a10010c0e240043038f0010c193c00430b990010c0e2c004306210010c17a40043024b0010c0e140043029f0010c386400430daf0010c091c004300ad0010c26ec004303c90010c29c40043015d0010c095400430cb30010c110c0043001b0010c10fc004309cd0010c265c0043081b0010c1eb4004307a50010c1e9c004302750010c046c004302150010c2684004303450010c10ac0043075f0010c099400430b4d0010c25c4004306030010c09ec004309610010c1aa4004306470010c311c14110009815080026000200098001800261b5e000986d480026000e00098123800260bd20009870c8002617fa000980ca80026027e0009844180026089200098222800260712000981c7800260c9e000985cc8002607160009814f80026015a000984dd8002614e2000981518002615fa000980ae8002619660009842b80026050200098407800260012002185b98008613420021814580086003600218223800860e920021860a80086099e00218335800860c6e002180508008608b20021807980086003a0021821f80086149e0021824280086104a00218243800861606002186ab800861216002180138008600f600218308800860bb2046e800ec01bc0f49001b84418006e0892001b82228006e000e001b80018006e1b52001b81508006e0712001b81c78006e0c9e001b85cc8006e0c42001b82f48006e0496001b80008006e053e001b85388006e0546001b857e8006e1c32001b86d78006e02ba001b86598006e0886001b821f8006e0c16001b83d28006e0f4e001b83d18006e068a001b83068006e0f12001b81a38006e0016001b86ab8006e0042001b80798006e17ea001b822c8006e1492001b878e8006e003a001b800d800ae006a002b8662832ea004303470010c1e9c004303450010c1e9400430c470010c2d1c00430acd0010c282400430e170010c00740043001b0010c00d400430cc5065d4002e0886000b821f8002e0f4e000b83d18002e068a000b83d28002e000e000b80018002e1b52000b81508002e0712000b81c78002e0c9e000b83058002e1106000b82248002e088a000b85cc8002e0c42000b81258002e0002000b814f8002e14e2000b81518002e15fa000b86d78002e1966000b803a8002e1a02000b86df8002e1d7e000b845b83482001302470004c05740013009104e64001e0002000780018001e1c32000781508001e1b5e000785388001e1b52000780ae8001e1d9e0007814f8001e08d20007831b8001e099e000780048001e0016000783b38001e1712000780d28001e034e0007843a8001e0e32000782528001e10a2000782638001e1562000784dd8001e1c46000787568001e088e000782408001e1a92000782218001e0c060007855a8001e087e000783d28001e0f46000785048001a001700090005c0004001700030005c3864001702a10005c36bc00170a710005c36a40017015d0005c3b3c0017000b0010c2144004300210015c10a4005701dd0015c158c005709bb0015c301c00570197043d4008608d20021831b80086099e0021819780086054200218148800861722002181f1800860ec60021855880086094a002184948008616a60021814280086168200218223800860caa002182408008608860021821f800860f4a0021878e8008601ca0021800980086115e0021853f800860c8600218480800860f7a002185d48008615aa0021814b8008607b609548009c08340027023d026b4002e105a000b80048002e1d9e000b82348002e0c6e000b82678002e0002000b814f8002e0542000b80018002e14e2000b81518002e15fa000b870c8002e1b5e000b86d48002e02ba000b86598002e0bd2000b83108002e0716000b81c68002e0962000b850b8002e0e92000b82638002e094a000b813a8002e04a6000b82238002e06b6000b82408002e0886000b821f8002e0f4a000b85248002e154a000b80058004e14fe001386868004e07b2001382a58004e17620013813f8004e04ba001383bb8004e018a077a8005c20b4001700030005c29c4001702a10005c000400170daf0005c3b3c001704690005c18dc001704cf0005c1d24001704470005c110c0017043f0005c1e9400170aa50005c188400170a490005c1294001704810005c3864001705e90005c131c0017035b0005c36a40017015d0005c002400170a170005c094c001704b10005c09d40017029f0005c06a4001709bb0005c0a8c00170afd0005c062c0017023d0005c002c002707a30009c3434002700070009c0224002706030009c0efc0e45000b81c68002e0716000b81ec8002e0d22000b85c38002e1032000b81d98002e11c6000b84f88002e044a05328004c000c00130da90004c00040013015d0004c0a840013029f0004c002400170b890005c069c001703ef0005c0fb4001708510005c26ec14d9) (ReplayFast.packedGroup 4 0x261b520009800180026053e0009815080026000200098003800261c32000986d780026048e00098056800261376000981e48002614e2000981518002602ba00098659800260bd20009831080026071e000981c680026094a000980048002e0962000b850b8002e04ea000b81298002e0036000b85988002e003a000b80108002e1506000b85b98002e1342000b81458002e0016002782238009e0e92002785c28009e182a002782678009e0cd60027831b8009e08b60027822c8009e0d56002784798009e173a0027836d80ac2001702a10005c0004001700030005c36a4001700070005c091c001703c90005c057400170a170005c0074001703890005c0e3c0017064f0005c0a7c00170a710005c0a8c00170afd0005c110c0017000b0013c1e241aad002181e480086048e002181ed8008608360021855b800861d42002181de8008602fa09c48005c110c001700070005c000c00170da90005c0a84001703890005c0e3c0017064f0005c0004001702470005c0f240017015d0005c285c0017001d0005c1e240017060d0005c10fc001707a50005c094c00170cb30005c01e40017000b0010c15cc0043025d05d8400761706001d80aa81bca00370da9000dc00040037015d000dc0a8400370009000dc12c400370275000dc220c00370449000dc111400370007000dc000c00370389000dc0e3c0037064f000dc2e640037))
def a19 : List (Nat × Nat) := [(3,0x7141f009e04c024408203e), (4,0xe2835013c098048821408203e), (9,0x3fc1e20e506283041600af), (14,0x2000c506082e015e0ad050024411e085), (16,0xfd07c83c41820af0520280128091)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4888001c13840007045f0001c1174000707c10001c057c0779000186d480006053e00018150800060002000380ae8000e0006000786d78001e1c32000780038006e04de001b85c68006e10a2001b800d8009e0276002787208009e004e002b8123800ae0792002b85be800ae156e002b8388800ae0df2002b81dc800ae0042002b81f3800ae0fba002b80d3800ae1476002b848a800ae1376002b8711800ae0b6a042a8013c0004004f00030013c3864004f0da90013c001c004f0b8d0013c006c004f0e410013c2e44004f04a50013c1954004f013b0013c2144004f0b7b0013c09bc004f015d0013c3b3c004f02a10013c22bc004f023d0013c3a9c004f00130013c2c74004f0d230013c3ad4004f0835071f4006e0006001b80008006e000e001b85c68006e10a2001b85bd8006e1c32001b81508006e1b5e001b86d48006e02ba001b87678006e1106001b814f8006e1d66001b87588006e0286001b80ce8006e0eae001b80098006e015a001b82528006e115e06548003c0004000f00030003c3864000f02a10003c36bc000f0da90003c0574000f029f0003c001c00370113000dc04ec00370189000dc285c00370e41000dc006c004f02470013c0f24004f0b7d0013c2adc004f07110013c1be4004f03b90013c0084004f03e70013c1f74004f01a70013c28ec004f09150013c26ec004f0e230013c16d40855002181e480086048e00218150800861d4e002181f180086105e0021859f8008607f60021858581f8a003702a1000dc36a400370001000dc057400370007000dc04ec00370003000dc044c00370a17000dc06240037029f000dc29c4003702a3000dc36bc0037001b0010c069c004303eb0010c0fbc004303ed0010c26ec00430e230010c299c0043042b0010c2c240043023d0010c2c6c004303db0010c20d400430b670010c38fc0043014b0010c28dc0a95001b80008006e0006001b870c8006e1b52001b80038006e0542001b80ae8006e0276001b80898006e142e001b87208006e1d9e001b82348006e0c6e001b82678006e0ec6001b82238006e0886001b821f8006e1722001b82528006e1b5e001b82408006e1252001b832a8006e0312001b81308006e14e2001b86598006e1d4e001b81f18006e115e001b853f8006e050a001b85a08006e0172001b83218006e0042001b81218006e0036002785d48009e0f4e002785bc8009e01de0027873f83882004304690010c18dc004304cf0010c0a840043015d0010c04ec00430a170010c0f8c00430b410010c0a14004307630010c111c004304430010c10fc00430b910010c1294004304810010c1d84004304d70010c09d4004300210013c0f6c004f0a5d0013c1fbc004f09550013c2bfc004f0a2f0013c0fd40e75002185c880086094a0021832a8008617520021807782aea003704a5000dc11a400370929000dc1954003708af000dc190c003700b9000dc0cbc00370b53000dc0a4400370243000dc2b5400370ba9000dc03bc003705a1000dc1b6c061d000780008001e053e000781508001e0006000785388001e05460007857e8001e1c32000786d78001e1b52000780ae8001e1106000782248001e088a000786598001e000e001b80a18006e078e001b85018006e1722001b82528006e0036002180138008607c600218010800ae07f6002b81ff800ae0806002b8621800ae0026002b8123800ae0fc6002b8598800ae0ec2002b8535800ae0a16002b8545800ae0306002b8020800ae04ea002b8541800ae04f6002b840b800ae0de6002b86cb800ae06b2002b8015800b600e6002d8527800b60f12002d8021800b60f4a002d83d1800b60886002d8555800b6088e002d8241800b60f96002d800a800b60cd6002d8421810c2005700c90015c161c1b29002784288009e02ba002780a18009e1406002781e38009e07ca002780d38009e18aa002785cb8009e1c4605ac8010c0004004300030010c386400430da90010c001c0043015d0010c050c00430a030010c3b3c004304690010c18dc004304cf0010c1d8c004304470010c110c0043043f0010c1e9400430ab10010c29c400430b910010c292400430a090010c0cb4004302a10010c36bc00430aa50010c1294004304810010c24a40043001b0010c1954004303c70010c0a7c004302a30010c32cc004303e30010c0a1400430b410010c004c004308af0010c29fc004306430010c0074004307610010c29ac004302750010c2ea4004300ef055d40076094a001d8234800761252001d832a80076115e001d832180076065e001d85a9800760522001d81218007615aa001d85d48007601da001d8077800760e2a001d836d80c3a00370001000dc000c00370e19000dc36a400370007000dc057400370143000dc280c00370b91000dc1294003703c7000dc0a7c003702a1000dc29c4003702a3000dc2bf400370daf000dc32cc00370b89000dc06a40037038f000dc0e3400370e1b000dc325400370a39000dc1704003705e3000dc12c400370a17000dc362400370021000dc091c003704e9000dc060c0037027b000dc096400370275000dc094c0037001d000dc27f40037028b000dc002400370b31000dc2a0c0037000b000dc110c00370447000dc1d2400370c15000dc133c0037066b000dc34fc00370637000dc1aac08b5000b86598002e087e000b83058002e0f12000b83d28002e06b2000b80398002e00f205748004c08641621000780008001e053e000781508001e0006000785388001e05460007870c8001e1b5e000786d48001e02ba0007800380026048e000981e480026015a000984dd800260012000b81f28002e07ce000b85c48002e07d2000b81f68002e1476000b824c8002e10a2000b829d8002e1342000b87118002e0b6e000b80c58002e13f6000b820c820ea00130da90004c000c0013029f0004c0a84001300010004c001c00130e190004c36bc001302470004c02b4001309bb0004c0574001300090005c214400170a590005c2b5c001703e30005c3a7c0ac5) (ReplayFast.packedGroup 3 0xcb30015c118c005705bd0015c01ec0057045d0015c110c005704890015c111c0057046f0015c366c005704850015c22fc090d0027821f8009e0c1a002783058009e0f4a002785248009e1b4e07a2800dc000400370da9000dc090400370cb3000dc08ec003708a1000dc18dc003704cf000dc11440037044d000dc112400370461000dc118c0037029d000dc16f40037007f000dc01e400370145000dc05040037045d000dc0d5c00370a43000dc09a40037015b000dc084c00370119000dc001c00370bbf000dc11f4003705ed000dc112c003705ff000dc111c00370443000dc18340037090d03054001e088a000782688001e08c20007822e8001e1b320007821f8001e090e000783368001e0c76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b814e8006e0b7a001b803c8006e03ea001b80a28006e0282001b81c78006e0712001b81c58006e0996001b82688006e08be001b822e8006e07c2001b83698006e0036002d8311800b604a6002d84cd800b60c7e002d8645800b60056002d821f800b60f4a002d83d1800b612c209848015c1134005704490015c295c005704450015c11840057) (ReplayFast.packedGroup 1 0x6e0002001b86d48006e0482001b86598006e0476001b84508006e0c6e001b82678006e08a2001b82308006e08c6))))
def a20 : List (Nat × Nat) := [(0,0x714122041), (1,0x1c407a02fc148094), (3,0x6360e204b823c0ae05602a013c09c04c013c082030), (4,0xff07c83c41c80d606a030417c0b7), (5,0x17e01580a804f02000bc04101f00f002c00e), (13,0x8083901c20d4064031415c0a104f024410a041), (14,0x35784041fc0f807883381980c806082000f006403081780a804f02280f804000e), (16,0x7141f20f407883801a80cc064030415e0a004f8238108041), (19,0xed46af2fc07102820c005602a013c09c04880f8060020), (21,0x34417e43880c805702b015009e04e0260100041)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d80268017613a2005d8524833d2009f04690027c116c009f0c1d0027c23b4009f00d70027c1ff4009f08c30027c1754009f004f002ec0a9c00bb08df0155401660896005982ff80166088e00598221801660cde00598306801660c16005981a38176200ab0da9002ac056c00ab0269002ac000400ab045d002ac0d5c00ab068b002ac290c00ab0303002ac0c5400ab02e5002ac243405e1005384d582792008b0cb30022c0004008b09890022c09a4008b08070022c01fc008b0da90022c056c008b038d0022c0e24008b04d10022c290c008b04610022c1174008b00530022c2604008b00150022c18dc008b04cf0022c1144008b044d0022c1124008b004d0022c1e94008b0d9f0022c1224008b06010022c009c008b04470022c113c0895001580008005608be001581e1800561302001586598005613120015813480056100e0015803f8005600f2001586d48005602b60015822e8005606ae001583458005609a2001585218005608c2001582348005608b2001586308005608a20015822680056089200158026800560f4a001583d180056002a004582118011604b200458022801560a360055813d823e200a7029d0029c32cc00a700010029c262400a702690029c201c00a7007f0029c01ec00a700750029c36a400a7015b0029c1a2c00a704d10029c290c00a704610029c117400a702550029c151400a70053002ac18dc00ab04cf002ac114400ab044d002ac112400ab004d002ac274400ab07a7002ac367c00ab0489002ac367400ab060b002ac2c4c00ab068501824014e0002005382318014e07aa0053814e8014e1966005384c48014e04d2005384038014e01c20053803f8014e00f2005386d48014e02b6005383458014e09a2005382308014e08ba0053812a8014e08d20053822c8014e18c2005382288014e089a005382248014e009a005384e88014e0f4e005382eb8014e04ba005380288014e0abe0053813f817ba009b04450026c10fc009b066d0026c121c009b063b0244400ce196600338000800ce131200338134800ce100e0033803c800ce00ea003386d4800ce02b600338345800ce09a20033822e800ce04aa003384e8800ce0f4e00338393800ce1a5200338244800ce16260d9c800dc0e240037038b000dc00040037045f000dc36a4003701e1000dc006c006700330026c0684009b0ca30026c010c009b06230026c266c009b05a50026c26cc009b09b50026c255c009b094f0026c1434009b09eb0026c2684009b01b70026c070c03ad004386d48010e0002004380168010e028a004380a08010e03c2004383458010e1486004384c48010e1966004381348010e02b2004385f88010e0232004384038010e08960043803b8010e00f20043803e8010e00fe004380268010e000e004382248010e089a004382288010e099e004384428010e0c6e004382348010e11420043822d8010e053200428026c1184009b004b0026c317c009b05f70026c1e94009b07a30026c339c0f4d004b84d98012e136a09d68021c32cc008700010021c2624008702690021c201c008700eb0021c01fc0087007d0021c01e400870da90021c0564008702830021c1a2c008704d10021c290c008704630021c11840087045d0021c3664008700070021c1ff4008704490021c013c0087044d0021c1144008706110021c133c0087098b0021c185c00870c590021c32a40bf500418659801060002004184c480106100e0041803f8010600f20041831b80106007a0041826780106000e0041822880106089a04488019c006c00670da90019c07840067038f0019c0e240067038b0019c0e14006700010019c132c0067068b0019c118c006703e10019c1b4c006700330020c188c0083099b0020c1694008309b30020c26d4008309bf0020c143c0083050d0020c0724008308270280400ce1b5200338000800ce005a003380a2800ce0282003380f0800ce0d1600338521800ce131200338231800ce196600338134800ce02b6003385f8800ce023200338403800ce08960033803c800ce00fe00338227800ce094a0033832a800ce00660041844280106150e004182288010603d60041835980106040e0041822680106045200418113801060a7a004182248010613460041824b80106000e004180f780106136609e48019c32cc006700010019c2624006708070019c03ac00670da90019c07840067068b0019c1344006704630019c117400670d9b0019c10fc0067002b0019c1144006704cf0019c18dc006704690019c22840067045b0019c07ac006706b30019c081c006700d70019c0a5c006702290019c089c0067053d0019c1fd4006707fd0019c125c0067028f05df400b608be002d83df800b6135a002d84e182e0200370141000dc0e340037038f000dc0e240037038b000dc00040037068b000dc138400370463000dc11840037045f000dc117400370da9000dc32cc0037029d000dc09040037023b000dc16f4003705a7000dc22840037007d000dc006c005b01a10016c328c005b002d0019c188c0067099b0019c1694006700330020c00f40083044f0020c183c0083044b0020c111c008304430020c180400830a450305400f60c6e003d8267800f608a2003d8226800f60892003d852b800f6088a003d8000800f608c2003d8659800f608c6003d82de800f600fa003d8268800f61b52003d8521800f6004e003d8221800f60912003d8223800f60896003d823a800f6006a003d8242800f6148e0486801ac18dc006b04cf001ac0004006b07a5001ac2924006b0da103d1400ce07a60033840d800ce077a0033862d82682005b00010016c36a4005b02410016c32cc005b023b0016c2284005b06370016c133c005b04510016c1134005b04490016c1184005b04630016c0a74005b05bd0016c01fc005b007d0016c01e4005b01f30016c0514005b01410016c0784005b02690016c0564005b02130016c0464005b00070016c275c005b05ed0016c317c005b06090016c1e94005b0a490016c36840f45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d8268801761486005d82708017608c2005d822f8017604aa005d80228017613ea005d81eb80176009e005d84c0801760786005d832d801760526005d8028801760c6e005d801380176099e005d822880176089a005d822480176009a005d8244801761b3e07a48028c11a400a3045b0028c307400a300d70028c1ff400a3027b0028c175400a30051002ec146c00bb0615002ec096400bb0449002ec108c00bb004d03d24013e08c6004f81eb8013e0b4a004f82528013e071a004f81c58013e070a004f82308013e08ba004f82a28013e0cce004f80f68013e0a7a004f82ac8013e092e004f812e8013e0d0e004f81498013e009e005d831b80176099e005d82408017608a2005d8226801760892) (ReplayFast.packedGroup 2 0x1761b52005d810b80176053a005d80008017608ba005d81ab8017608c6005d81c7801760da6005d81348017602b6005d8659801761312005d84038017600f6005d802c80176089e005d80758017601b6005d803f8017600f2005d80ee80176071a005d81c4801760d16))))
def a21 : List (Nat × Nat) := [(10,0x76b08083f01620ae0560278132094048822009e041), (13,0x1c80e106a031415c0a104f024410a041), (22,0x7102000ff07883901c20d4), (25,0x1abcc6c5d007003501900b1057027413009104001e409e041), (26,0x76a35797401c20c904f0270122080027010406002f), (30,0xed46af07083301920ae05602a013c09c048820009c041), (32,0x1da8d5e0e1066032415c0ac05402781380980488200082030), (33,0x10007203841a80cc06482c415c0a80508278122041), (34,0x2020fc070032018a0b105702b014209e048821409e041), (37,0xf107203841a80d0067832411c04e), (38,0x18d8ba212e05702b015004f01f00ec06e030), (39,0xd5e1c40bf05e025c11e07f03f41f00ec070034019a0c8062830015c0ac054028413c098042820009e03e01c00c0040010), (40,0xed617e0bc04b823c0fe07c03201760b805702b015009e04c825011008003a013c07c03b01c00dc060020), (41,0xff07703901a80d0067833411c04e), (42,0x19c0c805882b815809104001e009c041), (44,0x686094032015c0ac05400e006e030), (46,0x10107003341900c505882b814209e048821409e041)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250033c295c0b09005d8234801760d32045a8028c169400a304cb0028c0f8400a3038d0028c0e3c00a3038b0028c138400a304630028c118400a3045f0028c117400a305a70028c152400a300030028c26ac00a30051002ec0f0c00bb065b002ec05cc00bb0535002ec087c00bb021d002ec23fc1345005184d5801460a8a00518392801460cce005181ea801461346005181de80146043e005184c78014602c6005182a7801461a7a09a08027c36a4009f00010027c118c009f038f0027c132c009f03e10027c1b4c009f01dd0027c006c009f038d0027c0e2c009f045d0027c0d5c009f068b0027c1344009f0a430027c2624009f04e10027c1184009f045f0027c0954009f0cb30027c09a4009f015b0027c0464009f08070027c01e4009f007b0027c01fc009f00c90027c036c009f00e10027c03ac009f00590027c113c009f04a50027c0174009f0ac30027c2fc4009f004f0028c014400cf00670040c0f5c010302070040c01dc010305450040c0f0c0103065b0040c0a4c0103007d0040c18dc010304cf0040c11f4010309b30040c25bc0103063f0040c1e3c010305990040c13e4010309a10040c2b24010309a30040c102c010301750040c047c02e1007d8234801f608b6007d806b801f60d32007d82ea801f60512007d8237801f60a42007d84d98184a00ef0207003bc118c00ef03d7003bc138400ef0667003bc1e4400ef01ed003bc256400ef09a3003bc0ecc00ef0abd027c4019e0036006786d48019e0002006782318019e071e006782658019e07c2006783698019e00ba006786598019e04aa006785218019e09a2006783458019e08ba006781ab8019e03ba006781348019e02b6006784c48019e100e0067803c8019e00fe006780648019e01b6006780708019e01d60067803d8019e00b2006782278019e094a006785618019e17e2006780278019e00a20067832a8019e133e0067808c8019e071a006781c58019e0b4e006784508019e0c6e006782678019e0902006782288019e08fa006782268019e08de006784d98019e13ca006784b78019e0c7e006782248019e0502006784d08019e00ce007784c0801de004e00778244801de00ea00778235801de0ce608ae803ac32cc00eb08a1003ac24a400eb0637003ac129400eb0655003ac267c00eb0989003ac201c00eb00e1003ac036c00eb0aeb003ac02ac00eb043b003ac317400eb038106d14019e088a006786598019e0002006784c48019e04d2006784038019e00f60067803c8019e1b52006780ad8019e08c6006783698019e08ba006781ab8019e1486006782708019e08be006782a28019e0cce006781ea8019e0ab2006784d18019e077a0067812e8019e02c2006780358019e0982006783368019e090a006784128019e051205848028c000400a3068b0028c117400a303570028c09a400a30da90028c056c00a30cb30028c262400a308070028c01ec00a300590028c113c00a304a50028c2b0c00a304610028c117c00a302910028c0a6c00a307bf0028c216400a300550028c11f400a3066b0028c29841291004f82528013e0996004f81f08013e071a004f81c48013e0496004f82318013e08c2004f822f8013e08ba004f80338013e00e6004f82348013e1142004f822d8013e040e004f83fe8013e009e0051814b801460786005183948014200e7032d0039c18dc00e704cf0039c114400e7044d0039c112400e7004d0039c1e9400e70a490039c35bc00e70bff048d4019e0996006781f08019e071a006781c48019e1312006782708019e08c6006782308019e08be0067822e8019e0f7e006784fa8019e135a006785c08019e0b4e006781408019e00ce007382a2801ce07860073832d801ce02e600738299801ce043e007380b5801ce0a62051a8033c0e3400cf038b0033c199c00cf03d50033c268c00cf021f0033c14cc00cf02970033c05dc00cf055f0033c09fc00cf00630033c18dc00cf04cf0033c120400cf04510033c107400cf00a902374018e08d2006382f78116200bb0001002ec117400bb0357002ec36a400bb0463002ec0e3c00bb04cb002ec0f8400bb06d3002ec09a400bb015b002ec32cc00bb0989002ec201c00bb007b002ec016400bb00db002ec046400bb01dd002ec006c00bb038d002ec0e2400bb038b002ec1a2c00bb0a43002ec138400bb045f002ec0a7400bb0213002ec085c00bb005d0031c018c00cf05490033c0f5c00cf00670039c0f0c00e7065b0039c0a4c00e702310039c08bc00e7053d0039c179400e7006f0039c146c00e7027b0039c14c400e703f30039c307400e703f10039c2b1c00e706370039c133c08f9006f8270801be08c6006f822f801be08ba006f808f801be02ce006f84d1801be07f201788033c000400cf04630033c0f5c00cf045d0033c0d5c00cf02690033c36a400cf015b0033c32cc00cf09890033c201c00cf007b0033c016400cf044f0033c03ac00cf00db0033c020c00cf007d0033c01e400cf01190033c077400cf068b0033c134400cf0a430033c118400cf05450033c199c00cf01ed0033c268c00cf05590033c097400cf01770033c23ec00cf02930033c019c00df032f0037c18dc00df0b530037c133c00df04510037c11f400df044d0037c279400df063f0037c112400df02810037c268400df04450037c0a1c00df006b0037c10fc00df04850037c209400df04870037c122400df07d70037c1b1c00df0da50037c0dcc0c61006b8000801ae04aa006b84e8801ae095607a68033c118400cf045d0033c11a400cf045b0033c307400cf00d70033c175400cf00670035c19ac00d70ac50035c13c40c39006782278019e08c20067822e8019e08a20067823e8019e08de006784f28019e088e006781408019e0886006784788019e087e0067846181e9a00c70da90031c084c00c7029d0031c000400c7045d0031c0d5c00c702690031c056c00c70cb30031c262400c708070031c01ec00c700590031c077400c709f50031c014c00c700550031c318408f9) (ReplayFast.packedGroup 0 0xcf))
def a22 : List (Nat × Nat) := [(39,0x3901a80c806282c415c0a104f024410a041), (40,0xe204041f80f807703901c00d4068033c1900c5060028413c085), (46,0x3b585e01fc0f804001d00d0037), (49,0x3b585f01f80f804001e80b803c), (51,0x31b17e8ba212805702b015006802080e0052026), (53,0x2e8047813a098048817808201a), (55,0xe203e81a80cb05e02a8132097), (57,0x76a35784b823c0fe07002b81580a804f013c07c03b01b80c0040004), (58,0x1abc3880fe07e02000f2061024810406002f), (59,0x1c408003f41e20d4066827412808c), (62,0x3b599742f010007f03e01e20ec072034019008003a0138070037)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1955 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1955 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1955 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1955 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1955 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1955 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1955 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1955 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1955 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1955 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1955 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1955 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1955 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1955 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1955 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1955 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1955 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1955 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1955 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1955 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1955 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1955 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1955 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1955 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1955 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1955 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1955 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1955 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1955 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1955 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1955 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1955 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1955 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1955 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1955 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1955 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1955 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1955 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1955 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1955 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1955 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1955 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1955 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1955 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1955 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1955 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1955 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1955 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1955 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1955 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1955 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1955 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1955 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1955 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1955 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1955 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1955 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1955 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1955 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1955 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1955 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1955 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1955 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1955 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1955 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1955 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1955 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1955 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1955 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1955 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1955 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1955 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1955 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1955 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1955 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1955 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1955 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1955 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1955 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1955 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1955 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1955 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1955 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1955 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1955 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1955 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1955 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1955 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1955 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1955 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1955 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1955 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1955 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1955 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1955 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1955 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1955 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1955 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1955 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1955 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1955 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1955 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1955 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1955 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1955 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1955 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1955 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1955 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1955 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1955 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1955 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1955 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1955 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1955 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1955 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1955 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1955 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1955 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1955 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1955 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1955 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1955 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1955 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1955 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1955 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1955 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1955 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1955 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1955 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1955 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1955 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1955 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1955 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1955 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1955 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1955 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1955 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1955 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1955 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1955 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1955 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1955 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1955 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1955 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1955 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1955 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1955 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1955 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1955 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1955 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1955 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1955 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1955 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1955 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1955 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1955 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1955 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1955 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1955 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1955 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1955 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1955 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1955 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1955 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1955 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1955 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1955 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1955 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1955 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1955 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1955 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1955 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 54, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1955 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11062) : outRef i%2≠0 → outRef i/2<1955 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11062 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11062 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11062 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11062 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11062 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11062 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11062 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11062 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11062 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11062 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11062 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11062 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11062 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11062 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11062 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11062 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11062 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11062 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11062 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11062 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11062 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11062 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11062 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11062 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11062 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11062 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11062 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11062 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11062 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<11062 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 35, newAt (1920+i.val)<11062 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1955) : newAt i<11062 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
