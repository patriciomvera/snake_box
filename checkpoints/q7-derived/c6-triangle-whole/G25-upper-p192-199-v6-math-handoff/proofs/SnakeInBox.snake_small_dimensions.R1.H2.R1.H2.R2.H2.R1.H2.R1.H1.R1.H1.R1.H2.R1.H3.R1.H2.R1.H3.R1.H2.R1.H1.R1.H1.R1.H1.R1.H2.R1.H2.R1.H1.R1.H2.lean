import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa44a90ca40a8f8a3ae8daa3368bda2ad38d39ace7b4de56804e0cc6e31a28d82764a2f289c8701fec837a35e8a815f908f10983754824373481909508068b7a294a1c0d928a30b742e02668a1328482ca101c568157855d07341cc0cd8335106441404a83270c982d50b442cf04801bb else (if page < 2 then 0xa4768b04e813a14e893bc67a59e267912ce4b419554b4d2dc471d1d863e98f647418f56c511d36cd2934a47290da2bda133a74eb43a719d23ac1a896518c042fcd8f02ff4bfc6914bf263b8bfe699c8aa225c8962268899225089e227458e67559c166e189d653042d64042ed61be89b else 0x8212008956255c7e065597dfe5567bbe4c0795de5679564b489e6361897a07f88d60798cde3857ff63308ce5f698cd5f678cca3317b9e23778f5e3c88b9e3a88aa0808005d7175b9eea7595d63784580a00058136031814605e920a47d6965a56940a47a8e0a2c5587565559969be93f)) else (if page < 5 then (if page < 4 then 0x968e7e194e6537919e7fc9072423906e7ee8eee3c48ee23cb8eea3c38f223b98c123039eaa30c8c027a19e928209e8e79a9e76799663d98a68019fd67f9a017e2df8a9eddf877bde76879827879e0277f6251893773640490266429ae231d59496b75af16b48cf621856a55ad56995ab else 0x2a6ca9929e8a7823fa75a618dbfd6fe5bec6f45bcd6ebdbaa6da1b5a6d49b486cf1af76ac9a9e6a4da826949a245e2970652e13c34b8521d47710a6411ceba31d8c0928dc9b116444310e002f3060285da1168939b526e0a0f66df9b8a83ea1e266699a2670999e66fa09a673a0a2874) else (if page < 6 then 0x44d513244b512944a1125448911f447911a43c10ea4304fba3898e233884e20387ce1e3868e19384ce0a3820dff3788dd23744db236c4d1a3460d16344cd12342cd08341cd033404cfe33f0ce13374cd63354cbe32e4caa3274b092c1cb042bd4ad32b3cace2b20ac52ae0ab72ab0aaa else 0x23e08ea0cb03290c901c104b0127243435107a01c40528128a626986a5e5b726b4dace6b11ac36b0996a65a19676589961657d95e649d91363518d063398ab58914f94d1533c4ced33a4cdd3364cd13324cc13214c613174bfd27549c526d49a52674999263497d25c496d25a48b122b))) else (if page < 10 then (if page < 8 then 0x87fe69898b262676e1db79229d9387edd9187ddd9087d5f3e7cede3e7841d667591d586941a4f6c6dba6487121a428db186c4cfdd6c59b126a21a6626b5a4661e89366939a48690c10e5bd52c359855fc2f9d1ae55009b05c109aa26a14ca40e416605950343eb8fa63e9414f267414c else (if page < 9 then 0x6379bbe6f2a72566866a9596a63a54f1bf76f9e985a5fe978a5de976a5d2973a5ca971a5c296fa5ba96b00ec2397ee0c31816c9c0273cf3b3cdd4668dc2816a05688e958a566932678da1c683989168259dde775a04280c753a3ab8e4a6ac8e725948b6263d8b8a525881649887f269d else 0x56281dc40295b15be1f4698b67735dd5afe3480b1a6eee05800d1fb766241968b2886355c9aff477d9dd231d6e84a35b3e4b6297a3a8d3a65611dae8f5df15a0748cf00448e32388020006898754d934b4a09142595dae868bda6566c4d1f2c65b326c3da8669059396e3db4a0198197)) else (if page < 12 then (if page < 11 then 0x12d44d051a146a12a852208f021c0e3026076b5da99a19e8c9b5e5a080b61d67e863d0888e0919c99f9f9c9e72b9bde0937565e9e92b60a782ae68d8caa716a1226f69c762547a0202c928dec17b19e81912de86823a09c9c5e0287001e067a724d37f2e83f774c09855a5679a60d594 else 0x8e8a6db68a5a5b68c96e49b4532b02c1fa27754bf605ac2745a88148575031994d01da3ec95f0a125ea67aa5e478ba205e0c441ab99c631677b1d1298d683672e280a81e1a079b651b21c7d39257b15dd51555da0765e07383195b57a173a5bb16e233e0511012cf360f855f15cc1732) else (if page < 13 then 0x1bc019a23dd5212ea8feaa60425f1bd42bb026c3a76bf07a700e0099689444b8edcfe80d2813724e9b9fa6106b51fd8ebe1fddaf81eba68110a59cb671da7799ae44c825244e0abc6dc7765b2668adab64be1ae964ed28445119b36b9d65954e134d63810d46ae191a0a0c37a1c08e4c else 0x4d1d3486de8fec0038e3e1330c6956dcbea09e405508f44c40e1448e06404e514f814440592c1565db2e8b95da604e621f55b26c72e0d0085a5db305b656d25a2909d42702ba1d5886871e8ea90315b050a002b98b31fa9972a2d563198c789fe36a24e1d958b250c932ea0376cbc7c9)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1125a558798b5d894d21e4329b1f06168184d80ba05db99c9468d0a868dd7425d1444c6c119db2b59b02120946c4ad87000c0428b1d4d2a11e48789084c7c47e187fd634cbb85a489554ad1e9194992c722b9da57dd0d0d901666054acea57a8259568f9be36e04a81323ca64883e28d else (if page < 16 then 0x6e35fe9768c1e71db84781bc408913065d602bc25b04f04555ff410705b48c13af4f32904672443c4f2c99a8a3d5d78d1c38acb1b2af5a282c51ada38c0d212308fa33e90d9c702e6d5519054d11e63968cad9fb3a604a022a681a9e3da576c908a821981835daddd75db576a91f9eb1 else 0x3888d146b218dd6b328618f0517114809bd3d895eb0821de646309cd2eb886a7dd5fc08735565a05db856b59c6538a8b0a4cf933836ecd0667bdc6e71be6517b35de523a5c71700de90a0704b7593a71889655cb428143e08be80b95426cf27edab5655d38f4b5a3222029566011078e)) else (if page < 19 then (if page < 18 then 0x6e31b8a7cbc50c50a99c53cb5ead5bf5b2da5ee3956ca007a4da44fb08fc0d91bb895c52f8f3e114c4450c0875b1c2424a0e6954f552cf3499581989c44e4e4db17f29c25580465c884343c2cd7dd834695446e2671a35d876e3ca600d2d99455e5078d92986b25bc76dce21a6dd23f2 else 0x9062805a17cc484364149050e6693b523231bad4cfa61e5a678de47c24f11ce966076547cdd3d5b541e1576484c8f3044e82797088c6e59f7ac10b593b9f6094f4b9e8c4a50a099029115b08884b7981511de3bd8c09cfa80a9c2e60d183c4ba60356560a316975f7d518e39f2f85ab7) else (if page < 20 then 0x6b6dfac7d863a90608ea16dfd84160d980d7554c96139069b13fa9680e901e401a15dc02285351319b07a249cfb9c223079c1e26e8ae229a9c14e3522fe296662e5d396c221b9fb5d148f91afb8f14f4f8dde3108d6c02fa0225e78109ce2907a0489fa24b79689b989fa641f9fda5e0 else 0x606226c99967a503104a39d80d198dd9ae4743e2de8af5b1931603fc02e9ad05d699920128b171bd960027b2791775a6b29ba23666e8069c6cea38f2481ad90fdd5ed8949b8e111c44f28a15db579cead3a5c21104d87b78d7d18a43d199f6680fe724e4b7f78c5d03157c4b66984e31))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x8afe37e76cdb1a3b408a2597d800278005d7c64a3896b0f1c756a1c58e954c36fcccff6302650275028f8b7488b9075ad121d07600bf5c80208c2be7bb49929e587a10728f1d01ec7a53b44ed28c6268066319210c3452d56382f488767a97749d7b1b615f260d636f6e19b806e09805 else 0x3ef0e6e6e78c3e2f18bc12c9cc4a3b393742e695cf2fbca404d3d39839c939a39c5b875738e6755e58338c7ce9e4a7945d6ed54599c18bd7675d8255b81cfd62e66af5d017708fd97442b5d24f95b16f45c28ba13a54bcf451939b90353a560a26463dad5d0608181f592e37b4d5e35c) else (if page < 24 then 0x217486c424088d73658c462ec88e512983a3d2a3e91c0e7f48fa296aa5b095e6e256b81c3c86f21b8ee473124f3500d83e607965b22908b6229808438bc49e143e70d6e225897c398388b212a28f803fb92e50e8221dbb4002d6780c14809061a2ff0e098497a1dce034100f433663d2 else 0x207e2df1c181451db41461e122851d606f31d5c88622154151f722861dec06e8f188581e7479c7325e9402b8230126883020908591259cbb158082e5d5175289902c002fc4863cc4ef589e935c20cd4111c41dac20947fa1c840be3618edc4fa145f60b47633e3c53720b088c22ec85c)) else (if page < 27 then (if page < 26 then 0x87a4714993237f5ce0f265a4279f4c4a6472060bed12351587a753e05b113cf547c48c47015b908a53d856e93db5d59be04e923e6792529204ec34f8c70fad5d748b15201581264d14b5011a1c5dbe36b76da6d0765948b526d4982249427a52a6624e0049c5a04852215c4727ee52b5 else 0x14628b732d2b85d3030c6bc481768ec0b30e7d80f1ab9cd02f7844809084fc70653f5243083c4f7c50d4ff13f91dc07bc5d267158a919916df664303019f78a51cc813b9c4489bdcc711f15a19f9e20a13ddeb23b680e894c5cef4d444f35a2c84b99264078ad55505b1488076616ce) else (if page < 28 then 0x20e93fd94b47591fd13891a60ec561680c6974a39b1de8ea0608c0eb8da06f4537885501d1382553805671fceb914cc7051f75d1d60b12a051518841e7c70c02f14e2125152593c51ee2dd557e1b7879673b99ee622cbd273b14625b094bd0904240013845208a078654c91a9719d980 else 0x298a1dd981c21088415d6070a5d9d753210c82f1c2c8917a207521ba47717c287541ea8805204c781571078221290ce2a087118e5d8078770bec10255440e70890)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x8b6c76f34da99ca67074e8e5e99ca6707a31de182221308398df599a1f798278da48cb20bc8d3226628c031a27b8f7c70644608541e16328208877e508889721b628823614212158855215c4471e359fb213e36f11b8476898055522ac000214c79b20c470911088a03964874228c8ac else (if page < 2 then 0xa6708271f8a36534922bf73b299ca67080aa67299c606a99ca6718211e18791a670809237e27f39919ed8b7074f60a889c877c6e95565f0a1e1d54d22608db99448aa1bf0772226df1c1e253eb1ece99c40315531e2a2d12fdc76d1c2df0c22886e779a9f178e3448f8e6085220f63fb else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca6722801f8e99ca67299ca6723231bb075d05b699ca67299c21a699ca6706fe1d2e99ca67299c1c3699ca67048aa67299c2269ae5545483b1bd88da5dbdd3f8dc699ca67084e1e2c4908aa87838aa4f0a1b246e81d79779)) else (if page < 5 then (if page < 4 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c) else (if page < 6 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c8d9299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c))) else (if page < 10 then (if page < 8 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else (if page < 9 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca670847a67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c)) else (if page < 12 then (if page < 11 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c) else (if page < 13 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else (if page < 16 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c)) else (if page < 19 then (if page < 18 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c) else (if page < 20 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c) else (if page < 24 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c)) else (if page < 27 then (if page < 26 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c) else (if page < 28 then 0xa67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c else 0x299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299ca67299c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xa084ee82137a084be8212da084a68211fa0847682119a08447f810407e02f8203f017807e080fc06e01f8203f01b80bff810407e03b8203f01d80beec0f603b00ddd80ec05601b9b847e6c07601f00e006e032013005adc0ee03700bdb80dc04e017e20410188046080c40520118203101780465e11f978447780bc04e00fde02f015809f680b405600dec05e02b005eb01d80b4057d80b405600bec05e02d015e701b80bc04fb80bc04e0078f84663e111be01f00d805fb00f806c01719088d900c805401364032017004d900c805c02b5c03e01900bee01f00c805e8804401e009a20110078036780bc02200f9e01f008803ef00f804401f7804401e007f804401e007bc02200f005fc02200f005d1026804401b3405a011006da01100680166804401a00bb402200d005c9014804401324032011004d2019008802648044012005c8044012007,0xa400a2a0a1409fe09e809d209bc09a60990097a094c091e08f008c2089408660837080807f2078e075f0730070206d406a60690067a064c061e05f005c305950568053b050d04e004ca04b4048604590443041503e703b9038b035e0330030202d402a60279024c022001f301c70199016b013e011000e300b50087005a002c0000) else (if page < 2 then (0xb88506e2111de06702780bf781ac09e02fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813f6819409a02de206d02680b7e81c40da04de206d03280b7881b40d602de206902480a7c81c40d2029f20710348127c81a40ca049e206903280a7881a40ca049f20710348197881a40ce029f2071034819ec214fb08506c2137b084470817c0b2051fe05f027807ff81840be01fc205f027807ff81840be04fc205f02d807fe81840ba05bc205d02d8137c81840b2019c20590248067c81840b2049f205902a8067081640aa019f206102c8156c815c092019f205902b8127081640ae019f206102c815f881840a2011e2051024804708144092011e205102680470814409a011a204d02480478814409e011c205102780473c0de04f007e781bc0be04fcf037814409f9e05f028813ef814409e047fa06d02e81376813408a00db604f026812ec812408a009d205902481168a10d,0xadc0ac60ab00a820a540a2609f809ca099c096e0940091208e408b60888085a082c07fe07d007a207740746071806ea06d406be06a8069206640636060805da05ac057e0550052204f404c60498046a043c040e03e003b203840356032802fa02cc029e02700242021401e601b701880159012a00fc00ce00a00072004400160000) else (0x5882bc15608fed05682ac11bda0b105682afac1760af055dd82bc15608beb05d82b4157760ad055822eec15e0ad055d882a414a089e705b82bc14f6e0af053821f9c1520a7043db82a414e087b705782a414fc20a104e82678414209f04ed0827c13a099df050827c11fbe0a104f825e8413e097047ef828413e09be106e828413b4209d04d82368413e09d04ded82ec13e09bbb04f826c117b60bb04e826eec13a09b045ed827c13a09bbb04f82741374209904b82275c16e09f04beb827c12e087b704f825c10fae0b704c825edc132097043db827c132097cf057827c11f9a0ad04e82373415a08d042d6827411a085c90548264113920a9044821724132089042d48264112087810388184083020790308106040f2071020c081f40c20418103e81c40830207d03c8106fe141be8507f81ec0b603bfa07b02d80eef2161bc8506f211fbc8447c81dc0ae037f207703380dff81e40ee037fe07903b815ee2161,0xb0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae0198018201540126011000fa00e400ce00a00072004400160000))) else (if page < 5 then (if page < 4 then (0xed075833415bfa0ed0758337e41d20c9054f4839c1920a98083841ba0a1e106e83641a3fe0df067827ffc1c20df04ff0837c19e09fff070837c19ffa0dd0668277f41ba0d504eee835419a09dfd070837413bc20dd0668277841ba0d504efe83741b609ddd06d833413bf20d90648267841b20c904cfc83841b20c9f906c8354133b20d50648267841b20d5064fc83641ae0c9f907083641afc20d906b8327841a20cd064f0834419e0c9d10678334193dc0de068033c19408e0277703781a00cf063023809dde0cf063813f3c1960c7027e8833c18e04fd1067832c09fd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117b20c90628227a41b20c9062f3833c18e087e706b833c18fce0cf064831f5c19e0c9063ea833418a045d5064831408baa0c90628217fc17e0b704fff82fc17609fff05f82ec16ffe0fb05f82efe817c0bc05d82c815409afa05f02f01760b205500ebec17609b01dfd82ec15603bbb055826c0777e0bb055826fd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bdc82dc14e037,0xc840c550c260bf70bc80b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106ab0655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a022401ce019f01700141011200bc008d005e002f0000) else (0x7802a013007001400638015009803000a0031f009e04c01e003c018f004f02600e001e00c7e02700f801c009f14189c5022404103fe07ffd03efd81efe40f3ee077f503af781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3aa055d1028df80fef407b62031af017d680b6ac05752029a7013d280967c03f3601b9900ccb805e5402b1e00f8d006c5802e240130a0058083fc1fa0e1fd07d83d41bb0107f83f41f7fe0fb06d82effc1f60eb05dff83ec1d60dbfd07d83ac177fe0fd07d82effc1fa0fb06dc041f20f5074fb839c1ae0b7ff07b835c16ffe0f707382dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7,0x82b07e207990750070706cb06b5069f06890674065f064a06350620060b05f605e105cc05b705a2058d05780563054e05390524050f04fa04e504d004bb04a60491047c04670452043d0428041303fe03e903d403bf03aa039503800350032102f102c2029302640235020601d701a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x3e01e00a803c01c0051f80e005401f00c0028f007002a00e006001478033815007002700a38019c0a80300138051f00cc05401e0098028e006602a00c004c0147c032015007802400a3c01900a80380120051c00c80540180090028fe05702a00fc02e0147802b815007001700a3801580a803000b0051fc0ae03f00b8047fc0f804f01f80f001ef804f01e00e601efe07802780fc07000f7e03c013c07c038007be01e009e03c01c003de009e03981c003dfc0e004f01f80c001efc07002780f806000f78038013c070030007bf819809e03f013003df00cc04f01e009801ef006402780e004800f7c02d813c07801b007bc015c09e03800b803dc00ae04f018005c01ef005402780e002800f7002a013c060014007bf81f809c03f01f0039fc0f804e01f80f001cfe04e01f80e601cfe07802700fc07000e7e03c013807c0380073f81c009c03f0180039c009c0398180039e00e004e01c00c001cfe06702700fc04e00e7803381380700270073f819809c03f0130039e00cc04e01c009801cfe05d02700fc03a00e7802e813807001d0073f816c09c03f00d8039e00b604e01c006c01cfe05602700fc02c00e7802b01380700160073c015009c03800a0039c009c030008c039fc0f004c01f80e0018f807802600f007000c7f038013007e0300063f819809803f0130031fc0ba04c01f8074018f005d02600e003a00c7002e813006001d0063f816c09803f00d8031e00b604c01c006c018f005702600e002e00c7002b81300600170063c015809803800b0031c00ac04c0180058018,0x11f211a91160111710ce1085103c0ff30faa0f610f180ecf0e860e3d0e010db80d7c0d330cea0ca10c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00874082b07e20799075d071406cb0682063905f005a7055e051504cc0483043a03f103b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1b009d402758034017b006802fc01a00b9c012007a803400b140120058c0273005cc00f600798016c00bda8eafd00e5bb08d5ffc0f807801f80f0070fe07e03800fc07c0307f03e01c007e03c0183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307e03e019c07c03c013bf01e00ce03e01c009df00f006701e00e004efe07003380fc0600277e038019c07c030013b8019c073030013bc01c00ce038018009df00e006601e00c004ce006703300c004e0267c03c01900780380123f01c00c803e0180091e00e006401c00c0048e006603200c004c0247f038017407e03000ebc01c00b6038018006dfc0f805701f80f002efe07802b80fc0700177e03c015c07c03800bbe01e00ae03c01c005dfc0e005701f80c002efc07002b80f80600177c038015c07803000bb8015c07303000bbc01c00ae038018005dfc0cc05701f809802ef006402b80e004801770032015c06002400bbc01740ae03800e805df00f005601e00e002cfe07002b00fc06001678038015807003000b3e019c0ac03c0138059e00ce05601c009c02ce006702b00c004e0167c033015807802600b3801980ac0300130059f00c805601e009002cf006402b00e004801670032015806002400b3c015c0ac03800b8059c00ae056018005c02c,0xee10ecf0ebd0e9d0e7e0e600e400e210e000ded0ddb0dc90db80da60d950d7d0d650d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0xb904ade82e7d4167760b7059d6829410b520a5042d682a414baa095042ea827412b3a095042ea826412b32095042ce826412b5608d045cd82341174e097043cb822410f8a089042d2822410b0e085fa07502af903a8157c81d40cbf40f2075f606b015ed03580afb819c04fd40da065da069032e7011eb032e7032df02e816ef81640af640aa015ea05902ad902a81179804f98156d8156b81568806402a01300900450027d02080f6080f405b0407a03bf204101cc101c8066080e405304072037ea015ea03df402b98057d019e50168096d012801690128016d0148096b011ce023940475402a005aa01900ae402a005,0x7880773075e07490727070506e306c1069f067d065b0639061705f505d305b1058f056d054b0529051404f304d204b10490046f044e042d040c03eb03d703c303af038e036d034c032b030a02f602e202ce02ba026302420221020001df01be019d017c016801540141012e011b00fa00da00ba009a0087007400610040001f0000) else (if page < 9 then (0x68832e8320091da41f80f803e01e3b583e00f1c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c08400300122007103080a404001100700237017209d04d02327407a01f00f007602a00d7702f81600af053023a3c04f01f008003e01a00b4780bc05b01f00ec04001f00b58010006102f01700a0020b001e40e206102f01600a0020b802000e206c0340140061fa0e106b833c19209f04efe83d41abf20f506afe83e41ebd60cb055fd83ac157ee0e7053f7839c18fee0e9073fd83741b7ee0d704bfb837c1afea0d5062ec835418bb60d5d706af203501980c80628213f417a09dbd0568277f417a0bbbd05d8276f41760adb90548267e41720b7b905b8266e416e0a9f504afa82969412bea0b9,0xa0b09d9099a09750952092f0919090308ed08d708b2088d0875085d0845082d081507fd07e507cd07b5079d0785076d0755071606b20676061f05d6057f051b04c40460040903b30391036f034d032b030902e702c502a30281025f023d021b01f901e401cf018601640142012000fe00dc00ba009800760054003f002a00150000) else (0x17804001e40e206702c00de3c03e01b808003e01a008801e5804d01e00c005a02a01271416e037bf45d1070833413a09902080f7281760ad04e8238117c4059c001c20de06a834018bc402080ffa01bb40d40660325a604e0072d30260031c507e03e01980c803e01e3b817c0af055029811d5500140060026e02f014009d04d0233b81bc0cf066831811c04eaa8085005001bf41aa0bc05c02c8148099b802000e20680328134060011bf02000fe07a038819c07c037eac70303501980c92c038819407803001680abab1c0c0e206f032013f901800ba05a02b015009801c0095f010007d03d01c40ca03c9601c40ca03b01780b7ab1c0c1c807903881a80d3d58e060e403881b40cc02ddd86afdd86c302f813c03fd00e2e06f02780bef008003e81e40be05701bee033417809d04d0217801be0da06b033813db40ba04f026c115fc0f807b83981adc80d406603201680ac054011004b901680ac054011004801400600257c0e405a02b01500255d03901680ac05400957c04401200500180092701100480140060025040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e58717073019b8b1bb41c8064e046d906d016b6c1abc1a8054d606870660133ab1d041e0070e8071707501aaaa022810800a0025540450218014006,0x10c5106e100a0fb30f900f2a0ee10ecb0e810e5e0e1f0dfa0dd50d7e0d350d030cba0c640c320bdc0b780b140ad50a7e0a3209c3096c092208c908700858081907da0783073a06f106b50679060a059b0551050704bd0473041c03ea03b803860354032202f002a402720240020e01dc01aa01780146011400e200b0007e003f0000))) else (if page < 12 then (if page < 11 then (0x11e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c0040011007003230038010006402c0140046e031417809d04d0217141780a004e826810b0007c83d81e80c905c7082e013a09904b0222000fd07a03b01b80bb8003f41e80dc06682b78417c09f04d025811db80bc0500274134094dc05e02741340940466002fc1740b6057027bd81bc0d806b831812dc00c005082701300908083f01f00f00700302f014009d04d02501190107f03e01e00e00604041fc0fc07c03c01810007e83d01d80dc05e70030014209e04c024310148094046022010bd00b80548298148088f607703a01ce0c60537803001620ac0540243c01800b105702b0121f20f607a03a01b00b8fa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e4001fe0fa07b03b817df00e006c83581a8098b8050026412c0940446f02f813e09a04b023bb817c0b005782a814dd00d80680324188088e806c03401920c60446c02e013209604a0223841bc0dc06c0340141b00b80500264128088c0050827813809804870030014209e04e0242000ff07b03b81bc0bebe050027c1340960476402a012008904302131814c096047022010f700b00548298148088f007483981c80c80547602f015a0aa0520232000fd07d03b01b9c50648216aa007c02200f0025f810007f03d01840ae03e01bdf810007f03b01840b603e01df40381de010007903a01c40ce037,0x12ad125611ff11a8115110fa10a3104c0ff50f9e0f470efe0eb50e6b0e220dd80d8e0d450cfc0cb30c6a0c210bd80b8e0b450afb0ab10a670a1e09d5098c094308fa08b10868081f07d6078c074306f906b00667061e05d5058c054304fa04b10468041f03d6038c034302fa02b10268021f01d601990176013700d3006f00570000) else (0x2000fd07a036c17609dff07e83e41b80bbe046af02d01580a9c08d860d502d015b811abc1ae05a02a5f010007d03d01e40b803c8003f41e80e106d82ef58033815c04e01755408f00f806e01f00d0064022004e105e027413409404671419a085bc02000f2074038812403328034012407003001480163005801b808003e0190045f010007d03a01c40d603b9600f006002d015004400b7804001e40ec07402480e22204a015006801c00c005c001f20f406c03241531802c007c032011003cb00d803c01800b40477804001e40e606801c7101fe0fa07c83b81bdce0b805802a4148088e706482dc1520a40445b82c01520a404c821e000ff07c835416e099ee05f02bc1540a90474a80d402e01600ac0152603300d80500270037f83f41f20e805bfe835414009d04d5b02781300970437202b01500a50427c03dc1cc0d605b7f03f01f60ea06d6a02701300950427e03e01ea0e406a6f826012e08fe2033c09f0007f83f41e80dc05de002000e206e028012408203e01e00a63c07f02780f804001f00d0046e0071034018409e041017de010007903b01c40ca038bc02000f207402f815c0717004001c40d806802780c2f008003c81d80ba05501c46006e02000c8050022007cf064829812c08e044021ebc07e02f81680ac04e00f5780fc06002f81680ac04ebc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e5f010007d03d01d00b803cae01f00ba05a02a01300392e03700f806002f013003a1804c016007001a00a00258010006102e01600a00209600f006002d01500900197804001e40ec07403400e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e,0x1356130c12d012911252121311bc1172113310c0107710540ffd0fa60f4f0ef80ea10e4a0df30da90d5f0d150ccb0c810c380bef0ba60b5c0b130ac90a7f0a430a0709cb098f0953091708db089f0870084d08030786072206cb0674061d05c6056f051804c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 13 then (0x554088013c09a030010006402355009a011006801a3005801c0080032013f907382f81760b704b00dac008003f81840ae0500100067a01bb4047cf8ddb1801c00800320130044600aa04901c0080032011aa8049008802801355009e0110078012aa04400a004f02280c004001100676a35781a80cc064aa814104001840bc04f0268114060020008d54088013c09a0450180080022006002554017804401e004d5e0e003001680ac05488013c092030010006402200ef906a833419209ded46af011c400a004f01800b4040011005c400a0030010004401c005e046af009f0235781cfb51c0e3c05e02780f804001f00b00465006702480dc060029008d0410006102f015407803801900900412803281240700300148047b51abc0e406a0330192c008003081780ae0490100047e41ec0e806a83241717c04001f40e804d02280f001bc08d5e07f02f815009fc08d5e06102f815009fc08d5e07903081680b3fe0fd07c836016ffe0e106e03601a00a08003841bc0d8068030013c0980487e83841bc0d806802825007103280e006002900471023c05b017807c032011d5c1c5042eae0e281977601680ac054e800e003501980c8060c6c0b605700d805dc501c0060d5c0cc0265f805600b2fc02a0051ab819c04edb60e003065c05d00eb1a02d806d8d015c02ed0c0c80245fa05602a0058028e2c0e407001900c1ac019c0cc0270133811abc23006102d00dc0400190044e80d605b01f00f007600be204a023005802080a4032011e205f823c08003f815c04001f,0x11b71151111210c81072100e0fe90fd10f870f300ef10eb20e3f0e000d730cf30cb40c680c040bc80ba30b3f0ae80ac30a9e0a860a2209cb094d08f608aa084607fd0799074d070106b50679063005bf0576051f04c804a3047e044c040003c1039c03770352032d030802e302be02990274024f021001d10192011f00c800640000) else (0x2aa83f015c07c01755507f02b80fc02ee7e0fc07801f00e1c0c0472c03901c40d406601e00c005a02a01100480140060025f823c0bb05b82000fe07102780ec06e02000fcb823c0b703700dc06002f010007c03400ebe04b017608003e81c4076030016806fab1c0c2f817803e81e40ec07101d80e30010006102f01700a004101f00f00332808c02dc0d003701800a404001900472035019006e02f01380480140048801c40c2030010004401c0088f015c09e03e010007c03200e8801c40c203000f804401c00c9701b808203e01780a802200ee405a02b0088032015005001b8814103d80c005e02000f803a5c07103580f8076030017803a5003801800a404c011002cb00e206b01d80c005a024be02000fa07403580ec05b7804001fc0f207403400df9f1c540d4066f907a039c1920b704cfa02f01700b2056826410b1801c00800320160088017e41bc0d7067832416e096bf02000fe071033817807c037fd07a03ac1b80cd05df102501180308124060029010006650071033810406e02901275638185f010007d03881980b803beac70303e81c40da066be02000fa07a03081540797c04001f40d805502680f2f808003e81c40b604d01de3405702a006e027c6c5d105702a006e027aa8029008802801355022005002480c005a02000f8046e008003f81c40d804f0180047e41ce0c805802a41480980480213811abc0fe05f02a007eaa0538220084037017809e04d02280c004001100275638181fc0e206f0324600ae04901b8080032008aa80190088028013c407c835c17c0a604ced833417609d04a0233e41ce0cf06482dc15fc407c832415e0a904ceb032e8714098048d5c1c50260123880f906482a413a099fe07e03c01c20cf066830013e09daa8013d806482e0132096042fc83241600a90520266fd03d01780b8059026410a02c0147802f41760700160073781760b704f826813208eed46af03e81c40da0669601b009a03c01800b4048011,0x16821643160415c515ad14fb146313d8135a12da125d11df1170110c10a810440fe00f7e0f1a0eb60e5f0e080db10d5a0d280cdf0c890c320bdc0b780b2f0abe0a6709f409a8095108fa08a30864081807d90766070206920646059f055304fc04bd0473042a03e103970358032602dc026c0254020b01c2014f010600b000640000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x22007102800a4040019008803b58197438a055f405e02dc1640ad05482523007902a80dc04001f00cfc03801b20c804c65c05d02b815802bbf40a504280b0051ac038a085032eae0e2801758197438a0d5d5e17007f02000e206c028011406002fe046af0b002000fa061028013c040019c680b6057010407fbb00c205f02a013fab1c0c2e008003e81c40dc05001800a71a02d815c0a8013eec03f81840be054fe07002d815c06002080ff1b02d815c07f02080fe2007102480c0040019008803bb51abc0fe07103781935783f80e206f032013ff815c09e04c010407e018eac70307303900cc064a082000e206e0248114060020008803bab1c0c2e00e403e81e40e206e02800c3ab1c0c38814104001f40cc030016f0235784600c205a01b80a4032011aa812801c00c00520260120044015c40bc0460100079030808003200888013c092030014808003e011be04b010007d03580ec06002daa8110027812406002d0100046aa04400a004f01680a4040011aa811802c00dc04001900500225007102480e0052024008fe83b81d60cf05d82b41177004001c40ca04d0148047c019007003501980c8048a081e40aa03c01900900337c04001f40e806102d80ee3005802b80dc04001900a71028208003e819406002de806c02a414c09904b0223d81dc0e7067832416e0a9b801f40e2068028010405be00ce06401840a2011f405e02c8152099042dd82c015a0a404e822ed415541c009c0300073e41ae0cf06482dc13ff20f407383601920b7f906b82ec16e09f01b70235781840be05400ffc83241520a60520223fc1d60cf06682ec15b2b03e01e00ea06402a73f07f03f00fc07ce7e0fe07801f80e174813c09800f0062e9027813801e00e5d204e0260038018f906a8280132096e106d82ec13a099,0x149a1436140413ae1357131b12dc129d126b124612141194111410d5109610160fd70f980f420ef60e920e460dfa0da40d580cda0c5a0be70b740b010a900a2c09c8096208fc0896083f07e90792073c06e5068e063705e0058a053404dd0494044b040203b6036d032402db028f024601fd01b30174013500f600b70078003c0000) else (if page < 16 then (0x1c0c1e0070fd07603541a00cd0648233d41d00a9053026410bc4097010405e02d008801eaa071008202f016807c02310028013406002d010004401dab8aa81c5088013c06002000c8047b51abcaa812e03901b80c803e01d80c005e00e0024780bc037017808003e01900771017e0afba055408f02ec13a09b01f008002c0110026b032e955038a11002780c00400110044a02300b701b80c005202000c804400b100308124060019008803b0017e06102a8107b51abcaa812e039019009e03e01d80c005e004a081d00aa03c01c00c8052005fe07c83d4180011a082000c205502800f00700320120082c008003081780aa05001071017e09fe203fc17f8d8ba20ee06782f815409f01700a358197438a16004001840bc0580278082000ff07c83d01b00b7ba40b704e025c03c01c00c634057027808203faaa0fe04e01f80395541fc09e03f007ae8026003155415c0980170063b5169c0b405602a55507f02600fc018aaa0fe07001f80c174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a4045748b4e09e011007aec13e09b0430213fc1fa0f407083701777004001c40dc06502800c32e04b81740ae05601b807c0300074400c204d01800b40400110074001fa0f406682b413bfa0fa06f036c19e0cd04d4001c20d5067831414004fe046af02f815009e01f8f00f804001f009803b5707140a204f008eae0e2835758197438a0cc0646ae0e2815758197438a065d6065d0e2814409e011eac7030b8039010007903881b809a030008eb032e871400baa0b6057010407fac0cba1c5042e362fc82d815c04101fdd02d815c04101fe6832c18a0bc05802b4149d00b805802b4152088,0x1349132412ce1285122e11d5117110fe10570ff30fd00f430ec30e450dee0db20d180cb40c780bfa0ba30b800b5d0aea0a6a0a2009c709880949090a08e508a60867082807e907c4079f0763073e071906da069e065505fe058b052704dd0487043003e4039a035b033602f702d202a0025401c701950159012700db009f00490000) else (0x55507802780e001eaaa0f004e01c00395541e00e00380182aa83f819007e0246af07001cc0c1f60f70778392000e106f03601a009deac7032aa04b0250071035019807803801680a65c07f02780f806002f015003a000f207603081780a002000c805bb587101fc0fc0105e010007903b01b40ca038e204b80dc04f01800bc00ffe0d606782f816c09f04d023810d7809402000f206701b80c0053740aaa13a08f016c07c03c01d808003e016e205e023008003c81a00c202000cdc010007103601a00c2030008f101f40bc0578274117aa0c505e028013a08cd806482a414009904a5f80fe079038817809e03e01bf6a2aa87141ababc1e00da06b03500e15541f80e003e0183880ee05802bc11c084aaa0fc04f01f003d748aaa0f004c01c00318d8aaa0f005701c005d5541c00ae03000bb5707101dc0a602700b805801ee004e01a80cc06403000733c1920c705d82b413a084027d7827c11e084cf04f823c1090007f83901a80cf05f02df2415208a044e682b411a086afc5550096782bc11e0848a04302136014009904b0223b584001fe0fa07c03b81cc0de06b4780c205e02080f803e0160077e836c17c0bb059027c075fe0fa07c83b81bc0befd0708274134099bc02000f206502c01140717804001e40ce058013dc0100071035813c09a030b005001c00c004001900a004401c008d841c506a7d03b81d80eb0678334155fe0f907b03b81c20cf05df1026c06903380f8070016d5e0e003501980c8060f00700338190090028813b2e02cc08203f017f6a35781c80e206d03300b7880fa05782b4135e00e006402b00a202c008df810007f03d01e409e03e01bd54088014006002000b8044010004d6065d2aa071422004f01800a4040011,0x13eb13ac136d132e12ef12bd128e124411aa114610d6109710400fe90f790f150e880e170db30d690d200cd70c730c410bf50bb60b6c0b2d0ae10a950a5609f0099a0937090808d908820853082407ff07d007ae077206ff069b064505fc05c00569051f04c8044c042703d1037b032402d80282024301ea01ad015700f300800000))) else (if page < 19 then (if page < 18 then (0x1da8dda0f003876a35783c00e1b80bc05d827412808c045db01d80dc03e01c00dc064030017809801d7004001c40ca04f02280c3f81e0070030817c0a804fb0033c10006f030816009e020e805802a414c088cbc0ba056010407bcf838a06a03376a3a09abff41a00cd06502b413b97438a0f003801a80cd55023c05e01d80dc04001f0070013ab1c0cd6065d0e285c010007903881b80a0030017f02357844410006e030815009e04d022808001d80061028010407c03b01c00c002200e00455408881b80bc03e01800bc04001f00c8012aa0440108050027811406002d01000640237808c02000f2074024811404001900a5e026c0b604001f40f206701f00dc065c08cba1c50b002000fa06102f014004180058028012408203e018006402200edc05001f00dc05e029010006402200eaa812804280dc0600290120044015c409704780ee030017808003e01180030817809e04901800bc032011a004f01b80c003e01900a00440118005002080f807802900c80440197e04001fc0f205e02d80ec06f7e04001fc0f205b02780ec06f6003c81c40c205b02c01400410007f83f41dc0e406f02f816f55025806c01d80c005a00c0034001fe0fd07703901bc0d405f7102fc11e04001fc0b602000ff102fc12e04001fc0ce030017df00fa074038818409a0418003fc1fa0e406a033c17d7804001fc0f205802a80df8808003c8194082030014d800f206102f0124082011f004e01c00d40660320072aa071023c01f00c8044013c407d02f015e09f045f1023c01f00c8044017fe0fd075833c19a0aa8c015c09201f00c80475783f80c205f02a013f5418a0bb050027c13bfa0db050027c13a0948003fc1fa0f406d8276f807d03c81b00b6041d5e0fc03881b40cc02df6073833c1920af054f101ec0b8054827c10f9e0c905782a412c087e204b80e206701780b7a083c01c007003073f07f03e00fc078aaa0f807801e00e1c407b02bc152096e7e0f807801e00e1c407e836c15409f,0x16c1168f165d1607157d152614d0146c143013f113bf139a13511305129211eb115110c7103a0fad0f2f0eb10e310db40d380cc50c540be40b750b050aa10a3d09d90975090f08ab084707e3078c073506de0687063005da0581053704ed04a4045a040e03c5037c033202e8029c0253020901c00176013700f800b9007c003d0000) else (0x1be0d4067827f681ac0d4ea07303938813a03681ac07c01abf45d10e202bc058028aa812c03600ec06002d00880165003701800a404c011002ff83e41e80e806c02df881700b004e810007103581840b605001f00c0041c407f83ac1780af04d7102820f907b03d00600290100064023c4019f6839ff101fe0fd07a833c15bc407b02f8152096043fe83981c80bb05802b4149bb0027d001c007903501a40c0029fd07d03d01b80cd05e02b63c05b02780f807602000f80478813a02e816c07c02ae203b819e0b00578212f808003e81e80f204d01e4400a004d01800b4040011003de010007903b01600aa038b802000fe071032814005e011e203fc1fa0e106f0276aa04400e204d01800800320110077101fe0e406702f01600af055027813a090e200f7880ff07d03781620af055827c135c407e83ec1f20d806482b7e41c80cf06482f816e0af05502a41118d038802e01600a3880af05682a7701780bb056827412808be203f41f60f907503901b20d4054f02357858010007f030814009a02000cf102000ff07c83b8133c405802bc1538008002080f006e01f00c80500117402300bc050027813409804600e006e0200046ae067027802200fe201f40f20760340104023a1c1f80f006601c00da02dfc07c0380102071020c4009e04d01800b40400110077102000ff07e83e81dc0cd04eed0364192099ff06a033c16e0a004f8213fc1bc0bb04f826812c08ede06782f816e09f04d0228109bb41f00f00700204083cfc1f80f807802040839781740b605700cc05dec0de06c035018c0be05d827c12c08ef00700338198090028813ae8027813003700bf0232e87140b4056eb06682f01600ad054822e8208003a01c40d806803281400610007e83b01cc0cd05d8276f008003f81e40aa03700cf3e07001980c8060,0x14cd149e147c145a141013c4135e130712be121911cf1151113b112310d9108f103910210fc80f720f0e0ec40e7a0e230dbf0d680d040cba0c470bbc0ba60b350ade0a610a2209f2099c092b08ab0861083107c1072706e80691063805ef058b052704f804a2044c03e9039d035103050288023201f301b4015e00ed0096003f0000)) else (if page < 20 then (0x74107f03800fc060dc05d82741340990466e03341780bb04e82501170007e83e81aa0bc04eeb00e28330190005e046c3070017c09e01fe283f81e00cc06401f80e1dac1f80f804081077683f81e00e004081079f83e01e00810308107901c20d4068833c18a084ba01c40708078039c409704780f6030017808003e00e8f00f805e02000f804c023c409700c005e02300776a3579740aab10030812406002901000440192803400dc060029008801eaa047807c03b010007c02c0110058012f008003c81d80c205501c740376955025c06e03200f80760300178038009da8c6a12e05d01b807c03701800bc01dbb0aa81c508f017807c02000f806401d7e41fc0ae03881bc0c9c407f83f41f3a80cf05f02ec14009f0427f83f41f20e406a033c17dfa0f9070835019e0cd04cff83e81ec0e406a033c17dc404f8274133c4070827c133800be05b828013e099ff07c83901c20d406782fae803fc1be0d400f7101f20e10600047880e104e8267b81c80de06a034019e0c9047013a000ff07c835019e0bb057fe83b41cc0ade203e41d40e405f02a412dc407f83e41cc0e406f033f9019e0be05782a814c084e406782f815e0aa053027f819740aaa06a0330193841ba0d604ef101fc0f903e8083880e104f8277e41b40d904cf1019a0af050027c13babc0e406a033019004400a0030013fc1c20df06a7f83bc1c80afd406782f814009f04d023b5019e0be050027c13a084e106f835013fc407f83f414009f04e823b841be0d4067f5039016e0a9053f6839819a0adeae072ff06f835019ffe0df06a027ffc1de0e4067f7839019e0af,0x1287124811ff11a9115f112010d4107d103e0ff20fa60f500f110ea00e490dff0dcd0d690d120c920c3b0ba10b210aa10a550a2509cf0979092308cd089d086d082407ce078f0752072206b2065b062c05d5057e052804d204860457041a03ea03bb037102fe02cf02a0024a01f401c5016e013f010300d400bc008d005e002f0000) else (0x4081fc083bb01fa0f906a027c13a0998003f41f20d806b82de000f9073835c19355022004f02680c005a0200088012c015c09e03e01c008003e01900a003a000f907a039c1c00cf0638316e915541f009c03c0072000fd07083781a009f04eeaf2e815541c00608003e41c80e106a033c18a0a00427803301720ae04cc001c20d40678324140099e283c01980c803801978814104001fc0ec06b00d4b01dc0e406482f81760b705782a411c03c01800b401955022005002480c005202000f8044009740aaa0f807001e00c18d816c0ae04f010407fdc0e4070835019e0cd047013be01b40d406402600b003800d0050013b51abcba455504c00628208003c81c409202000c8046fd02a013004101ce362e884d816c0a801f00e006402f00b6ae0e28330191c506a8216000ff07703901bc0d405f02ee000fd07a03981b80c505e7141f40be05d82c813e09deac6af039f1005a013008f102f00fd072037019a08003c81c40cffa0f407303341920bb05482778817009b02000e206702800f8070030009f141fc0e006603200fc0609601b007603001780b4019d58e0617807f83dc1c80b704001e40e206601c7c03dc1b20d40640263b51cfc1e0070d6065d0e2844009e030014808003201100776a32e974038a11007000c0040019008803b8817809402000f2071014805ef008003c81a00c205501c5e01000790398160071c08d5e0e002f815003fabc1fc05f02a013c03f740aaa007880114060020008803800b6004001840bc0580278080023ac0cba1c506782f814009f04eeaf0bc04a01f80f804001f00d406401b80c00538d8ba21c405800b8051f20b90277e82f409d550047da8b4e013e205e023008003c818404a02000cec032417009904b025010fc407f83901780af055027c1098d0aa81c407d027410c01f008803f811abc38817c08f02000fa061010007c02c00ee046af03e81840ba056ba01c407f83e41ec0ee06a02c415e01e,0x1647162515cc1582154514d2145613f213a6134f1310129f1263120c11c2116b10b910390fed0fa10f3e0ec20e760e120dd30d530d210cfe0c9a0c430bec0bc70b970b190ab60a2b09d4097d08e3089a086807db074e06ea0693064905fd05b1058c053504d1046b03d1038503630341032903040293023d01d9016600cc00800000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x8003841bc0cf06682801330007e83841b80d4068833c18a0a004eee03141780a004e8217b587102f80d5050027c13a080038819757838018007f03901c40c806002a014009e04101f00c0041ac01980c8028813c023c0c2f80fc04001e40d806603200f0077c40bc01fc0f207402c0107b5871026c0fe07c00f804c016afc03700f805c014004e203341920ad05482741157403880f605f029813c017e203fc1fa0e1056f101e00cc06002000e004c0107101ea0cc0640290118088042f0836816e0a004c8258129fe0fd07a038417609d9d02e80da06b01f00f0076032ed60fd07b03b81c20de05d81faaa833013804c00e5550660320098048ff07e03e81e00ee07003781800be05bf102e013604001f80e407103501a00a004e01f00e006002e016808802dc404001e40e204101800a4040008e204001fe0ee06f02b4133c40568204082011e204001fe0e4067827fa083e01c0078030710082031008dfa2e89550388110057814009e049018008003e011d606872aa04a02200cf05f02f015e0ad0550140070030014808003e0110056783241800be05d82dc15e0ac0530264120084bf45d12aa071025812805b82bc14e02d008d54037017808a03e01800bc04001f00700340139e0cd06482ec15a0a904f82268208003881940a003c01c00c8060014f807b83c01d20e406470232e955038a0c004001840a004101f00c0040011a0811806e02900b004401c007e205041e00cc038013004155023c07f03080ec06e02000f80380094106782000e2061028013c09a0450180080023c08d5e0f006002000fe064030814009e04101f00c0041c08d5e0c004001fc0dc06102f014008203e0180083880fd07c83541920be05e0274135c407f83e41c80de06b033c1920b8ff07203501a00cf064823809db68d0e0dd06d035813a0560265fa2e8955038814105781c407002c0100064015bb42fc12e07f03f01760b704001f00e203e01d80dc06002f00776b0bc03f81f008003a016006f7e01500980480027f41ec0f507503a417c0b7059025b841b40d9064f403601a00c90630217b01c20dc067833419208f042db01d80dc03701800bc04c01f00c8047b587102f00fd07082000f207403400e37683f01e00e0040810758197438a10007e83d01dc0de067832018c09f04ed550e283c01aa070aaa1c507f03c01c807e0385550e283c010a070aa81c507e03c013a08103e01c00bc041,0x1b941b3d1abf1a7619f6193518e91869181217ac1760170916b01673160f15ab1555150c14a81442140313c41347126111f01199115c111210d310a30ffc0f070e700de30d490ce60c680c1f0b780b140abd0a3d09a508f1084a07d907680705069f0605053704d10492042203f303aa034702ca024a01fe0157011800bf00800000) else (0x25c04f01f00c005e023ed67403811abc3880e103c81d408202f00fdd02aa81cf8817009d02000e206b03400f806001ad5e1c407001e40e205a02080c005a019d5e5d00e203800f207102080c0052019e205e027412808c03c013808003c81c00b603e01c00c005202000e00678814104001f40f206b01f006b5785041f008003c81c40c204901c00dc060020bf02000fe079038816c07c03b01b80bf8814104001e40e20490100066f008003c81c40aa04901c702357871028208003c8168082019e806ed0e205041fe0f807803841bc09804001e80f207002a80e006002f010007c038018ed46362e8850416e0ae05402000f207101f00ec06e030017f5638187102820f8072038419e08003e81e40e2041017f032e8155438808003e81e40e2041018007ee887102820f807803901c2081038810405fabc3880f804001e40e2061024810406001fd5e5d02aa83c00e17804001e40d005502480e388080038813c082030017807f9f85e01fa0f0072033c1800bb04001e40e006102a810406ffc0f80780380102041e282f81780bb05b82a8135b0c1fc0e002f813c03f97438a0e006002000e206002080e006002ded465d0e285c01f80f804001c409e030ed60e106f034014007c03c6b032e87142e00fc07c02000e206e02780c3fc1fa0e4070835019e0bec004001e40e206e027812408203000cec307f03c01c009e038017c09fc507f03e01e00e4070835019e0cc0500204083cfc2f80fc07c03c010007a0380170079fe0d406782ec14009f0425550e282140980488003fc1c80d406782f8177fc0f007002b80e006002080ff2e02e815c04101ff141fe0f007203801800be05d82dc15c09fc6c0ae04f01fc08203fc6c0ae04f026008203f00c63605702b013c04101f80b38a10007e83d01e00e406a82f0159e00ba04e01c008203dd5e65d2e807141e009e04c02000e0061027810407dc08cba1c50b002000c20500278080033abc1c005f02a013c03fc08d6065d0e28300100061027810407802f00cdf807c839c16e0b005680a38a0f007001bc0c004f017c001fe0e406a033c17609fcba1c507801bc09e02fd6065d0e283c01c20d006782f81760b70408106000ff072035019e0bb05bc1010f6b0e205e01f00e104001c40d005802480e39f83e81f00f006a82f013a081020f3f07c03c01c20de068028013a081020ed83001780bb05b02c815c0aa04f0274075ac0cba1c507f03f01f00f007083781800a004edf90e283c01800ba05b02000fa079038010407c030017ff833c18a0bc05d828013e09d,0x1d1e1cd41c471c221ba41b241aa419be195a18c0184217de1787171415f81537148313f6136912dc129d124611e2112110d8108110350fa80f280ecf0e420dec0d6f0d090c710bf10b9b0b5c0b050aa20a6309d8098c093308da08690820077906f906ad061305ba0563050c04c0042603cf03bb032e02bb023b01b1011700630000)) else (if page < 24 then (0xed465d0e285c01fc0fc07802000e204f02080c0023ac01fc0f006002b808203f01d00c402397438a0f006002000fe070037015008203e01800ac04ffc0fc0700300102041008f0835019e0be05d827c132084d601c506a8130091ac038a0850260123f81f80f00600204082011b802000f2071033814009e030ed673f0e20384102041ed61c407081e0041c407f838419e0cd06482b415209fe202000f207102080a4032011ed61c407f83f41c20cfe203a81c20d006783341920ad054827f9f15579f169fb59abcc6c5f90e203f81e00ae04001fc0f204101f00f007603000c8053a09abc1e0070e203f41f60de06a033c15e09f01df141fc0e006002b80fc060027810407c03c00c80479f997438a0fe06002040e004101880475807141c00c005702040c20410188047b59c08d5e17e0bc05801fc0fd070030017808003c815007c03b01c00dc041fe0cf05b827c1340990426b032e83f41f20e405802b4153c08d6065d0e2838018008003e810407c030d5e5d02aa83e01e0081020eb032e87141fe0f0077038018009904081072e15f8aaa1c509d04d82000ff077037816c04101f00f0077c507803800a204f008f3f07f03f018007e03c0046e8155438a0f0028813c02355019e0c0040014409e04101f00f007603701800bc01c004ed46af2e9155413c01ecf06002000e2061027812408a04101f004401d2e038813c07c030017809801dac0cba1c508003fc1fa0cf05f76a2aa83c00e1c407f83f41bc0cf05782b7880f907a039019e0bc05782a413208adda1c40700204083d40c905b82a414c0a404ccb019e0be05782a411c07103280f006002de203fc1ee0e405e02bc14209fed46af09601c80e206a03300f006002d0067503341780b705782b41540a7e203d81e00e004b01c00c002e0145800e206102f0170082011ed20d505e02e01640a404c81f00f1abc2f017009402dc10007903901c40c203801b80c00520110050018009c0c38817e0bc03f81c008003c81d00e206002d80f807755038808003c81c4082029008802b880f007002040f206002080b0023740aaa005fd07a03681aa0cd0648266e8155401722041da06a032416e09904a02238a0de06782ec16e0ad04f8268109abc1fc0e004e017c0a804f00e6af2aa07142000ff07203801a80c005702b0150064030015008203e01c007c0098d82800c005702b013804101f00e00390007b03b81bc0c005f82d815c09e,0x1bb01b091a8919d5197f191c18dd189e184817e41798175916e81684163815ba15a2158a14a2147013ff135a12da125a1165110f10a9101c0fc30f360e750e2b0dd20d790cb80c6c0bd50b710b0b0ad90a820a0409c5096f08e4088007f30790071f06c80655056d04b9044603d503b0035a0335032002ca025901f300f100710000) else (0x76a35797403880e006a033c10004902080b4023c407703781b00d7068033c1920af04cd540e202000a004f02080b403201194033c1920c005f02ec16e0af056026412003801800a4022005aa81c4088018409a041014807c023c402801340820290088017811ac0d0e1c40700330100079020807c023c407703501a00cf066832415e09d04cd540a082000c205e02a80f007603801b80c805a02000f8046f011805b82000f204901b8080032011ed46af2e804401c004901800b404001f008eb034397403880e0067027810005402080475797403880e004f02000a804f0208047811ac0d0e5d00e2038019c09e040010406155025812806783241800be05d82dc15e0ac04c824007603801b80c005a029008f101aa0cf066832415e09d04cd54067830010006f027811408203e018007c023daccba1c507f030010004101f00c005e02200f804801c004ff07e83e41c20d904ef6b07f03f018008404001e40dc05e02080f8060011d5c1c5088038418009f04e813006002f0100047581974ba01c5088038418009f04e813006002f01000475019e0be04f8274132084f906c027c13a09904470033c1800ae040014009e04902080c005c01900b004400980080028010406001900b004401c008ed465d2e807141c00a104f820009e041018004401dac0cba5d00e2830017c0a104f82000a004c02080c005e011d601c5070030015c08003c013008203e01800b8023ac0cba5d00e2838018009e040010407c030008df807003781a80cd060027c11c084040014009e04902080f80600110076a033c17c0bb04f827412c084d601c50b0038019e0ae04001e409e04c017008002200fd601c507e83801aa0ae04f827410004f026810407e03001780475807141fa0d406782b813e09d04c810407fc507e03e01800ae04f827413204101fe002f816e09f04e8266aa04780bc04501f008003e00e0068026e8050419e051027810407c030017807c022004d601c508803f41aa09f04e813c060020008803b811ac0cba1c50b002000f20610278083811abcba01c40a083d013a09904001fc0c20380107101e80a404e8267b51abc3880fe07c02000f006402080c005fda8ba41c409704b025009c038010406002f008eaf2e8071013c080030813c082030e046af0e202000f20610278104032011fc07c03901780b805902b413a09a042f6a31b071023c11c08c04401c20ae02080c005c011e2050410007902480c0052011ba457f097027813803e01800bc038011aa811e02f00ec06e02000f80440090403bda8cba1c507e03e01e00e004001f40bc05002780c0041dacd605fa2e885041fe0fc07c039019e0be05d82dc13208001e00e8061da8cba1c50b803f01f00f0040013c061dac1fe0e406a033c17c081020c780ae04f01f00dc04001f008dd02aa830013c04f02080f8078038018008af012e03e81e40e206701f00e006002f0076b00e28354180080038810407c030017804758197438a0fe07803901800bb0588204082011fe07c83001760b70520250023dacd6065d0e285c01fc0fc07802000e206e0278104060011,0x233f22a5222721b420e82075201e1f911f131e521dd41d471cba1c3a1bad1aab1a4719ad18ec18a317fc176216ae1658160f155114d4142d136c12c5122b114310e0102c0f5e0ed10e530e0a0d8a0cf00c560bd60b2f0af20a6509cb095808d8085b07b4075006d0065d0649059504ad042d03c7036302d6024b01be012400c10000))) else (if page < 27 then (if page < 26 then (0x7e83e41ce0e105682a41296004001840bc04900c8046000ff07703901bc0bb05bc001c20d4067832414009de205f80fe07903881ac07d6003e81c40c205e0268082f808003e81e40be05b01dc001fe0fd07c838419e0c9fe078038015c08102080bbfc1d60e406b833c1760b79601ac09a03b01800b4023c404001e40d005802080662005002481040520110076001b008203b01780b4053d40c905b82a414c0a404450018007d0388104070030a003000f206102080f807940060010407c03c01b80c3fc1f20be05b82c812c03688013c092041014804401dc40bc01e40e205802080a6800c0038810407c03c01c71009e0410180044018008a0030008203e01e00e006140060020008203e01e00e2800c00400104078038018636057027813804101ff6b0e2038419e07e03e7141fc0f0037813c05ffe0cf05782a814c09fcf06482dc15e099043f100d806502080bc05b1801b807c032011002cb007602d0148044017c406b833c15e09f04d4a00f207101800a40478d81740ae04f010407fc00ce06601c40a2011c6c0b6057010406c031bc01fc0f206102a80df8807f03c81940820149601f40e202d01500a6800c0040010407c030e203e4198061028df905d02b808203ff9070830013e09ddb06682ec13a085fd07c83841b20bbf9064826412c085c6c0ae0388104063e00ae0560104063e00ae0540104063c40bc8104023c40a00104061c58d6065d0e2c001fe0fa077035019e0b7a0030010004101e00e005f7e02200e407083141760a804e82100a0041018004401d7401c20d4067821008203f01dd540a082e816c050027811408203e01d80dc060011bf25540e2850416c0500278104076030008d54088014009a030014808002200ed506682f013a09a04676a357871028208003e819806002d,0x149f144913f2139b134412ed1296123f11e81192113c10e5108e10370fe10f8b0f340edd0e860e300dd90d820d2b0cd40c7d0c260bcf0b830b370aed0aa40a5b0a1109c7097d093308e9089d0854080807be0774072a06e006a30664062805ec05b00574053504f904bd048d045d042b03d4037d02c9026301bc012f00bc00730000) else (0x155025003701800a4048011005001358197438a0e1067833016e09d04ceb032e87141c20cf04f8274132084eac7030e205040fa07903880c005bbc0d406782b814009f042010407f55038812808c00c005202000c802ba01c08d5e1c40be05e00fa079030f40376955038812e09600bc05a011e046af0e205f02f007d03c81840a955023c05b01d80dc03e0190088012aa04400e2061014808003e01100675638185f00fa07a03c81c40cc041e205041000710328184070014008f6b0e203f41780af0568274132084c004001e40ae04101f00f006e019d005802800c005202000c804401d80080028010407c03000880380118004101f00f0070030017808c01db40d4067829813e09d04c82201098008003081540a004502080f806180080027810407c03c01c007c0277009701f40e206702780f805e011c003e81840bc0500268104070030c004001b808203e01800bc04c00ec003f81c40d605e028010407c030c004001840bc05c028010407c030aa8110030812406002d00f80479f87101fc0fc06001e0040011ff07803901c20ba040810407fdac3880ff07e83c01c20de05f7101fe0f906682bc15a09f04cff83901a80d0067833411c04ee7e1c407e83c01c20af03f01c3fc1ce0e406a033c18e0bb05bd540e204780fe06100f804400900070834019e0c504e826409f0007c83841a80cf0628274133c20cf06282ec13e09d04c821376071023c05e02a008003e00ede056827c13a09a04c8238109ac0cba0e105682a414009d04cff03841800ae04f82741320848003881b809a02d010004401dfe0f707202ec16e0af04700dffc1fa0f907703ac1ae0d4067f101fe0f9073032413a09904b702357871023c06102a007c01dd40e1066832416e0ad0548223c81c40dc06102f0124060020aa81c40a080c005e02000f8013fc1fa0f907703781ae0c5054fc83241760b005682a413a084b703f81ac08203b01b80c005f6e05e02080dc06002f00f803af808003e81e40d604d01ddd00e205041c20410178047f41f20e106f03401760b78003fc1dc0e406a02dc13fac0cba100070833c13e099bf01fc0f206102d80ec06f7e0280079030810407c03cf805b82700f004101f00478a0fc07c027c13a099042df00fa079035817008203c,0x19e1196e18fb1888181517a5173216bf164c15d9156614f31480140f139c132c12bd124d11dd116d10fd108d101c0fac0f3c0ecc0e5c0df60d900d2d0cc70c630c000b9a0b370ad10a6d0a0909a6094008dd0877081407b1074e06eb0687062105be055c04f60493043003cd036a031302ba0264020d01b4015d010400ae00570000)) else (if page < 28 then (0x358197438a0c004001c408203e0178047811ac0cba1c507f03801800ae037014008203e0187101fe0fc07803901c00d4067830015355038814102800c005e02000f8046fd1744aa81c402080bc052011bf45d109602a414a07d03880ec05f748aaa1c40a082701000610208048023c40b004e810006102d814007c02a010788107b51abcba011e04f02600a804f01f00800220048003fc1c80d406782ec15f0007f03f41aa0c505d02771a050419e0ae02f013c08a04101f00c003e011e041c5070017c09e01fe283fc1dc0e4070033c17609f0408106aa04780bc04f01d80dc04001f0026b032e87141c20cf05f027c13b5502300cf05f02dc13e09d04d025406e02000c8047f41dc0e406f03501a00cf05d82dc13e08401d00dae8155038811e08e04602200e104e80f8070030008f02357955023c05402780f804001f00c8038009c0c38817e0bc04b81fc08003c81c407c038017f5635785041c007d03c81c40c005a02a00ec06fabc38814104001f40f206603200f802600a0027101fa0f9078033c1920bc058827c1320900425d02bf155038811e08c03e41b20c904f024003f7e09702ec16e08003f81b807603701800bc01d550388178096046010007903080c005a019008f6a357974028203c01d80dc06002d01480478a0ff07e03c01c80bb05b82c015a0a904273f07f83c01c80e106f035019e0be0408106580c905b82a414c08803881ac076030016f5638185c01c807d03c81c40d406602780c38419e0c506002b813e09d04d8264108045c004001c409e04d022810407c02f010004757155038a0c0027810407c03c018006402355022206e02f010407c02f010007c022004ff06a02f01760b805b828013a09901d00dbb583f01f0050026811408203e018004401d0007c83d81bc0da06a02dc15c0a804c80dbfc1fa0f707203841a80bb05802b41537e09d02000fe07902d80f00760370156af0e203e013a08003c81c008201f00cf0235785e010007903a01840b405401bd540e2047823011002800c003e019008f101f80f906002bc0f806001680800230007f83901c20d4067831414009d0424001c80e106a033c18a09d04c821009ffa0e106783141800ae04f82741320458003081780a004902080f807803000cc001fe0e4070833c1900c50500274109c0c2e007f03c81c80e206a0320140061c08d5e0c003c818409e04d02080f80797809b02d810007903a015c07c0370196002000a004101e00e00600110070023000fe05002080f007003000880380115500bc03e01c007c032014008802800980058027812408203e018006402200ec0028010407c03c01c00c002200c004702357871023c06102a013c03e011ff07c83b81c80de05d82dc152036e0614103c81c40d406402080dc053c407f83901c20d0067832411c084ff072038419e0c9050027411c04e,0x206a1fea1f431ec51e521dec1d791cf91c7b1c661bcc1b751b1e1a841a3819ba194718e1183a179616ef165515bb1521148713ef135512bd12231196110b107e0ff30f660edc0e520dc50d380cae0c210b960b190a9b0a1b099b091b089d081f07a1072406a7062905a9052904ab042e03b1033102b4023701c4015400e100700000) else (0x6b02aa03f41c80e006002b813c09904081c00c204101f00bc02355038a0f80720380102078038017809e04101f00bc03e011e283fc1fa0e006a82b813a09904081075803f41c80e006002b813e070030810405e011d600fd07203801800ae04001c00c204101780471b07141fe0fd072035019e0ae04f027408203faaa1c50600260100070030814008203e017806402397038a0ff07203801800ae04f810407fac038a0fd06002b813e09d04c810407fac01fc0fd07203801800ae038018408202f008dd0067830013c08002781140820300178046220fe07c0300100070030814009e04502080bc032011d601c407203801800ae0208047e41b40d405b8264128088aa812808801c40a004901c00c005202000f8046aa071025011808801c40a004f01800a4040019008d540e203000bc05002080b403e011fd06d03241780b705902a41320940456b0343955025811007e83e817c0bb05902741340990388184078030016808003e011d606872e8155038811808803fc1fa0ee067827c13a07101800800232e038813c06e03001780a802355038805002080bc05a011e046af0e2030010007d030814009204100f80475787102fc17807002000fe07903881800b405601f00e38195503880c003f818409c04100f80478197e83880fe060027408202f008dfa2e883d01780b70590250058028ba01c404e80780317e0aa81c407e835418009d04d02500a004100c8047880fd06682b413bc407f03f01c00700300107880fd06f033c19a0be04f8274129c08d5e1c40a082000f20710308140082019aa8110038813406002f010006402200de046af0bf05e02c00fe07e83901c00cf06002f017608003c81c00c204101f00ec06f5503880c0028010405e01900880335803901c00c00570270082011,0x148313b512f4127611dc114210a810010f810f010e670dda0d280cc20c6c0bd20b2b0ab80a3b092c085107ed079406fa064605c6055304e004a103fa03bd036602f5026801e800d900660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1829 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10634 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000001100000001000040004200000200010002000000024000800000020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10635 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10635 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10635 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10635 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10635 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10635 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10635 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10635 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10635 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10635 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10635 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10635 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10635 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10635 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10635 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10635 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10635 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10635 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10635 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10635 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10635 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10635 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10635 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10635 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10635 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10635 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10635 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10635 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 37, refAt (1792+i.val)<10635 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1829) : refAt i<10635 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10635, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1829) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10635, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1829
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa783088029e08b600a7822f8029e08c600a7847e8029e1c6200a783b68029e08f200a787008029e08ca00a782308029e08ba00a7805380336019a01118596804461c7e046c8066c029c019b024b0066c38c4019b00850066c1844019b045b0066c1df4019b0def0066c1ffc019b04770066c117c019b04630066c18ec019b07890066c1db4019b0bc30066c11e4019b0e010066c2c3c019b097f0066c20ec019b0c3b0066c2654019b02870066c0544019b0b210066c14b4019b00cb0066c08cc019b00650066c260c019b09cb0066c22ec019b032d0066c0884019b086d0066c099c138d0065823c801960c220065822d801960eda006584bf801960f12006586f78019608ca006582308019608ba006584238019608ee0065813980196161e006581988019600ca00cd83ad80336063600cd85fe80336171200cd846d80c0a014f00850053c1844014f045b0053c117c014f04630053c38c4014f077d0053c1e24014f076d0053c1194014f04610053c1174014f04a50053c114c014f0def0053c211c014f07ff0053c11dc014f0bc30053c11e4014f0e010053c2c3c014f0ab50053c091c014f0c990053c326c014f03f30053c2f34014f032d0053c30bc014f00cf0053c0334014f01110053c337c014f03950053c0e6c014f03a70053c0c6c014f09610053c1c7c014f082f0053c05a4014f00a7008fc2c8c023f040f008fc049c0a2500a781238029e1bde00a7864d8029e193200a781f98029e0e3e00a784178029e065a00a783088029e08b600a7822f8029e08c600a7847e8029e0ffe00a782338029e12fe00a7841d8029e028a00a786988029e171200a781438029e196600a786ca8029e017200a7824d8029e153600a7809f8246a010b0e310042c11dc010b0e010042c37bc010b027f0042c0214014f011f0053c2a2c014f06fb0053c1314014f0be10053c1e54014f076505404021604fe00858028802161bde008583ff802161c620085823b8021617860085823c8021604e6008582328021608c20085822e80216161e008580428029e1c6a00a782298029e08ae00a7822d8029e08be00a783b68029e0efa00a786498029e08c600a782348029e11fa00a7831d8029e0df600a7846a8029e075600a785e58029e019e00a781258029e00da00a780358029e00ce00a7852d8029e196e00a786668029e08da00a7841c8029e074200a784c18029e130e00a782a98029e1b0e02c48042c09fc010b0def0042c1ffc010b0e310042c11e4010b04770042c3804010b04650042c1184010b045d0042c1164010b04550042c0214014f0be10053c2a1c014f0a830053c2ecc014f06fb0053c0eac014f00a700afc092c02bf006d00afc314c02bf046d00afc212402bf0b1d071d4029e04fe00a786f78029e010a00a785f08029e0df600a787188029e150600a785438029e08ee00a780108029e00a200a783ff8029e178600a7823c8029e04e600a787008029e08ca00a782308029e08ba00a7822c8029e08aa00a786ac8029e1abe00a786558029e179600a781148029e00f600a7822d8029e16fe00a7822b8029e08a600a785ac8029e0f6a00a785bd8029e0c5200a782288029e131200a784198029e090e00a784af8029e091e00a782608029e1aa200a7811e8029e014e015f80a38057e1c7a084880a3c20ec028f097f00a3c057c028f0d5b00a3c2ce4028f01470144c34c40f5100a786f78029e176600a783db8029e11ea00a7862c8221a010b027f0042c37bc010b07ff0042c38c4010b04770042c2f0c010b04790042c3804010b02990042c0214014f024b0053c019c014f00630053c38ec014f076d0053c1e24014f0c930053c314c014f04690053c1bec014f03ab0053c2c74014f02890053c2cbc051d008585088021608ee008580108021600a2008586f7802160ffe0085823c8021604e600858587802161abe0085855a8021619560085825c8021604520085822d80216019e0085807d8021611e60085807c8021601260085822b8021608820085812880216010a00a784768029e0cca00a782298029e0d2a00a785188029e0df600a783da8029e0ed200a785018029e09d200a78053816be18a2047a814cc014405330477014cc09cc05330def014cc2c3c05330cc7014cc1edc053304b9014cc01b405330c39014cc11b40533029902d7c23f40b5f0e3303f9412e6004204b98028812e6161e04b986af812e6195604b986a8812e606e204b98037812e600f604b981ba812e60cd204b98370812e606f604e2813fc38c404ff0477013fc008404ff0051013fc37bc04ff0bc3013fc11e404ff0275013fc380404ff0465013fc118404ff045d013fc116404ff0455013fc2c3c04ff0e37013fc260c04ff0e41013fc09c404ff0123013fc390c04ff03e3013fc09fc09730a87025cc221c09730987025cc22cc09730435025cc22640973097d025cc080c09730d1b025cc349c09730b81025cc25ec097304f9025cc18dc097305c3025cc29e409730db1025cc09440973025d025cc212409730d8d025cc358405dd03e3812580f8e0f9603e385da8116a04ff0e43013fc390404ff0123013fc09c404ff0e31013fc11e404ff0e37013fc260c04ff0477013fc008404ff0051013fc37bc04ff0bc3013fc09d404ff0e01013fc2e3404ff0b0f013fc392404ff0549013fc09fc07c7029701f1c261c07c708b301f1c1f8c07c703e3025cc10d409730899025cc25f409730203025cc346c09730d27025cc2e040973097b025cc18dc097305c3025cc29e409730251025cc097409730d8d025cc358405dd03e3809180f8e1bde03e3848b80f8e05b603e383b28391a052f0419014bc107c052f0439014bc07a4052f05c1014bc2164052f05af014bc0f8c0971027f8028809fe04ea027f86f7809fe161e027f813c809fe0f8a027f814b809fe0186027f8229809fe086a027f822b809fe1132027f822d809fe0eda027f83c6809fe162a027f84c3809fe12fa027f86db809fe1a36027f8400809fa1c930e430724c39241c81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5386298014e132a005380a88014e050e005382968014e00ca005381d18014e0466005384c18014e199a005381238014e193200538029804461936011180888047e104a011f808f8049e0f0a012780a08049e1636012784288049e0436097a808fc0fcc023f0d19008fc0874023f06ab04bd404461bde0111858780446065a011182a98044610da011181338146a019b06110066c116c019b0def0066c211c019b04a50066c1ffc019b02750066c2c3c019b0ab50066c333c019b0d070066c091c019b0c990066c014c019b0c9b0066c0e8c019b039f0066c0cb4019b03f30066c105c019b02870066c32cc019b0b1b0066c1a2c019b05cd0066c25ec019b041b0066c2424105d00a786f78029e010a) (ReplayFast.packedGroup 2 0x5382328014e08c20053822e8014e1c02005387188014e1bde0053823b8014e1786005380428014e0c220053822d8014e0eda005383c48014e014e005381978014e0756005385878014e0ffe005383be8014e08be005382318014e0c760053846a8014e019e005380668014e0496005380658014e094a0053823c8014e171a005384bf8014e1076))))
def a0 : List (Nat × Nat) := [(41,0x1ac01c80e006002b813e0800380184082011), (66,0xd600e4070030015c070030810405e011), (83,0x1ac01fa0e4070030015c0800380184082011), (102,0xc6c1c50a003901a80c0057027410808003801840a004101f00f005c011), (163,0x32e04b81fe0d406782b814c09f04e826411008403700f806000e), (331,0x8003fc1fa0d5062828013c09d), (497,0xd601c508003fc1fa0cf057027808203f), (604,0x1550180080037014009e04502080f805e011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8380678020e155a008384bf8020e1076008386238020e0d2e0083861f8020e188604888040c014c010301250040c1194010304610040c117401030c9d0040c38c401030def0040c11dc01030bc30040c11e4010302730040c1164010304550040c0084010300830040c0204010b024b0042c01b4010b006b0042c019c010b00850093c38d4024f0a5b0093c32dc024f07cb0093c0fe4024f045b0093c1db4024f00cd0093c260c024f09870093c20e4024f0ad50093c154c024f021f0093c336c024f0d870093c25f4024f02330093c1284024f013b0093c1c24024f00050626403361bde00cd823b80336178600cd83db80332010b0e310042c37bc010b04770042c2f0c010b00530042c1194010b04610042c1174010b0c9d0042c020c010b00810042c092c010b00210042c0494010b04790042c09cc010b0e010042c2c3c010b00850093c38ec024f076d0093c1e24024f0a1b0093c314c024f011f0093c114c024f07c50093c312c024f0c490093c0e8c024f046b0093c2ab419c1011f81258047e1bde011f86538047e165e07868080c092c02030b350080c20e40f0900858718802161bde0085823b802161786008580298021608ca008582308021608ba0085864e802160106008580408021600da00858125802160042008580928021608f20085813a802161c02008585c6802160f6e0085861c80216010a010184bf80406019a0101822d804061662010184068040608ae010183b3804060826010180a280406148a0101822980406169e010183e2804060862010184bd804060b7201018214804060ad601018620804061232010185c4804060466010181f2804060a7e01018626804060ab6010182258040604520101854c80406080605d08066c11b4019b0def0066c2c3c019b045f0066c1df4019b0c930066c118c019b089f0066c11a4019b0c1503864021604960085820f802160eda008583c580216166200858406802160826008580a280216148a008585a780216086205b88040c11dc010300f70040c0084010301250040c11e4010302730040c305c01030b0f0040c356401030bb90040c32ac01030d5f0040c36ec010300650040c01bc0103007b0040c03fc010303710040c1a540103056f0040c1b84010308f70040c3554010305790040c0dec010303ad0040c22540103008102c54020e00a6008387188020e08ee0083807b8020e0042008380928020e08ca008382308020e08ba0083864e8020e1bde008385e18020e08f2008381398020e1c02008385878020e04da0083820c8020e00ca008380368020e00d6008380428020e1c6a0083852d8020e196e008383e58020e07f20083822d8020e08be008383b68020e0efa008382318020e1c7e0083844f8020e08da008383e38020e0c9e008380668020e1656008381f38020e014e008381718020e0fba008380688020e01960083807e8020e11c2008383e88020e0b520083804181a5a01a3078d0068c119401a304610068c117401a304590068c200401a30e150068c1cfc01a30a77034b4029e0f1a00a783c48029e04e600a786178029e1a3e00a780658029e01a200a7835381a5a010b0e310042c09cc010b04770042c37bc010b0bc30042c014c010b04650042c1184010b045d0042c3274010b01250042c09b4010b00650042c092c010b04790042c3804010b0e390042c0214014f01f30053c38ec014f076d0053c1e24014f0a1b0053c2ed4014f09cb0053c20ec014f01510053c0884014f052d0053c271c014f04270053c25f4014f05310053c077c014f07a30053c14ec014f07970053c06e4014f01bd0053c06cc014f01b50053c25ec014f082f0053c10ac014f03df02934021600c6008580338021600da008581258021601ee0085801080216024a008582328021608c20085822e80216193a008586f78021617860085813980216161e00858236802160c9e008580428029e014e010180888040608be010183be8040616420101823180406113e01018065804060202011f84658047e0ade011f82bc8047e011206968088c25fc022300630088c019c0223024b0088c116c02230b310088c2034022307670088c209c02230a450088c25f4022302190088c1c5c022301410088c25ec02230c410088c06a4022302110088c142c0223077702ab4033608be00cd83be80336164200cd823180336113e00cd806580336119600cd833f81a5a014f07c50053c0a44014f028b0053c114c014f03f90053c115c014f08270053c116c014f097d0053c1e24014f014106204021600da008580108021604ea0085813980216161e00858127802160f32008580d18021618620085861e8021617ea0085844f80216052600858065833f200cb00f70032c008400cb0c170032c2c3c00cb0cab0032c357c00cb0dbb0032c01bc00cb007b0032c03fc00cb03710032c15bc00cb06e10032c23dc00cb05790032c0dec00cb03cd0032c011c14ad005387188014e1bde0053823b8014e17860053823c8014e04ea005387008014e08ca005382308014e08ba005385c68014e010a005382528014e0c22005384238014e08b60053822f8014e0eda005386498014e0f1a005382318014e08d2005383358014e098a0053847e8014e00a6006581388019613de006585458019617a6006584f680196181e006584c180196130e0065821a801960496006585e3801961132006581438019612fa006581d18019604060065868d801960a6e0065854c80196032e0065846f80c6a00a70e310029c021400a706110029c116c00a7077d0029c37bc00a707ff0029c11dc00a7045f0029c118c00a7063b0029c23f400a707890029c1db400a704650029c118400a7045d0029c211c00a70bc30029c11e400a70e010029c2c3c00a700a70029c0cbc00a703ab0029c235400a700cf0029c032c00a700cd0029c092c00a700530032c0b2400cb0a5b0032c2cb400cb0cb70032c01a400cb046d0032c2cd400cb09830032c261c00cb05530032c361c00cb0c990032c200405d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x858139802161c0200858587802161c72008584bf8021610760085850d802160f8a008580a880216074600858296802160466008586278021608fe0085834b80216155a0085866680216074e008581d480216093e0085830e80216107e008585c4802160eb6008580428049e13960127810b8049e138e012782138049e0b76012784be8049e0a62012784328049e0856012780ef8049e07be012782938049e0372053a8042c1844010b045b0042c11b4010b06fd0042c19ac1895008383088020e08b6008383c48020e0eda0083822f8020e08ca008382308020e08ba008382528020e08a6008380928020e193a008386f78020e08ee008385e18020e08f2008381398020e161e008386558020e188a) (ReplayFast.packedGroup 2 0x93c0f9c024f04190093c07ac024f09fb0093c1b14024f082f0093c25ec024f0139033c402161c620085802980216010200858041802160496008583088021608b6008583c6802160f12008583b68021608ca008582308021608ba008582528021608a60085809280216193a008586f78021608ee008585e18021608f2))))
def a1 : List (Nat × Nat) := [(41,0x6b007203801800ae0380184082011), (50,0x6002000f8071028013c08a04101f00c005e011), (64,0x6b007203801800ae030810405e011), (65,0x1ac038a0e006002b80e206102080f805c011), (66,0xd600fd07203801800ae04f8184082011), (83,0x1c08d6065d2aa071410007903881b80c205e02780c0040011), (102,0x6b032e87141fc0fc070030010007e0308104060011), (104,0x1ac0cba5d12aa07142200f405e02dc16409402780c0040011), (128,0x8003fc1c80d406782b808203f), (136,0xcb81c507e83901c00d406782b813e09d04c010407e02f), (143,0x18d8bf21c507f83901c00c0057027c08203f), (147,0x7e83e41e80e406682f81760b704e8264108036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a30088c1fcc022304630088c1e640223006f0088c117c02230ce10088c044406b5008587188021600a6008580408021608ee0085807b802160042008582328021608c20085822e80216193a008586f78021617860085813980216161e0085804180216023a00858042804fe027e015f84278057e1516015f82358057e05aa015f82628057e0c9e015f83b78057e1bca015f86db8057e0ae6015f855e815ba027f0e31009fc11e4027f0477009fc014c027f0465009fc1184027f045d009fc0204027f0c9d009fc03dc027f0083009fc0214027f0125009fc260c027f0121009fc09c4027f0021009fc37bc027f0bc3009fc09d4027f0e01009fc2c3c027f013f00afc116c02bf045700afc114c02bf07bb00afc057c0353081900d4c261c035308b300d4c06a4036b043500dac2264036b097d00dac080c036b0d1b00dac2e04036b061b00dac13e4036b063700dac170c036b0db100dac0944036b025d00dac35840f8901a98010806a61bde01a985e1806a604e601a98587806a614ba01a9848b806a6098a01a98261806a60ede01a986db806a60ae601a9855e815ba02bf027100afc09d402bf0b8d00afc391402bf0549014b404fe1c02013f820c804fe1c62013f823c804fe08ee013f8029804fe08ca013f8230804fe08ba013f8040804fe193a013f807b804fe0106013f8042804fe024a013f84c1804fe04e2013f8010804fe1bde013f85e1804fe04ea013f822f804fe0eda013f83c4804fe178e013f85da804fe08c6013f84c3804fe098a013f848b804fe086a013f844c804fe12fa013f8693804fe0406013f868d804fe12f6013f829b804fe1702013f853c804fe032e013f831b804fe0836013f823f804fe04a2013f80f5804fe0ac2013f8469804fe0a96013f8140804fe051a013f813e804fe04c20ce48092c29fc024b00210092c37bc024b0bc30092c09cc024b0b0f0092c11b4024b09ef0092c1ef4024b02d70092c193c024b04c50092c3794024b076f0092c36dc024b05730092c2af40add008587188021600a6008580408021608ca008582308021608ba0085864e80216010600858138802161bde0085823b8021617860085823c802161c0200858042804961306012580f9804961bc60125806580496019a012580ce80496117e0125828d80496040a09248066c116c019b04570066c114c019b06150066c0e9c019b04770066c0084019b02730066c184c019b039f0066c3374019b0d5d0066c01f4019b007f0066c3224019b07b50066c1144178900cb80f98032e130600cb81388032e04ea00cb86f78032e08be00cb83b68032e08c600cb82628032e151600cb848b8032e086a00cb844c8032e12fa00cb86938032e12f600cb85398032e14f20a888042c1194010b04610042c1174010b0c9d0042c020c010b0a7f0042c09c4010b04770042c03dc010b00210042c37bc010b0bc30042c11e4010b0b0f0042c2fe4010b046d0042c27bc010b07bd0042c2d44010b064f0042c1314010b07dd0042c37f4010b07990042c18ac010b045b0042c25fc010b0a7d0042c0a54010b0bd70042c1fcc010b03a70042c0ea4010b004d0042c0cdc010b03170042c2edc010b01450042c17fc010b0b890042c1e94010b097d0042c1d84010b0a390042c073c0bb50083823b8020e01ee008380108020e1bde008385e18020e04e6008385878020e1956008386dd8020e00ca0083803d8020e01fe008383a78020e0dc20083847b8020e1aaa008382bc8020e0d2a008381e68204201030def0040c1ffc010303230040c1274010304c50040c118c0103045f0040c116c010300810041c2ccc01070e3b03e5402061bde008183ff80206093a00818262802060f320081840c802060ede0081823b802061632008180108020600a20081843d8020617860081813980206161e0081825c802060102008381698020e0986008386db8020e0ae60083855e815ba010304790040c37bc01030a7f0040c0d5c010309830040c09c4010307ff0040c1274010304c50040c118c0103045f0040c1e640103087b0040c11dc01030bc30040c09cc01030de30040c3434010306150040c0cd4010303a70040c322419b9005387188014e1bde0053823b8014e17860053823c8014e1c02005382328014e08c20053822e8014e171a0053802980206193a00818092802060102008382528020e0c22008382298020e08b6008383b68020e01060085812580216010a00cb8065803360f7600cd852d80336165a00cd865b8033600d200cd800f8033607f200cd8066804fe1306013f84c3804fe1072013f856a804fe0aa6013f810f804fe19b6013f86c3804fe12fa013f8119804fe0276013f8595804fe15320c4c8065c020c0197024b0065c18440197045b0065c1e34019707890065c1db4019704650065c11840197045d0065c1294019704530065c049401970c9d0065c37bc019704770065c2f0c019704790065c09cc01970b0f0065c25fc0197083b0065c286c01970c530065c0544019707c50065c14b4019703a30065c08cc01970c4f0065c1a5c01970aad0065c3384019706ff0065c11ac0197066b0625402161c620085802980216010200858041802160c220085822d802161926008582348021608be00858231802160f26008583be802160f12008583b68021608ca008582308021608ba008582528021608a60085809280216193a008586f78021608ee008585e18021608f200858139802161c020085858780216010a00cb83dd8032e165a00cb871f8032e018600cb800f8032e08da00cb83aa8032e0dfa00cb83278032e014e00cb84448032e0fba00cb809f8032e0ea600cb85168032e01960b20809fc2cb4027f046d009fc193c027f06fd009fc32dc027f0a5b009fc0fe4027f04a5009fc114c027f07bb009fc007c027f0069009fc1064027f024b009fc1844027f045b009fc117c027f0463009fc0494027f0c9d009fc2c3c027f03e7009fc049c027f0321009fc34ac027f08e1009fc2ca4027f0c85009fc1dec05d5) (ReplayFast.packedGroup 3 0x97d00afc04ec02bf02c300afc294402bf0b2b00afc00141b25013f8042804fe0496013f8718804fe00a6013f8040804fe08ee013f807b804fe0042013f8232804fe08c2013f822e804fe193a013f86f7804fe1786013f823c804fe1c02013f8587804fe0222013f871d804fe023e013f822f804fe0eda013f83c4804fe1436013f8229804fe08c6013f8629804fe1892013f8625804fe098a013f843b804fe14da013f83e2804fe093a013f84c4804fe0746013f833f804fe00de013f807e804fe19c2013f8471804fe08d6013f84e5811ea0223006d0088c092c022300810088c11e4022304770088c2c3c0223046d0088c1ef40223075d0088c193c02230c370088c1274022302950088c13140223))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x477009fc0084027f0465009fc1184027f045d009fc014c027f0081009fc3274027f0def009fc2f0c027f0479009fc3804027f0459009fc04fc02bf0a5b00afc32dc02bf07cb00afc0b5c02bf03f900afc116c02bf098300afc1db402bf098700afc040402bf0e3f00afc0b5402bf0ad500afc154c02bf03ab00afc087c02bf0cdb00afc361c02bf) (ReplayFast.packedGroup 0 0x27f0085009fc019c027f006b009fc01b4027f024b009fc38c4027f))))
def a2 : List (Nat × Nat) := [(41,0x35803901c00c00570184082011), (64,0x1c507203801800ae0380180082011), (65,0x7141c00c004001c40c004101f00c005e011), (66,0x6b007203801800ae02080f805e011), (101,0x1ac0cba1c507f83901c00cf04f8274102041), (102,0x197038a10007f83b81bc0c005d02d80a004101f00c005e011), (136,0x38a0fe07203801800ae04f82740c004101f80c005e011), (146,0x1c507f038013c081037018009e04101f00c005e011), (159,0x6b007203801800ae040010405e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d864b800b600e2002d8636800b608fe002d8042800b617ce002d8250800b603e2002d83eb800b608be002d8231800b601fe002d803e800b6073e002d84b4800b6128a002d823a800b60b62002d80e3800b61306002d8565800b6044a002d8011800b6022a002d8098800b6045e002d86c1800b61546002d80e0800b607e2002d81fa800b6033e002d8095800b603a2002d80d3800b60a8e002d8294800b612f6002d8116800b604ba002d810e800b61b16002d8674800b60af6002d829c800b6005a004b8025804fe04ce005a8098c2b1c02630c950098c03fc0263007d0098c01ec0263006f0098c11bc0263039f0098c13bc026309690098c251402630c170098c2c3c026309e30098c1954026307b30098c1254026308330098c0df40263036d0098c28ec026302770098c2ae41ba1011582328045608c20115822e8045608b20115822a80456182e011584d18045613860115838280456158e0115864a804561a22011582298045608ae0115822d8045608be01158024804561c3e011582448045617d204a28011c2b1c00470c950011c3444004704650011c11840047045d0011c1164004704550011c305c004709a30011c270c004707050011c114c004704570011c116c00470b0f0011c11c40047046f0011c325c004700710011c31b40047047f0011c021400470be70011c12840047045f0011c118c004701170011c01ec004700790011c13bc004709450011c11cc0047009f0011c122400470be90011c128c00470a410011c1fe40047088d0011c00fc004704d30011c2254004705e10011c28dc004705d70011c2bcc00470023008ac002c022b0651008ac1b6c0ded008580f88021608aa0085860b802161346008584e1802160e0a008583eb80216158e0085864a802161a22008582298021608ae0085822d8021608be0085823180216098a0085808b8021600fe0085803d8021600f20085803b8021609de008584a28021608ea00858239802161bde008583ff8021610fa008586138021617b6008585b3802161bee008586a2802161ae20085814e8021605720085814f802160d0e008581e88021602260085844b8021607e6008582c88021612a6008581308021612ae00858155802160482008580228021617d200858287802160d420085815780216045a0cd28015c1164005704550015c305c005709a30015c270c005707050015c13bc005709bb0015c11c400570d050015c2b1c00570c950015c3444005704530015c115c0057045b0015c117c005704630015c1314005701190015c03fc0057007b0015c01e40057006f0015c11bc0057039f0015c325c005704730015c2c3c0057002b0042c2f9c010b0dd50042c1284010b06510042c2d9c010b0b6d0042c1f24010b046d0042c23ac010b0d710042c0a84010b00490042c0ab4010b00810042c0ac4010b00990042c0084010b00f70042c1954010b07ab03f84020607e60081823a8020608220081823880206038e0081855d8020617c6008180ba8020603fe008182878020602620081841a8020610760081809e8020602ce059c8024c2b1c00930c950024c01bc00930b0f0024c027c00930e070701400ae09de002b8238800ae1a0a002b822b800ae08b6002b822f800ae08c6002b8563800ae192a002b808c800ae00fe002b803e800ae00f6002b803c800ae00ee002b8237800ae073e002b864b800ae128a002b8239800ae08b2002b822a800ae1bde002b860b800ae0ffe002b815d800ae184e002b85b3800ae17ba002b8082800ae1b5a002b808a800ae073a002b82cb800ae0b2a002b80158012600920aee8029c119400a704610029c117400a704590029c37bc00a70b8d0029c380400a70e310029c11dc00a704790029c2f0c00a700530040c0204010b0c9d0042c0214027f04a5009fc1844027f0845009fc116c027f045f009fc1db4027f078d009fc118c027f066b009fc1314027f049d009fc193c027f013f00a8c092c02a3015f00a8c0544035302c700d4c296c03530b2d00d4c32dc0353006900d4c0fe40353032b00d4c2cd40353098300d4c261c03530e3f00d4c0ca403530ad500d4c154c035303ab00d4c087c03530cdb00d4c361c0353097d00d4c04ec03530a5100d4c2a641b25015f86f78057e181e0cee80a8c04fc02a3024b00a8c38c402a3047900a8c021402a3061100a8c116c02a3078900a8c20ec02a3076d00a8c25fc02a30e0100a8c35dc02a3015100afc14b402bf023300afc014c02bf0c5300afc0a1402bf03a300afc0c9402bf098900afc1e4c02bf008100afc11dc02bf045f00afc118c02bf04c500afc127402bf04d100afc211402bf078d00afc19ac02bf046500afc118402bf045d00afc129402bf0c9d00afc37bc02bf0bc300afc2e3402bf0b0f00afc2d2c02bf0c4f00afc313402bf030100afc0c7402bf069700afc08a402bf0a9900afc000402bf094900afc0fcc02bf044f00afc03f402bf03e100afc1e3c02bf07130193404fe00a6013f8042804fe064a013f84c4804fe1c62013f8308804fe08b6013f83c9804fe0102013f823b804fe08be013f8231804fe098a013f824e804fe09a2013f8422804fe0f1a013f8335804fe0efa013f83b6804fe08ca013f8230804fe08ba013f864e804fe1bde013f85e1804fe08f2013f813a804fe1c02013f8587804fe15ee013f8195804fe1306013f84c3804fe0222013f8138804fe178e013f8545804fe122e013f8065804fe050a013f821a804fe058e013f81d1804fe1132013f84be804fe1a4e013f868d804fe12f6013f85c2804fe14f2013f83d281e5a022302730088c2c3c02230cab0088c01bc022300ff0088c1d3c0223056f0088c15e402230089034b402161c62008580298021601020085823c80216010a011180368044600d60111809f8044604e20111808e804460222015f816b8057e07c602d48088c04fc022300850088c1194022304610088c117402230e310088c014c022300810088c3274022304790088c38040223011100afc032c1c75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4590016c1154005b0c170016c014c005b09a30016c270c005b07050016c13bc005b09bb0016c11c4005b0d050016c2b1c005b0c950016c3444005b04530016c115c005b045b0016c117c005b04630016c01ec005b00710016c01bc005b0c970016c11cc005b046f0016c2c3c005b0c6d0016c11fc005b002b0016c0214005b002d0022c125c008b00990022c3884008b00210022c03dc008b00450025c00fc009706550025c219c009704a30025c138c00970ae70098400b6158e002d864a800b61a22002d8232800b608c2002d822e800b608b2002d822a800b6182e002d84d1800b61386002d8382800b609de002d84dd800b608e2002d8682800b608a6002d822b800b608b6002d8587800b608de) (ReplayFast.packedGroup 2 0xb6158e002d864a800b600a6002d8688800b608a6002d822b800b608b6002d822f800b608c6002d8262800b60ce6002d803d800b600f2002d803b800b61376002d8277800b608e2002d8232800b608c2002d822e800b608b2002d822a800b61346002d8682800b6005a004580908011617da0c268016c1194005b04610016c1174005b))))
def a3 : List (Nat × Nat) := [(17,0x6b00e203fc1f80e1067827c100079028810405e011), (21,0x31b07101fc0e1064830015c09f040010405e011), (22,0x6b00e203901800ae04f810405e011), (36,0x5540e203000e204d02080bc032011), (41,0x1ac01c80e006002b8082011), (64,0xe2038419e0cd06482b415209f), (66,0x2fd07101fe0e1064827c100079038010405e011), (136,0x6b032e871418008003881b80a004101f00c002200e), (138,0x1ac0aa81c407f838419e0c906002a413e071028010405e011), (152,0xd5e5d22aa87101f809c04001e40e205002080bc02200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750045c11c4011704650045c11840117045d0045c1164011704550045c2c3c011707090045c124c01170b550045c2794011708330045c125c01170df70045c1fdc01170df90045c260c011704a10045c128c0117009f0045c028c011704890045c11fc011707110045c25ec0117020d03934012e08ea004b856f8012e1296004b821c8266a008b0ac70022c3254008b0d110022c114c008b04570022c116c008b045f0022c01ec008b00750022c01c4008b04ef0022c11d4008b04710022c11bc008b04650022c1184008b045d0022c1164008b04550022c305c008b0b0f0022c1c1c008b0c1b0022c2d54008b09e50022c20cc008b04970022c37dc008b0d1d0022c1fdc008b0df90022c1284008b0cbf0022c128c008b009f0022c028c008b07050022c1224008b047f0022c04b4008b07110690400be08ca002f8230800be08ba002f822c800be0026002f8563800be192a002f8688800be08a6002f822b800be08b6002f822f800be08c6002f8262800be0ce6002f808c800be00f6002f803c800be00e2002f864b800be1376002f8277800be08ea002f8239800be08e2002f8237800be08aa002f8587800be005e004584dc801161c2e004580228012e10d6004b86a48012e11d6004b85b18012e0096008b81178022e003a008b80108022e0e12008b85dd8022e092e008b85b38022e18da008b80248022e1ae2008b85b68022e08fe008b81688022e0946008b85758022e036204f48025c2c3c0097086b0025c131400970c950025c0464009701170025c01ec0097046f0025c0e7c009704ef0025c2514009704750025c11cc009704710025c1b6c00970a9d0025c3024009706670025c1a0c009704cd0025c225c009706dd0025c2d9c0e11004582298011608ae0045822d8011608be0045823180116098a0045833980116158e0045864a8011602320045807f8011600f60045803c8011608ea004582398011608e2004582378011608ca004582308011608ba0045822c80116008a004b823d8012e1112004b86148012e01ea004b82658012e129a004b86e58012e0946004b804f8012e003a004b870780b3a008b04650022c1184008b045d0022c1164008b0e170022c114c008b04570022c116c008b045f0022c118c008b04c50022c2b1c008b0c950022c0464008b007b0022c01e4008b04ef0022c11cc008b046f0022c1154008b00450025c0074009707090025c2d9c00970b6d0025c11b4009707c70025c23ac009700490025c35c4009702d10025c383c0945004582298011608ae0045822d8011608be00458231801160ca60045826280116158e0045864a8011602320045803d8011600f20045803a8011600de004582778011608e6004582378011608ca004582308011608ba0045822c8011608aa004585878011613c6004583d980116008a004b85b38012e16da004b83168012e08da004b83e38012e11d6004b84a48012e1ae2004b81688012e1c1e04a28022c114c008b04570022c116c008b045f0022c2b1c008b0c950022c1194008b04610022c1174008b04590022c1154008b0b0f0022c1c24008b04930022c20cc008b07f70022c37e4008b04a30022c027c008b0e0f0244400be158e002f864a800be00f6002f803a800be08de002f81cf800be192e002f8277800be08ea002f8239800be08e2002f860b800be161e002f8682800be0e0e002f8466800be003a002f82d3800be13a2002f82ba800be00be06f28009c2b1c00270c950009c3444002704530009c115c0027045b0009c117c002704630009c1314002706730009c26ec002704710009c11bc002704550009c37bc002708fd0009c004c005f002f0022c26e4008b00450025c1bec0097008b0025c1c240097004b009fc0074027f0257068a4022e1bde008b82298022e08ae008b822d8022e08be008b82318022e17b6008b82628022e0ce6008b84418022e0ffe008b85638022e192a008b808b8022e00fe008b803d8022e00f2008b86d58022e16ce008b843f8022e1bee008b86b88022e0942008b82518022e07e6008a8025c2b1c00970c950025c3444009704530025c115c0097045b0025c117c009704630025c325c009707090025c00740095008b86f78022e0df6008b823a8022e0826008b84418022e09de008b84a28022e08e6008b85878022e112e008b80898022e04c2008b859d8022e12a6008b84ab8022e15ca008b81208022e0266050e8025c37bc009704c50025c19cc009708830025c0f4400970bdb0025c1ffc00970c950025c045c0097007b0025c01d40097046f0025c0e7c009704730025c11c400970c170025c2c3c009707090025c279c00970d150025c2d94009705a50025c33cc0bf5004583ea8011608ea0045856f801161a8a0045821c8266a005f0ac70017c3254005f0d110017c114c005f04570017c116c005f045f0017c118c005f0def0017c1ffc005f06530017c1944005f0bdb0017c23f4005f04c50017c19cc005f08830017c045c005f007b0017c01d4005f046f0017c0e7c005f0c970017c2514005f04730017c11c4005f02590017c1154005f0c170017c2c3c005f07070017c21f4005f07f70017c2334005f001d0017c279c005f0d150017c2df4005f04a30017c1694005f0ae70017c0ae4005f0b3b0017c33cc005f05930017c022c005f05a102674004e1bde001385638004e192a001386888004e08a60013822b8004e08b60013822f8004e08c6001385ed8004e11fa001384dd8004e098a001383398004e1106001383ff8004e02320013803d8004e00de001382378004e073e0013864b8004e128a001382398004e08e20013822a8004e182e001385878004e0e16001384358004e116e001380828004e1a2e001382768004e10d2001381e98004e195e001386608004e15e2001382518004e0776001380228004e0e0e0013843f8004e1372001387078004e04f2001385728004e0702001380178004e0cc2001386c88004e002605708022c2b1c008b04710022c11bc008b001d0022c1aa41a29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x409007ac012c01eb0475007ac104c01eb07d5007ac2b1c01eb0c95007ac344401eb0453007ac115c01eb045b007ac117c01eb0463007ac01c401eb046f007ac0e7c01eb04f3007ac119401eb0461007ac117401eb0459007ac2c3c01eb0049007ac122401eb01e3007ac00fc01eb04a3007ac0fcc01eb0aeb007ac04cc01eb022b007ac05cc01eb0939007ac1a8401eb050f007ac08c401eb056d007ac07fc01eb098b007ac08cc01eb098d007ac08340311003f8563800fe192a003f803d800fe00f2003f84a2800fe08e6003f83fc800fe111a003f801f803d6112a00f5851b803d60bc200f580058138a011704530045c115c0117045b0045c117c01170ac70045c3254011700750045c13bc0117) (ReplayFast.packedGroup 2 0x4fe192a013f803d804fe09de013f8239804fe0db6013f84f1804fe08c6013f807f804fe08de013f81cf804fe08ca013f8230804fe08ba013f822c804fe08aa013f83d8804fe08a2013f8425804fe1066013f8604804fe076a013f8329804fe1312013f85b0804fe1b7e0496807ac11c401eb))))
def a4 : List (Nat × Nat) := [(9,0xbf41c4070830013c080038010405e011), (23,0x1ac03880fe070830015c09e040010405e011), (31,0x6af2aa07101f807102080bc05a011), (34,0x1ac03880ff0708278138080038810405e011), (37,0x1c407f83f41c209d), (69,0xd605d12d407101fe0e404f026010007102080bc030011), (122,0x1ac0aa81c407f83901c20c906002a413a07102080bc032011), (159,0xd606872aa87102f00fc07c03901c209e04001e40e204101800bc03c00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdef001dc2c3c00770cab001dc01bc00770a1f001dc19fc0077065d001dc1fcc00770c55001dc2fd400770bf3001dc23f40077045b001dc2ce40077091d001dc11ac00770615001dc184c00770c89001dc0eac1779002d813a800b608ee002d823c800b6004a002d8652800b603de002d8010800b600a2002d8139800b608ca002d8230800b6161e002d8681800b61872002d86de800b61076002d86bd800b61a6a002d8655800b6179e002d8698800b608b6002d830a800b600de002d8309800b61912002d8477800b6143e0bbc8012c0584004b01ef0012c0794004b02250012c29bc004b07a1057e4007600a6001d80008007602c2001d800b8007608f2001d80f78007608ee001d80108007600a2001d86f780076198e001d800e8009608a60025822b8009608b6002583b6800960f12002583be800961926002586bb8009608d200258655800961aa2002583858009600f6002585fd821ba003b0017000ec11dc003b0def000ec331c003b0053000ec0004003b0161000ec3294003b0479000ec09d4003b0273000ec0074004b054d0012c1a44004b07a10012c33e4004b0af50012c27cc004b0a4d0012c01b4004b0b59025c400760036001d83e2800760746001d823b800761bde001d86638007602c2001d86528007608f2001d80f7800760042001d80288007604ea001d85878007603ca001d820c8007615f6001d800e80096150e002584f5800961aee00258291800961956002586a88009604a2002580388009607120025833d800960f6a00258228820ca003b0477000ec37bc003b0cc7000ec11e4003b01ef000ec09cc003b001d0012c1e64004b079b0012c35dc0971001d80108007600a2001d86f780076098a001d847e8007617b6001d823d8007608da001d8036800761956001d825c800761aa2001d803d80076021e001d808c80076049a001d80478007610de001d8291800760b06001d82c08007604a2001d81e580076079e001d8410813b200370ca5000dc11e400370275000dc09cc00370d9f000dc340c1a590001800b8000608ee000180108000600a20001823c8000604e6000180298000608ca000182308000608ba0001822c8000608aa000186f780006182e00018587800060f720001843e8000608a60001822b8000608b6000183b6800060f12000183c6800060f220001858a800060972000181258000600da000186538000617ee0001815d800060e0a000185a18000607460001815c80006075600018647800061b260001803780006000e000180008006e0cc60696800bc014c002f0465000bc1184002f045d000bc37bc002f0c17000bc2c3c002f046f000bc11cc002f0945000bc13bc002f0ac7000bc3254002f039f000bc01cc002f006f000bc01c4002f0075000bc01fc002f00ff000bc0464002f0017000dc129400370611000dc307c00370453000dc116c00370beb000dc1ee400370dd9000dc27a40037045f000dc26e4003709a3000dc2f8400370847000dc2e4c00370b8f000dc2dec00370a21000dc1f0c00370027000dc1de400370463000dc2fb400370d63000dc218400370b67000dc1be400370b5f000dc302c003704b3000dc1b7c003705f1000dc1e7400370671000dc332400370025000dc33dc00370caf06cc4005e158e0017864a8005e00a6001784dd8005e1bde001786888005e08a60017822b8005e08b60017822f8005e08c6001782628005e0ce60017800b8006e17da001b85ae823f2002f002d000bc2b1c002f0c95000bc014c002f0d11000bc114c002f0457000bc116c002f045f000bc118c002f0079000bc01c4002f0c97000bc13cc002f0475000bc11cc002f0471000bc11bc002f0465000bc1184002f045d000bc1164002f0455000bc2c3c002f0013000bc00bc002f07d5000bc0114002f09b9000bc104c002f004b000bc00ec002f022f000bc0074002f0021000bc005c0037001b002dc1c2400b70497002dc07b400b70983002dc016c0117084b0045c2eec01170beb0045c31b401170be70045c11fc011704a10045c3604011701c70045c26dc01170df50045c360c011701c30045c0704011703ef0045c067c0117012b0045c069c011705470045c25ec011701530045c08740117043300ca4016e158e005b864a8016e1a22005b82298016e08ae005b822d8016e08be005b824b8016e1306005b80f68016e0096005b823a8016e0826005b82318016e08ca005b82308016e08ba005b822c8016e0092005b801f8016e09ba005b82448016e0946005b80f18016e09be005b852c8016e0266005b83888016e07de005b847d8016e12f6005b80d5820ba00770465001dc11840077045d001dc116400770013001dc01140077004b001dc26e400770ac7001dc325400770d11001dc114c00770457001dc116c0077045f001dc118c007704c5001dc19cc00770967001dc045c0077007d001dc01ec00770075001dc01c40077006f001dc11bc0077039f001dc26ec007704ef001dc25a400770945001dc11cc00770455001dc2c3c007709e3001dc1b6c007707b3001dc022c0077003b002dc1d6400b7047b002dc11f400b7047f002dc0d8c00b7064f002dc290c00b70653002dc03d400b70bbb002dc233400b709e7002dc009c00b70cbf002dc229400b7005b009fc13340dd100f58563803d6192a00f58688803d608ca00f58230803d608ba00f5822c803d61bee00f5807a8128200770ac7001dc325400770d11001dc119400770461001dc117400770459001dc004c00770045001dc26e400770455001dc01ec007709e3001dc1ecc0077008b001dc012c0077026f001dc114c00770457001dc116c0077045f001dc01f400770075001dc01c40077046f001dc0e7c00770c97001dc26ec007704ef001dc25a400770945001dc11c400770259001dc2c3c00770d63001dc31b400770be7001dc11fc007704a1001dc03d40077013f001dc2d54007708cd001dc3454007709e5001dc009c00770cbf001dc18b4007708a5001dc016c00770599001dc00ec0959) (ReplayFast.packedGroup 4 0x4630045c1df40117079f0045c15f4011702370045c194c01170d510045c357c011703750045c1e34011704c50045c2f6c011706750045c01ec011705750045c01bc0117056f0045c0dec011704ab0045c043c01170c930045c11a40117001d0045c1db40117098f0045c1194011704610045c1174011704590045c115401170b8d0045c0894011708230045c18cc011708490045c094401170c5b0045c28bc011707ef0045c220c0117081f02e2400ee1bde003b860b800ee10fa003b8665812e2003b0477000ec11e4003b0273000ec0144003b0e35000ec114c003b0457000ec116c003b045f000ec118c003b04c5000ec37bc003b0bdb000ec19d4003b07ff000ec194c003b08fd000ec2c54003b0021000ec1c2c003b006d000ec12e4003b0c5d043f4000600a20001800b8000608f20001823b8000604ea00018029800061bde0001800080076194a001d80b080076003a003b8012800ee00b6003b8039800ee1956003b801d8022e01fe008b82298022e08ae008b822d8022e0eda008b83c48022e1822008b848e8022e08f6008b8581811aa00e7024b0039c377c1661003b813a800ee08ee003b823c800ee004a003b8652800ee0042003b8028800ee04e6003b86f7800ee161e003b8655800ee00de003b801d801ce1766007385df801ce16b2007386d98315a0077002d001dc00ec0f89005b820982c0200770275001dc11dc00770479001dc009400770161001dc008400770051001dc09cc0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4770045c008401170b0f0045c37bc011704790045c09cc01170e350045c114c011704570045c116c01170b150045c1e44011704b90045c21fc011707ff0045c117c0117) (ReplayFast.packedGroup 0 0x45c014401170cab0045c01d40117))))
def a5 : List (Nat × Nat) := [(0,0xd600e406002b813e080038010405e011), (11,0x1ac03880e406002b8082011), (13,0xe283f81c20c0057027c13a099), (14,0x39f87141fc0c004f02000e005002080bc022004), (18,0x7f83f41c20cf062827c13a04f), (22,0xd605540e283fc1c20c0057027c13a099040010405e011), (29,0xc6c0c0057027813808003801b80a004f022810405e011), (45,0x3fc19e0c505d828013e09d), (57,0xd601c5070833c1740ae04f827408203f), (69,0xd601c507e83841a00c004f027410007002080f805e011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79f0033c36dc00cf056f0033c2af40ae5000d80008003604e2000d800b8003608f2000d823b8003604ea000d8029800361bde000d80068019e194a006780b08019e0f420067867c8019e00c6006785f88019e13e2006786cd8019e11fa062a8031c058400c701ef0031c079400c70afd0537400360002000d853f8003604e2000d802880036002e000d823c8003608ee000d86f780036182e000d83dc8003610fa000d815d8003608a6000d84c18003608ae000d822d800360eda000d83c8800360202000d858b800361a1a000d815380036164a000d815180036190e0cdc8000c005c000304770000c0084000300510000c11e4000302750000c09cc000300530000c1194000304610000c1174000304590000c115400030b0f0000c0004001b00f70006c003400c70e350031c114c00c704570031c116c00c7045f0031c1db400c707890031c37fc00c704630031c27ac00c7024b0031c332c00c7006b0031c296c00c70cb70031c0fe400c704130031c018c00cf0e3f0033c26fc00cf0b450033c16d400cf00ff0033c03f400cf00670036c2eec00db084b0036c11ec00db03a506704019e08a60067822b8019e08b6006782328019e08c20067822e8019e08b20067822a8019e01a2006781f38019e0e120067832e8019e129206968031c11dc00c704790031c09cc00c700510031c38d400c704530031c115c00c7045b0031c37fc00c7006d0031c324c00c704690031c1db400c7098f0031c018c00cf08890033c343c1781006385878018e00a20063823b8018e00420063804c8018e01ee0063823c8018e04e60063871a8018e08a60063822b8018e08b60063800e8018e1bfe006380358018e00da006383e38018e08da0063822f8018e08c6006383c98018e08ca006382308018e08ba0063822c8018e08aa006381d28018e191e006380318019e0e12006785a08019e0d2e006784a48019e01fa006785f78019e103a06668031c114c00c704570031c116c00c704650031c118400c7045d0031c116400c704f706be4007608be001d82318007604e6001d80378007601fe001d83a7800760ade001d83b580076011206968006c005c001b04770006c0004001b00f70006c0264001b00210006c0144001b04790006c09d4001b02730006c014c001b0b8d0006c2c3c001b000d000ec0584003b003b000ec0444003b0cab000ec357c003b04b9000ec3544003b0dbb000ec301c003b001d0031c116c00c7006f0031c01ec00c700ff0031c1d3c00c702290031c08f400c7005b0031c115c00c7056f0031c15d400c705790031c2cdc00c701470031c1dd400c70a990031c08b400c702410031c098400c704170031c0fcc0a1d003b80b0800ee04ea003b8125800ee00e6003b8209800ee028a003b844e800ee0ad209cc800ec0584003b0ca5000ec11dc003b00f7000ec0264003b0021000ec0144003b0479000ec09cc003b0def000ec2c3c003b0065000ec32ac003b04b9000ec36ec003b0c07000ec09b4003b074f000ec1534003b0691000ec33e415ad000d800b8003608ee000d80008003601ee000d804c800360042000d80288003608f2000d80298003608ca000d82308003608ba000d822c8003608aa000d860b80036161e000d83dc8003608a6000d822b8003608b6000d83b6800360f12000d86ff800360496000d8653800360f0e000d81fc8003617ee000d8382800360b6e000d81d180036001a001d85a180076137e001d85a2800760b6a001d807f8007601fa001d8647800760efe001d81248007607520e148006c1194001b04610006c1174001b04590006c1154001b0c170006c005c001b07b90006c114c001b04570006c116c001b076d0006c014c001b04790006c1e24001b00010006c37fc001b024b0006c329c001b0bf70006c1c14001b03a30006c01b4001b00510006c11dc001b0def0006c11b4001b000d000ec0b04003b0bff000ec03fc19c1000d800b800360002000d860b800360f72000d82298003608ae000d822d800361bfe000d80368003608da000d8327800360f92000d82328003608c2000d822e8003608b2000d822a800360eda000d80298003608f2000d83c4800360496000d86538003617ee000d8382800360f0e000d81fc8003600c6000d80338003608be000d8231800360efa000d8245800361076000d813a8003613d6000d83c68003603de000d823b8003601ee000d80108003600a2000d858780036104e000d86ed80036082a000d86878003612fa000d824680036037e000d815f800360282000d85a0800360abe000d823f800360d2e000d811b80036029a000d854a800361292000d8043800360906000d848880036001a001d82ee8007610ea001d81208064a000300170000c11dc000300210000c0144000304790000c09d4000302730000c014c000304650000c11840003045d0000c1164000304550000c37bc00030b0f0000c0004003b0e35000ec114c003b0457000ec116c003b045f000ec1db4003b0789000ec324c003b078d000ec1e44003b0b15000ec118c003b09eb000ec11a4003b08fd000ec00740077003b0045c022c01eb024b007ac01ac01eb0063007ac329c01eb0a5b007ac38fc01eb09bf007ac0b6c01eb02dd007ac0e9401eb03d1007ac0eac01eb0c8f007ac01bc01eb0117007ac304c01eb056f007ac1c2401eb063f007ac19740d2d008b86f78022e08ee008b823c8022e04e6008b80288022e1c6a008b82298022e08ae008b822d8022e08be008b82318022e11fa008b83b68022e131e008b858a8022e0f22008b83be8022e0ffe008b82338022e0042008b82328022e08c2008b822e8022e08b2008b822a8022e161e008b86558022e1abe008b825c8022e00de008b803a8022e0452008b843f8022e0ade008b83cf8022e045a008b82bf8022e0afa008b81198022e046e008b8045803d6011e00f58424803d60cba00f583f7803d60dca00f5823f803d60d2e00f58253803d6093600f58364836ca011f01630047c0f9c011f05650047c0ff40aa1) (ReplayFast.packedGroup 4 0x1ec0d84007b045f001ec118c007b04c5001ec324c007b0469001ec11dc007b0def001ec2c54007b078d001ec1e4c007b076d001ec11e4007b01ed001ec29fc007b0271001ec0084007b0051001ec1194007b0461001ec1174007b0b0f001ec01b4007b0453001ec115c007b0087001ec0134007b058d001ec15d4007b09d7001ec0904007b049f001ec065c007b0199001ec129c007b003d0045c0224011705370045c124401170201048a4022608320089862d802260f5a0089856d8022607f60089851980226160e0a948043c117c010f04630043c1e44010f077d0043c0084010f02730043c1194010f04610043c1174010f04590043c1154010f056f0043c15cc010f00730043c1c24010f065d0043c19fc0d2d007383cf82af200db045f0036c118c00db078d0036c1df400db00210036c1eec00db07c50036c1e7c00db08dd0036c197400db067f034b401ae00a2006b813a801ae1bde006b8587801ae198e006b8385801ae05be006b8236801ae150a006b8339801ae17be006b8035801b611fa006d83b7801b60f32006d8315801b61032006d86d0801b60986006d8274801b61b6e07f28033c37bc00cf07ff0033c008400cf00510033c09cc00cf04650033c118400cf045d0033c116400cf04550033c305c00cf0b0f0033c1ee400cf07070033c21f400cf0ccb0033c114c00cf04570033c116c00cf045f0033c1df400cf078d0033c1e4400cf0b150033c118c00cf))
def a6 : List (Nat × Nat) := [(0,0x35803901800ae040010405e011), (6,0x6b0072030015c09f038010405e011), (14,0xd6065d0e285041fc08003881b80a0030017808002200e), (29,0x6b00e2838419e0ae04f827408203f), (30,0x1dace807023581974aa81c507f83b81c20dc06c830017e0ae04f027413008102080f805e011), (49,0x8003f41c20d4067831413e09d), (51,0xd601c50570278138070027810405e011), (53,0x38a10007f03901c20cf04f02740fc070027810405e011), (54,0x1c08d6065d2e8155038a09e04c01b809e03e01800bc040011), (57,0x1c08d5e554037015009e04501f00c005e02000f803801a009), (67,0x1c08d6065d2aa071422009e04c01b809e03e01800bc040011), (68,0x1dac1fe0fd07703841bc0dc06c83501800bb05b02b815409e04e82600fc03a), (71,0x38413a09a04c8258118088)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d800b800f608f2003d813a800f600a6003d8232800f608c2003d822e800f61bde003d860b800f60f72003d8229800f608ae003d822d800f60eda003d83c4800f613d6003d801e801760496005d86538017616260786801ec1194007b0461001ec1174007b0459001ec1154007b0c17001ec014c007b0001001ec09c4007b0017001ec11e4007b07b9001ec114c007b0457001ec116c007b0d0b001ec1c14007b076d001ec11dc007b000d001ec03dc007b011d001ec0484007b0a7f001ec0084007b0051001ec2c3c007b003d002ec1f2400bb0a71002ec260c00bb0b17002ec343400bb049f002ec129c00bb03a7002ec337400bb006f002ec01ec00bb065d002ec275400bb047f002ec33c408d5003d8232800f608c2003d822e800f608b2003d822a800f6182e003d8029800f60002003d8138800f6002e003d823c800f60f72003d8229800f608ae003d822d800f61a16003d8382800f60746003d83b6800f603de003d8006800f608ee003d8010800f600a2003d8587800f60052003d8037800f6009a003d866a800f61706003d801e80176074e005d858b8127a007b0051001ec005c007b0477001ec0084007b000d001ec2edc007b0275001ec305c007b07b9001ec114c007b0457001ec116c007b076d001ec014c007b0479001ec1e24007b09eb001ec117c007b0463001ec1e34007b0793001ec0004007b0121001ec29fc007b0465001ec1184007b045d001ec37bc007b0bf1001ec0afc007b046d001ec0af4007b07e1001ec0aa4007b0c05001ec343c007b0bcd001ec1acc05490029832e800a60cfe06968006c0004001b0a7f0006c09c4001b00170006c11e4001b04770006c014c001b04650006c1184001b045d0006c37bc001b000d0014c019c0053006b0014c07b4005309830014c00a4007b0d47001ec33ec14b500298029800a6002e0029823c800a608ee00298000800a604e20029853f800a6001a00298033800a600d6002980f6800a6004200298028800a604ea002986f7800a60052003d822d800f608ae003d8229800f6007a005d8543801761506005d85d9801760116005d84f5801761b46005d83e28017610e6005d80aa801760746005d8044801761aba0c0a801ec0034007b0029001ec116c007b0457001ec114c007b07bb001ec014c007b0017001ec11e4007b0477001ec0004007b0271001ec29fc007b0067001ec01ac007b01ed001ec37bc007b07ff001ec0084007b0051001ec09d4007b003d002ec206400bb005d0068c022c01a307c50068c034401eb0091007ac0eac01eb00f50235402460746009180288024608f20091823b8024604e6009186688024601220db8807ac079401eb045b007ac115c01eb0453007ac1f1401eb03a3007ac260c01eb01ed007ac29fc01eb0271007ac37bc01eb0395007ac0e9c01eb0089007ac185401eb0873007ac2c4401eb05fd007ac2b6c01eb0adf007ac071c01eb09eb007ac184c01eb0267007ac101401eb0401007ac2adc01eb03dd007ac23e401eb06b5007ac08f40a89009180108024600a2009185878024600de0091803a80246012200f5850f803d6076e0dd68068c008401a300510068c37bc01a30b0f0068c23f401a308ff0068c1fcc01a304c30068c00dc13a5008981d5802261306008980f680226181e00898044811aa012300210048c0144012300710048c01ec012305d90048c15d40123006f0048c0084012300510048c2c3c01230a1f0048c30cc0123056f0048c0dec09c50089820c8022608b60089822b8022614fe0089813880226074e008981d4802260c2a0089830e80226032e008980cc8022601120091856f802460a1a009180c58024602fa00918203817b2011702710045c09d401170def0045c058c011703e70045c368401170d370045c34e401170aff0045c18ac011703dd0045c29a4011708fd0045c1484011709f10045c07d415f9005d8006801760052005d822d8017608ae005d8229801760f76005d800b8017608f2005d80298017608ee005d80008017604e2005d853f8017600ce005d8035801761306005d80f6801760042005d80288017604ea005d8139801761bde005d85c680176161e005d807d8017601f2005d8049801760122005d8476801761bce005d8518801761b86005d802e8022e13d6008b86d18022e1b42008b84398022e02aa008b83e28022e04a2008b81d18022e19a2008b81cc8022e074e008b81d58022e0752008b840d8022e0c2a008b82358022e0c3a008b854c8022e032e008b80cc8022e15b6008b80448022e1b5e008b80bd8143200bb062b002ec1dc400bb04c5002ec2f6c09d9003d8006800f60052003d822d800f608ae003d8229800f60f76003d8029800f6002e003d823c800f608ee003d8000800f604e2003d853f800f600ce003d8035800f603da003d86f7800f60ffe003d8010800f600a2003d813a800f604e6003d8587800f6049e003d83cc800f609e2003d83d0800f60346003d80d0800f60f3e003d8262800f617b6003d8126800f602c6003d84fb800f614ca003d86f3800f60f8a003d8247800f60746003d86eb800f60982003d8668800f6006e003d8027800f60732003d82b7800f60aea003d81bd8363a005300170014c11e4005300530014c11dc005300010014c09c400530a7f0014c0034005300670014c01ac005309830014c07b400530def0014c1ffc005304670014c0084005300510014c09d4005304650014c11840053045d0014c1164005304550014c2c3c0053045f0014c1db4005307890014c1df400530c930014c118c005309eb0014c368c00530da10014c11a4005308fd0014c2f6c005308730014c055400530dc30014c09440053003d0014c21fc005308490014c2d64005303a30014c36340053047f0014c075c005301cb0014c2a54005301ad0014c06bc005309150014c126c005302150014c2264005306e50014c29d400530029002ec324400bb0537002ec20ac00bb0405002ec100400bb005d0045c0e5c01170a4f0045c10bc0a89) (ReplayFast.packedGroup 4 0x73801e801ce002e0073823b801ce001a0073807b801ce013200738000801ce023a00738090801ce14fe00738138801ce08f20073813a801ce00a600738232801ce08c20073822e801ce08b20073822a801ce182e007385c6801ce0f7200738665801ce08a60073822b801ce08b6007383b6801ce0f12007384f5801ce00e6008983e48022614e200898535802260a3e0089803d8022608d6008986788022613920796803dc1ee400f70453003dc115c00f7045b003dc117c00f70463003dc13ac00f70a0f003dc196400f70833003dc1ecc09290073823c801ce182e007383dc801ce08a60073822b801ce08b6007383b6801ce131e00738232801ce08c20073822e801ce08b20073822a801ce0e0e0073823b801ce171a0073802e801ce00d600738327801ce08f600738235801ce19e2007383cb801ce168e007384e48147a00d7045f0035c118c00d7078d0035c1df400d700210035c014400d702730035c2c3c00d7079f0035c36dc00d707e90035c01cc0add005d822f8017608c6005d83c6801760efa005d80108017600a2005d813980176161e005d8236801761446005d8327801761b6e005d83f48017600e6056e801ec0004007b000d001ec0474007b0121001ec09c4007b0017001ec11e4007b0477001ec09d4007b0053001ec37bc007b003d002ec329400bb0161002ec1e8400bb0cf9002ec018c00bb0bf1002ec139c00bb05eb06d1400f60002))
def a7 : List (Nat × Nat) := [(6,0x35803901800ae038010405e011), (20,0x1ac0cba5540e2844009e030010006402200e), (30,0x35803901800ae04f810405e011), (46,0xd6065d2aa07141fc07e037014009e04101f00bc03e011), (53,0x7023581974aa81c5037014009e04101f00bc03e011), (57,0x35803901800ae04e010405e011), (61,0x76a2e9155413801c), (72,0x7022e8155038a0c0037010407c03c017807c032011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf583dd803d613c200f583e2803d608c600f58315803d613d600f58439803d604a200f58469803d60c1e00f580eb803d6039600f5854a803d6035a00f580d7803d6122a00f5810a803d6113200f58648803d60a6e00f58202803d6080200f58309803d60b7600f58133803d6085e00f582a2803d60ec20a8e8066c014c019b00010066c0034019b01210066c0474019b003d0066c01cc019b00870066c005c019b04790066c0134019b0def0066c00c4019b0be10066c263c019b0dc30066c0244019b04770066c09c4019b00d10066c0084019b00510066c09d4019b04650066c1e24019b077d0066c27ac019b008904394024608f60091807c811aa011302510044c117c011304630044c0264011304610044c1174011304590044c115401130b0f0044c193c01130bbb0044c2954011304670044c0e8c011308d30044c11fc011301cb0044c126c011306e50044c29d4011300750044c0e6419a9008780298021e002e0087823b8021e08f2008780008021e04e2008780068021e02420087808e8021e00e6008780268021e01a2008784c78021e0062008785f08021e01320087853f8021e0042008780288021e04ea008782368021e1112008783df8021e010e0089822d8022608ae008982298022613c2008983158022613d6008984398022604a2008980eb8022611a608788043c0004010f0a7f0043c00c4010f00530043c005c010f04770043c11e4010f02710043c0034010f01210043c0474010f00730043c0134010f00d10043c1efc010f0be10043c2224010f098f0043c0264010f00210043c0144010f02750043c1194010f07890043c27ac010f08730043c0944010f01d70043c234c08fd004d80188013600e6004d800b8013608ee004d8006801360132004d800080136023a004d80908013614fe004d81388013600a2004d823c8013604ea004d8029801360eda004d82108013610a6004d82118013608da004d823d8013608d6004d856f8013603da004d84c1801360f9e00cc8018c01cc0063003d0018c005c006304770018c0034006300f70018c0264006300010018c0474006301210018c09c4006304790018c014c00630def0018c00c4009b045b0026c115c009b04530026c1eec009b004d0043c2064010f098f0043c0224010f09830043c0344010f07c50043c021c012306730048c370c012300f50048c03e40123046b0048c193c01230091007dc0e9c01f70615007dc065c01f70815007dc080401f70203007dc25ec01f709a7007dc25f401f701b3007dc052c0a7500f980f2803e618b600f982fe803e60c6e0558807ac11e401eb0def007ac022401eb098f007ac11dc01eb045b007ac115c01eb0453007ac1eec01eb0819007ac021c01eb0673007ac370c01eb0983007ac09c401eb0021007ac014401eb0b0f007ac11ec01eb0915007ac193c01eb01e5007ac024401eb0399007ac0e9c01eb03a9007ac185401eb061d007ac2c4401eb0adf007ac085c01eb0613007ac2e0401eb0405007ac100401eb050d007ac234401eb08c9007ac26cc01eb061b007ac08a401eb042f007ac10ac0a8900d184c78034604ea00d180b1803461a6e00d18533803461a7200d1857f8034609ce008b80f282bf2011304790044c263c011308190044c116c011304570044c114c011307bb0044c29fc011302710044c11dc011302750044c37bc01130bf10044c11b4011301e50044c10640113064f0044c0174011307c50044c0244011303a70044c1854011300870044c19cc011308890044c1f7401130ca10044c17cc01130a470044c21cc0113097d0044c27ac011301bb0044c081c01130a7b0044c0f64011305bf02ab4021e00a2008785878021e098a008782618021e0ede008786db81fca00bb098f002ec09c400bb0275002ec37bc00bb0163002ec34dc00bb0aff059e40136007a004d80188013608b6004d822b8013608a6004d83dd8013600e6004d800b8013608ee004d80068013601ee004d804c801360002004d808e801360242004d81388013600a2004d823c8013604ea004d81398013600a6004d8127801360f32004d80f0801360842004d83d0801360346004d80d0801360846004d80b18013613ee004d80268017603da005d84c180176009e005d823d8017608d6005d83e7801760bfa00cc8027c1f14009f03a30027c1eec009f04770027c0084009f00510027c2c3c009f064f0027c37b4009f00910027c1e7c009f00370027c013c00bb0399002ec15bc00bb0575002ec0dec1b1d004d83cc80136098a004d83398013604ea004d82118013603c2004d81f7801361496004d81278013614fe004d81388013608ee004d80108013600a2004d86f780136161e004d85f8801361112004d8511801361bd2004d820c80136164e004d8523801361b6e004d867f83232006300730018c00f4006300170018c11dc0063000d0018c03dc006300990018c00040063011d0018c048400630a7f0018c09c4006304790018c09d4006300530018c1db4006307890018c263c006309eb0018c3684006308730018c0174006300310026c11ec009b0c5b0235400c600a60031800b800c600020031853f800c6001a00318090800c608ee0031804c800c601ee0031801e800c608f200318039800c604ea00318138800c60eda003183c4800c61b42003184c7800c613d600318439800c600ba00318128800c608be00318231800c6098a003183c6800c60f26003183be800c6004200318028800c608ca00318230800c608ba0031822c800c608aa00318587800c60c9e00318475800c608ce00318036800c6010e00318035800c608a600318037800c60062004d8026802260e120089822b8022613ae008981d18022611a60089824f8022619aa0089823f802261622008981cc8022603ae008980e5802260596008983968126a00bb0251002ec324c00bb0469002ec11dc00bb0021002ec014400bb0465002ec118400bb045d002ec116400bb0455002ec222400bb005d0044c075c011307090044c234c08fd) (ReplayFast.packedGroup 4 0x6306110018c116c00630c930018c11a4006304790018c1db40063098f0018c1e2400630c170018c1194006304610018c1174006304a50018c114c006307b90018c37bc00630ddf0018c3294006301610018c35ec00630b090018c1f140063000d0018c091c006300550018c326400630c9b0018c0cb4006300210018c0cbc00630b050018c0e8c006303ab0018c333c006301170018c043c0063007f0018c01f400630def0018c1ffc006306110018c116c0063045d0018c06740063019b0018c32cc006309130018c0c6c00630d630018c235c0063090b0018c239c00630add044b40086082e002181f98008602c20021813a800860c6200218010800c60f2e003183c1823a2004301610010c2a54004301ad0010c06bc0043089b0010c0ffc0f01000d823b800360f1a000d833580036161e000d86558003600de00288000c005c000304790000c09d4000300530000c1194000304610000c117400030def0000c0004001b003d0006c00340043024b0010c296c00430cb70010c1f2c0043045b0010c1db4004307890010c27ac1625000d803980036007a000d800b8003608ee000d80068008601ee0021804c8008600020021808e8008602420021813880086004200318028800c608f20031813a800c600a6003186f7800c60062004d85f080136009a008784c78021e01a20087804380336130600cd86e180336012200cd8066803d608b600f5822b803d608a6))
def a8 : List (Nat × Nat) := [(0,0x1ac01c80c0057010405e011), (6,0x1ac0cba5540e2830010004101f00c0032011), (16,0x358197438a0fd07083781a00b005682a413e09d), (24,0x358155038a0e1068030015c09f02080f805c011), (39,0x3b51abcba05540e2830013c09803701500a004101f00bc022004), (46,0x38a0fe07203841a80cf04e8264102041), (68,0xed468832e95541c20d906a030013c098038815009e04101f00c002200e), (69,0x10007e83841a80d1067831414009d), (72,0xed60ff070830017e0ae04f02740f8078), (104,0x38a100070835019e09d04c81f00f004f), (124,0xff07e83e41c20c005f82b813c09d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45b0018c1ee40063045f0018c1db4006307890018c324c006307910018c118c006309eb0018c11a400630031001cc092c00730c8b001cc00ec0073049f001cc1eec00730a5b001cc2cb40073001f001cc2c4c00730051001cc2cac007303a3001cc015400730069001cc00e4012308470048c2784012306fd0048c11ec01230e3f0048c11ac012303ab0048c3384012303d10048c01bc012301170048c294c0123056f0048c18fc0d2d00698232801a608c20069822e801a6006200698029801a6002e0069823c801a6182e00698000801a6094a00698229801a60f720069801d801a614b600698308801a608b6006983c4801a60eda00698645801a6093e006986f7801a6048e0069864c801a61936006985fe801a61c7e0dc4802ac263c00ab0269002ac26fc00ab0d0f05e0400e6002e0039823c800e6000200398308800e608b600398232800e608c2003983c4800e600a60039822e800e6094a00398229800e60eda00398018800e619160039824f800e61bde00398125800e604ea003984f5800e6182e003983dc800e600760039852d800e6162600398028800e61656003981d1800e6161e0039823b800e60f760039800f800e6005200398037800e6199a003981d5800e6073600398085800e601fa00398596800e60f220039801c8015600aa0069871f801a608d60b48802ac184400ab045b002ac117c00ab0463002ac1e4c00ab046d002ac0ccc00ab05e9002ac2fbc00ab0697002ac20740ccd005180b18014607ce005183808014612fa0051809d82b8200730017001cc11e400730001001cc18440073045b001cc119400730461001cc1e2400730053001cc1174007304a5001cc114c0073076d001cc00c400730c8b001cc127c00730def001cc092c00730275001cc27ac00730c17001cc1ee40073003b001cc296c00730b13001cc11dc007307bb001cc007c00730069001cc104c00730b2d001cc1e4400730b0f001cc0cc40073032d001cc38fc007303a5001cc0cbc007303ab001cc33340073006f001cc00a400730c8d001cc1f1400730409001cc058c1b6900318000800c60c220031822d800c608be00318231800c6002e003183b6800c6182e00318232800c608c20031822e800c6094a00318229800c60f720031823c800c600a6003186f7800c6006200398423800e613c20039801c8014614fe005185e48014602420051808e801460dfa0051865280146012209be801cc119400730461001cc1174007304a5001cc114c00730b7b001cc262400730def001cc211c00730c9d001cc11e400730611001cc116c0073076d001cc263c0073045f001cc118c00730477001cc1e4400730793001cc1df400730c17001cc1ee400730b0f001cc32ac0073006f001cc01d4007300390028c1eec00a3001f0028c044400a30d5f0028c15bc00a300930028c1d5400a304d10028c08a400a3022d0028c193400a3057d0028c119c00a302330028c08dc00a3008f0028c1f1400a3090d0028c197400a306e50028c188c00a3047f0028c126c00a3020f0028c069400a301cb02ab400e608ca00398230800e608ba003986f7800e6108e0039864e800e619560039808c800e601fe00398308800e608b60039822f800e608c600398252800e608a6003984f0800e61442003985bd800e6171e0039823b800e60f22003983c6800e60f26003983c4800e6182e003983dc800e608f20039813a800e604e600398587800e6194a003986bd800e608f6003983e2800e617de00398529800e608fe0039834b800e6103a003984d4800e6133a0039801c80146004a005185a280146012a0db2801cc119c00730465001cc11840073045d001cc327400730611001cc116c0073045f001cc118c00730793001cc1df40073076d001cc305c007304a5001cc114c007307b9001cc37bc007302e5001cc1d5400730c01001cc18f400730583001cc10ec00730103024d400c6002e00318000800c60c220031822d800c6192600318234800c604ea003183b6800c600a60031823c800c60f12003184f5800c6131e0031822f800c608c6003183c6800c60efa0031860b800c608ca00318230800c608ba00318252800c608a6003183dc800c608ee003186f7800c6161e00318335800c60062003983dd800e600a200398138800e61b4200398439800e60f8a0039801b800e6048e0039802a800e61932003985ea800e61936003983ff800e608ce003986eb800e6007200cd804380336122a00cd80eb80336039a00cd818f803361142049a8043c0fcc010f04170043c09d4010f00730043c1e5c010f07830474401ce152a007380d6801ce035e0073844c801ce08020780801bc0944006f07c5001bc1eec006f0477001bc1e34006f066b001bc117c006f0463001bc1e44006f077d001bc1194006f0def001bc2c3c006f0029001bc234c006f00370039c11fc00e70ded0039c375c00e701d70039c1ffc00e70121023d4014608ca005182308014608ba0051800080146094a005182298014600a60051800b8014604ea005183088014608b6005183b68014608f2005183c48014613d600518018801460f760051823b801460f1a005183358014608be00518231801460efa0051860b801460f7200518139801461bde0051858780146007a005181238014600aa0051864c801461936005183ff801460f3e00518026801460f8a005186eb8014600ea0051801c80146021a00518028801ce074600738667801ce065a007381d5801ce179a032e8028c0fcc00a306110028c116c00a30def0028c2c3c00a303a50028c333c00a303990028c0e6c00a303a70028c0eac00a308d90028c363c00a3031b0028c0cbc00a3047f0028c0da400a3022b0028c258400a301f90028c113c00a308370028c05a411e1004d80b1834ba007b0477001ec1e34007b066b001ec117c007b0463001ec1e44007b077d001ec11e4007b0273001ec37bc007b0b0f001ec32ac007b0d5f001ec317c007b006f001ec01d4007b0111001ec15bc007b07ff001ec1e7c1869) (ReplayFast.packedGroup 4 0x5382778014e08e2005386828014e0002005384c08014e182e005383dc8014e08a60053822b8014e08b60053822f8014e08c6005382628014e175a005385638014e192a0053808c8014e019e0053803f8014e00f2005380388014e0fda0053864b8014e128a005382398014e08de005381228014e08ca005382308014e08ba0053822c8014e08aa0053800b8014e00720053823f8014e0076005383828014e17ce005384bb8014e0fa6005386e48014e16ee005381208014e1b5a02b6801dc107c00770471001dc04dc007703eb0018400e609de00398238800e61a0a0039860b800e60f7200398229800e608ae0039822d800e608be00398231800e6098a003985d6800e6158e0039864a800e601fe00398237800e6073e0039864b800e6161e00398051800e616de0039806f800e6056a0039824e800e6056e00398369800e60af60039821e800e61312003981e481a92006304710018c102c00630b0f0018c247c006305250018c08a40063012d0018c2b440941001782d88005e182e001783dc8005e08a60017822b8005e08b60017822f8005e08c6001782628005e175a001782778005e08ea001782398005e08de001786f78005e161e001783ff8005e05660017847e8005e10d60017850983812000304650000c11840003045d0000c37bc00030c170000c2c3c000300530000c005c000302730000c09d4000304770000c11e4000300010018c1294006306110018c114c0063))
def a9 : List (Nat × Nat) := [(0,0xd600e406002b8082011), (11,0x1c40bf05e02c00fe072038019e0c004e01e40e0041), (24,0x5fa2e887101b40c904c825812808003c81c4082030), (27,0x1ac0cba5d02aa07141c20d9060027813008102080f8060011), (28,0x1c407f03e01c009c0388124082011), (29,0x2fd17443880d5064827c13208003c81c4082030), (30,0x1ac0cba5540e2830010004101f00c003e011), (38,0x1ac0cba0e105682a413a099), (40,0x1c20d405d82dc13a099), (41,0xd605540e203f81f00e4070035419e0c004f8270082011), (42,0x73f07c83901c20d4068033c1800be05d82dc0fc011), (57,0x4001fe0fd07083641920c505802b415209d), (67,0x6b032e87142000ff07e83841b20d005802b415209d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x969007bc251401ef0473007bc37bc01ef0b0f007bc1ffc01ef02b3007bc1c2c01ef0d3b007bc22e401ef0601007bc031401ef05fb007bc31bc01ef0649007bc0e3c12ed00f582d8803d6142600f5850a803d60fda00f58279803d608ea00f58238803d608de00f581f5803d603aa00f58381803d609b600f58290803d6030600f5809c803d607b600f584d6803d602ee082e800bc1194002f0461000bc1174002f0459000bc1154002f0c17000bc014c002f0707000bc1ee4002f0453000bc115c002f045b000bc117c002f0463000bc1314002f0bad000bc2b1c002f0c95000bc01bc002f0001000bc1fb4002f04ef000bc11d4002f0471000bc11bc002f0def000bc2c3c002f0d05000bc024c002f0017007ac37ac01eb0987007ac154c01eb0221007ac2ec401eb09c7007ac128c01eb0d29007ac083401eb022f007ac25ec01eb0179007ac228c01eb0c73007ac122401eb07ff007ac027c0fe9001782778005e08e2001786828005e171a001780298005e0a3a001782328005e08c20017822e8005e08b20017822a8005e182e001783838005e0002001784c08005e0f72001782298005e08ae0017822d8005e08be001782318005e158e0017864a8005e0232001780678005e00ea001780388005e08de001781cf8005e192e001782398005e161e0017800b803d6007200f5823f803d601ea00f78382803de114a00f7865f803de153e00f786b682dda01eb0c17007ac1ee401eb0453007ac115c01eb045b007ac117c01eb0463007ac131401eb0bad007ac2b1c01eb0c95007ac01e401eb0075007ac11bc01eb039f007ac325c01eb04ef007ac251401eb0475007ac11cc01eb0471007ac2c3c01eb040b007ac330c01eb00cd007ac089c01eb0129007ac0fa401eb0509007ac14bc01eb0521007ac08cc01eb0183007ac094401eb0577007ac335c01eb04ff007ac289c01eb005f007ac25dc01eb04a1007ac134c01eb0dc1007ac191401eb0841007ac2abc08d900cd83f68033608ea00cd841880336105e00cd81158033602ee00cd85cb803360b9204a08049c2e340127051d0049c1194012704610049c1174012704590049c115401270c170049c1c1c012707b90049c114c012704570049c116c0127045f0049c118c012704c50049c2eb401270ac70049c3254012700750049c01c401270c970049c13bc012709450049c11cc0127046f0049c2c3c0127024f0049c024c019b07050066c358c019b08a90066c32fc019b07450066c35b40cbd0093860b8024e0f72009382298024e08ae0093822d8024e08be009382318024e098a009385d68024e158e0093864a8024e00de009382328024e08c20093822e8024e08b2009385878024e019a00938049803d608fe00f5860e803d6014600f58357825da019b024f0066c107c019b0c170066c1ee4019b04530066c115c019b045b0066c117c019b04630066c1314019b0bad0066c2b1c019b0c950066c045c019b00cf0066c325c019b04650066c37bc019b07ff0066c0acc019b08fd0066c31cc019b0a250066c35bc019b08ad0066c11ac019b047f0066c10e41721009382388024e161e009382058024e07d6009380e98024e0a420093842b8024e0452009385688128200a700010029c260400a704750029c11cc00a704710029c014c0127097f0049c024c019b00cd007ac26bc01eb05d3007ac05b401eb018f066240336012600cd84bf80336000200cd809a803360b6200cd860b803360f7200cd83f680336158e00cd864a8033608ea00cd82398033608ca00cd82308033608ba00cd822c8033608aa00cd86f780336171a00cd8587803360f6e00cd83ee80336142600cd85ec80336114e00cd804a803360e0a00cd82aa80336012200cd80c68265a012b05b1004ac2854012b097f004ac04d4012b07ed004ac11d4012b0473004ac11c4012b0685004ac2ebc012b014f004ac0634012b097d004ac2684012b09ab004ac1c6c012b020b004ac14f4012b016d02884024e12fe009380008024e026a009384c08024e0fda0093823a8024e08e2009382378024e1bde00938049802561bd600958694802560aa600958110814e2012704ef0049c11c401270d050049c25fc012700010049c04d4012709810049c305c012707b90049c114c012704570049c116c0127045f0049c118c012704c50049c2eb401270ac70049c3254012701190049c033c012707ed0049c325c012704750049c11cc012702450049c1194012704610049c1174012704590049c115401270b8d0049c005c012700390049c11fc01270093004ac1c14012b0555004ac2f9c012b0997004ac06340fa50093809a8024e08ea009382388024e026e009383428024e1986009380a68024e029e009384178024e07d200308029c000400a709810029c1fb400a704750029c11cc00a704710029c37bc00a700530049c024c012b09cf004ac07cc012b0ad5004ac26bc012b018f004ac05b41355009380298024e086e009380008024e026a009384c08024e182e009382758024e17be009384b38024e0f72009385638024e192a0093803c8024e00ee009383f68024e08ea009382398024e08e2009382328024e08c20093822e8024e08b20093822a8024e1bde009385c68024e161e009384d28024e0f6e009380348024e0e0a009382aa8024e0122009380b88024e031a009380bb8024e09460093828c8024e157e0093809e8024e088e009384178024e0a82009381f88024e07ea0c028048c2604012307ed0048c11c40123046f0048c0914012309ab0048c1f4c0123018504b5401a60b6200698509801a6142a00698134801a61302006983f6801a609e60069823a801a608e2006986f7801a6171a0069809b801a607d6006980ea801a6173a00698292801a607b6006984aa801a61b9e006980b7801a60a2e006982de801a602d6006980b8826b200a700010029c04d400a709810029c1fb400a704750029c11c400a7046f0029c37bc00a700530034c07cc00d30acb0034c34a400d305530034c08840a71) (ReplayFast.packedGroup 3 0x1790085c086402170cbf0085c17bc0217023700ca4040e0146010383578040e1c5a0976807ec16c401fb07b7007ec284c01fb07dd007ec285401fb0001007ec260401fb0ac7007ec325401fb0079007ec01dc01fb046f007ec0e7c01fb07ed007ec13cc01fb0475007ec11cc01fb0471007ec119401fb0461007ec117401fb0459007ec2e3401fb069b007ec1a6401fb0cc3007ec25ec01fb04a1007ec03ec01fb06cd007ec318c094500fb823a803ee1bde00fb85c6803ee12aa00fb8417803ee0e6e0540807bc305c01ef07b9007bc114c01ef0457007bc116c01ef045f007bc118c01ef04c5007bc2eb401ef04eb007bc2f7c01ef0ac7007bc325401ef0119007bc01d401ef046f007bc0e7c01ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc170085c014c021707070085c16c4021707b90085c114c021704570085c116c02170ac70085c3254021700770085c01d4021700710085c01bc0217046f0085c0e7c021700010085c1fb4021704ef0085c13cc021704750085c11c402170b0f0085c1edc02170a130085c03dc021701030085c11fc0217069b0085c03f40217097b0085c1c140217) (ReplayFast.packedGroup 0 0x21700170085c1194021704610085c1174021704590085c11540217))))
def a10 : List (Nat × Nat) := [(11,0x1ac0aa81c407c03901c00cf0600270082011), (41,0x1ac0aa81c4072038019e0c004f8270082011), (52,0x3b487101fa0f9072035419e0af04f82640f8041), (72,0x18d8ba21c40a083e41e80e406782bc15409f0180080032011), (73,0x35815503880e006a830015e09e04e01e4082011), (74,0xe203e41e80f0072035019e0bc057827c13208a), (102,0xbf45d12aa07101dc0cf057821810808003c81c4082011), (122,0x1c407e83e41c80d506782bc140099), (123,0x17e8aa81c407f038015e09c038010403e011), (125,0x7101fa0ee075833c1800af0540218108041), (126,0x6b02e895503880fe07c839019e0c90600264082011), (129,0xbf45d12aa071025011005781c4092038018008003e011), (133,0x1ac0aa81c407f03901c00cf0600270082011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d823780476073e011d827780476128a011d8587804760e7e011d84bb804760b5a011d832381d52021f04710087c04dc021f04750087c1054021f040d0087c1fb4021f04f30087c076c021f06cf0087c327c021f097b0087c05e4021f02190087c2204021f01950087c1ebc021f016b0087c282c021f069f0087c0fac12f900f78086803de0fba00f783db803de046a00f7860b803de0f7200f78229803de08ae00f7822d803de08be00f7800b803de092e00f78231803de098a00f785d6803de09d600f785ef803de158e00f7864a803de00ee00f78037803de08de00f781cf803de09de00f78238803de000200f78232803de08c200f7822e803de08b200f7822a803de1bde00f78587803de0ffe00f78159803de0e1600f7807b8043e012e010f85558043e0182010f83838043e0f9a010f85548043e1a9a010f81318043e04aa010f80878047608fe011d839f804760c8e09768087c11d4021f04150087c11c4021f0def0087c2e34021f06990087c1b3c021f0c9f0087c25ec021f083d0087c2134021f02190087c1504021f09b3029a40436182e010d83dc8043608a6010d822b8043608b6010d822f80436002e010d824b8043608c6010d826280436175a010d82778043608e2010d80008043608ca010d82308043608ba010d822c8043608aa010d868280436021a010f83828043e021e011d804c8047617ce011d863d825da021f0c170087c1ee4021f04530087c115c021f045b0087c117c021f04630087c1314021f0bad0087c37bc021f07ff0087c308c0565010d80008043608ca010d860b804360f72010d82298043608ae010d822d8043608be010d800b80436092e010d8064804361332010d82778043608e2010d86828043608c6010d826280436175a010d81af80436158e010d864a8043601fe010d803a8043600de010d823780436073e010d83f680436192e010d823a8043608e6010d82308043608ba010d822c8043608aa010d86f780436161e010d80868043e0132010f85f78043e021e011d8383804760126011d800f804760caa011d860c8047604ae011d84fa80476163e011d8524804760766011d82a9804760442011d84c480476146a05388087c0004021f09990087c114c021f04570087c116c021f045f0087c118c021f04c50087c2eb4021f07ed0087c2b1c021f0c950087c11d4021f04710087c11bc021f04650087c1184021f045d0087c1164021f0def0087c2704021f01370087c042c021f05530087c33ec021f0d0d0087c0574021f003b0087c34a4021f047f0087c2214021f0c1d025040436182e010d83dc8043608a6010d822b8043608b6010d822f8043608c6010d826280436175a010d81af80436158e010d864a80436022e010d80678043600ea010d864b804360002010d82328043608c2010d822e8043608b2010d822a804361bde010d8587804360ffe010d81598043611fa010d85ed80436012e010d86b98043608d6010d8085804360e0e010d86c48043613ea07d88085c11d4021702170085c1054021704710085c102c021709990085c1fb4021704f30085c2704021701370085c2e9c021701890085c14e40217016d0085c055c0217096d04bd4032609de00c98238803261a0a00c9860b803260f7200c982298032608ae00c9822d8032608be00c9823180326098a00c985d68032608c200c9822e8032608b200c9822a8032600a600c9804c80326007200c9823f80326015e00c983828032618f600c985f3825da015f0c170057c1ee4015f04530057c115c015f045b0057c117c015f04630057c0d7c015f0ac70057c3254015f00750057c13bc015f04710057c1154015f0b0f0057c08d4015f00af0064c08cc019307cd0064c2d340c9900af8029802be182e00af83dc802be08a600af822b802be08b600af822f802be08c600af8262802be175a00af8563802be192a00af808c802be08de00af81cf802be192e00af8277802be019200af85c3802be075e00af81d8802be015e010b870d80ada015f046f0057c0e7c015f09d90057c02bc021702670085c335c02170885025040326158e00c9860b803260f7200c982298032608ae00c9822d8032608be00c9823180326098a00c985d680326192a00c9807f8032600a600c9804c8032617de00c9808c80326019e00c9803f8032608de00c981cf8032609de00c985878032610aa00c9815b8032608da00c9850e803260c9e00c98475803260c7200c981298032612de00c980188032609da00c981188359a00a70c170029c13ac00a70bdf0029c37bc00a702b30029c1c2c00a700c10029c305c00a707b90029c114c00a704570029c116c00a7045f0029c118c00a704c50029c2eb400a704eb0029c2f7c00a70ac70029c325400a701190029c033c00a704730029c11bc00a70def0029c2c3c00a707ff0029c0acc00a7070b0029c287400a70d09031c4005e182e001783dc8005e08a60017822b8005e08b60017822f8005e08c6001782628005e175a001785638005e192a0017803a8005e00e2001780378005e128a001782398005e08de001780008005e08ca001782308005e08ba0017822c8005e08aa001785c68005e161e001780298005e0e0e0017828e8005e002e00c9808580326021a00c98382803261b4e00c9845480326197e00c982f280326125e00c9860c803261ada00c980648043e077a010f81c18197a021b04710086c0814021b07ed0086c11d4021b010d0087c261c021f09c70087c26bc021f021f0087c05b4021f069f04be404360b62010d850a804361302010d82298043608ae010d822d8043608be010d823180436158e010d864a8043600ee010d803a8043600de010d823780436073e010d82778043608e2010d82308043608ba010d822c804361bde010d858780436083a010d8127804360e06010d8119804360306010d809c804360032010d82bf8043604ae010d851280436154a010d83ff804360206047e800cc1fb400330475000cc08bc00330015000cc0064021b04e50086c05dc0901) (ReplayFast.packedGroup 3 0x11d82378047608ca011d82308047608ba011d822c80476026e011d8442804760312011d825080476047a011d855f8047612e6011d8251804760cd6011d86a180476190a0488807bc043401ef0c17007bc1ee401ef0453007bc115c01ef045b007bc117c01ef0017007bc125c01ef0463007bc131401ef0bad007bc0d7c01ef0ac7007bc325401ef0075007bc01bc01ef0473007bc11bc01ef0001007bc119401ef0461007bc117401ef0459007bc115401ef0b0f007bc1edc01ef07dd007bc03dc023b0099008ec04740257047f0095c043c025707070095c2d340257001f0095c19541bc1011d804c8047608a6011d822b8047608b6011d822f8047608c6011d856380476192a011d803b8047600de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xac70095c3254025700790095c01dc025700750095c01bc025704730095c11bc025704650095c11840257045d0095c1164025704550095c37bc02570b0f0095c1ffc025702b30095c025c0257011d0095c1c1c0257001f0095c27d40257065504724047608e2011d810280476081a011d82298047608ae011d822d8047608be011d83f68047609e6) (ReplayFast.packedGroup 1 0x2570c170095c1ee4025704530095c115c0257045b0095c117c025704630095c0d7c0257))))
def a11 : List (Nat × Nat) := [(11,0xd605540e203901c00cf0600270082011), (12,0x5540e203b815e0a6043007c02200f), (41,0x1c407f0380138079038013c082011), (87,0x2fd07101fc0e006482bc13809903c813c082011), (100,0x1a20aa81c407f03e01c00af04e013c082011), (123,0x1ac0aa81c407f03901c00c004e0264082011), (133,0xe203fc1fa0e406002bc13e099), (134,0xd605540e203e01c80e00600270082011), (135,0x1c407e83e41e80e406482bc13e099), (142,0x6b02e8955038812c09404401fe0f9057827c13205002780c0040011), (149,0x6b02aa07101fe0f907002bc138099038013c082011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4784358011e0e1a0047826b81912008304150020c0864032900358277800d608e20035800b800d6137600358682800d6182e003583dc800d608a60035822b800d608b60035822f800d608c600358275800d617be00358563800d6192a0035808c800d6022e0035803f800d600f20035803b800d600ea00358038800d608de003581cf800d60002003583f6800d6192e003584a2800d608e600358122800d608ca00358230800d608ba0035822c800d608aa003586f7800d6171a00358587800d60ffe0035847e800d617da0035801a801060e0a004186368010616ce0041823f8010604a6004185b980106152a004184bb80106157e004180468010605760041869f8010613320041815c8010602260041844b801060bea004184938010604aa004184ab8010603920041831a801060482004180208011e008e010d828f804360fa6010d83508043619a604968046c305c011b07b90046c114c011b04570046c116c011b045f0046c1fb4011b09450046c11cc011b046f0046c1194011b04610046c1174011b04590046c1154011b0b0f0046c22e4011b08c30046c36b4011b07070046c125c011b024104d5400d6182e00358275800d617be003583dc800d608a60035822b800d608b60035822f800d608c6003586f7800d611fa003585f6800d617b6003583ff800d6098a003581af800d6158e0035864a800d6022e0035803b800d600ea00358037800d608de003581cf800d6192e00358277800d6128a0035823a800d608e600358238800d608ca00358230800d608ba0035822c800d608aa00358587800d6138600358383800d6021a00358137800d61a7e0035815c800d607a2003580a3800d608fe003580ec800d6027e0035824b800d6003e003584ac800d6181a003582fd800d6029a003580a7800d602a200358457800d610c60035801a8023609da008d80468054e16e2015382b98054e006606b080a8c0f4402a30c1700a8c1ee402a30ac700a8c325402a3011700a8c01f402a3007900a8c01dc02a3046f00a8c0e7c02a304ef00a8c11cc02a3047100a8c37bc02a3097700a8c128402a30abf00a8c1b5402a3072b00a8c04b402a308ab00a8c041c02a3092900a8c097402a3081300a8c08cc0e5100358563800d6192a0035803b800d6192e00358277800d608e600358237800d6115e00358431800d609da003585b8800d600660035801a80546156604e280a7c25a4029f094500a7c1f7c029f038500a7c25dc029f0391025440536003e014d8326805360afa014d802c8053600c2014d82d0817d2028f03d100a3c114c028f045700a3c116c028f045f00a3c118c028f04c500a3c045c028f047300a3c11bc028f0c1d00a3c177c028f097700a3c041c028f06d500a3c1cac09d9013f80f6804fe1332013f8238804fe0816013f83f6804fe08ea013f8239804fe08de013f80ec804fe038e013f863e804fe023a013f8113804fe0d1a013f860c804fe030e013f8679804fe097e013f829c804fe0932013f810f81232023b01c7008ec20c41b05010d86f78043608be010d82318043617b6010d81b08043611fa010d85f6804360ffe010d82628043606be010d856380436192a010d808c8043600fa010d803a8043608de010d81cf80436192e010d82778043608ea010d82398043608ca010d8587804360e16010d843580436020a010d845c804360c02010d82fc804360bf6010d81ea804361162010d8546804360bbe010d8128804360776010d823f80436195e010d824780436021a011d824b80476100a011d8030816aa021b025d0086c11c4021b040b0086c16c4021b09810086c263c021b01c70086c26dc021b08310086c1a34021b0a930086c08cc021b01a70086c204c09210017860b8005e0f72001782298005e08ae0017822d8005e08be001782318005e098a001785638005e192a0017807f8005e00fe0017803e8005e00ee001782378005e073e0017864b8005e09de001782388005e0002001782328005e08c20017822e8005e08b20017822a8005e1bde001785d68005e002e010d843e8043600f6010d807b80436014a010d86f98043606fa010d81b58043606da010d81b38043606de010d81bf80436076a010d8329804361482010d851d804361ace010d84ce804361312010d84bb8043612f2010d85bc804360ea2010d85cd804360af2010d80718043608f6010d80778043608fe010d834d8125a01ef029b007bc1ecc0e390017860b8005e0f72001782298005e08ae0017822d8005e08be001782318005e098a001785d68005e158e0017864a8005e019e001780378005e0002001782328005e08c20017822e8005e08b20017822a8005e1bde001785878005e002e00f7824b803de021a00f7807b804760e0a011d833f804760912011d809b804760ffe011d815980476023a013f804b804fe139e013f83b480ae2026f0ac7009bc3254026f0077009bc01c4026f006f009bc2c3c026f0099009bc38ac026f0c7b04bb4047608ea011d83db80476082a011d83ee80476182e011d83dc8047608a6011d822b8047608b6011d822f8047608c6011d826280476175a011d82758047617be011d856380476192a011d80678047609de011d84a28047608c2011d822e8047608b2011d86f780476161e011d8159804760e16011d804b804760182011d863d804760dda011d86ce80476143a011d82518047604aa011d823f8047604a2011d84a08256a01ef010d007bc305c01ef07b9007bc114c01ef0457007bc116c01ef045f007bc005c01ef0497007bc118c01ef0ac7007bc325401ef0079007bc01dc01ef0075007bc01bc01ef0475007bc11cc01ef0471007bc11bc01ef0001007bc119401ef0461007bc117401ef0459007bc115401ef0b8d007bc2c3c01ef00f7008ec2664023b012b008ec0264023b011d009bc1c1c026f051d009bc007c026f0ac5009bc15cc026f0655009bc2394026f047f009bc08a4026f0257009bc2c7c026f01db009bc20b4026f05d3009bc093c026f013b009bc087c12f9) (ReplayFast.packedGroup 3 0xbef002fc131400bf0473002fc11c400bf0977002fc128400bf0abf002fc370400bf080b002fc13b400bf00d702d14011e08e2004782058011e0242004782298011e08ae0047822d8011e08be004782318011e158e0047864a8011e02320047808b8011e00f20047803a8011e08de004781cf8011e0fda0047864b8011e09de004784a28011e09e60047823a8011e08e6004785878011e1302004786618011e019a004781138011e0252004783468011e0a12004781198011e030e004780c18011e0aee004784ed8011e046e004780308011e00be004785cb8011e12ee004782508011e0de2004782698011e1b82004784498011e07ea004784bd8011e0a8a004780bc8011e04ba004782ea8011e0082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4782758011e17be0047808c8011e01fe0047803c8011e00ea0047864b8011e09de0047823a8011e08e6004782388011e008e0061824b8018601320061837a80186003e006182b9801860caa0061815e8018608da006181148018600be006185cb80186145609da802fc114c00bf0457002fc116c00bf045f002fc118c00bf08eb002fc026400bf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x47822d8011e08ca004785878011e08c20047822e8011e08b2004785638011e08de004781cf8011e192a004780378011e00ee004780818011e08fe004780908011e08be) (ReplayFast.packedGroup 0 0x47860b8011e0f72004782298011e08ae))))))
def a12 : List (Nat × Nat) := [(11,0x35807101c80e00600270082011), (26,0x6b02aa07101c80c004e01c0082011), (32,0x3f41d60be05d82c815409a), (35,0xd605540e203f81c80d80578270132079038810403e011), (47,0x1da8bf45d12aa07102e012c094032415e08804001e40e407102780c0050011), (70,0xd601c40bf04e823c0e4057829813808003f81e40b6041), (123,0xba455507002700c001c), (142,0xe203fc1c80e1067832415e084), (155,0x17e8ba25540e202bc1000710278104032011), (163,0xe805fa2e887102f014105782000fa07902480e0060011), (167,0x5fa2e887102820af03a0154070005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8122802361bde008d85c680236161e008d849e802360c36008d81218023602ca008d8096802361582008d800c8023607ea008d8390802360f4e008d82a28023604ca008d81ab8023604ba06d2801ac3184006b01c506384005e158e0017864a8005e02320017807f8005e00fe0017803c8005e00ea001780388005e0002001783f68005e192e001782778005e128a001782388005e08de001782328005e08c20017822e8005e08b20017822a8005e1bde0017860b8005e161e001783dc8005e08a60017822b8005e08b60017822f8005e08c60017800b800d6137600358682800d6006a008d843e8023600f6008d8090802360156008d824b802360132008d85f78023601be008d8383802361386008d83828023618da008d85f38023608fe008d84bb802360942008d85208023602ca008d841980236092a008d83d980236070e008d81c5802360df2008d82eb802360b0e008d827d8023616ce008d813080236112a008d81168023615b2008d80468039e039200e783fe8039e08da00e784c98351201bf0ac7006fc13bc01bf0471006fc26ec01bf0d05006fc37bc01bf0c17006fc21f401bf0121006fc325401bf00ff006fc026401bf0bef006fc115401bf007b006fc1ee401bf0453006fc115c01bf045b006fc117c01bf0463006fc0d7c01bf0119006fc01e401bf0077006fc01d401bf046f006fc0e7c01bf07ed006fc251401bf0475006fc11cc01bf0b0f006fc355c01bf06f5006fc256401bf0c0d006fc20cc01bf046d006fc125401bf07b3006fc1be401bf0cb9006fc17e401bf0977006fc266c01bf05d7006fc3514112900ab8277802ae08e200ab800b802ae137600ab8682802ae1bde00ab860b802ae006a00ab843e802ae024200ab8232802ae08c200ab822e802ae08b200ab822a802ae00f600ab83dc802ae08a600ab822b802ae08b600ab822f802ae08c600ab8563802ae192a00ab803e802ae00f200ab8038802ae192e00ab84a2802ae08de00ab8000802ae161e00ab82d8802ae015600df83828037e18da00df85f38037e08fe00df84bb8037e094200df85208037e02ca00df84198037e00c200df824a8037e0e0e00df83d98037e004e00df81c48037e078a00df82eb8037e15de00df85f282252015704ef0055c11c4015700170055c26ec01570d050055c37bc01570c170055c00d40157087d0055c0484015704650055c11840157045d0055c1164015704550055c01ec015707b90055c114c015704570055c116c0157045f0055c118c01570ac70055c3254015701190055c03fc015700750055c11bc0157039f0055c325c015700010055c2c3c015709c30055c1c1c0157010d0055c11fc01570c1d0055c2da4015700a30055c037c01570b0d0055c25dc0157043d0055c15ec015705d50055c02ac01cf07250073c039c022709890089c3324022706a50089c22e40bf5010d8238804360816010d84c0804361bde010d860b8043610fa010d80908043608aa010d803d80436022e010d83f680436128a010d823a8043608e6010d82378043603b2010d80708043604de010d80f680436023a010d86648043619f6010d80948043607d2010d83468043607a2010d829080436030e010d80c18043603ee010d829c8043604d6010d80c7804360b26010d84a98043609ca010d81308043615220ad88070c115401c30c170070c270c01c307070070c37bc01c3087d0070c048401c3007b0070c1ee401c304530070c115c01c3045b0070c117c01c304630070c046401c300750070c11bc01c3039f0070c13bc01c30b8d0070c2c3c01c307c90070c21ac01c30cf70070c041401c308b90070c180401c305a70070c011c01c300e10086c335c021b0d850086c1614021b03b902fd4011e08ea0047820a8011e08e2004782058011e0fda004782798011e12ee004782508011e0486004780b28011e025a004785608011e07ea004783908011e0a8a004781328011e04ba0a8c801ac13bc006b0471001ac005c006b09bb001ac3414006b0c17001ac1ee4006b0453001ac115c006b045b001ac117c006b04eb001ac2b1c006b0c95001ac045c006b0079001ac01dc006b0075001ac01c4006b0c97001ac2514006b0475001ac11cc006b046f001ac0004006b0465001ac1184006b045d001ac1164006b0455001ac2e34006b0b0f001ac00d4008f01210023c011c021b07050086c358c021b0c6d0086c04dc021b0be70086c11fc021b04970086c25dc021b01c70086c2afc021b00610086c1c1c021b051f0086c1de4021b08a90086c32fc021b05ef0086c1794021b0d6d0086c3064021b06f10086c0944021b07c10086c095c021b0631023540186038e006184c0801860fda0061823a80186026a006180f7801861356006180e08018602f2006180d3825ea008f01210023c305c008f04650023c1184008f045d0023c1164008f04550023c2844008f07b30023c1254008f07b90023c114c008f04570023c116c008f045f0023c2b1c008f0c950023c045c008f00ff0023c01e4008f00770023c01d4008f006f0023c11bc008f039f0023c325c008f04ef0023c11d4008f04730023c11c4008f0b0f0023c270c008f07070023c040c008f047f0023c0764008f00470030c266400c300610086c125c021b00990086c007c021b06550086c3064021b02570086c33ec021b02250086c0334021b0b970086c28ac13b500cd800f80336013200cd82b980336045200cd85f7803360caa00cd82298033608ae00cd822d8033608be00cd82318033608ea00cd82398033608e200cd82378033612ee00cd825080336157e00cd86e0803360cae00cd844a8033615da00cd82d180336088a00cd806b803360de200cd82358199a00c309990030c076400c304710030c102c00c301210030c2b1c00c30c950030c01d400c307ed0030c13bc00c304750030c11cc00c3046f0030c2c3c00c301ed0030c047400c302270030c1a3400c302330030c061c00c309db0030c14e400c30b970030c087400c304a10030c224c12f5) (ReplayFast.packedGroup 4 0x46c11c4011b040b0046c37bc011b07ff0046c11d4011b04130046c2b1c011b0c950046c045c011b00790046c01dc011b006f0046c325c011b04f30046c11cc011b046f0046c2c3c011b00350046c31cc011b0ae50046c117c011b045b0046c115c011b008d0073c02ac01cf08af0073c218c01cf0c770073c240401cf088b0073c28c401cf06250073c33ac01cf0d130073c187401cf03550073c359401cf09650366402ae08ae00ab8238802ae081600ab8563802ae192a00ab803a802ae08de00ab81cf802ae0fda00ab864b802ae09e600ab823a802ae08e600ab8122802ae171a00ab8587802ae127a00ab830d802ae048600ab80b2802ae025a00ab8560802ae044e00ab81fa802ae0e4200ab860c802ae0a8a00ab8671802ae04ca00ab812b802ae04ba00ab810e802ae0b0a00ab8133814e2011b04570046c37bc011b0b0f0046c00d4011b0ae50046c11c4011b040b0046c11d4011b04130046c2b1c011b0c950046c01e4011b00770046c01bc011b0c970046c13cc011b04730046c11bc011b008d0055c22bc015708630055c31dc015709010055c222c01570e0d0055c0d5c01570a310055c1894015701050055c33ac01570a630055c1874015702370055c35940157012f0055c1b34015708090055c088c13f9008d822b8023608e2008d8661802360816008d856380236192a008d8037802360fda008d864b8023609e6008d823a8023608de))
def a13 : List (Nat × Nat) := [(11,0x1ac03880e40600270082011), (26,0xe203b819e0cd06482bc13a099), (35,0x76b2fd174438817807e838419e0c906002bc13209004001e4070028), (48,0x1c4072038419e0c9057829813e04e), (70,0x6b02aa07101dc0e006783241800af04e8264100079038010403e011), (85,0x6342aa07101fe0ee06783241800bc057826410007902080a003e011), (102,0x2fd1744afc5540e205f02e012c09404782200fc06482bc100079038813c07c030014008003e011), (111,0x17e8aaa1c4070830015e09c027810403e011), (112,0x17e8aaa1c40bc05041fc0e106783241800af04e02640f2041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c500a8c23f402a3067300a8c127402a3047b00a8c31dc02a3010900a8c122402a307b700a8c1bec02a3020500a8c043402a3047f00a8c116c02a3045700a8c054402a7061d00a9c150402a70cbd00a9c0e3402a708cf04aa405460fda0151823a8054608e2015180b8805460e22015185d18054609ca0151857480546045e0a04809fc0274027f0235009fc384c027f03e7009fc2604027f0475009fc104c027f0ac7009fc3254027f006f009fc0914027f0def009fc2c3c027f013f00a8c118c02a3045f00a8c183c02a3045b00a8c115c02a3093d00a8c186c02a30d4b00a8c1abc02a3035300a8c026c02a3061f00a8c053402a309cf00a8c37ec02a3043700a8c079c02a309fb05d74053607ce014d823a805360826014d83db805360fba014d80f58053613f60bae809fc08d4027f0e13009fc2714027f0def009fc1ffc027f0ac7009fc3254027f0117009fc01d4027f046f009fc0e7c027f07ed009fc11c4027f0b0f009fc1314027f08fd009fc19cc027f049d009fc11ec027f0109009fc1edc027f06fb009fc0814027f010d009fc0bbc027f0165009fc2214027f0ae9009fc04e4027f001905024043601420e1c8084c10d4021309cf0084c30b408d9009d811a802761c26009d84c0802761bde009d83ff8027608ea009d820980276158e009d864a8027600f2009d803b8027600ea009d80378027608de009d81cf802760fda009d82398027608e2009d85c680276161e009d866180276006a009d857280276013a010982318042608be0109822d8042608ae0109808380426047e0109863b80426093a010981a9804260d36010984bd804260212010d805a8043618c6061c8084c25ec021304750084c11c4021302050084c26bc0213021d0084c271c021302570084c281c0213024f06994041e08ae010785638041e192a010780378041e08e2010781228041e1bde010785878041e127a0107830d8041e0d32010780b28041e06a60107800c81e9a013b0def004ec2c3c013b0981004ec00d4013b0ae5004ec1ffc013b046f004ec0e7c013b0ac7004ec3254013b0471004ec1314013b08fd004ec19cc013b049d004ec11ec013b009d0083c1a6c020f00fb0083c1f74020f0c2d0236403ee08de00fb81cf803ee1bde00fb84e7803ee135e00fb837d803ee04ae0d52805ac11c4016b040b005ac13cc016b07b7005ac1f74016b06cd007d40236002e008d84e2802360002008d84c0802361bde008d83ff8023608ea008d820980236158e008d864a802360232008d808b80236019e008d83f680236192e008d82798023608e2008d82378023608ca008d82308023608ba008d822c80236161e008d8046802d605a600b583dd802d605b200b58229802d6131200b5822b802d6090e00b5822d802d608be00b58231802d6098a00b58073802d61ae600b58339802d60df600b5810b802d616a600b58083802d6059a00b5860e802d6014200b5805a80426115a01098250804260b120109812b80426077e0109829c804261b52010986948042604ca01098390820c2020f04530083c115c020f045b0083c117c020f04630083c1314020f03610083c2604020f0ac70083c3254020f00790083c01dc020f006f0083c1fb4020f0c970083c11d4020f04730083c11c4020f046f0083c1194020f04610083c1174020f04590083c2c3c020f00350083c1224020f009d0083c0374020f08af0083c218c020f0c850083c123c020f04ed0083c08bc020f04910083c33ac020f016d0083c128c020f01710272403760fda00dd84a28037608ea00dd82388037612ee00dd825080376002200dd83d380376045e0a608046c0004011b09810046c37bc011b07ff0046c11d4011b00170046c104c011b0ac70046c3254011b01170046c01dc011b0c970046c11c4011b046f0046c0914011b04650046c023401bb010d006ec044c01bb045b006ec0374020f08af0083c218c020f0c1d0083c1ccc020f033b0083c183c020f025f0083c118c020f0c730083c25ec020f04c50083c2f6c020f016d0083c19cc020f0d730083c0484020f06fb0083c383c060d00dd822b803761bde00dd83ff80376158e00dd864a80376022e00dd803c8037600ea00dd80378037608de00dd81cf803760fda00dd864b8037609de00dd84a28037608ea00dd82398037608e200dd812280376161e00dd849e803760c3600dd80b280376024200dd8231803760c1e00dd86a5803760d5e00dd824e80376111600dd804d803760c3e00dd80948037601ba0107837d8041e07a2010783a08041e0e56010782ef8041e020e0624806ec260401bb0217006ec03740213013f0084c096c0213097b0084c05e4114500dd81e98037601ba010982ef8042604ce0109802c804260212014d829c8053604ae014d82218053616ae0626809fc0d84027f060b009fc1894027f0491009fc010c027f020d009fc1784027f0539009fc095c183101298310804a608d201298305804a60782012981e181b42024309810090c37bc024307ff0090c2b1c02430c950090c045c024300790090c01d4024307ed0090c325c024309450090c11d4024304730090c11bc02430b0f0090c131402430bdb0090c19cc0243049d0090c35cc024306fb0090c2d4c02430a250090c348c02430c190090c08bc024305e10090c090409c9011386f78044e0ffe011385638044e192a0113808b8044e019e0113864b8044e08ea011382378044e08be0113823f8044e08c6011382628044e17b6011383398044e093a011386b98044e115a0113837d8044e16a607148086c2b1c021b0c950086c0464021b00cf0086c01d4021b006f0086c325c021b00e70086c118c021b045f0086c183c021b045b0086c043402270c1d0089c352c1279010d86f7804360ffe010d823780436073e010d858780436093a010d81ab80436020a010d845c804360c02010d82ef8043607aa06268073c37bc01cf07ff0073c13bc01cf04750073c11cc01cf046f0073c2c3c01cf04c50073c23f401cf049d0073c381410d5) (ReplayFast.packedGroup 3 0x153004dc222c01370353004dc182c01370361004dc12440137016d004dc08240137069f004dc2ba401370189004dc04e401370019004dc15cc01370571004dc15dc0137009b00aac08b402ab023700aac2b9402ab069d00aac320c12f9015385638054e192a0153803b8054e00de015382378054e073e015383f68054e08ea015385878054e1a96015380508054e0c3a015386738054e14be015380b88054e045e0153836c8054e047a04e480a8c08fc02a3023500a8c384c02a309c500a8c37bc02a307ff00a8c11d402a3041300a8c2b1c02a30c9500a8c045c02a3007900a8c01dc02a3007500a8c01bc02a3046f00a8c0e7c02a3047300a8c11c402a3046500a8c2e3402a30b0f00a8c118c02a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40b0004c005c001303e70004c2714001302350004c0004001309810004c11d4001304130004c2b1c00130c950004c01dc001300750004c01bc0013046f0004c0e7c001307ed0004c13bc001304f30004c37bc00130b0f0004c384c0013009d0004c04fc001301510004c117c0013060f0004c116c0013064b0004c191c00130009004dc115c0137) (ReplayFast.packedGroup 0 0x13008d0004c11c40013))))
def a14 : List (Nat × Nat) := [(4,0x6b02e815503880e4070033c18009904001c0082011), (70,0x6b02aa07101c80e0067830013208003c81c0082011), (90,0x7101fc0f907703ac19e0c005e02bc15a0a804c8218082011), (110,0x17e8ba21c409604401dc0e406482bc0c204d01800a0040011), (115,0x1abc38817e0bc05801fc0e4070033c1800bc04001e40e0041), (125,0xe7e1c407f83e41cc0e406783000e00610280134082030), (131,0x31a15503880ee070032415e09904301e00e004d02080a003e011), (132,0xed6702357974038814107e83e413a0990400184070020), (134,0x1c08d5e1c406002000fa061024810403e011), (137,0xd1065d0e203901c00cf0640300100079038010403e011), (144,0x35795503880e4070033c1800af05302000f207002080b403e011), (148,0x39f03901c0060), (166,0xe203f81f20e406783341800af0548274132011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15300afc116c02bf045700afc186c02bf093100afc172402bf017700afc05e402bf015500afc055c02bf047b00afc0cfc02bf035d00afc23fc02bf066f00afc1d7c19f90157823a8055e08e2015784d88055e18060157809e8055e07ea082e80aac11cc02ab047500aac063c02ab01f304a14054e08be0153823f8054e08c60153805b8054e01420153867e8054e000e015383038054e077e05888013c1f14004f04750013c104c004f0ac70013c3254004f00750013c01c4004f006f0013c11bc004f039f0013c13bc004f0b8d0013c2c3c004f02390013c009c02a708a900a9c32fc02a7054900a9c1fac02a7092d00a9c142402a7022d02b8405461302015182d88054608ea0151820980546158e0151864a8054600f20151803b8054600e2015183f68054609e6015182398054608e20151823780546048a015186f780546161e015183dd80546028a015180908054608f60151847e8054602a20153817f8054e0fce015386ba8054e06d20153865e8054e0632015384218054e02e2015380b58054e02da015380c08054e089e015384bd8054e00820c2080a8c1fb402a3094500a8c11d402a3047100a8c24ec02a300fd018c404860fda012182798048608ea01218238804860d36012184bd8048602f2012184b680486008207b6804dc002401370001004dc260401370def004dc1ffc01370475004dc005c01370413004dc2b1c01370c95004dc046401370117004dc033c01370071004dc1fb401370c97004dc11c40137046f004dc091401370465004dc11840137045d004dc116401370455004dc2c3c0137009b0090c114c024304570090c116c0243045f0090c118c024304c50090c2f6c024300e70090c19cc0243049d0090c35cc024306fb0090c085c0243012100a8c054402a7047f00a9c307402a70c6d00a9c22b402a70a1700a9c1c2402a7025700a9c051402a7094303e94048600020121823a80486002e012182098048600120121804d8048608a60121822b8048608b60121822f8048608c601218262804860ce6012186f7804860ffe012185ed80486192e0121856380486192a0121808b80486093a012186b9804860df6012181348048600f20121803b8048608e2012182328048608c20121822e8048608b2012186d58048618e6012187078048605060121855f8048202a3047500a8c114c02a3045700a8c116c02a3045f00a8c118c02a304c500a8c19cc02a30def00a8c1ffc02a30bdb00a8c325c02a30ac700a8c325402a3011700a8c35cc02a306fb00a8c085c02a3036100a8c260402a3007900a8c01dc02a3007100a8c1fb402a3047100a8c11bc02a30b0f00a8c04fc02a308af00a8c218c02a3048f00a8c124402a3016d00a8c069c02a3020d00a8c150c02a3053900a8c097402a301f300a8c217c04f1013f83f6804fe128a013f823a804fe08e2013f822a804fe12ee013f8250804fe1b92013f807e81c2201370def004dc1ffc01370ac7004dc325401370079004dc01d401370071004dc325c013704ef004dc251401370473004dc11c40137046f004dc2c3c013707c5004dc358c01370c6d004dc026c027f049d009fc222c027f0107009fc0b4c027f00b3009fc04fc067500b38563802ce192a00b3803f802ce00ee00b38038802ce09de00b384a2802ce08e600b38238802ce08de00b38587802ce0c0600b38002802ce0dd600b386ba802ce12ba00b38059805460c0a0626809fc1ffc027f049d009fc1314027f0463009fc117c027f045b009fc1fb4027f0945009fc11d4027f0471009fc0914027f093d009fc03f405f5010783bc8041e197e010786b68189a01fb0165007ec260401fb0135007ec26ac01fb0a61007ec05dc01fb0179007ec003c01fb000b007ec20dc01fb0ce3007ec0fd40905009b84c08026e1bde009b83ff8026e158e009b864a8026e0232009b808b8026e019e009b803c8026e00ea009b80388026e08de009b81cf8026e0fda009b864b8026e08ea009b82388026e048a009b85878026e1b92009b83a28026e0172009b84548026e000a009b85138026e0f76009b849e8026e1312009b809a8026e08b6009b82438026e08be009b82318026e098a009b80738026e1ae6009b83398026e1596009b80f98026e1a52009b837d8026e044205388004c0004001309810004c005c00130ac70004c32540013006f0004c11d4001304710004c37bc001302350004c002401370271004dc29fc01370bad004dc2b34013704c5004dc118c0137045f004dc116c01370457004dc114c0137061d004dc384c0137008d004dc026c01fb060f007ec352c01fb0353007ec0d5c01fb05cb04da4026e046a009b822b8026e08a6009b87098026e0c3a009b85638026e192a009b803c8026e00ee009b82378026e073e009b83f68026e08ea009b82398026e08e2009b86f78026e171a009b85878026e1986009b801a8026e18c6009b808382ac2011b02710046c104c011b0def0046c09a4011b01230046c046c011b0b510046c0d54011b0deb0046c085c13f100098000800261302000986f7800260ffe0009823a80026002e0009820980026158e0009864a8002600f20009803b8002600de0009823780026073e000983f68002608e2000982328002608c20009822e8002608b2000985c680026011a000980048026e08a6009b822b8026e08b6009b822f8026e08c6009b82628026e11fa009b85ed8026e093a009b823d8026e06c2009b804d803f608fe00fd8050803f601f600fd811f803f60c9600fd8323803f619ce00fd8247803f6045e00fd8248803f602da00fd8272803f6088e00fd80b88150201f70471007dc25dc01f704a1007dc2afc01f7009d007dc10d401f70437007dc37ec0fb9009d83f68027609e6009d823a80276175e009d83908027602ee09ac804dc114c01370457004dc116c0137045f004dc118c013704c5004dc19cc01370001004dc260401370017004dc2b1c01370471004dc37bc01370b0f004dc03f401370035004dc1a6c01370ae5004dc32a401f5) (ReplayFast.packedGroup 3 0xad8056802c60c4a00b183028189a015302510054c16c401530def0054c1ffc015304670054c3254015300770054c01c4015307ed0054c11d4015304710054c11bc01530b0f0054c1b0c015300b10054c02a402c3033f00b0c183c02c3030700b0c285402c3046300b0c05c402c3049b00b0c26ac02c3043700b0c06140a79015f800b8057e08ea015f80a28057e0002015f809a8057e1302015f83f68057e1bde015f80af8058606a60161817d805861262016182e48058602ee016180bc8058602aa015680afc005c02bf047500afc051402bf000100afc04d402bf098100afc37bc02bf07ff00afc2b1c02bf0c9500afc033c02bf007100afc11bc02bf039f00afc1fb402bf046500afc2c3c02bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa98038802a608de00a981cf802a6000200a983f6802a609de00a984a2802a608ea00a98239802a608e200a98587802a60f8a00a98013802a60f7600a980a8802a6028a00a9865d802a61bba00a980af802a60c0600a98002802a60dd600a986ba802a604ba00a9865e802a6015200ad824e802b6111600ad819d802b60cde00ad8325802b60c8e) (ReplayFast.packedGroup 1 0xa9804d802a6001200a986f7802a60ffe00a9800b802a6158e00a9864a802a600fe00a9803c802a600ee))))
def a15 : List (Nat × Nat) := [(4,0x1ac0aa81c4072038019e0c004c81c0082011), (19,0xba05540e2038018009d04c010403e011), (70,0x1c80e006782ec15e09d04081e40e0041), (77,0x35815503880e4070033c18008003c81c0082011), (78,0x3880f907a039019e0bc05782a414c099), (84,0x3581740aa81c4072038019e0c004001c0082011), (89,0x3a01bb0aa81c407001e40c005602080a4032011), (125,0x5fa2e8955038812c09403e41e00e4070033c1800bc0578264050011), (126,0x15502580e4067832417c0bb05b82bc15209f01e00c005a011), (131,0x376155023c11803c8158076037010007c032011), (144,0x3880f9072033c1920c005e02bc134011), (159,0x17e8ba25540e205e0258118072033c1920af04c02000f206101800a003c011), (168,0x1740aa81c4072033c1920c005782740f00700208078032011), (169,0x3811a20cba16008c032010006101b8080032011), (170,0xe203fc19e0b105782ac13e09a), (171,0xe203f81f20ea072030017c0a904f8250114011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d82048023608ea008d820980236028a008d84cf80236097a008d85d3802361122082e8021c09a4008700090021c37bc008707ff0021c005c00870ac70021c3254008700770021c01d40087046f0021c0e7c008700010021c1fb400870c970021c13bc008709690021c2514008704750021c11cc008704710021c2c3c0087008d0021c08e400870c650021c02a4008708af0021c218c0087004300b0c127402c3088b00b0c0d1402c3060b00b0c0d8402c3095900b0c303402c3049100b0c189c02c303d500b0c1f7c02c30c1900b0c095c02c300c700b0c0d5c02c3099900b0c083402c30cfb00b0c14e402c3022102a94010e0472004385638010e192a0043803a8010e00de004382398010e08de004386f78010e161e0043863b8010e15ca004380a88010e008604c480a8c08e402a3092b00a8c186402a300c300a8c025c02a30655060c4010e0ce6004385638010e08de0043864b8010e192a0043803b8010e10c6004384578010e1bde004383ff8010e022e0043803c8010e128a004382398010e17b6004386128010e1ae6004382768010e0df6004387078010e06220043865e8010e071a00438021805460bc20d7e8054c117c0153045b0054c115c015304710054c009c0153040b0054c0f9c01530def0054c1ffc015304750054c104c01530ac70054c3254015300750054c01bc0153046f0054c0e7c01530c970054c13bc015304730054c091401530b0f0054c24f40153061b0054c02a402a3049d00a8c0d1402a3001f00a8c256402a30c0d00a8c1cfc02a3092300a8c189c02a3060f00a8c2b9402a3024f00a8c04b402a30b8b00a8c077402a30ca300a8c27ec02a3082f00a8c04e402a30a0b00a8c2e8402a3025100a8c099c129d00a9822f802a608b600a9822b802a60c3600a98122802a6127a00a98013802a6047200a98563802a6192a00a98037802a6192e00a986a5802a60c1e00a98058802a60c3200a9805481312016300c30058c025c1c5100a98498802a607ce00a986f7802a60ffe00a9823a802a6082600a9864a802a6023200a9808b802a6019e00a9803c802a60fda00a98277802a6128a00a98279802a608e600a98238802a608de00a985ed802a6184a00a986b9802a6069e00a98050802a6133200a9810b802a610b600a98713802a603be00a980a5802a613fa00a980ca802a6045a00a980bf8298201430def0050c23fc014306730050c1ffc0143039f0050c2c3c0143070b0050c32c417a1008d86f7802360ffe008d800b80236158e008d864a8023600ee008d80388023609de008d84a28023608de008d83dd802361c26008d86b180236011a00a1830180286017200a1824e80286111600b28046c11bc011b09450046c13bc011b0d630046c0024011b0def0046c1ffc011b04750046c005c011b04130046c2b1c011b0c950046c0464011b006f0046c0004011b07ed0046c325c011b04730046c0914011b0b0f0046c02340143049d0050c0bec014303450050c19fc01430ae50050c267c0143009b0050c0d5c014309990050c2e9c01430ba10050c05640143015b0050c17240143018f029c4026e1206009b84618189a011b0ac70046c3254011b00790046c01c4011b0c970046c3724011b093d0046c116c011b045f0046c118c011b0c23024b40026002e0009856380026192a00098038800260002000983f68002608ea000982388002608de000986f780026161e00098004802360136008d81388023614fe008d85d680236011a00a182628028608c600a1822f8028608b600a1822b8028608a600a183e280286004e00a180a8802860f7600a1830780286028a00a1856580286197600a186ee8028617f200a185a88028606ae00a183ee80286014200a982ff802a61c22097c804dc002401370def004dc1ffc01370475004dc005c01370413004dc2b1c01370c95004dc01dc0137006f004dc11bc0137039f004dc0004013707ed004dc119401370461004dc117401370459004dc2c3c0137009b0054c02a4016304530058c115c0163045b0058c117c016304630058c1314016308fd0058c12740163047b0058c02c402c3016100b1c11fc02c70d4b00b1c028402c7097700b1c128c02c70a5f00b1c05c402c7036505614058608a60161822b8058608b60161822f805860002016184c08058608ea0161800b8058608260161856380586192a016180378058608e6016182388058608ca016182308058608ba0161822c805860d36016180908058612f6016180a4805860296016180c880586031a016180568058609420161863b8058609120161832d80586102e016184be8058603fa0161867681eda01630def0058c114c016304570058c116c0163045f0058c118c01630bdb0058c0d84016304c50058c0004016309810058c1ffc016300170058c2b1c01630c950058c033c016300770058c01c40163046f0058c0e7c016307ed0058c11d4016304710058c1194016304610058c1174016304590058c115401630b8d0058c2c3c016300b100b0c11fc02c3015300b0c1c2402c3013500b0c057c02c3023f00b0c192c02c3064700b0c123c02c3049100b0c05b402c304e500b0c111c02c3017102a04057e08ea015f80a28057e1302015f83f68057e08e2015f81228057e08b2015f82508057e142e015f83e98057e02ee015f80bc8057e02aa015f84d88057e02ae015f809e8057e07da082e8058c16c401630a150058c114c016304570058c116c0163045f0058c118c01630def0058c1ffc016304750058c005c016304130058c2b1c01630c950058c0464016300770058c01c4016300010058c1fb4016304ef0058c11cc016304710058c11bc016304650058c11840163045d0058c116401630b0f0058c0484016301490058c0514016301910058c0634016302790058c02b4016304a10058c180c016300050058c1bac016307490058c09440163025d0058c02c402bf020500afc1904138d00b1816f802c60fba00b18282802c604ce053c8056c1fb4015b04710056c20dc127d) (ReplayFast.packedGroup 3 0x7ff0021c11d4008700170021c104c00870ac70021c3254008701190021c045c008700cf0021c01e40087006f0021c0004008707ed0021c325c008704ef0021c2514008704f30021c11cc008704710021c11bc008704650021c11840087045d0021c116400870b0f0021c010c015304530054c115c0153045b0054c117c015304630054c125c015304c50054c2f6c015306730054c127401530d730054c308c01530d970054c025c015306fb0054c122401530e0f0054c0284015301eb0054c085c015304a30054c216c0153073d0054c02c40153073f0054c195c015304a10054c11fc0153008d0054c09e4015303e70054c389c0153014b0054c328c015301950054c120c0153024102f04023608e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382098010e158e0043864a8010e00de004380008010e0fda004382388010e1bde004385878010e04d200438021802a604e200a985d6802a6024600a985ca802a6023600a985a8802a6098a00a98094802a6068a00a981aa802a6133200a9810b802a6117e00a98585802a6124200a984c2802a6156200a984958248a008700090021c37bc0087) (ReplayFast.packedGroup 0 0x10e00120043823a8010e002e))))
def a16 : List (Nat × Nat) := [(4,0xd605540e203901c00cf06001c0082011), (33,0xd605540e203901c00c003c81c0082011), (70,0x3880ff072037019a0af054827c13a08a), (77,0x1bb02fc17804001fc0f205602780ec06e019), (80,0xdda6af0bf05e02c00fe07e83801800bc04001e40e006102080f8076037), (86,0x1c407c839019e0c905782a815208a), (88,0x5540e203000c204f02080b403e011), (168,0x357155023c1100670184076037018008003e011), (175,0x31b17443880f9072033c1800af04f8274050011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb8238802ee161e00bb816f802ee0f6e00bb83ee802ee167e00bb805d8031e155600c7850e8031e088200c781358031e0c8e00c781288031e04aa00c7829a8031e08fe00c7838c826ca018304750060c05c4018300970060c1314018306730060c37bc018307ff0060c104c01830ac70060c3254018301170060c033c018309450060c2c3c018301450060c20240183026b0060c02ec018309cf0060c2824018306fb0060c0fb40183012f0060c1aec0183055b0060c18ec018302550220402ee012e00bb8262802ee0ce600bb86f7802ee0ffe00bb8563802ee192a00bb808c802ee019e00bb8277802ee08de00bb8587802ee0f6e00bb8385802ee1c1e00bb8060802ee0a0e00bb8572802ee0fb200bb8220802ee017605fa8054c025c015304530054c115c0153045b0054c117c015304630054c1314015306730054c37bc01530bdb0054c11d4015300170054c104c01530ac70054c3254015301170054c01e40153006f0054c11cc015300010054c1194015304610054c1174015304590054c115401530b0f0054c25dc015304a10054c1cfc01530c7b0054c11fc015306930054c1c24015301450054c015c015309cf0054c25b4015306fb0054c1d040153072b0054c1214091d0057804b8015e098a005783398015e1bde005783ff8015e158e0057864a8015e00f2005782778015e128a005785878015e0f6e005783ee8015e0e160057808d8015e1556005785728015e07260057807681a02006700430019c002400670def0019c1ffc006700170019c2b1c00670c950019c01d40067006f0019c11bc0067039f0019c0004006707ed0019c13bc006709690019c2514006704750019c11cc006704710019c2c3c006700a90019c1274006703530019c0d14006701610019c009c006709590019c3034006703e70019c189c0067024f0019c058c006707430019c0cec00670033002bc273c00af0999002bc04ec00af0355002bc25f400af03d7002bc087c00af07df002bc2b5400af0257060c400ce158e0033864a800ce00ee0033803a800ce08de003381cf800ce09de0033823a800ce08e600338238800ce1bde00338587800ce06ae00338601800ce018e003382d5800ce047600338326800ce00660057802b81d1a02c70def00b1c1ffc02c7049d00b1c131402c7046300b1c117c02c7045b00b1c2b1c02c70c9500b1c01bc02c7024500b1c2c3c02c702fb00b1c24f402c7069900b1c1cfc0c1d0161856380586192a0161803f8058600f20161803b8058600e2016180378058609de016184a28058608ea016182398058608e201618237805861bde01618587805860f760161870980586028a0161833f8058615ca016180b08058e0fce016380028058e1aea016383358058e0ae20163865e8058e06f6016381bc8058e062a016382248058e04d6080880b0c1eec02c30def00b0c1ffc02c3049d00b0c131402c3046300b0c117c02c3045b00b0c2b1c02c30c9500b0c01bc02c3047100b0c091402c30b0f00b0c0bec02c3093d00b0c24c402c3073f00b0c0cec02c3065b00b0c058402c7099900b1c0814140101618706805860fba011a8054c2844015307b50054c1144015300430054c002401530def0054c1ffc015304750054c005c015304130054c2b1c01530c950054c01d4015300710054c01bc0153046f0054c0e7c015304730054c11c4015300010054c2e3401530b0f0054c02a402c3023900b0c009c02c3015100b0c319402c303e700b0c102c02c304c500b0c23f402c30c2500b0c19cc02c3047b00b0c042402c307b700b0c1bec02c3010d00b0c183c02c30dcd00b0c1a4c02c302f900b0c31dc02c30ae500b0c196c02c3013b00b0c25f402c301dd00b0c328c02c309fb00b0c20bc02c301390505404ee0fda013b8238804ee0d3e013b809d8058602da0d248054c37bc015307ff0054c005c01530ac70054c3254015300770054c01c4015304710054c11bc01530b0f0054c384c015300a900b0c1f9c02c3000500b0c058402c7061900b1c0d3402c704c500b1c1d2402c70141033940586158e0161864a8058600de0161858780586012e016183358058610060c4c80a0c2b1c02830b0f00a0c11c40283046f00a0c32540283007100a0c00140283007700a0c1bac0283025d00a0c180c0283025100a0c045c0283047300a0c37bc0283014100b0c273c02c3097100b0c1bec02c30265039740506158e0141864a805060232014182778050608e6014186f780506161e014183ee805060e16014184b58050604ce05048054c005c01530e130054c0004015302450054c37bc015301230054c1314015308fd0054c19cc015300a9023d4048e08c60123830c8048e08be0123804b8048e08b60123863d824f2015300170054c384c015307bb0054c2b1c01530c950054c01c40153006f0054c11bc0153039f0054c0004015307ed0054c13bc015309450054c091401530def0054c2c3c015300a90091c117c0247045b0091c115c0247061b0091c048c0283072300a0c183c0283000700a0c02dc028307e500a0c362c02830377039d4048e1262012382388048e081a012387098048e0f76012380fd8048e0246014184cc80506040a014183208280202470def0091c1ffc02470ac70091c3254024700cf0091c2c3c024707b70091c1f740247070b0091c046c02470ae50091c32a41269011b83f68046e08ea011b80a28046e0826011b85538046e08e2011b82068046e03d6011b851e8046e097a011b83628046e0412011b838c8046e1122011b849b8046e10b6082e8054c37bc015307ff0054c119c01530ac70054c3254015300cf0054c01c40153006f0054c11d4015304710054c11bc015304650054c11840153045d0054c116401530b0f0054c125c015300970054c19fc01530c7b0054c1da4015304890054c24f4015306fb0054c07ac0153045b0054c10d4015309cf0054c383c015301530054c1b140153070b0054c18340153065b0054c26c4015306770054c0304015301410054c1f640935) (ReplayFast.packedGroup 3 0xa98037802a608de00a981cf802a6000200a983f6802a608ea00a98232802a608c200a9822e802a608b200a9822a802a6161e00a98054802ee0e7a00bb8251802ee02e200bb8060802ee0f6200bb805d8058e139e016384cc8058e0df6016383b48058e09d2016380768058e0912016380b08058e08fe0163866c8058e045e016383358058e09ca0163811e81b6202c303e700b0c11d402c3013b0063403b6158e00ed864a803b600de00ed8587803b618ea00ed833583212018f065b0063c04cc018f069d04be402ee1bde00bb83ff802ee08be00bb8231802ee098a00bb824e802ee012e00bb81af802ee08ea00bb8209802ee158e00bb864a802ee019e00bb803b802ee08de00bb81cf802ee09de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45f0054c118c015304970054c13140153049d0054c025c015300a9005dc3624017700c303ec402a6001200a98019802a608a600a9822b802a608b600a9822f802a6092e00a986f7802a60ffe00a98231802a6098a00a9824e802a6012e00a98021802a611fa00a9823d802a60ce600a98508802a6002e00a98563802a6192a00a98067802a600ee) (ReplayFast.packedGroup 1 0x6700090019c37bc006707ff0019c2b1c00670c950019c033c006700750019c2c3c006700330054c114c015304570054c116c0153))))
def a17 : List (Nat × Nat) := [(25,0xd605540e203901c00c004001c0082011), (43,0xd5e1c407f03e41c80c906002bc15209f04e82000e0061027810405a011), (99,0x7c835819a0c905d82b413a094), (118,0x2aa07100a004f0268104052011), (141,0x7101fa0f907a039019a0c905782a413e09d), (145,0x1ab8aa81c406702000c204101700a0032011), (157,0xe203fc1f20d706482bc13a099), (160,0x39f87101f20c004001c00c205b02080a4032011), (176,0x1c407f83e419a0c905782b413a099)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe29005bc0594016f00bf005bc1c54016f0639005bc2764016f0a29005bc1f6c016f0589005bc099c016f0059005bc0974016f023b005bc0e44016f0255005bc2214016f07eb005bc1514016f014302ae4010e0c9e0043870c811b2006700090019c0294006700170019c2b1c00670c950019c01dc006700710019c01bc006704ef0019c251400670b0f0019c384c006700330021c231c00870d750021c0ddc0efd00338004800ce002e00338709800ce012e00338000800ce048a003380198010e08ea004383dd8010e028a004380528010e0826004385638010e192a004380378010e0fda004382398010e08e2004382328010e08c20043822e8010e08b2004386f78010e161e00438021802de024600b7805b803060cfe00c1863d80306127a00c1822d8030608be00c1823f80306091200c180608030e0cb600c380618034e139e00d384cc8034e040a00d384b68034e130a00d3856a8034e140200d384bd8034e031e00d380b6814aa018707b70061c02e401870e0f030640306098a00c183398030612ce00c180528030608ea00c1800b80306082600c1856380306192a00c1806780306000200c182328030608c200c1822e8030608b200c185878030608f600c18327803060ed200c1823e8030603d600c18707803060c1a00c1805d80306111200c1810b8030610b6008c805dc029401770ac7005dc3254017700ff005dc13bc01770def005dc2c3c017706ad005dc03cc01770aab005dc0f1c0af500b78000802de048a00b7800b802de1c2600b78021802de024600b78004802de012e00b78019802de0f7600b78052802de158e00b7864a802de00f200b78037802de08e600b78238802de161e00b7824b802de08be00b78307802de08b600b7822b802de127a00b7830d802de126200b7805b802ee002200bb8304802ee0cb600bb805c802ee133200bb810282802017307b7005cc1f74023500118008802e612a200b98075822f2016f0471005bc1024016f0017005bc11d4016f0145005bc104c016f0ac7005bc3254016f0001005bc11ec016f00b7005cc25b40173097b005cc096c0173020d005cc320401730891005cc0d4401730217005cc216c01730837005cc20bc017303f502e7402de08f600b78327802de098a00b78339802de014a00b7800b802de158e00b7864a802de01fe00b78067802de00f200b78237802de073e00b7823a802de000200b786f7802de161e00b786a4802de0a9e00b78444802de126a00b78304802de03d600b7805b802e6046200b98203802e61ace00b982b1802e60eae00b98130815e2016f0475005bc0514016f0413005bc12f4016f083d005bc11c4016f0165005bc1fb4016f0945005bc27ec016f055b005bc20dc016f082f005bc08b4016f013d005bc258c016f0a61005bc14b4016f0515005bc1094016f042d025b4010e00120043800b8010e1c260043804b8010e08ea004383dd8010e028a004382098010e158e0043864a8010e00f2004380388010e0002004383f68010e08e2004382378010e08ca004385878010e13020043809a8010e1bba004380548010e08c600438021802de024200b7823f802de08b600b7822b802de0c3600b78498802de0b9200b780bb802de02f200b780aa8055a015307ed0054c2514015304750054c11c4015302450054c117c0153060f0054c116c015304570054c24f4015300fd030d4025e014a009785638025e192a009780388025e00de009782378025e073e009782778025e128a009785878025e0eb2009780038025e016e009786c58025e06ee073a8021c0004008707bb0021c04d4008709810021c1fb4008704750021c11c40087046f0021c37bc00870043004bc2b2c012f01f3004bc34a4012f0553004bc085c0a71004380008010e048a004380048010e002e004387098010e00660043823d8010e0c9e004382628010e0ce6004385878010e0fda004382388010e0f760043823a8010e028a004385638010e192a004380388010e08de004386ee8010e026a004384c08010e014a004382098010e019e0043803c8010e128a004382398010e1bde004386a48010e0a9e004384448010e126a004380218025e012e00a98244802a605ea00a9807e802a60b9200a98307802a6031e00a984fc831fa012f0363004bc290c012f0475004bc0514012f0413004bc3254012f0119004bc01e4012f04ef004bc2514012f046f004bc07ac012f0e0b004bc156c012f0257004bc08b4012f06c7004bc353c17490043823a8010e028a004382098010e0fda004382378010e048a004382328010e08c20043822e8010e08b20043849e8010e08b60043822f8010e02a6004382448010e133e004387078010e03d60043825e8010e1c16004380ad8010e0c1a004384fd8010e111e082e8019c029400670a110019c1a3c00670ac70019c3254006701190019c03fc006700cf0019c01e4006700710019c01bc0067046f0019c0e7c00670c970019c13bc006709690019c251400670c170019c2c3c00670d630019c2f9c00670dc90019c28340067085f0019c02e40067093d0019c1cc4006700d70019c034c006708c10019c289c0067043f0019c16240067045b0019c12bc006704b10019c12d4006709890019c117c00670cf70019c118c0067059b0019c38240067067f0019c03bc0067074d02c740026002e0009856380026192a000980378002608ea00098238800260002000986f780026161e00098004800ce0086003380198025e04e20097853f8025e175a009785668025e098a009782318025e0c320097822f8025e08b60097822b8025e08a60097830e8025e0e7e009783078025e001e009781a98025e06ae009782068025e1332009781028025e12660097867d8025e0ace009780138025e086e09bc8007c118c001f045f0007c116c001f04570007c114c001f06190007c2b1c001f0c950007c01d4001f006f0007c11cc001f046f0007c2c3c001f00970007c0544001f06570007c384c001f06a10007c334c001f05730007c003c0cd5) (ReplayFast.packedGroup 4 0x2fe000200bf84c0802fe0b6200bf800b802fe006600bf8013802fe001200bf8052802fe158e00bf864a802fe00f200bf8037802fe0fda00bf84a2802fe09e600bf823a802fe08e600bf8238802fe048a00bf8232802fe1bde00bf8587802fe16b600bf805f8034e0c9e00d380218034e01a600d7823f8035e0c1e00d7822d8035e127a00d780088035e1c5200d782448035e04ae00d7867d8035e0aa600d781108035e1c4a00d7829c8035e031a00d781068035e1146097a8069c029401a704750069c104c01a70ac70069c325401a701170069c01e401a7006f0069c11cc01a704650069c118401a7045d0069c116401a70b0f0069c02ac01a700350069c116c01a7045f0069c122401a700110069c030401a7060d0069c030c01a7046b0069c0f44116900c382388030e081600c3823a8030e082600c382798030e1aca00c384b281a22018304710060c330c01830ac70060c3254018300750060c01bc018307ed0060c13bc018304750060c11bc01830b8d0060c2c3c0183093b0060c059401830ac10060c0064018303f50060c1b8c01830bab0060c19f40183096d0060c08dc09f900bf8013802fe08ca00bf805b802fe08b600bf822f802fe08fe00bf801a831ca016f0471005bc102c016f03e7005bc11d4016f0413005bc2b1c016f0c95005bc033c016f0075005bc11bc016f039f005bc325c016f04ef005bc25a4016f0945005bc0914016f0b0f005bc115c016f093d005bc186c016f))
def a18 : List (Nat × Nat) := [(4,0x6b02aa07101c80e006001c0082011), (7,0x6ae2aa071019c09d030810405a011), (8,0x1550258110038814009a03b01800b4040011), (25,0x3581740aa81c40720380180080030810403c011), (33,0xe065540e203f8180061027010403e011), (75,0x5540e203000e20610248104032011), (84,0x343155038812c072033c15e09f02400c0050011), (91,0xe046af31a1740aa81c406002bc13a09904001e40c205002080a003e011), (92,0xe203f81f20e406683241800af054827c13a011), (93,0x1c08d5e1c406002000fe071030813c082011), (95,0x3581abcba05540e203e01c80e006783001000790308104050011), (96,0x5540e203fc1dc0cf06483001780af05482640e2061026810403e011), (97,0x3b597e83880ff07e833c15e0ad04e8264058028)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d822d804b608ae012d8096804ee0c3a013b82a0804ee197a013b81c6804ee119e09548096c08e4025b07ed0096c11d4025b04730096c11c4025b01710096c2b0c025b07110096c0d94025b09db0096c2e8c15d100c582d880316158e00c5864a8031600ea00c5823780316073e00c583f68031612d200c584a28031608ea00c582398031608e200c5858780316180600c5802180316047600c583ed80316144a00c5860c80316044e00c58079816f2016f04c5005bc19cc016f0981005bc0464016f00cf005bc01d4016f0945005bc11cc016f046f005bc11ec016f064f005bc371c016f00d3005bc2224016f00b70062c0c24018b00350186402de08e200b78205802de08ea00b78209802de0fda00b78279802de08e600b78237802de01e600b78113802de0d9a00b7860c802de12ca00b782da802de049e0714803ec2b1c00fb0c95003ec01dc00fb0075003ec325c00fb04ef003ec11cc00fb0b0f003ec2e5c00fb0a2b003ec0d9413b50003800b8000e0066000380138000e07ce0003811c8000e0012000380528000e08ea000382098000e158e0003864a8000e00f20003803a8000e00de000382798000e08e6000382388000e08de000380008000e048a000386f78000e161e00038001801f602a2007d8612801f6092e007d822f801f608b6007d822b801f6127a007d830d801f60022007d8357801f61c52007d8304801f60c1e007d812b801f60d32007d803e802de133200b7867d802de0aa600b78110802de03d600b7842d802de018200b780a58389a00fb0245003ec24f400fb0e29003ec031400fb04c5003ec19cc00fb0239003ec2b1c00fb0c25003ec222400fb0043005b4000e08e20003800b8000e0066000380138000e0816000380048000e014a0003823a8000e0826000385638000e192a0003803c8000e00ea000380378000e0002000383f68000e09e6000382328000e08c20003822e8000e08b2000386f78000e161e000384c08000e017e0003803e8000e0006012d800a804b600fe012d830d804b608ae012d822d804b608fe012d86a5804b60c1a012d806b804b601e6012d8113804b60d12012d83b9804b6025e012d8284804b615c6012d811481b9a01e701710079c20c401e709ad0079c05ac01e7016d0079c20bc01e7097b0079c06dc09e900d7823a8035e02e200d782388035e081600d781f38035e082600d783f68035e09e600d783888035e026600d785d18035e0d3a00d7834f8035e135a00d784be8035e086e0688803fc273c00ff0471003fc059400ff0dfb003fc10dc013900158238800560816001582398005608de0015809d8005601ae0015855280056044e0015812b83062000702690001c2c3c000700010001c2b1c00070c950001c01bc000700790001c005c000700090001c0294000709810001c02fc000705b10001c0f9c000700ff0001c033c0007007f0001c01d40007046f0001c0e7c000704ef0001c25a4000709450001c11d4000704730001c11c4000702450001c1194000709a50001c300c000700430001c08ec000707db0001c289400070d230001c306400070e290001c0054000702270001c24f40007045b0001c035c0007047f0001c190c000700030079c17ec01e70d8b0079c25bc01e70df10079c0dcc01e705c70079c359c01e7070f02544035e08ea00d782098035e08e200d780908035e198600d780a4820ba017f0473005fc0914017f0463005fc117c017f045b005fc24f4017f0011005fc1abc017f061f005fc00d40c1d007d8000801f61302007d800b801f60066007d8013801f60012007d8052801f61422007d83da801f608a2007d823a801f60826007d8563801f6192a007d808c801f6019e007d803a801f600de007d8238801f608ca007d8230801f608ba007d822c801f61bde007d8587801f6098a007d8339801f612ce007d805f801f608f6007d81b1801f60c9e007d8521801f601a6007d8444801f600fa00d7806b803ce18d600f38714803ce05e200f3812b803ce01e6012d867d804b6042e0552806bc11ec01af064f006bc131401af0673006bc259c01af0475006bc005c01af0413006bc000401af07ed006bc11c401af0245006bc119401af0461006bc117401af0459006bc24f401af045b006bc11fc01af010d006bc11f401af0217006bc03cc01af060d006bc05c401af00d70096c0f64025b016b04d6403ce130200f38279803ce08ea00f38238803ce08de00f386f7803ce02ca00f38079804b6156e012d8694804b61062012d83fd81c8201e704710079c059401e702390079c2b1c01e70c950079c01d401e707ed0079c13bc01e708850079c2ba401e705390079c04e401e702570079c0064105100eb823a803ae082600eb810b803ae10b600eb83f6803ae09e600eb8239803ae08e200eb8237803ae03d600eb8707803ae0c1a00eb80b2803ae018200eb811b803ae031a00eb827e803ae114600eb84d6803ae09ba00eb84bd803ae044e00eb8390803ae0ff600eb84ed803ae041a00eb811982a5a018304750060c104c018307ed0060c11c40183096d0060c12f40183097b0060c20bc0183020d0060c04e412c5007d82d8801f6014a007d8508801f608ea007d8209801f6158e007d864a801f601fe007d803e8030600f200c180378030608de00c181cf803060fda00c182778030609e600c182398030608e200c1812280306171a00c1866180306006a00c18060803ae05ea00eb849d803ae02ca00eb8096803ae061a00eb8560803ae003200eb86e0803ae044e00eb8390803ae0ff600eb8371803ae04ba00eb8005803ae15da0ad28060c11c401830cc30060c0294018304750060c104c01830ac70060c3254018300cf0060c01e40183006f0060c11cc01830def0060c2c3c018300110060c030401d7060d0075c035c01d7047d0075c154c01d70cf50075c095c159d00d782388035e081600d7823a8035e082600d782798035e042e00d784b28035e10b600d78344820ba01a708b90069c180401a700c50069c1f640bf5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb7812b802de097600b785cf802de0fb200b7805e817da002b0ac7000ac3254002b006f000ac00cc002b0003000ac31dc002b0b0f000ac11bc002b039f000ac01dc002b0009000ac0294002b0e2d000ac005c002b0027000ac0004002b0981000ac0054016f0463005bc187c016f00350307400560002001584c0800560012001580198005600060015803e80056158e0015864a8005600de0015863b80056161e0015823780056073e0015803b80056014a0015871680056047e0015800b80056004e001581f38005608ea001582098005600f20015803a8005609de001582398005608e200158232800561bde001585c680056016e0015806280056040a0015800a804b60c1e012d823f804b60912) (ReplayFast.packedGroup 2 0x2de098a00b78339802de12ce00b7811c802de158e00b78612802de014a00b7864a802de023200b78067802de00ea00b784a2802de08e600b78237802de1bde00b78587802de08f600b78327802de1b8e00b78069802de062600b78444802de1c1e00b784cc802de08fa00b782a9802de159e))))
def a19 : List (Nat × Nat) := [(1,0x3581740aa81c407203801800800308104050011), (10,0x3581740aa81c4072038019e0c00400184082011), (62,0x5540e202000f207102080a403e011), (63,0xe203fc1f20f0072038019e0c005e02bc152099), (91,0x6af2e807101f00e4070036819c0cd06002bc13a09904001e00e206102080a403e011), (95,0x6ae2aa0710258110077033c15e09d04c81c40a0030014008003e011), (96,0x7101fe0e406e033415e0a904e826813208a), (105,0x3811abc38817e0b0047810007f030814004001f), (107,0x5fa0e203fc1f20e4067833415e0ad04e8264058028), (117,0xbf45540e204781fe0fd072033c19a0af04e826407c02c014008003e011), (121,0xe406782f81760b705782b413a084)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd8375802f6159200bd8317802f601aa00bd8408802f60ea200bd8104802f612d600bd8132802f6086a00bd82f1811aa002b04c5000ac1274002b064f000ac21dc002b0989000ac11d4002b07bb000ac0514002b0e13000ac104c002b0ac7000ac3254002b0117000ac01c4002b046f000ac0e7c002b07ed000ac13cc002b0473000ac11c4002b0b0f000ac0054017b040d005ec02f4019f00cf0096c267c025b01050096c273c025b09990096c0814025b096d0096c11ac025b097b0096c096c025b016d0096c1afc025b01890096c0954025b013d0096c0564025b04bd0096c20bc025b01770272404160f6e010583ee80312019f0ac70067c3254019f006f0067c2c3c019f00cf0082c24ec020b02f70082c19fc05e500cf85638033e192a00cf803c8033e00de00cf82398033e161e00cf8067804160cfe0105800880c3a019f03410067c31ec061500c5820680316028a00c582098031603d600c5825e803160d8a00c584bd8031602da00c5810480316031200c5811980316027a00c5836580316105e00c582278031613f600c581188167a017b07bb005ec11d4017b0413005ec37bc017b0b8d005ec0264017b090f005ec203c017b02f7005ec267c017b065b005ec02e4017b0931005ec2e9c017b0999050040056098a0015824e800560c9e001582818005610ee0015823a800560f76001580a2800561c260015820980056158e0015864a8005602320015808b8005601fe001580378005608de001581cf800560fda0015864b8005609de00158238800561bde001585878005608f60015800a802f6015200bd84ff802f6133200bd84b6802f612f600bd812d802f602da00bd8106802f6016e00bd84de802f6017a00c580628033e110a00cf817b8033e0cfe02f28062c0fbc018b04c50062c1274018b064f0062c11d4018b01450062c2714018b04130062c2514018b015b0062c16cc018b0af90062c2644018b055d0062c2044018b046b0062c09541a0100bd823a802f6028a00bd8209802f60fda00bd86f7802f6171a00bd84cf802f602ba00bd80ad802f6190600bd8223802f6110a00bd809981502016f0cfb005bc14e4016f022102a9402a608de00a9867b802a6020a00a982d383662002b0877000ac2624002b04c5000ac1274002b0475000ac0514002b0413000ac2b1c002b0c95000ac0464002b0c97000ac13bc002b0def000ac2e34002b0099000ac243c002b02f7000ac24ec002b030f000ac2ddc002b0d79000ac0d24002b01eb000ac28fc002b04bd000ac00540153008d0054c05dc14110015843b8005613120015826280056093a00158239800560696001585cc8005619ee001581e981352000f00170003c11d4000f07bb0003c0514000f0e130003c000c000f00090003c104c000f0ac70003c3254000f00790003c01dc000f00710003c0004000f07ed0003c13cc000f04730003c11c4000f046f0003c0914000f0b0f0003c16c4000f09810003c0054000f04630003c117c000f045b0003c115c000f00070054c0014015306eb0054c35d4015300e30054c32f40153060f0054c210c0153061d0054c04840153016d0054c0604015300f30054c20240153097b0054c086418410007822f8001e08b60007822b8001e08ea000780a28001e1976000785878001e0fda000782388001e158e0007864a8001e00e2000782378001e1bba000782098001e00f2000780378001e073e000782778001e128a000782398001e048a000780548001e127a0007830d8001e16d6000780518001e000e00b78008802de006600b786c5802de068600b78116802de190600b7834e825f2002b0017000ac11d4002b07bb000ac0514002b0e13000ac000c002b0009000ac104c002b0ac7000ac3254002b0079000ac01dc002b0071000ac11bc002b039f000ac0004002b07ed000ac11cc002b0471000ac2c3c002b04c5000ac21dc002b049d000ac2624002b0503000ac0054016f0b75005bc0014016f06eb005bc35d4016f0ac9005bc18bc016f00e3005bc0354016f0cbd005bc0484016f0751005bc0c14016f016d005bc05c41355001583dd80056002e0015823a80056028a0015800080056197600158587800560fda00158238800561c260015856380056192a001580388005608de001586ee8005600060015830b8005600120015820980056022e001581cf8005609de001584a28005608e60015800a802de024200b78019802de0c3600b78176802de08ae00b78337802de014600b78003802de08b600b786c5802de0d4600b7822f802de045a00b7824d802de0cbe00b782ad802de083e00b780f4802de154200b7835b80bf2006701350019c2604006707ed0019c11d4006709310019c1724006701770019c05e40067015500ab4005600060015826280056093a00158327800560a060015843b80056161e00158000800560fda00158238800560f760015800b8005608ea001580a2800561c260015856380056192a001580388005608de001586ee8005600120015808c8005601fe0015803c80056073e0015864b8005609de001584a28005608f6001586b18005618da00158054800560066001584ff80056002a00b7867b802de020a00b78244802de0b4e00b7804f83662006700010019c2604006700090019c005c00670ac70019c3254006700710019c01bc00670def0019c2c3c00670acb0019c388c0aa50015826280056093a00158327800560a06001582398005608de001584ff8005610d60015870d800561c160015812b82312000700090001c005c00070ac70001c3254000700770001c01d40007006f0001c11bc0007039f0001c0004000707ed0001c11d4000704730001c11c400070b0f0001c0294000700330001c08e4000700270001c0f9c00070003000ac38b4002b0c77000ac35ac002b022d000ac01f4002b0015005bc0544016f0c25005bc125c016f0609005bc183c016f069d005bc02dc017b065b005ec2e2c017b097d005ec08a4017b069f005ec1134017b023d005ec25cc0a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x473000ac11c4002b0def000ac2c3c002b0035000ac0bb4002b093b000ac0594002b0807000ac35e4002b033d000ac085c002b01eb000ac216c002b0a3f000ac0304002b0a35000ac131c002b0ae9000ac25d40fd50007845c8001e0c020e1a8002c000c000b00090002c005c000b0ac70002c3254000b00770002c01c4000b006f0002c0004000b02450002c2c3c000b0e130002c001c000b0005000ac118c002b0619000ac117c002b0099000ac31ec002b045b000ac38ac12790005870980016158e0005864a80016022e0005803b8001600e20005823780016073e000582398001608e20005858780016098a0005843b80016093a000584c4800160a060005832780016002a000585ba80016000a) (ReplayFast.packedGroup 2 0x560002001584c080056002e0015800280056004e0015811c800560006001580048005608ea001582098005601460015804f80056002a00ab819c802ae091200ab8055802f608be045a800ac028c002b0981000ac11d4002b0413000ac2b1c002b0c95000ac01e4002b0075000ac11bc002b039f000ac1fb4002b0c97000ac13bc002b))))
def a20 : List (Nat × Nat) := [(1,0x1ac0ba05540e203901c00c00400184082011), (2,0x1ac0ba05540e203901c00c0040010403c011), (3,0x1abc38817e0bc04781c008003f81e40e206001f00e004001f), (10,0x7563819ac0ba05540e203fc1c80e006783001000790288104050011), (25,0x7101f20e4067830015e0a904f8268128011), (84,0xe061c40bf05e02e008003f81e40e407102800f8070030), (91,0x7f83e01ec0f007703901c00de06002f81760b7), (98,0x15502300fd07c83d01c80cd05f02ec16e0b2057827c13a03801b8080032011), (130,0x15502300fe07c839019a0c005f02ec16e0b2057827c13a03801b8080032011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f82098027e158e009f864a8027e00f2009f803b8027e08de009f81cf8027e0002009f83f68027e09e6009f82398027e08e2009f806b8027e1856009f80678027e0476009f804f803ae0e7200eb806a803ae0b7a00eb8467803ae01d600ef865e80c1201d700d70075c30ac01d704750075c104c01d700cf0075c11c401d704f30075c1fb401d700d50075c16f401d70ac70075c325401d700770075c01d401d7046f0075c0e7c01d704ef0075c2e3401d70b0f0075c048401d70c790075c327c01d7023303f540356081600d58209803560d9a00f28051c1b5c10e1009f80008027e01ae009f80048027e002e009f85638027e192a009f803c8027e00de009f82328027e08c2009f822e8027e08b2009f86f78027e161e009f804f8028e014600d4806bc260401af0475006bc11c401af0437006bc1f7401af0987006bc37ac01af0205006bc26bc01af0213006bc05b401af0d3d02a14035608e200d582058035608ea00d58209803560fda00d582798035608e600d580678035605e600d58008803560d1200d5807981832019f04710067c0594013900a386f78028e000200a3800b8028e001200a3804f8028e08ea00a382098028e158e00a3864a8028e00de00a382328028e08c200a3822e8028e08b200a385878028e019e00a383578028e014600d5803f8035601ae060c8051c1edc0147014d0051c383c0c19009f80518027e013e00d580678035605e600d5834980ce2019f09810067c11d4019f04130067c00d4019f02ed0067c01fc02990015800b80056000a00158013800560472001580018005600120015856380056192a0015808c8005600f20015803a8005600de001582778005608ea001582398005608e20015823780056000200158122800561bde0015858780056002a00cf80558033e08c600cf830c8033e125600cf822f8033e013200cf837a8033e0ae600cf82b78033e0caa00cf822d8033e045200cf81168033e183200cf822b8033e04ae00cf806780356127a00d5830e8035600fa00d580768035606b200d5830f80356133200d5867d803561c1e05528067c0264019f04630067c0f9c019f0a110067c1ed4019f04510067c104c019f073f0067c195c019f00110067c183c019f0aed0067c187c019f07eb0067c1a74019f0c8305c5402ae158e00ab864a802ae023200ab808b802ae00ea00ab8037802ae08de00ab81cf802ae0fda00ab864b802ae09de00ab823a802ae08e600ab8587802ae098a00ab843b802ae093a00ab84c4802ae0a0600ab8564802ae00fa00ab8003802ae13fe00ab84cc802ae015600cf80618033e042e00cf805f8033e019e00d5849d80356101200d5817b8035605e600d5811b80356003e00d5827e803560cfa056e8067c140c019f0ac90067c2b1c019f0c950067c03fc019f00790067c01bc019f04730067c2c3c019f00cf006ac004401ab078f006ac0c3c01ab00ef006ac134401ab04c9026c4033e0a0600cf85648033e158e00cf864a8033e01fe00cf82378033e073e00cf864b8033e08ea00cf82388033e1bde00cf81a08033e061600cf85f78033e1c5200cf851a8033e04ae00b68061c193c0187039f0061c37bc018705530061c11ac018703d10061c1bbc018705010061c099c01870d690061c09ac0a6500bf8281802fe159200bf8563802fe192a00bf803a802fe00de00bf8237802fe073e00bf864b802fe08ea00bf8239802fe08e200bf86f7802fe161e00bf8707802fe03d600bf851f802fe146a00bf805b802fe04ae00bf860c802fe1c5200bf832a802fe003e030e8055c0f9c015704750055c104c01570ac70055c3254015704f30055c11c401570def0055c2e34015700990055c243c0157080f0055c0bdc0157093b0055c0c3c01570d790055c0d24015702170055c07ac0157085b0055c03040157014b071340056002e0015800280056004e001580018005600120015856380056192a0015803b8005600de0015823780056073e0015800080056161e001584c080056002a00ab803e802ae159200ab8281802ae093a00ab8262802ae08c600ab802c802ae1c5a00ab8307802ae006a00ab830f802ae18ea00ab82848321200b30463002cc028c00b3009f002cc183c00b30035030f400560002001584c080056002e0015800280056004e0015800480056158e0015864a8005600f20015803780056161e0015800a8016608c60059805f8016601460059804f801660c1e0059801a8187a002b0017000ac0014002b0027000ac000c002b0009000ac11d4002b0413000ac2b1c002b0c95000ac0464002b0079000ac01d4002b006f000ac11bc002b039f000ac325c002b04ef000ac11cc002b0471000ac0004002b0465000ac1184002b045d000ac1164002b0b0f000ac1314002b0877000ac1274002b0989000ac140c002b064f000ac2b24002b0007000ac27fc002b0015002cc0164015700ab0061c033c018702f30061c0044018700c301734033e130200cf811c8033e158e00cf864a8033e00ea00cf82378033e073e00cf83f68033e192e00cf82778033e09e600cf823a8033e08e200cf86f78033e161e00cf80b28033e017a00cf805b8033e110a00cf85748033e04ae00cf809c8033e0032057e805ec34a4017b0a35005ec20c4017b0501005ec09940e410059826280166093a00598281801661592005983278016610ee005984c48016613020059808b8016600ea005981cf801661bde00598587801660aa600598235801661bd60059867d801660dde005981278016604ae0059802c802f608860dd28055c000c015704c50055c1274015708770055c2624015705030055c2b2401570b0f0055c13bc01570c970055c11bc0157039f0055c2b1c01570c950055c01d4015701190055c0024015700050055c001c015709ff0055c0054015700010055c2604015700170055c009c015707ed0055c11d4015704710055c1194015704610055c1174015704590055c37bc015701eb0055c03ac01570a3f0055c38a401570a350055c095c016d) (ReplayFast.packedGroup 3 0x5030074c193c01d306f50074c122401d309ff0074c273c01d3046b0074c03a40d71012d822f804b608b6012d822b804b6127a012d830d804b60d5e012d83498183a003f03e7000fc08e4003f0ac7000fc3254003f006f000fc11d4003f0471000fc2c3c003f0497000fc31a4003f001f0096c093c025b05730096c15bc025b02290096c08b4025b069d0717403be08e200ef8205803be07ce00ef823a803be082600ef83f6803be09e600ef83db803be0fba00ef80f5803be13f600ef8362803be12f600ef80b6803be041200ef8574803be031200ef809c803be105e00ef8113803be0fd604bc8075c37bc01d70b8d0075c026401d7080f0075c1a6405ed009f800b8027e004e009f80048027e08ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb8407803ae068e00eb830c803ae069200eb80b0803ae131200eb8262803ae061e00eb824e803ae071a00eb836081d2a01d302390074c2b1c01d30c950074c046401d301170074c01d401d3006f0074c251401d304750074c11cc01d304710074c11bc01d302450074c2c3c01d300eb0074c04b401d30c650074c125c01d30c690074c007c01d3) (ReplayFast.packedGroup 0 0x9984e780266158e0099864a8026600ee00998237802661bde009985c6802660132))))
def a21 : List (Nat × Nat) := [(10,0x1ac0ba05540e203e01c80e00600200082011), (15,0x1ac0d0e5d00e203e41c00ce0668274132080028010403e011), (44,0xd5c1c4077033c15e09d04c81c40a2011), (76,0xe203fc1f20e0067033415e09d04c82000e20600288104052011), (79,0x6b02e815503880f9072038019e0c0030010403e011), (81,0xeac7032aa04b025007103300f007603801800b4052024), (85,0x6af2aa07101f00e407003381800af04e8264100071030010403e011), (94,0x1d58e0617807f83dc1c80cf05e02ec16e0b205782a413208003c81c4070037), (95,0xeac7032aa07101fe0fd07c03b81c80e006703341800be04e82000e2060028010403e011), (97,0x75638185f02f00ff07e03e01dc0e006002f81000790388104076037), (103,0x1c407c83d01c80cf05e02bc152099), (106,0x3d01c80cf05f02ec16e0b205782b413a099), (107,0xe203e41ea0e4067830015e011), (116,0x6b02e815503880f9070033815e09d04c82000e206002080a003e011), (119,0x2e8155038811e07f03e41c80cd06002bc13c09d04c80f8040011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x758004801d6014a00758000801d6130200758001801d608a60075822b801d608b60075822f801d608c60075823a801d6002e00758209801d6158e0075864a801d6022e0075807f801d600f20075803b801d600de007583f6801d6192e00758279801d608e600758238801d608de00758232801d608c20075822e801d608b200758587801d600ea00db806c8036e08fe00db801a8036e091200db86428036e002200db839a8036e045e00db82518036e02e200db80798036e01aa00db82728036e07ee00db80978036e04ca00db80b68036e0a1e00db845a8036e12f600db84d98036e04be0a18806cc029401b30ac7006cc325401b30077006cc01bc01b3046f006cc0e7c01b30b0f006cc038c01b30ce7006cc277c01b309dd006cc179c01b303770271401d6002e007584e2801d6001200758052801d60002007584c0801d6000600758229801d608ae0075822d801d608be00758231801d6158e0075864a801d600f20075803b801d600de007583f6801d608ea00758239801d608e200758237801d608ca00758230801d608ba0075822c801d61bde00758587801d612ee00758250801d6157e00758008801d609120075801a801d608fe0075800a801d6003e00758117801d61a5200758272801d6016e007580c6801d602ee007584c3801d603ce00c0800fc0294003f06e7000fc15bc003f000b033640056161e0015823780056073e0015856380056192a001585b78005605c20015823d80056098a001583398005601fe0015823a800561bde001582a78005605c6001586a480056000a001581308005610160015812d82412000b00a50002c2174000b05790002c03640ead000380048000e002e000385638000e192a0003807f8000e00020003800180016000a0015811c80056004e0015800a8007e013e001f80748007e003e0075865a801d601d600758262801d610ee0075824e801d6131200758327801d600ea00db84e78036e08d600db83b18036e013200db81a08036e18ce00db80788036e09a200db81eb8036e0d7a00db806d8241a01330ac7004cc32540133006f004cc2c3c01330c75004cc1424190900758327801d608e200758205801d607ce0075823a801d6082600758563801d6192a0075808c801d600f20075803b801d600ea0099823780266073e009984a28026609e60099823980266161e009983db802660fba00998601802660476009983608026601460099804c803be0d9a0d648075c186401d700ed030f40266062e0099837a80c3a003f0001000fc005c003f0009000fc000c003f0005000fc009c003f0015000fc027c003f00e9000fc08fc003f0239000fc11d4003f0413000fc2b1c003f0c95000fc01e4003f0077000fc01d4003f006f000fc11bc003f039f000fc13bc003f0def000fc2e34003f0b0f000fc03bc003f09cf000fc0264003f0e2d000fc007c01d7060f0075c117c01d701610075c116c01d705410075c115c01d709470075c187401d702410075c32b41b49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x47f0052c025c014b07090052c0514014b015503e9401de0942007784bb801de1302007782d8801de08ea00778209801de0fda007784a2801de08e600778238801de027e007780e2801de01fa0077813d801de001600778117801de14c2007782e4801de1a8200778116801de031a0c82800ac000c002b0453000ac115c002b045b000ac117c002b0b0f000ac11cc002b0ac7000ac3254002b006f000ac01e4002b0009000ac0294002b0465000ac1184002b045d000ac1164002b0001000ac25dc002b0011000ac1224002b04a1000ac2604002b0463000ac1314002b0673000ac005c002b00ff000ac11bc002b039f000ac1fb4002b0945000ac11d4002b0245000ac01dc002b047f000ac2dbc002b0015006dc11ec01b70889006dc04d401b707d3006dc23ac01b70005006dc2ea401b70179006dc039401b704850247401de000600778229801de08ae0077822d801de08be00778587801de08e600778563801de192a00778037801de00f200778004801de014a00778232801de08c20077822e801de08b200778000801de12ee00778008801de091200778250801de00ea007784c0801de08c600778262801de0ce60077823a801de002e00778209801de00e2007783f6801de192e007784a2801de08e2007785c6801de027e0077807e801de1a920077813d801de0a92007780f5801de001600778117801de14c2007782e4801de045a007780c681382001700a50005c1b9c0017056f0005c002c0d41) (ReplayFast.packedGroup 2 0x2b0003000ac114c002b0457000ac116c002b045f000ac005c002b0ac7000ac3254002b0079000ac01c4002b006f000ac1fb4002b0c97000ac11d4002b0473000ac0914002b0465000ac1184002b045d000ac1164002b0455000ac2c3c002b0977000ac285c002b0011000ac1224002b0015003bc01dc014b))))
def a22 : List (Nat × Nat) := [(1,0xd605d02aa07101c80e00600200082011), (2,0x1da8d5e17004001fc0e206c0308124060011), (5,0xaa8110038818406002d010006402200e), (10,0x1ac0aa81c407c03b81c80e0067830015e09804001c40c205002080a003c011), (15,0xaa81100388184092030016808002200e), (58,0xd605540e203e01c80e00678300132080030810403c011), (76,0x2aa07100a004d02080a403e011), (108,0x2aa07100e20610248104052011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1829 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1829 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1829 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1829 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1829 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1829 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1829 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1829 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1829 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1829 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1829 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1829 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1829 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1829 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1829 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1829 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1829 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1829 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1829 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1829 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1829 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1829 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1829 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1829 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1829 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1829 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1829 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1829 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1829 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1829 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1829 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1829 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1829 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1829 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1829 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1829 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1829 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1829 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1829 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1829 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1829 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1829 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1829 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1829 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1829 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1829 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1829 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1829 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1829 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1829 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1829 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1829 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1829 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1829 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1829 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1829 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1829 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1829 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1829 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1829 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1829 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1829 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1829 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1829 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1829 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1829 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1829 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1829 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1829 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1829 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1829 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1829 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1829 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1829 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1829 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1829 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1829 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1829 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1829 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1829 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1829 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1829 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1829 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1829 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1829 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1829 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1829 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1829 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1829 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1829 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1829 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1829 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1829 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1829 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1829 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1829 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1829 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1829 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1829 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1829 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1829 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1829 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1829 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1829 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1829 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1829 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1829 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1829 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1829 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1829 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1829 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1829 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1829 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1829 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1829 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1829 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1829 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1829 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1829 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1829 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1829 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1829 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1829 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1829 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1829 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1829 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1829 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1829 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1829 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1829 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1829 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1829 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1829 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1829 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1829 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1829 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1829 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1829 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1829 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1829 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1829 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1829 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1829 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1829 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1829 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1829 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1829 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1829 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1829 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1829 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1829 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1829 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1829 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1829 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1829 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1829 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1829 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1829 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1829 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1829 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1829 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1829 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1829 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1829 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1829 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1829 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 28, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1829 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10652) : outRef i%2≠0 → outRef i/2<1829 ∧ newAt (outRef i/2)=i := by
  by_cases he0_83 : i<5312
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
    · by_cases he41_62 : i<3968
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
          · by_cases he56_59 : i<3776
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
      · by_cases he62_72 : i<4608
        · by_cases he62_67 : i<4288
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
          · by_cases he67_69 : i<4416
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
        · by_cases he72_77 : i<4928
          · by_cases he72_74 : i<4736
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
  · by_cases he83_125 : i<8000
    · by_cases he83_104 : i<6656
      · by_cases he83_93 : i<5952
        · by_cases he83_88 : i<5632
          · by_cases he83_85 : i<5440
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
        · by_cases he93_98 : i<6272
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
          · by_cases he98_101 : i<6464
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
      · by_cases he104_114 : i<7296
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
        · by_cases he114_119 : i<7616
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
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
          · by_cases he119_122 : i<7808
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
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
    · by_cases he125_146 : i<9344
      · by_cases he125_135 : i<8640
        · by_cases he125_130 : i<8320
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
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
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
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
        · by_cases he135_140 : i<8960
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
          · by_cases he140_143 : i<9152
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
      · by_cases he146_156 : i<9984
        · by_cases he146_151 : i<9664
          · by_cases he146_148 : i<9472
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
        · by_cases he156_161 : i<10304
          · by_cases he156_158 : i<10112
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
          · by_cases he161_164 : i<10496
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10652 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10652 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10652 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10652 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10652 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10652 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10652 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10652 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10652 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10652 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10652 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10652 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10652 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10652 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10652 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10652 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10652 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10652 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10652 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10652 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10652 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10652 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10652 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10652 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10652 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10652 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10652 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10652 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 37, newAt (1792+i.val)<10652 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1829) : newAt i<10652 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
